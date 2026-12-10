#!/usr/bin/env python3
"""Write the lemmas of the 16 digits of the chain subroutine from the bytecode in Code.lean."""

import argparse
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CODE = ROOT / "LeanSphincsFv/Code.lean"
OUTPUT = ROOT / "LeanSphincsFv/Wots/ChainDigits.lean"

# The entry of the subroutine, the number of steps of a chain and the bytes of one step.
ENTRY = 0x376
STEPS = 15
STEP_BYTES = 43
STEP_GAS = 62
# SWAP1 and JUMP back to the caller.
RETURN_GAS = 3 + 8


def read_code() -> bytes:
    """The bytes of the code, from the number and the size in Code.lean."""
    text = CODE.read_text()
    size = int(re.search(r"def CODE_SIZE : Nat := (\d+)", text).group(1))
    number = int(re.search(r"def CODE_NUMBER : Nat :=\s*0x([0-9a-f]+)", text).group(1), 16)
    return number.to_bytes(size, "big")


def dispatch(code: bytes, x: int) -> tuple[int, int, int]:
    """The opcodes, the gas and the first step of the leaf of digit `x`, from the entry.

    The stack starts as `d :: v :: ret`, with `x` the 4 high bits of `d`.
    The dispatch ends when `v` is on top, after the JUMPDEST of a leaf that is a jump target.
    """
    d = x << 252
    stack: list = [d, "v", "ret"]
    pc, gas, ops = ENTRY, 0, 0
    while True:
        op = code[pc]
        if stack[0] == "v" and op != 0x5B:
            return ops, gas, pc
        ops += 1
        if op == 0x5B:
            gas += 1
            pc += 1
        elif 0x60 <= op <= 0x7F:
            n = op - 0x5F
            stack.insert(0, int.from_bytes(code[pc + 1:pc + 1 + n], "big"))
            gas += 3
            pc += 1 + n
        elif op == 0x81:
            stack.insert(0, stack[1])
            gas += 3
            pc += 1
        elif op in (0x10, 0x11):
            a, b = stack.pop(0), stack.pop(0)
            stack.insert(0, int(a < b if op == 0x10 else a > b))
            gas += 3
            pc += 1
        elif op == 0x57:
            dest, cond = stack.pop(0), stack.pop(0)
            gas += 10
            pc = dest if cond else pc + 1
        elif op == 0x50:
            stack.pop(0)
            gas += 2
            pc += 1
        else:
            raise ValueError(f"unexpected opcode {op:#x} at {pc:#x}")


TAIL = bytes.fromhex("602752602852603a5f20")


def leaf(code: bytes, x: int, start: int) -> bool:
    """Check that the leaf of digit `x` holds the steps `x` to 14, then SWAP1 and JUMP.

    The step of index 0 pushes its index by PUSH0: the result says whether the leaf starts so.
    """
    pc = start
    push0 = x == 0 and code[pc:pc + 11] == bytes([0x5F]) + TAIL
    for j in range(x, STEPS):
        if j == 0 and push0:
            pc += 11
            continue
        if code[pc:pc + STEP_BYTES] != bytes([0x7F, j]) + bytes(31) + TAIL:
            raise ValueError(f"step {j} of digit {x} is not at {pc:#x}")
        pc += STEP_BYTES
    if code[pc:pc + 2] != bytes([0x90, 0x56]):
        raise ValueError(f"digit {x} does not return at {pc:#x}")
    return push0


HEADER = """module

public import LeanSphincsFv.Wots.HashStep

/-!
# The 16 digits of the chain subroutine

`tools/generate-chain.py` writes this file from the bytecode, and checks it with `--check`.

Each lemma runs the subroutine for one digit: the tests on the digit, then its steps.
-/

@[expose] public section

-- The steps rewrite with one simp set, whose rules each digit uses only in part.
set_option linter.unusedSimpArgs false
-- Every digit takes the same hypotheses, which digit 15, with no hash, uses only in part.
set_option linter.unusedVariables false

namespace LeanSphincsFv

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {message : Message fork} {state : TransactionState} {substate : Substate}
  {returnData : ByteArray}

"""

SIMP = ("lessThan_digit, greaterThan_digit, hx, BitVec.reduceToNat, Nat.reducePow,\n"
        "    Nat.reduceMod, Nat.reduceDiv, Nat.reduceLT, ↓reduceIte")


def lemma(x: int, ops: int, start: int, gas: int, push0: bool) -> str:
    """The lemma of digit `x`."""
    n = steps = STEPS - x
    ladder = ""
    first, value = x, "v"
    if push0:
        ladder = (
            f"  refine Triple.seq (hashStep0 (pc := {start:#x}) (by unfold StepAt0 TailAt; decide +kernel)\n"
            "    hfork hA hF hsize (by simp; omega) (by omega)) ?_\n"
        )
        first, value, n, start = x + 1, f"(stepWord A {x} v)", n - 1, start + 11
    if n > 0:
        ladder += (
            f"  refine Triple.seq (ladderSteps hfork hA hF hsize (by simp; omega) {n} {first} "
            f"{start:#x} {value} _\n"
            "    (by unfold StepAt TailAt; decide +kernel) (by omega)) ?_\n"
        )
    return (
        f"/-- The chain subroutine at digit {x}: {n} steps, for {gas} gas. -/\n"
        f"theorem chain_{x} (hfork : .shapella ≤ fork) {{d v ret : U256}} {{rest : List U256}}\n"
        "    {size : Nat} {A : ByteArray} {F : List (Nat × ByteArray)} {gas : Nat}\n"
        "    (hA : A.size = 0x27) (hF : ∀ f ∈ F, Apart 0x27 0x21 f = true) (hsize : 0x48 ≤ size)\n"
        "    (hrest : rest.length ≤ 1000)\n"
        "    (hret : isValidJumpDest (validJumpDestinations CODE) ret.toNat = true)\n"
        f"    (hx : digit d = {x}) (hgas : {gas} ≤ gas) :\n"
        "    Hoare fork (Known CODE message 0x376 (d :: v :: ret :: rest) size ((0, A) :: F) gas\n"
        "        state substate returnData)\n"
        f"      (Known CODE message ret.toNat (ladder A {x} {steps} v :: rest) size ((0, A) :: F)\n"
        f"        (gas - {gas}) state substate returnData) := by\n"
        f"  iterate {ops} sp_stepK [{SIMP}]\n"
        + ladder
        + "  sp_stepK\n"
        "  sp_stepK\n"
        + (f"  exact Triple.of_imp fun _ h => by\n"
           f"    rw [show ladder A {x} {steps} v = ladder A {x + 1} {steps - 1} (stepWord A {x} v) from rfl]\n"
           "    exact h\n\n" if push0
           else "  exact Triple.of_imp fun _ h => h\n\n")
    )


def render(code: bytes) -> str:
    """The Lean file of the 16 digits."""
    out = [HEADER]
    gases = []
    for x in range(16):
        ops, gas, start = dispatch(code, x)
        push0 = leaf(code, x, start)
        total = gas + STEP_GAS * (STEPS - x) - push0 + RETURN_GAS
        gases.append(total)
        out.append(lemma(x, ops, start, total, push0))
    table = ", ".join(str(g) for g in gases)
    out.append(
        "/-- The gas of the chain subroutine at each digit. -/\n"
        f"def CHAIN_GASES : List Nat :=\n  [{table}]\n\n"
        "/-- The gas of the chain subroutine at a digit. -/\n"
        "def chainGas (x : Nat) : Nat := CHAIN_GASES.getD x 0\n\n"
        "/-- A bound on the gas of the chain subroutine, at every digit. -/\n"
        f"def CHAIN_GAS : Nat := {max(gases)}\n\n"
        "/-- The gas at a digit is at most the bound. -/\n"
        "theorem chainGas_le (x : Nat) : chainGas x ≤ CHAIN_GAS := by\n"
        "  match x with\n"
        + "".join(f"  | {x} => decide\n" for x in range(16))
        + "  | _ + 16 => simp [chainGas, CHAIN_GASES]\n\n"
        "/-- The chain subroutine, from the digit of its first word. -/\n"
        "theorem chain_digit (hfork : .shapella ≤ fork) {d v ret : U256} {rest : List U256}\n"
        "    {size : Nat} {A : ByteArray} {F : List (Nat × ByteArray)} {gas : Nat}\n"
        "    (hA : A.size = 0x27) (hF : ∀ f ∈ F, Apart 0x27 0x21 f = true) (hsize : 0x48 ≤ size)\n"
        "    (hrest : rest.length ≤ 1000)\n"
        "    (hret : isValidJumpDest (validJumpDestinations CODE) ret.toNat = true)\n"
        "    (hgas : chainGas (digit d) ≤ gas) :\n"
        "    Hoare fork (Known CODE message 0x376 (d :: v :: ret :: rest) size ((0, A) :: F) gas\n"
        "        state substate returnData)\n"
        "      (Known CODE message ret.toNat (ladder A (digit d) (15 - digit d) v :: rest) size\n"
        "        ((0, A) :: F) (gas - chainGas (digit d)) state substate returnData) := by\n"
        "  have hlt : digit d < 16 := by\n"
        "    unfold digit\n"
        "    have := d.isLt\n"
        "    omega\n"
        "  obtain ⟨x, hx⟩ : ∃ x, digit d = x := ⟨_, rfl⟩\n"
        "  rw [hx] at hlt hgas ⊢\n"
        "  match x, hlt, hx with\n"
    )
    for x in range(16):
        out.append(
            f"  | {x}, _, hx => exact chain_{x} hfork hA hF hsize hrest hret hx hgas\n"
        )
    out.append("  | _ + 16, h, _ => exact absurd h (by omega)\n")
    out.append("\nend LeanSphincsFv\n")
    return "".join(out)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="fail if the file differs")
    args = parser.parse_args()
    text = render(read_code())
    if args.check:
        if OUTPUT.read_text() != text:
            print(f"{OUTPUT} is out of date: run tools/generate-chain.py", file=sys.stderr)
            return 1
        return 0
    OUTPUT.write_text(text)
    return 0


if __name__ == "__main__":
    sys.exit(main())
