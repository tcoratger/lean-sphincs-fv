#!/usr/bin/env python3
"""Write the lemmas of the 16 FORS calls of the body from the bytecode in Code.lean."""

import argparse
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CODE = ROOT / "LeanSphincsFv/Code.lean"
OUTPUT = ROOT / "LeanSphincsFv/Body/ForsCalls.lean"
PHASE = ROOT / "LeanSphincsFv/Body/ForsPhase.lean"

# The return points of the 16 calls of `fors`, in order.
RETS = [0x29D5, 0x29F1, 0x2A0E, 0x2A2B, 0x2A48, 0x2A65, 0x2A82, 0x2A9F, 0x2ABD, 0x2ADB, 0x2AF9,
        0x2B17, 0x2B35, 0x2B53, 0x2B71, 0x2B8C]
# JUMPDEST and PUSH of the position of the root, before its MSTORE.
RET_GAS = 1 + 3
# The calls of trees 1 to 14: 13 pushes and stack operations, then JUMP.
CALL_GAS = 13 * 3 + 8
# The call of tree 15 returns to the point that the stack already holds.
LAST_CALL_GAS = 12 * 3 + 8

S0 = "11148#256 :: B0 :: 11169#256 :: A0 :: p :: T :: Pw :: d :: root :: m1 :: []"
S0_TAIL = "B0 :: 11169#256 :: A0 :: p :: T :: Pw :: d :: root :: m1 :: []"


def wrap(text: str) -> str:
    """Break the lines of `text` longer than 100 columns at spaces, indenting the rest."""
    out = []
    for line in text.split("\n"):
        indent = len(line) - len(line.lstrip())
        while len(line) > 100:
            cut = line.rfind(" :: ", 0, 97)
            cut = cut + 3 if cut > indent else line.rfind(" ", 0, 100)
            out.append(line[:cut].rstrip())
            line = " " * (indent + 4) + line[cut:].lstrip()
        out.append(line)
    return "\n".join(out)


def read_code() -> bytes:
    """The bytes of the code, from the number and the size in Code.lean."""
    text = CODE.read_text()
    size = int(re.search(r"def CODE_SIZE : Nat := (\d+)", text).group(1))
    number = int(re.search(r"def CODE_NUMBER : Nat :=\s*0x([0-9a-f]+)", text).group(1), 16)
    return number.to_bytes(size, "big")


def store_pc(code: bytes, ret: int) -> tuple[int, int]:
    """The position of the MSTORE after a return point, and the position it stores at."""
    assert code[ret] == 0x5B
    op = code[ret + 1]
    assert op in (0x60, 0x61)
    pc = ret + 1 + 1 + (op - 0x5F)
    assert code[pc] == 0x52
    return pc, int.from_bytes(code[ret + 2:pc], "big")


def tword(c: int) -> str:
    """The word of the leaf index of tree `c`, as the code computes it."""
    if c == 0:
        return "bitwiseShr 246#256 d"
    return (f"bitwiseOr {c * 1024}#256 (bitwiseAnd (bitwiseShr {246 - 10 * c}#256 d) "
            "1023#256)")


def opening(c: int) -> int:
    """The position of the opening of tree `c` after the start of the signature."""
    return 18 + 198 * c


def render(code: bytes) -> str:
    out = [
        "module\n\n",
        "public import LeanSphincsFv.Steps\n\n",
        "/-!\n",
        "# The calls of `fors` in the body\n\n",
        "At each return point, the code stores the root after the roots before it, then calls\n",
        "`fors` for the next tree.\n\n",
        "`tools/generate-fors-calls.py` writes this file from the bytecode, and checks it with\n",
        "`--check`.\n",
        "-/\n\n",
        "@[expose] public section\n\n",
        "namespace LeanSphincsFv\n\n",
        "open EthLib.Base (Fork U256)\n",
        "open EthLib.Execution.Evm\n",
        "open EthLib.Execution.Evm.Logic\n",
        "open EthLib.Execution.State (TransactionState)\n\n",
        "variable {fork : Fork} {message : Message fork} {state : TransactionState}\n",
        "  {substate : Substate} {returnData : ByteArray} {size gas : Nat}\n",
        "  {facts : List (Nat × ByteArray)} {F B0 A0 T Pw d p root m1 r : U256}\n\n",
    ]
    for c, ret in enumerate(RETS):
        pc, s = store_pc(code, ret)
        assert s == 0x88 + 18 * c
        rest = f"F :: {S0}" if c < 15 else S0_TAIL
        out.append(
            f"/-- At the return point of tree {c}, the position of its root. -/\n"
            f"theorem retStore_{c} (hgas : {RET_GAS} ≤ gas) :\n"
            f"    Hoare fork (Known CODE message {ret} (r :: {rest}) size facts gas state\n"
            f"        substate returnData)\n"
            f"      (Known CODE message {pc} ({s}#256 :: r :: {rest}) size facts\n"
            f"        (gas - {RET_GAS}) state substate returnData) := by\n"
            f"  iterate 2 sp_stepK\n"
            f"  exact Triple.of_imp fun _ h => h\n\n"
        )
    for c in range(1, 16):
        pc, _ = store_pc(code, RETS[c - 1])
        start = pc + 1
        if c < 15:
            target = (f"({tword(c)}) :: F :: add p {opening(c)}#256 :: {RETS[c]}#256 :: "
                      f"F :: {S0}")
            gas, steps = CALL_GAS, 14
        else:
            target = f"({tword(c)}) :: F :: add p {opening(c)}#256 :: {S0}"
            gas, steps = LAST_CALL_GAS, 13
        out.append(
            f"/-- The call of `fors` for tree {c}. -/\n"
            f"theorem forsCall_{c} (hfork : .shapella ≤ fork) (hgas : {gas} ≤ gas) :\n"
            f"    Hoare fork (Known CODE message {start} (F :: {S0}) size facts gas state\n"
            f"        substate returnData)\n"
            f"      (Known CODE message 0xaa ({target}) size facts (gas - {gas}) state\n"
            f"        substate returnData) := by\n"
            f"  iterate {steps} sp_stepK\n"
            f"  exact Triple.of_imp fun _ h => h\n\n"
        )
    out.append("end LeanSphincsFv\n")
    return "".join(out)


def render_phase(code: bytes) -> str:
    s0 = ("11148#256 :: leafWord0 Pw d :: 11169#256 :: treeWord0 Pw d :: p :: tailWord Pw :: Pw "
          ":: d :: root :: m1 :: []")
    s0_tail = ("leafWord0 Pw d :: 11169#256 :: treeWord0 Pw d :: p :: tailWord Pw :: Pw :: d :: "
               "root :: m1 :: []")
    gs = [CALL_GAS] * 14 + [LAST_CALL_GAS, 0]

    def frame(c: int) -> str:
        t = f"({tword(c)})"
        if c < 15:
            return (f"{t} :: forsWord Pw d :: add p {opening(c)}#256 :: {RETS[c]}#256 :: "
                    f"forsWord Pw d :: {s0}")
        return f"{t} :: forsWord Pw d :: add p {opening(c)}#256 :: {s0}"

    out = [
        "module\n\n",
        "public import LeanSphincsFv.Body.Fors\n",
        "public import LeanSphincsFv.Body.ForsCalls\n\n",
        "/-!\n",
        "# The 16 FORS rounds of the body\n\n",
        "`tools/generate-fors-calls.py` writes this file from the bytecode, and checks it with\n",
        "`--check`.\n",
        "-/\n\n",
        "@[expose] public section\n\n",
        "namespace LeanSphincsFv\n\n",
        "open EthLib.Base (Fork U256)\n",
        "open EthLib.Execution.Evm\n",
        "open EthLib.Execution.Evm.Logic\n",
        "open EthLib.Execution.State (TransactionState)\n\n",
        "variable {fork : Fork} {message : Message fork} {state : TransactionState}\n",
        "  {substate : Substate} {returnData : ByteArray} {Pw d p root m1 : U256} {budget : Nat}\n\n",
    ]
    for c, ret in enumerate(RETS):
        pc, _ = store_pc(code, ret)
        ht = "(toNat_tword0 d)" if c == 0 else f"(toNat_tword d (c := {c}) (by decide) (by decide))"
        if c < 15:
            nxt = f"(fun _ _ _ hg => forsCall_{c + 1} hfork hg)"
            post_pc, post = "0xaa", frame(c + 1)
        else:
            nxt = "(fun _ _ _ _ => Triple.of_imp fun _ h => by rw [Nat.sub_zero]; exact h)"
            post_pc, post = "0x2b91", s0_tail
        g = gs[c]
        out.append(
            f"/-- FORS round {c}. -/\n"
            f"theorem forsRound_{c} (hfork : .shapella ≤ fork) (hp : p.toNat + 5646 < 2 ^ 64)\n"
            f"    (hgas : FORS_GAS + {RET_GAS} + 3 + {g} ≤ budget) :\n"
            f"    Hoare fork (ForsAt message 0xaa ({frame(c)}) Pw d p {c} budget state substate\n"
            f"        returnData)\n"
            f"      (ForsAt message {post_pc} ({post}) Pw d p {c + 1}\n"
            f"        (budget - (FORS_GAS + {RET_GAS} + 3 + {g})) state substate returnData) :=\n"
            f"  forsStep hfork (c := {c}) (s := {0x88 + 18 * c}) (pcRet := {ret}) (pcStore := {pc})\n"
            f"    (by decide) rfl {ht}\n"
            f"    (by rw [toNat_addp (by omega)]) hp (by simp) (by decide)\n"
            f"    (valid_dest (by decide)) (fun _ _ _ _ hg => retStore_{c} hg)\n"
            f"    (by rw [CodeAt.size_code]; decide) (by sp_code)\n"
            f"    {nxt} hgas\n\n"
        )
    out.append(
        "/-- The gas of the 16 FORS rounds: each `fors`, the store of its root and the next "
        "call. -/\n"
        f"def FORS_PHASE_GAS : Nat := 16 * (FORS_GAS + {RET_GAS} + 3) + 14 * {CALL_GAS} + "
        f"{LAST_CALL_GAS}\n\n"
        "/-- The 16 FORS rounds, from the call of tree 0 to the store of the root of tree 15. -/\n"
        "theorem forsPhase (hfork : .shapella ≤ fork) (hp : p.toNat + 5646 < 2 ^ 64)\n"
        "    (hgas : FORS_PHASE_GAS ≤ budget) :\n"
        f"    Hoare fork (ForsAt message 0xaa ({frame(0)}) Pw d p 0 budget state substate\n"
        "        returnData)\n"
        f"      (ForsAt message 0x2b91 ({s0_tail}) Pw d p 16\n"
        "        (budget - FORS_PHASE_GAS) state substate returnData) := by\n"
        "  unfold FORS_PHASE_GAS at hgas ⊢\n"
    )
    for c in range(16):
        out.append(f"  refine Triple.seq (forsRound_{c} hfork hp ?_) ?_\n  · generalize FORS_GAS = F at *; omega\n")
    out.append("  exact Triple.of_imp fun _ h => h.weaken (by generalize FORS_GAS = F at *; omega)\n\n")
    out.append("end LeanSphincsFv\n")
    return "".join(out)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="fail if the file differs")
    args = parser.parse_args()
    code = read_code()
    outputs = {OUTPUT: wrap(render(code)), PHASE: wrap(render_phase(code))}
    if args.check:
        for path, text in outputs.items():
            if path.read_text() != text:
                print(f"{path} is out of date: run tools/generate-fors-calls.py", file=sys.stderr)
                return 1
        return 0
    for path, text in outputs.items():
        path.write_text(text)
    return 0


if __name__ == "__main__":
    sys.exit(main())
