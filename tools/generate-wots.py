#!/usr/bin/env python3
"""Write the lemmas of the rounds of the one-time key subroutine from the bytecode in Code.lean.

Round `i`, for `i` from 1 to 35, stores the end of chain `i - 1`, writes the index `i` at 0x23 and
runs chain `i`.
"""

import argparse
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CODE = ROOT / "LeanSphincsFv/Code.lean"
OUT = ROOT / "LeanSphincsFv/Wots"

# The return point of chain 0 and the address of the chain subroutine.
FIRST_RETURN = 0x1AAE
CHAIN = 0x376
ROUNDS = 35
# Rounds per file of lemmas.
SPLIT = 18

GAS = {0x5B: 1, 0x52: 3, 0x01: 3, 0x35: 3, 0x1B: 3, 0x56: 8}


def read_code() -> bytes:
    """The bytes of the code, from the number and the size in Code.lean."""
    text = CODE.read_text()
    size = int(re.search(r"def CODE_SIZE : Nat := (\d+)", text).group(1))
    number = int(re.search(r"def CODE_NUMBER : Nat :=\s*0x([0-9a-f]+)", text).group(1), 16)
    return number.to_bytes(size, "big")


def ops(code: bytes, pc: int):
    """The opcodes from `pc` to the first JUMP, inclusive: (pc, opcode, data)."""
    while True:
        op = code[pc]
        n = op - 0x5F if 0x60 <= op <= 0x7F else 0
        yield pc, op, int.from_bytes(code[pc + 1:pc + 1 + n], "big")
        if op == 0x56:
            return
        pc += 1 + n


def gas_of(op: int) -> int:
    """The gas of an opcode of a round."""
    if 0x5F <= op <= 0x9F:
        return 2 if op == 0x5F else 3
    return GAS[op]


def rounds(code: bytes) -> list[dict]:
    """The facts of each round, checked against the expected shape of the code."""
    out = []
    ret = FIRST_RETURN
    for i in range(1, ROUNDS + 1):
        listed = list(ops(code, ret))
        # JUMPDEST, PUSH of the address of the end of chain i - 1, MSTORE.
        (p0, o0, _), (p1, o1, s), (p2, o2, _) = listed[:3]
        assert o0 == 0x5B and 0x60 <= o1 <= 0x61 and o2 == 0x52, f"round {i} at {ret:#x}"
        assert s == 0x88 + 18 * (i - 1), f"round {i} stores at {s:#x}"
        seg = listed[3:]
        # PUSH32 of the index, PUSH1 0x23, MSTORE.
        assert seg[0][1] == 0x7F and seg[0][2] == i << 248, f"round {i} index"
        assert seg[1][1:] == (0x60, 0x23) and seg[2][1] == 0x52, f"round {i} index store"
        assert seg[-2][1:] == (0x61, CHAIN) and seg[-1][1] == 0x56, f"round {i} call"
        gas = sum(gas_of(op) for _, op, _ in seg)
        if i < ROUNDS:
            nxt = seg[3][2]
            assert seg[3][1] == 0x61, f"round {i} return"
        else:
            nxt = None
        out.append({"i": i, "ret": ret, "store": p2, "s": s, "seg": p2 + 1,
                    "steps": len(seg), "gas": gas, "next": nxt})
        ret = nxt
    return out


HEADER = """module

public import LeanSphincsFv.Wots.{imports}

/-!
# {title}

`tools/generate-wots.py` writes this file from the bytecode, and checks it with `--check`.
-/

@[expose] public section

-- The steps rewrite with one simp set, whose rules each segment uses only in part.
set_option linter.unusedSimpArgs false

namespace LeanSphincsFv

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)

variable {{fork : Fork}} {{message : Message fork}} {{state : TransactionState}}
  {{substate : Substate}} {{returnData : ByteArray}}

"""


def stack(i: int) -> str:
    """The stack under the return address during round `i`."""
    return "p :: 0x27a :: dg :: 0x2281 :: ok :: ret :: rest"


def after(i: int) -> str:
    """The stack under the end of chain `i`, after its call."""
    return "ok :: ret :: rest" if i == ROUNDS else stack(i)


def seg_lemma(r: dict) -> str:
    """The lemma of the segment of round `i`: from after the store to the call of chain `i`."""
    i = r["i"]
    ret = "0x2281" if i == ROUNDS else f"{r['next']:#x}"
    return (
        f"/-- Round {i}: the index of chain {i} at 0x23, then the call of the chain. -/\n"
        f"theorem wots_seg_{i} (hfork : .shapella ≤ fork) {{dg p ok ret : U256}}\n"
        "    {rest : List U256} {size : Nat} {Q P8 W E : ByteArray} {gas : Nat}\n"
        "    (hQ : Q.size = 35) (hsize : 0xa0 ≤ size) (hrest : rest.length ≤ 1000)\n"
        f"    (hgas : {r['gas']} ≤ gas) :\n"
        f"    Hoare fork (Known CODE message {r['seg']:#x} ({stack(i)}) size\n"
        f"        [(0, chainA Q {i - 1}), (0, Q), (0x60, P8), (0x68, W), (0x88, E)] gas state\n"
        "        substate returnData)\n"
        "      (Known CODE message 0x376\n"
        f"        (dShift dg {i} :: cdWord message.data p (4 + 18 * {i}) :: {ret} ::\n"
        f"          {after(i)}) size\n"
        f"        [(0, chainA Q {i}), (0, Q), (0x60, P8), (0x68, W), (0x88, E)]\n"
        f"        (gas - {r['gas']}) state substate returnData) := by\n"
        f"  iterate {r['steps']} sp_stepK [hQ]\n"
        "  refine Triple.of_imp fun _ h => ?_\n"
        f"  have h1 := h.mono (fewer := [(0x23, wordBytes (indexWord {i})), (0, Q), (0x60, P8),\n"
        "    (0x68, W), (0x88, E)]) (by simp [indexWord])\n"
        "  have h2 := h1.readFacts (start := 0) (length := 39) (readFacts_chainA hQ)\n"
        "  exact h2.mono (by simp)\n\n"
    )


def round_lemma(r: dict) -> str:
    """The lemma of round `i`: from the return of chain `i - 1` to the return of chain `i`."""
    i = r["i"]
    nxt = 0x2281 if i == ROUNDS else r["next"]
    cost = 4 + 3 + r["gas"]
    bound = 990
    return (
        f"/-- Round {i}: the end of chain {i - 1} is stored, then chain {i} runs. -/\n"
        f"theorem wots_round_{i} (hfork : .shapella ≤ fork) {{dg p ok ret : U256}}\n"
        "    {rest : List U256} {data Q P8 W : ByteArray} {budget : Nat}\n"
        "    (hdata : data = message.data) (hQ : Q.size = 35) (hP8 : P8.size = 8)\n"
        f"    (hW : W.size = 32) (hrest : rest.length ≤ {bound})\n"
        f"    (hb : {cost} + chainGas (digit (dShift dg {i})) ≤ budget) :\n"
        f"    Hoare fork (WotsPre message {r['ret']:#x} (endWord data Q dg p {i - 1})\n"
        f"        ({stack(i)}) (chainA Q {i - 1}) Q P8 W\n"
        f"        (ends data Q dg p {i - 1}) budget state substate returnData)\n"
        f"      (WotsPre message {nxt:#x} (endWord data Q dg p {i})\n"
        f"        ({after(i)}) (chainA Q {i}) Q P8 W (ends data Q dg p {i})\n"
        f"        (budget - ({cost} + chainGas (digit (dShift dg {i})))) state substate\n"
        "        returnData) := by\n"
        "  subst hdata\n"
        "  have hA : ∀ i, (chainA Q i).size = 39 := fun i => by\n"
        "    rw [ByteArray.size_append, hQ, size_memoryReadBytes (by rw [size_wordBytes]; omega)]\n"
        "  unfold WotsPre\n"
        "  refine Triple.seq (Grown.lift (cost := 4) (fun size gas hs hg => by\n"
        "    sp_stepK\n"
        "    sp_stepK\n"
        "    exact Triple.of_imp fun _ h => h) (by omega)) ?_\n"
        f"  refine Triple.seq (storeEnd (pc := {r['store']:#x}) (by sp_code) (by sp_code)\n"
        "    (by rw [hA]; omega) (by omega) hP8 hW (by rw [size_ends]) (by unfold WOTS_TOP; omega)\n"
        "    (by omega)) ?_\n"
        f"  refine Triple.seq (Grown.lift (cost := {r['gas']}) (fun size gas hs hg =>\n"
        f"    wots_seg_{i} hfork hQ (by omega) (by omega) hg) (by omega)) ?_\n"
        f"  refine Triple.seq (Grown.lift (cost := chainGas (digit (dShift dg {i})))\n"
        "    (fun size gas hs hg => chain hfork (hA _) ?hF (by omega)\n"
        "      (by simp only [List.length_cons]; omega) (valid_dest (by decide)) hg) (by omega)) ?_\n"
        "  case hF =>\n"
        "    intro f hf\n"
        "    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf\n"
        "    rcases hf with rfl | rfl | rfl | rfl <;> simp [Apart, hQ, hP8, hW]\n"
        "  exact Triple.of_imp fun _ h => Grown.weaken h (fun f hf => hf) (Nat.le_refl _) (by omega)\n\n"
    )


def render_rounds(rs: list[dict], part: int) -> str:
    """A file of the lemmas of some rounds."""
    first, last = rs[0]["i"], rs[-1]["i"]
    text = HEADER.format(imports="Round",
                         title=f"The rounds {first} to {last} of the one-time key subroutine")
    for r in rs:
        text += seg_lemma(r) + round_lemma(r)
    return text + "end LeanSphincsFv\n"


def render_all(rs: list[dict]) -> str:
    """The file of the gas of every round, and of the rounds by their number."""
    text = HEADER.format(imports="Rounds0\npublic import LeanSphincsFv.Wots.Rounds1",
                         title="The rounds of the one-time key subroutine, by their number")
    pcs = ", ".join(f"{r['ret']:#x}" for r in rs) + ", 0x2281"
    gases = ", ".join(str(4 + 3 + r["gas"]) for r in rs)
    text += (
        "/-- The return points of the 36 calls of the chain subroutine. -/\n"
        f"def RET_PCS : List Nat :=\n  [\n{wrap(pcs)}]\n\n"
        "/-- The return point of the call of chain `k`. -/\n"
        "def retPc (k : Nat) : Nat := RET_PCS.getD k 0\n\n"
        "/-- The gas of the rounds 1 to 35 but their chains. -/\n"
        f"def ROUND_GASES : List Nat :=\n  [0,\n{wrap(gases)}]\n\n"
        "/-- The gas of round `i` but its chain. -/\n"
        "def roundGas (i : Nat) : Nat := ROUND_GASES.getD i 0\n\n"
        "/-- Round `i`, for `i` from 1 to 34: the end of chain `i - 1` is stored, then chain `i`\n"
        "runs. -/\n"
        "theorem wots_round (hfork : .shapella ≤ fork) {dg p ok ret : U256} {rest : List U256}\n"
        "    {data Q P8 W : ByteArray} {budget : Nat} {i : Nat} (h1 : 1 ≤ i) (h34 : i ≤ 34)\n"
        "    (hdata : data = message.data) (hQ : Q.size = 35) (hP8 : P8.size = 8)\n"
        "    (hW : W.size = 32) (hrest : rest.length ≤ 990)\n"
        "    (hb : roundGas i + chainGas (digit (dShift dg i)) ≤ budget) :\n"
        "    Hoare fork (WotsPre message (retPc (i - 1)) (endWord data Q dg p (i - 1))\n"
        "        (p :: 0x27a :: dg :: 0x2281 :: ok :: ret :: rest) (chainA Q (i - 1)) Q P8 W\n"
        "        (ends data Q dg p (i - 1)) budget state substate returnData)\n"
        "      (WotsPre message (retPc i) (endWord data Q dg p i)\n"
        "        (p :: 0x27a :: dg :: 0x2281 :: ok :: ret :: rest) (chainA Q i) Q P8 W\n"
        "        (ends data Q dg p i) (budget - (roundGas i + chainGas (digit (dShift dg i))))\n"
        "        state substate returnData) := by\n"
        "  match i, h1, h34 with\n"
    )
    for r in rs[:-1]:
        text += (f"  | {r['i']}, _, _ => exact wots_round_{r['i']} hfork hdata hQ hP8 hW hrest hb\n")
    text += "  | 0, h, _ => exact absurd h (by omega)\n"
    text += "  | _ + 35, _, h => exact absurd h (by omega)\n\n"
    return text + "end LeanSphincsFv\n"


def wrap(items: str) -> str:
    """A list of numbers over lines of at most 100 columns, indented by 4."""
    lines, line = [], "   "
    for item in items.split(", "):
        if len(line) + len(item) + 2 > 100:
            lines.append(line.rstrip())
            line = "   "
        line += " " + item + ","
    lines.append(line.rstrip(","))
    return "\n".join(lines)


def outputs() -> dict[Path, str]:
    """Every generated file and its text."""
    rs = rounds(read_code())
    return {
        OUT / "Rounds0.lean": render_rounds(rs[:SPLIT], 0),
        OUT / "Rounds1.lean": render_rounds(rs[SPLIT:], 1),
        OUT / "Rounds.lean": render_all(rs),
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="fail if a file differs")
    args = parser.parse_args()
    stale = False
    for path, text in outputs().items():
        if args.check:
            if not path.exists() or path.read_text() != text:
                print(f"{path} is out of date: run tools/generate-wots.py", file=sys.stderr)
                stale = True
        else:
            path.write_text(text)
    return 1 if stale else 0


if __name__ == "__main__":
    sys.exit(main())
