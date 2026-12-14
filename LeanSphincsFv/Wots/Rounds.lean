module

public import LeanSphincsFv.Wots.Rounds0
public import LeanSphincsFv.Wots.Rounds1

/-!
# The rounds of the one-time key subroutine, by their number

- `tools/generate-wots.py` writes this file from the bytecode, and its `--check` checks it.
-/

@[expose] public section

-- The steps rewrite with one simp set, whose rules each segment uses only in part.
set_option linter.unusedSimpArgs false

namespace LeanSphincsFv

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {message : Message fork} {state : TransactionState}
  {substate : Substate} {returnData : ByteArray}

/-- The return points of the 40 calls of the chain subroutine. -/
def RET_PCS : List Nat :=
  [
    0x1ab8, 0x1af0, 0x1b28, 0x1b60, 0x1b98, 0x1bd0, 0x1c08, 0x1c41, 0x1c7a, 0x1cb3, 0x1cec, 0x1d25,
    0x1d5e, 0x1d98, 0x1dd2, 0x1e0c, 0x1e46, 0x1e80, 0x1eba, 0x1ef4, 0x1f2e, 0x1f68, 0x1fa2, 0x1fdc,
    0x2016, 0x2050, 0x208a, 0x20c4, 0x20fe, 0x2138, 0x2172, 0x21ac, 0x21e6, 0x2220, 0x225a, 0x2294,
    0x22ce, 0x2308, 0x2342, 0x2375]

/-- The return point of the call of chain `k`. -/
def retPc (k : Nat) : Nat := RET_PCS.getD k 0

/-- The gas of the rounds 1 to 39 but their chains. -/
def ROUND_GASES : List Nat :=
  [0,
    51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51,
    51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 42]

/-- The gas of round `i` but its chain. -/
def roundGas (i : Nat) : Nat := ROUND_GASES.getD i 0

/-- Round `i`, from 1 to 38, stores the end of chain `i - 1`, then runs chain `i`. -/
theorem wots_round (hfork : .shapella ≤ fork) {dg p ret : U256} {rest : List U256}
    {data Q P10 W : ByteArray} {budget : Nat} {i : Nat} (h1 : 1 ≤ i) (h38 : i ≤ 38)
    (hdata : data = message.data) (hQ : Q.size = 37) (hP10 : P10.size = 10)
    (hW : W.size = 32) (hrest : rest.length ≤ 990)
    (hb : roundGas i + chainGas (digit (dShift dg i)) ≤ budget) :
    Hoare fork (WotsPre message (retPc (i - 1)) (endWord data Q dg p (i - 1))
        (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) (chainA Q (i - 1)) Q P10 W
        (ends data Q dg p (i - 1)) budget state substate returnData)
      (WotsPre message (retPc i) (endWord data Q dg p i)
        (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) (chainA Q i) Q P10 W
        (ends data Q dg p i) (budget - (roundGas i + chainGas (digit (dShift dg i))))
        state substate returnData) := by
  match i, h1, h38 with
  | 1, _, _ => exact wots_round_1 hfork hdata hQ hP10 hW hrest hb
  | 2, _, _ => exact wots_round_2 hfork hdata hQ hP10 hW hrest hb
  | 3, _, _ => exact wots_round_3 hfork hdata hQ hP10 hW hrest hb
  | 4, _, _ => exact wots_round_4 hfork hdata hQ hP10 hW hrest hb
  | 5, _, _ => exact wots_round_5 hfork hdata hQ hP10 hW hrest hb
  | 6, _, _ => exact wots_round_6 hfork hdata hQ hP10 hW hrest hb
  | 7, _, _ => exact wots_round_7 hfork hdata hQ hP10 hW hrest hb
  | 8, _, _ => exact wots_round_8 hfork hdata hQ hP10 hW hrest hb
  | 9, _, _ => exact wots_round_9 hfork hdata hQ hP10 hW hrest hb
  | 10, _, _ => exact wots_round_10 hfork hdata hQ hP10 hW hrest hb
  | 11, _, _ => exact wots_round_11 hfork hdata hQ hP10 hW hrest hb
  | 12, _, _ => exact wots_round_12 hfork hdata hQ hP10 hW hrest hb
  | 13, _, _ => exact wots_round_13 hfork hdata hQ hP10 hW hrest hb
  | 14, _, _ => exact wots_round_14 hfork hdata hQ hP10 hW hrest hb
  | 15, _, _ => exact wots_round_15 hfork hdata hQ hP10 hW hrest hb
  | 16, _, _ => exact wots_round_16 hfork hdata hQ hP10 hW hrest hb
  | 17, _, _ => exact wots_round_17 hfork hdata hQ hP10 hW hrest hb
  | 18, _, _ => exact wots_round_18 hfork hdata hQ hP10 hW hrest hb
  | 19, _, _ => exact wots_round_19 hfork hdata hQ hP10 hW hrest hb
  | 20, _, _ => exact wots_round_20 hfork hdata hQ hP10 hW hrest hb
  | 21, _, _ => exact wots_round_21 hfork hdata hQ hP10 hW hrest hb
  | 22, _, _ => exact wots_round_22 hfork hdata hQ hP10 hW hrest hb
  | 23, _, _ => exact wots_round_23 hfork hdata hQ hP10 hW hrest hb
  | 24, _, _ => exact wots_round_24 hfork hdata hQ hP10 hW hrest hb
  | 25, _, _ => exact wots_round_25 hfork hdata hQ hP10 hW hrest hb
  | 26, _, _ => exact wots_round_26 hfork hdata hQ hP10 hW hrest hb
  | 27, _, _ => exact wots_round_27 hfork hdata hQ hP10 hW hrest hb
  | 28, _, _ => exact wots_round_28 hfork hdata hQ hP10 hW hrest hb
  | 29, _, _ => exact wots_round_29 hfork hdata hQ hP10 hW hrest hb
  | 30, _, _ => exact wots_round_30 hfork hdata hQ hP10 hW hrest hb
  | 31, _, _ => exact wots_round_31 hfork hdata hQ hP10 hW hrest hb
  | 32, _, _ => exact wots_round_32 hfork hdata hQ hP10 hW hrest hb
  | 33, _, _ => exact wots_round_33 hfork hdata hQ hP10 hW hrest hb
  | 34, _, _ => exact wots_round_34 hfork hdata hQ hP10 hW hrest hb
  | 35, _, _ => exact wots_round_35 hfork hdata hQ hP10 hW hrest hb
  | 36, _, _ => exact wots_round_36 hfork hdata hQ hP10 hW hrest hb
  | 37, _, _ => exact wots_round_37 hfork hdata hQ hP10 hW hrest hb
  | 38, _, _ => exact wots_round_38 hfork hdata hQ hP10 hW hrest hb
  | 0, h, _ => exact absurd h (by omega)
  | _ + 39, _, h => exact absurd h (by omega)

end LeanSphincsFv
