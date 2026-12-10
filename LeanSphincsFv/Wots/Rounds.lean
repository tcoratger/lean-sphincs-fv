module

public import LeanSphincsFv.Wots.Rounds0
public import LeanSphincsFv.Wots.Rounds1

/-!
# The rounds of the one-time key subroutine, by their number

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

variable {fork : Fork} {message : Message fork} {state : TransactionState}
  {substate : Substate} {returnData : ByteArray}

/-- The return points of the 36 calls of the chain subroutine. -/
def RET_PCS : List Nat :=
  [
    0x1aae, 0x1ae6, 0x1b1e, 0x1b56, 0x1b8e, 0x1bc6, 0x1bfe, 0x1c36, 0x1c6f, 0x1ca8, 0x1ce1, 0x1d1a,
    0x1d53, 0x1d8c, 0x1dc6, 0x1e00, 0x1e3a, 0x1e74, 0x1eae, 0x1ee8, 0x1f22, 0x1f5c, 0x1f96, 0x1fd0,
    0x200a, 0x2044, 0x207e, 0x20b8, 0x20f2, 0x212c, 0x2166, 0x21a0, 0x21da, 0x2214, 0x224e, 0x2281]

/-- The return point of the call of chain `k`. -/
def retPc (k : Nat) : Nat := RET_PCS.getD k 0

/-- The gas of the rounds 1 to 35 but their chains. -/
def ROUND_GASES : List Nat :=
  [0,
    51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51,
    51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 42]

/-- The gas of round `i` but its chain. -/
def roundGas (i : Nat) : Nat := ROUND_GASES.getD i 0

/-- Round `i`, for `i` from 1 to 34: the end of chain `i - 1` is stored, then chain `i`
runs. -/
theorem wots_round (hfork : .shapella ≤ fork) {dg p ok ret : U256} {rest : List U256}
    {data Q P8 W : ByteArray} {budget : Nat} {i : Nat} (h1 : 1 ≤ i) (h34 : i ≤ 34)
    (hdata : data = message.data) (hQ : Q.size = 35) (hP8 : P8.size = 8)
    (hW : W.size = 32) (hrest : rest.length ≤ 990)
    (hb : roundGas i + chainGas (digit (dShift dg i)) ≤ budget) :
    Hoare fork (WotsPre message (retPc (i - 1)) (endWord data Q dg p (i - 1))
        (p :: 0x27a :: dg :: 0x2281 :: ok :: ret :: rest) (chainA Q (i - 1)) Q P8 W
        (ends data Q dg p (i - 1)) budget state substate returnData)
      (WotsPre message (retPc i) (endWord data Q dg p i)
        (p :: 0x27a :: dg :: 0x2281 :: ok :: ret :: rest) (chainA Q i) Q P8 W
        (ends data Q dg p i) (budget - (roundGas i + chainGas (digit (dShift dg i))))
        state substate returnData) := by
  match i, h1, h34 with
  | 1, _, _ => exact wots_round_1 hfork hdata hQ hP8 hW hrest hb
  | 2, _, _ => exact wots_round_2 hfork hdata hQ hP8 hW hrest hb
  | 3, _, _ => exact wots_round_3 hfork hdata hQ hP8 hW hrest hb
  | 4, _, _ => exact wots_round_4 hfork hdata hQ hP8 hW hrest hb
  | 5, _, _ => exact wots_round_5 hfork hdata hQ hP8 hW hrest hb
  | 6, _, _ => exact wots_round_6 hfork hdata hQ hP8 hW hrest hb
  | 7, _, _ => exact wots_round_7 hfork hdata hQ hP8 hW hrest hb
  | 8, _, _ => exact wots_round_8 hfork hdata hQ hP8 hW hrest hb
  | 9, _, _ => exact wots_round_9 hfork hdata hQ hP8 hW hrest hb
  | 10, _, _ => exact wots_round_10 hfork hdata hQ hP8 hW hrest hb
  | 11, _, _ => exact wots_round_11 hfork hdata hQ hP8 hW hrest hb
  | 12, _, _ => exact wots_round_12 hfork hdata hQ hP8 hW hrest hb
  | 13, _, _ => exact wots_round_13 hfork hdata hQ hP8 hW hrest hb
  | 14, _, _ => exact wots_round_14 hfork hdata hQ hP8 hW hrest hb
  | 15, _, _ => exact wots_round_15 hfork hdata hQ hP8 hW hrest hb
  | 16, _, _ => exact wots_round_16 hfork hdata hQ hP8 hW hrest hb
  | 17, _, _ => exact wots_round_17 hfork hdata hQ hP8 hW hrest hb
  | 18, _, _ => exact wots_round_18 hfork hdata hQ hP8 hW hrest hb
  | 19, _, _ => exact wots_round_19 hfork hdata hQ hP8 hW hrest hb
  | 20, _, _ => exact wots_round_20 hfork hdata hQ hP8 hW hrest hb
  | 21, _, _ => exact wots_round_21 hfork hdata hQ hP8 hW hrest hb
  | 22, _, _ => exact wots_round_22 hfork hdata hQ hP8 hW hrest hb
  | 23, _, _ => exact wots_round_23 hfork hdata hQ hP8 hW hrest hb
  | 24, _, _ => exact wots_round_24 hfork hdata hQ hP8 hW hrest hb
  | 25, _, _ => exact wots_round_25 hfork hdata hQ hP8 hW hrest hb
  | 26, _, _ => exact wots_round_26 hfork hdata hQ hP8 hW hrest hb
  | 27, _, _ => exact wots_round_27 hfork hdata hQ hP8 hW hrest hb
  | 28, _, _ => exact wots_round_28 hfork hdata hQ hP8 hW hrest hb
  | 29, _, _ => exact wots_round_29 hfork hdata hQ hP8 hW hrest hb
  | 30, _, _ => exact wots_round_30 hfork hdata hQ hP8 hW hrest hb
  | 31, _, _ => exact wots_round_31 hfork hdata hQ hP8 hW hrest hb
  | 32, _, _ => exact wots_round_32 hfork hdata hQ hP8 hW hrest hb
  | 33, _, _ => exact wots_round_33 hfork hdata hQ hP8 hW hrest hb
  | 34, _, _ => exact wots_round_34 hfork hdata hQ hP8 hW hrest hb
  | 0, h, _ => exact absurd h (by omega)
  | _ + 35, _, h => exact absurd h (by omega)

end LeanSphincsFv
