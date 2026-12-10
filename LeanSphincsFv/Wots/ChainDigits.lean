module

public import LeanSphincsFv.Wots.HashStep

/-!
# The 16 digits of the chain subroutine

- Each lemma runs the subroutine for one digit: the tests on the digit, then its steps.
- `tools/generate-chain.py` writes this file from the bytecode, and its `--check` checks it.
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

/-- The chain subroutine at digit 0: 15 steps, for 1053 gas. -/
theorem chain_0 (hfork : .shapella ≤ fork) {d v ret : U256} {rest : List U256}
    {size : Nat} {A : ByteArray} {F : List (Nat × ByteArray)} {gas : Nat}
    (hA : A.size = 0x27) (hF : ∀ f ∈ F, Apart 0x27 0x21 f = true) (hsize : 0x48 ≤ size)
    (hrest : rest.length ≤ 1000)
    (hret : isValidJumpDest (validJumpDestinations CODE) ret.toNat = true)
    (hx : digit d = 0) (hgas : 1053 ≤ gas) :
    Hoare fork (Known CODE message 0x375 (d :: v :: ret :: rest) size ((0, A) :: F) gas
        state substate returnData)
      (Known CODE message ret.toNat (ladder A 0 15 v :: rest) size ((0, A) :: F)
        (gas - 1053) state substate returnData) := by
  iterate 30 sp_stepK [lessThan_digit, greaterThan_digit, hx, BitVec.reduceToNat, Nat.reducePow,
    Nat.reduceMod, Nat.reduceDiv, Nat.reduceLT, ↓reduceIte]
  refine Triple.seq (hashStep0 (pc := 0x178a) (by unfold StepAt0 TailAt; decide +kernel)
    hfork hA hF hsize (by simp; omega) (by omega)) ?_
  refine Triple.seq (ladderSteps hfork hA hF hsize (by simp; omega) 14 1 0x1795 (stepWord A 0 v) _
    (by unfold StepAt TailAt; decide +kernel) (by omega)) ?_
  sp_stepK
  sp_stepK
  exact Triple.of_imp fun _ h => by
    rw [show ladder A 0 15 v = ladder A 1 14 (stepWord A 0 v) from rfl]
    exact h

/-- The chain subroutine at digit 1: 14 steps, for 991 gas. -/
theorem chain_1 (hfork : .shapella ≤ fork) {d v ret : U256} {rest : List U256}
    {size : Nat} {A : ByteArray} {F : List (Nat × ByteArray)} {gas : Nat}
    (hA : A.size = 0x27) (hF : ∀ f ∈ F, Apart 0x27 0x21 f = true) (hsize : 0x48 ≤ size)
    (hrest : rest.length ≤ 1000)
    (hret : isValidJumpDest (validJumpDestinations CODE) ret.toNat = true)
    (hx : digit d = 1) (hgas : 991 ≤ gas) :
    Hoare fork (Known CODE message 0x375 (d :: v :: ret :: rest) size ((0, A) :: F) gas
        state substate returnData)
      (Known CODE message ret.toNat (ladder A 1 14 v :: rest) size ((0, A) :: F)
        (gas - 991) state substate returnData) := by
  iterate 29 sp_stepK [lessThan_digit, greaterThan_digit, hx, BitVec.reduceToNat, Nat.reducePow,
    Nat.reduceMod, Nat.reduceDiv, Nat.reduceLT, ↓reduceIte]
  refine Triple.seq (ladderSteps hfork hA hF hsize (by simp; omega) 14 1 0x152d v _
    (by unfold StepAt TailAt; decide +kernel) (by omega)) ?_
  sp_stepK
  sp_stepK
  exact Triple.of_imp fun _ h => h

/-- The chain subroutine at digit 2: 13 steps, for 929 gas. -/
theorem chain_2 (hfork : .shapella ≤ fork) {d v ret : U256} {rest : List U256}
    {size : Nat} {A : ByteArray} {F : List (Nat × ByteArray)} {gas : Nat}
    (hA : A.size = 0x27) (hF : ∀ f ∈ F, Apart 0x27 0x21 f = true) (hsize : 0x48 ≤ size)
    (hrest : rest.length ≤ 1000)
    (hret : isValidJumpDest (validJumpDestinations CODE) ret.toNat = true)
    (hx : digit d = 2) (hgas : 929 ≤ gas) :
    Hoare fork (Known CODE message 0x375 (d :: v :: ret :: rest) size ((0, A) :: F) gas
        state substate returnData)
      (Known CODE message ret.toNat (ladder A 2 13 v :: rest) size ((0, A) :: F)
        (gas - 929) state substate returnData) := by
  iterate 29 sp_stepK [lessThan_digit, greaterThan_digit, hx, BitVec.reduceToNat, Nat.reducePow,
    Nat.reduceMod, Nat.reduceDiv, Nat.reduceLT, ↓reduceIte]
  refine Triple.seq (ladderSteps hfork hA hF hsize (by simp; omega) 13 2 0x12d5 v _
    (by unfold StepAt TailAt; decide +kernel) (by omega)) ?_
  sp_stepK
  sp_stepK
  exact Triple.of_imp fun _ h => h

/-- The chain subroutine at digit 3: 12 steps, for 866 gas. -/
theorem chain_3 (hfork : .shapella ≤ fork) {d v ret : U256} {rest : List U256}
    {size : Nat} {A : ByteArray} {F : List (Nat × ByteArray)} {gas : Nat}
    (hA : A.size = 0x27) (hF : ∀ f ∈ F, Apart 0x27 0x21 f = true) (hsize : 0x48 ≤ size)
    (hrest : rest.length ≤ 1000)
    (hret : isValidJumpDest (validJumpDestinations CODE) ret.toNat = true)
    (hx : digit d = 3) (hgas : 866 ≤ gas) :
    Hoare fork (Known CODE message 0x375 (d :: v :: ret :: rest) size ((0, A) :: F) gas
        state substate returnData)
      (Known CODE message ret.toNat (ladder A 3 12 v :: rest) size ((0, A) :: F)
        (gas - 866) state substate returnData) := by
  iterate 28 sp_stepK [lessThan_digit, greaterThan_digit, hx, BitVec.reduceToNat, Nat.reducePow,
    Nat.reduceMod, Nat.reduceDiv, Nat.reduceLT, ↓reduceIte]
  refine Triple.seq (ladderSteps hfork hA hF hsize (by simp; omega) 12 3 0x10ce v _
    (by unfold StepAt TailAt; decide +kernel) (by omega)) ?_
  sp_stepK
  sp_stepK
  exact Triple.of_imp fun _ h => h

/-- The chain subroutine at digit 4: 11 steps, for 805 gas. -/
theorem chain_4 (hfork : .shapella ≤ fork) {d v ret : U256} {rest : List U256}
    {size : Nat} {A : ByteArray} {F : List (Nat × ByteArray)} {gas : Nat}
    (hA : A.size = 0x27) (hF : ∀ f ∈ F, Apart 0x27 0x21 f = true) (hsize : 0x48 ≤ size)
    (hrest : rest.length ≤ 1000)
    (hret : isValidJumpDest (validJumpDestinations CODE) ret.toNat = true)
    (hx : digit d = 4) (hgas : 805 ≤ gas) :
    Hoare fork (Known CODE message 0x375 (d :: v :: ret :: rest) size ((0, A) :: F) gas
        state substate returnData)
      (Known CODE message ret.toNat (ladder A 4 11 v :: rest) size ((0, A) :: F)
        (gas - 805) state substate returnData) := by
  iterate 29 sp_stepK [lessThan_digit, greaterThan_digit, hx, BitVec.reduceToNat, Nat.reducePow,
    Nat.reduceMod, Nat.reduceDiv, Nat.reduceLT, ↓reduceIte]
  refine Triple.seq (ladderSteps hfork hA hF hsize (by simp; omega) 11 4 0xea5 v _
    (by unfold StepAt TailAt; decide +kernel) (by omega)) ?_
  sp_stepK
  sp_stepK
  exact Triple.of_imp fun _ h => h

/-- The chain subroutine at digit 5: 10 steps, for 742 gas. -/
theorem chain_5 (hfork : .shapella ≤ fork) {d v ret : U256} {rest : List U256}
    {size : Nat} {A : ByteArray} {F : List (Nat × ByteArray)} {gas : Nat}
    (hA : A.size = 0x27) (hF : ∀ f ∈ F, Apart 0x27 0x21 f = true) (hsize : 0x48 ≤ size)
    (hrest : rest.length ≤ 1000)
    (hret : isValidJumpDest (validJumpDestinations CODE) ret.toNat = true)
    (hx : digit d = 5) (hgas : 742 ≤ gas) :
    Hoare fork (Known CODE message 0x375 (d :: v :: ret :: rest) size ((0, A) :: F) gas
        state substate returnData)
      (Known CODE message ret.toNat (ladder A 5 10 v :: rest) size ((0, A) :: F)
        (gas - 742) state substate returnData) := by
  iterate 28 sp_stepK [lessThan_digit, greaterThan_digit, hx, BitVec.reduceToNat, Nat.reducePow,
    Nat.reduceMod, Nat.reduceDiv, Nat.reduceLT, ↓reduceIte]
  refine Triple.seq (ladderSteps hfork hA hF hsize (by simp; omega) 10 5 0xcf4 v _
    (by unfold StepAt TailAt; decide +kernel) (by omega)) ?_
  sp_stepK
  sp_stepK
  exact Triple.of_imp fun _ h => h

/-- The chain subroutine at digit 6: 9 steps, for 662 gas. -/
theorem chain_6 (hfork : .shapella ≤ fork) {d v ret : U256} {rest : List U256}
    {size : Nat} {A : ByteArray} {F : List (Nat × ByteArray)} {gas : Nat}
    (hA : A.size = 0x27) (hF : ∀ f ∈ F, Apart 0x27 0x21 f = true) (hsize : 0x48 ≤ size)
    (hrest : rest.length ≤ 1000)
    (hret : isValidJumpDest (validJumpDestinations CODE) ret.toNat = true)
    (hx : digit d = 6) (hgas : 662 ≤ gas) :
    Hoare fork (Known CODE message 0x375 (d :: v :: ret :: rest) size ((0, A) :: F) gas
        state substate returnData)
      (Known CODE message ret.toNat (ladder A 6 9 v :: rest) size ((0, A) :: F)
        (gas - 662) state substate returnData) := by
  iterate 24 sp_stepK [lessThan_digit, greaterThan_digit, hx, BitVec.reduceToNat, Nat.reducePow,
    Nat.reduceMod, Nat.reduceDiv, Nat.reduceLT, ↓reduceIte]
  refine Triple.seq (ladderSteps hfork hA hF hsize (by simp; omega) 9 6 0xb48 v _
    (by unfold StepAt TailAt; decide +kernel) (by omega)) ?_
  sp_stepK
  sp_stepK
  exact Triple.of_imp fun _ h => h

/-- The chain subroutine at digit 7: 8 steps, for 596 gas. -/
theorem chain_7 (hfork : .shapella ≤ fork) {d v ret : U256} {rest : List U256}
    {size : Nat} {A : ByteArray} {F : List (Nat × ByteArray)} {gas : Nat}
    (hA : A.size = 0x27) (hF : ∀ f ∈ F, Apart 0x27 0x21 f = true) (hsize : 0x48 ≤ size)
    (hrest : rest.length ≤ 1000)
    (hret : isValidJumpDest (validJumpDestinations CODE) ret.toNat = true)
    (hx : digit d = 7) (hgas : 596 ≤ gas) :
    Hoare fork (Known CODE message 0x375 (d :: v :: ret :: rest) size ((0, A) :: F) gas
        state substate returnData)
      (Known CODE message ret.toNat (ladder A 7 8 v :: rest) size ((0, A) :: F)
        (gas - 596) state substate returnData) := by
  iterate 23 sp_stepK [lessThan_digit, greaterThan_digit, hx, BitVec.reduceToNat, Nat.reducePow,
    Nat.reduceMod, Nat.reduceDiv, Nat.reduceLT, ↓reduceIte]
  refine Triple.seq (ladderSteps hfork hA hF hsize (by simp; omega) 8 7 0x99e v _
    (by unfold StepAt TailAt; decide +kernel) (by omega)) ?_
  sp_stepK
  sp_stepK
  exact Triple.of_imp fun _ h => h

/-- The chain subroutine at digit 8: 7 steps, for 533 gas. -/
theorem chain_8 (hfork : .shapella ≤ fork) {d v ret : U256} {rest : List U256}
    {size : Nat} {A : ByteArray} {F : List (Nat × ByteArray)} {gas : Nat}
    (hA : A.size = 0x27) (hF : ∀ f ∈ F, Apart 0x27 0x21 f = true) (hsize : 0x48 ≤ size)
    (hrest : rest.length ≤ 1000)
    (hret : isValidJumpDest (validJumpDestinations CODE) ret.toNat = true)
    (hx : digit d = 8) (hgas : 533 ≤ gas) :
    Hoare fork (Known CODE message 0x375 (d :: v :: ret :: rest) size ((0, A) :: F) gas
        state substate returnData)
      (Known CODE message ret.toNat (ladder A 8 7 v :: rest) size ((0, A) :: F)
        (gas - 533) state substate returnData) := by
  iterate 22 sp_stepK [lessThan_digit, greaterThan_digit, hx, BitVec.reduceToNat, Nat.reducePow,
    Nat.reduceMod, Nat.reduceDiv, Nat.reduceLT, ↓reduceIte]
  refine Triple.seq (ladderSteps hfork hA hF hsize (by simp; omega) 7 8 0x86e v _
    (by unfold StepAt TailAt; decide +kernel) (by omega)) ?_
  sp_stepK
  sp_stepK
  exact Triple.of_imp fun _ h => h

/-- The chain subroutine at digit 9: 6 steps, for 471 gas. -/
theorem chain_9 (hfork : .shapella ≤ fork) {d v ret : U256} {rest : List U256}
    {size : Nat} {A : ByteArray} {F : List (Nat × ByteArray)} {gas : Nat}
    (hA : A.size = 0x27) (hF : ∀ f ∈ F, Apart 0x27 0x21 f = true) (hsize : 0x48 ≤ size)
    (hrest : rest.length ≤ 1000)
    (hret : isValidJumpDest (validJumpDestinations CODE) ret.toNat = true)
    (hx : digit d = 9) (hgas : 471 ≤ gas) :
    Hoare fork (Known CODE message 0x375 (d :: v :: ret :: rest) size ((0, A) :: F) gas
        state substate returnData)
      (Known CODE message ret.toNat (ladder A 9 6 v :: rest) size ((0, A) :: F)
        (gas - 471) state substate returnData) := by
  iterate 22 sp_stepK [lessThan_digit, greaterThan_digit, hx, BitVec.reduceToNat, Nat.reducePow,
    Nat.reduceMod, Nat.reduceDiv, Nat.reduceLT, ↓reduceIte]
  refine Triple.seq (ladderSteps hfork hA hF hsize (by simp; omega) 6 9 0x743 v _
    (by unfold StepAt TailAt; decide +kernel) (by omega)) ?_
  sp_stepK
  sp_stepK
  exact Triple.of_imp fun _ h => h

/-- The chain subroutine at digit 10: 5 steps, for 408 gas. -/
theorem chain_10 (hfork : .shapella ≤ fork) {d v ret : U256} {rest : List U256}
    {size : Nat} {A : ByteArray} {F : List (Nat × ByteArray)} {gas : Nat}
    (hA : A.size = 0x27) (hF : ∀ f ∈ F, Apart 0x27 0x21 f = true) (hsize : 0x48 ≤ size)
    (hrest : rest.length ≤ 1000)
    (hret : isValidJumpDest (validJumpDestinations CODE) ret.toNat = true)
    (hx : digit d = 10) (hgas : 408 ≤ gas) :
    Hoare fork (Known CODE message 0x375 (d :: v :: ret :: rest) size ((0, A) :: F) gas
        state substate returnData)
      (Known CODE message ret.toNat (ladder A 10 5 v :: rest) size ((0, A) :: F)
        (gas - 408) state substate returnData) := by
  iterate 21 sp_stepK [lessThan_digit, greaterThan_digit, hx, BitVec.reduceToNat, Nat.reducePow,
    Nat.reduceMod, Nat.reduceDiv, Nat.reduceLT, ↓reduceIte]
  refine Triple.seq (ladderSteps hfork hA hF hsize (by simp; omega) 5 10 0x669 v _
    (by unfold StepAt TailAt; decide +kernel) (by omega)) ?_
  sp_stepK
  sp_stepK
  exact Triple.of_imp fun _ h => h

/-- The chain subroutine at digit 11: 4 steps, for 348 gas. -/
theorem chain_11 (hfork : .shapella ≤ fork) {d v ret : U256} {rest : List U256}
    {size : Nat} {A : ByteArray} {F : List (Nat × ByteArray)} {gas : Nat}
    (hA : A.size = 0x27) (hF : ∀ f ∈ F, Apart 0x27 0x21 f = true) (hsize : 0x48 ≤ size)
    (hrest : rest.length ≤ 1000)
    (hret : isValidJumpDest (validJumpDestinations CODE) ret.toNat = true)
    (hx : digit d = 11) (hgas : 348 ≤ gas) :
    Hoare fork (Known CODE message 0x375 (d :: v :: ret :: rest) size ((0, A) :: F) gas
        state substate returnData)
      (Known CODE message ret.toNat (ladder A 11 4 v :: rest) size ((0, A) :: F)
        (gas - 348) state substate returnData) := by
  iterate 23 sp_stepK [lessThan_digit, greaterThan_digit, hx, BitVec.reduceToNat, Nat.reducePow,
    Nat.reduceMod, Nat.reduceDiv, Nat.reduceLT, ↓reduceIte]
  refine Triple.seq (ladderSteps hfork hA hF hsize (by simp; omega) 4 11 0x546 v _
    (by unfold StepAt TailAt; decide +kernel) (by omega)) ?_
  sp_stepK
  sp_stepK
  exact Triple.of_imp fun _ h => h

/-- The chain subroutine at digit 12: 3 steps, for 285 gas. -/
theorem chain_12 (hfork : .shapella ≤ fork) {d v ret : U256} {rest : List U256}
    {size : Nat} {A : ByteArray} {F : List (Nat × ByteArray)} {gas : Nat}
    (hA : A.size = 0x27) (hF : ∀ f ∈ F, Apart 0x27 0x21 f = true) (hsize : 0x48 ≤ size)
    (hrest : rest.length ≤ 1000)
    (hret : isValidJumpDest (validJumpDestinations CODE) ret.toNat = true)
    (hx : digit d = 12) (hgas : 285 ≤ gas) :
    Hoare fork (Known CODE message 0x375 (d :: v :: ret :: rest) size ((0, A) :: F) gas
        state substate returnData)
      (Known CODE message ret.toNat (ladder A 12 3 v :: rest) size ((0, A) :: F)
        (gas - 285) state substate returnData) := by
  iterate 22 sp_stepK [lessThan_digit, greaterThan_digit, hx, BitVec.reduceToNat, Nat.reducePow,
    Nat.reduceMod, Nat.reduceDiv, Nat.reduceLT, ↓reduceIte]
  refine Triple.seq (ladderSteps hfork hA hF hsize (by simp; omega) 3 12 0x4c2 v _
    (by unfold StepAt TailAt; decide +kernel) (by omega)) ?_
  sp_stepK
  sp_stepK
  exact Triple.of_imp fun _ h => h

/-- The chain subroutine at digit 13: 2 steps, for 205 gas. -/
theorem chain_13 (hfork : .shapella ≤ fork) {d v ret : U256} {rest : List U256}
    {size : Nat} {A : ByteArray} {F : List (Nat × ByteArray)} {gas : Nat}
    (hA : A.size = 0x27) (hF : ∀ f ∈ F, Apart 0x27 0x21 f = true) (hsize : 0x48 ≤ size)
    (hrest : rest.length ≤ 1000)
    (hret : isValidJumpDest (validJumpDestinations CODE) ret.toNat = true)
    (hx : digit d = 13) (hgas : 205 ≤ gas) :
    Hoare fork (Known CODE message 0x375 (d :: v :: ret :: rest) size ((0, A) :: F) gas
        state substate returnData)
      (Known CODE message ret.toNat (ladder A 13 2 v :: rest) size ((0, A) :: F)
        (gas - 205) state substate returnData) := by
  iterate 18 sp_stepK [lessThan_digit, greaterThan_digit, hx, BitVec.reduceToNat, Nat.reducePow,
    Nat.reduceMod, Nat.reduceDiv, Nat.reduceLT, ↓reduceIte]
  refine Triple.seq (ladderSteps hfork hA hF hsize (by simp; omega) 2 13 0x443 v _
    (by unfold StepAt TailAt; decide +kernel) (by omega)) ?_
  sp_stepK
  sp_stepK
  exact Triple.of_imp fun _ h => h

/-- The chain subroutine at digit 14: 1 step, for 138 gas. -/
theorem chain_14 (hfork : .shapella ≤ fork) {d v ret : U256} {rest : List U256}
    {size : Nat} {A : ByteArray} {F : List (Nat × ByteArray)} {gas : Nat}
    (hA : A.size = 0x27) (hF : ∀ f ∈ F, Apart 0x27 0x21 f = true) (hsize : 0x48 ≤ size)
    (hrest : rest.length ≤ 1000)
    (hret : isValidJumpDest (validJumpDestinations CODE) ret.toNat = true)
    (hx : digit d = 14) (hgas : 138 ≤ gas) :
    Hoare fork (Known CODE message 0x375 (d :: v :: ret :: rest) size ((0, A) :: F) gas
        state substate returnData)
      (Known CODE message ret.toNat (ladder A 14 1 v :: rest) size ((0, A) :: F)
        (gas - 138) state substate returnData) := by
  iterate 16 sp_stepK [lessThan_digit, greaterThan_digit, hx, BitVec.reduceToNat, Nat.reducePow,
    Nat.reduceMod, Nat.reduceDiv, Nat.reduceLT, ↓reduceIte]
  refine Triple.seq (ladderSteps hfork hA hF hsize (by simp; omega) 1 14 0x3ed v _
    (by unfold StepAt TailAt; decide +kernel) (by omega)) ?_
  sp_stepK
  sp_stepK
  exact Triple.of_imp fun _ h => h

/-- The chain subroutine at digit 15: 0 steps, for 75 gas. -/
theorem chain_15 (hfork : .shapella ≤ fork) {d v ret : U256} {rest : List U256}
    {size : Nat} {A : ByteArray} {F : List (Nat × ByteArray)} {gas : Nat}
    (hA : A.size = 0x27) (hF : ∀ f ∈ F, Apart 0x27 0x21 f = true) (hsize : 0x48 ≤ size)
    (hrest : rest.length ≤ 1000)
    (hret : isValidJumpDest (validJumpDestinations CODE) ret.toNat = true)
    (hx : digit d = 15) (hgas : 75 ≤ gas) :
    Hoare fork (Known CODE message 0x375 (d :: v :: ret :: rest) size ((0, A) :: F) gas
        state substate returnData)
      (Known CODE message ret.toNat (ladder A 15 0 v :: rest) size ((0, A) :: F)
        (gas - 75) state substate returnData) := by
  iterate 15 sp_stepK [lessThan_digit, greaterThan_digit, hx, BitVec.reduceToNat, Nat.reducePow,
    Nat.reduceMod, Nat.reduceDiv, Nat.reduceLT, ↓reduceIte]
  sp_stepK
  sp_stepK
  exact Triple.of_imp fun _ h => h

/-- The gas of the chain subroutine at each digit. -/
def CHAIN_GASES : List Nat :=
  [1053, 991, 929, 866, 805, 742, 662, 596, 533, 471, 408, 348, 285, 205, 138, 75]

/-- The gas of the chain subroutine at a digit. -/
def chainGas (x : Nat) : Nat := CHAIN_GASES.getD x 0

/-- A bound on the gas of the chain subroutine, at every digit. -/
def CHAIN_GAS : Nat := 1053

/-- The gas at a digit is at most the bound. -/
theorem chainGas_le (x : Nat) : chainGas x ≤ CHAIN_GAS := by
  match x with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | 5 => decide
  | 6 => decide
  | 7 => decide
  | 8 => decide
  | 9 => decide
  | 10 => decide
  | 11 => decide
  | 12 => decide
  | 13 => decide
  | 14 => decide
  | 15 => decide
  | _ + 16 => simp [chainGas, CHAIN_GASES]

/-- The chain subroutine, from the digit of its first word. -/
theorem chain_digit (hfork : .shapella ≤ fork) {d v ret : U256} {rest : List U256}
    {size : Nat} {A : ByteArray} {F : List (Nat × ByteArray)} {gas : Nat}
    (hA : A.size = 0x27) (hF : ∀ f ∈ F, Apart 0x27 0x21 f = true) (hsize : 0x48 ≤ size)
    (hrest : rest.length ≤ 1000)
    (hret : isValidJumpDest (validJumpDestinations CODE) ret.toNat = true)
    (hgas : chainGas (digit d) ≤ gas) :
    Hoare fork (Known CODE message 0x375 (d :: v :: ret :: rest) size ((0, A) :: F) gas
        state substate returnData)
      (Known CODE message ret.toNat (ladder A (digit d) (15 - digit d) v :: rest) size
        ((0, A) :: F) (gas - chainGas (digit d)) state substate returnData) := by
  have hlt : digit d < 16 := by
    unfold digit
    have := d.isLt
    omega
  obtain ⟨x, hx⟩ : ∃ x, digit d = x := ⟨_, rfl⟩
  rw [hx] at hlt hgas ⊢
  match x, hlt, hx with
  | 0, _, hx => exact chain_0 hfork hA hF hsize hrest hret hx hgas
  | 1, _, hx => exact chain_1 hfork hA hF hsize hrest hret hx hgas
  | 2, _, hx => exact chain_2 hfork hA hF hsize hrest hret hx hgas
  | 3, _, hx => exact chain_3 hfork hA hF hsize hrest hret hx hgas
  | 4, _, hx => exact chain_4 hfork hA hF hsize hrest hret hx hgas
  | 5, _, hx => exact chain_5 hfork hA hF hsize hrest hret hx hgas
  | 6, _, hx => exact chain_6 hfork hA hF hsize hrest hret hx hgas
  | 7, _, hx => exact chain_7 hfork hA hF hsize hrest hret hx hgas
  | 8, _, hx => exact chain_8 hfork hA hF hsize hrest hret hx hgas
  | 9, _, hx => exact chain_9 hfork hA hF hsize hrest hret hx hgas
  | 10, _, hx => exact chain_10 hfork hA hF hsize hrest hret hx hgas
  | 11, _, hx => exact chain_11 hfork hA hF hsize hrest hret hx hgas
  | 12, _, hx => exact chain_12 hfork hA hF hsize hrest hret hx hgas
  | 13, _, hx => exact chain_13 hfork hA hF hsize hrest hret hx hgas
  | 14, _, hx => exact chain_14 hfork hA hF hsize hrest hret hx hgas
  | 15, _, hx => exact chain_15 hfork hA hF hsize hrest hret hx hgas
  | _ + 16, h, _ => exact absurd h (by omega)

end LeanSphincsFv
