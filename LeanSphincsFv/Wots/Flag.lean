module

public import LeanSphincsFv.Wots.Entry
public import LeanSphincsFv.Wots.Swar

/-!
# The digit-sum check

- The code subtracts 375 from the sum of the 40 top digits of the word of the digits.
-/

@[expose] public section

namespace LeanSphincsFv

open EthLib.Base (U256)
open EthLib.Execution.Evm
open Swar

theorem toNat_m1 : (0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f#256 : U256).toNat = M1 := by
  rw [BitVec.toNat_ofNat]
  unfold M1
  exact Nat.mod_eq_of_lt (by decide)

theorem toNat_m2 : (0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff#256 : U256).toNat = M2 := by
  rw [BitVec.toNat_ofNat]
  unfold M2
  exact Nat.mod_eq_of_lt (by decide)

theorem toNat_k : (0x1000100010001000100010001000100010001#256 : U256).toNat = K := by
  rw [BitVec.toNat_ofNat]
  unfold K
  exact Nat.mod_eq_of_lt (by decide)

theorem toNat_ffff : (0xffff#256 : U256).toNat = 2 ^ 16 - 1 := by
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by decide)

/-- The sums of the digit pairs, in 20 bytes. -/
def sumPairs (dg : U256) : U256 :=
  add (bitwiseAnd (bitwiseShr 96#256 dg) 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f#256)
    (bitwiseAnd (bitwiseShr 100#256 dg) 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f#256)

theorem toNat_sumPairs (dg : U256) :
    (sumPairs dg).toNat = (dg.toNat / 2 ^ 96 &&& M1) + (dg.toNat / 2 ^ 100 &&& M1) := by
  unfold sumPairs add bitwiseAnd
  rw [BitVec.toNat_add, BitVec.toNat_and, BitVec.toNat_and, toNat_bitwiseShr,
    show (96#256 : U256).toNat = 96 from rfl,
    toNat_bitwiseShr, show (100#256 : U256).toNat = 100 from rfl, toNat_m1]
  have hA : (dg.toNat / 2 ^ 96 &&& M1) ≤ M1 := Nat.and_le_right
  have hB : (dg.toNat / 2 ^ 100 &&& M1) ≤ M1 := Nat.and_le_right
  have hM : 2 * M1 < 2 ^ 256 := by unfold M1; decide
  exact Nat.mod_eq_of_lt (by omega)

/-- The sums of the digit quadruples, in 10 lanes of 16 bits. -/
def sumQuads (dg : U256) : U256 :=
  add (bitwiseAnd (sumPairs dg) 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff#256)
    (bitwiseAnd (bitwiseShr 8#256 (sumPairs dg)) 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff#256)

theorem toNat_sumQuads (dg : U256) :
    (sumQuads dg).toNat = ((sumPairs dg).toNat &&& M2) + ((sumPairs dg).toNat / 2 ^ 8 &&& M2) := by
  unfold sumQuads add bitwiseAnd
  rw [BitVec.toNat_add, BitVec.toNat_and, BitVec.toNat_and, toNat_bitwiseShr,
      show (8#256 : U256).toNat = 8 from rfl, toNat_m2]
  have hA : ((sumPairs dg).toNat &&& M2) ≤ M2 := Nat.and_le_right
  have hB : ((sumPairs dg).toNat / 2 ^ 8 &&& M2) ≤ M2 := Nat.and_le_right
  have hM : 2 * M2 < 2 ^ 256 := by unfold M2; decide
  exact Nat.mod_eq_of_lt (by omega)

/-- The word from which the code subtracts 375: the sum in lane 9 of the product by the ones. -/
def digitSum (dg : U256) : U256 :=
  bitwiseAnd (bitwiseShr 144#256 (mul (sumQuads dg) 0x1000100010001000100010001000100010001#256))
    0xffff#256

theorem gapWord_eq (dg : U256) : gapWord dg = sub (digitSum dg) 375#256 := rfl

theorem toNat_digitSum (dg : U256) :
    (digitSum dg).toNat =
      ((List.range 40).map fun i => dg.toNat / 2 ^ (256 - 4 * (i + 1)) % 16).sum := by
  rw [← swar_sum dg.toNat]
  unfold digitSum mul bitwiseAnd
  rw [BitVec.toNat_and, toNat_bitwiseShr, show (144#256 : U256).toNat = 144 from rfl,
    BitVec.toNat_mul, toNat_k, toNat_ffff,
    Nat.and_two_pow_sub_one_eq_mod, toNat_sumQuads, toNat_sumPairs]

/-- **The gap is zero exactly when the 40 top digits of the word sum to 375.** -/
theorem gapWord_eq_zero (dg : U256) :
    gapWord dg = 0 ↔
      ((List.range 40).map fun i => dg.toNat / 2 ^ (256 - 4 * (i + 1)) % 16).sum = 375 := by
  rw [gapWord_eq, ← toNat_digitSum, sub]
  constructor
  · intro h
    have h' := congrArg (· + 375#256) h
    simp only [BitVec.sub_add_cancel] at h'
    rw [h', show (0 : U256) + 375#256 = 375#256 from BitVec.zero_add _]
    rfl
  · intro h
    rw [show digitSum dg = 375#256 from BitVec.eq_of_toNat_eq (by rw [h]; rfl)]
    rfl

end LeanSphincsFv
