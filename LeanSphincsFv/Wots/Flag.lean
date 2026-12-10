module

public import LeanSphincsFv.Wots.Entry
public import LeanSphincsFv.Wots.Swar

/-!
# The flag of the digit sum

The word that the code compares with 340 is the sum of the 36 top digits of the word of the
digits.
-/

@[expose] public section

namespace LeanSphincsFv

open EthLib.Base (U256)
open EthLib.Execution.Evm
open Swar

theorem toNat_m1 : (0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f#256 : U256).toNat = M1 := by
  rw [BitVec.toNat_ofNat]
  unfold M1
  exact Nat.mod_eq_of_lt (by decide)

theorem toNat_m2 : (0xff00ff00ff00ff00ff00ff00ff00ff00ff#256 : U256).toNat = M2 := by
  rw [BitVec.toNat_ofNat]
  unfold M2
  exact Nat.mod_eq_of_lt (by decide)

theorem toNat_k : (0x100010001000100010001000100010001#256 : U256).toNat = K := by
  rw [BitVec.toNat_ofNat]
  unfold K
  exact Nat.mod_eq_of_lt (by decide)

theorem toNat_ffff : (0xffff#256 : U256).toNat = 2 ^ 16 - 1 := by
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by decide)

/-- SHR by fewer than 256 bits divides by a power of 2. -/
theorem toNat_bitwiseShr {k : Nat} (hk : k < 256) (x : U256) :
    (bitwiseShr (BitVec.ofNat 256 k) x).toNat = x.toNat / 2 ^ k := by
  have h : (BitVec.ofNat 256 k).toNat = k := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  unfold bitwiseShr
  rw [h, ite_eq_left hk, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

/-- The sums of the digit pairs, in 18 bytes. -/
def sumPairs (dg : U256) : U256 :=
  add (bitwiseAnd (bitwiseShr 112#256 dg) 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f#256)
    (bitwiseAnd (bitwiseShr 116#256 dg) 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f#256)

theorem toNat_sumPairs (dg : U256) :
    (sumPairs dg).toNat = (dg.toNat / 2 ^ 112 &&& M1) + (dg.toNat / 2 ^ 116 &&& M1) := by
  unfold sumPairs add bitwiseAnd
  rw [BitVec.toNat_add, BitVec.toNat_and, BitVec.toNat_and, toNat_bitwiseShr (by decide),
    toNat_bitwiseShr (by decide), toNat_m1]
  have hA : (dg.toNat / 2 ^ 112 &&& M1) ≤ M1 := Nat.and_le_right
  have hB : (dg.toNat / 2 ^ 116 &&& M1) ≤ M1 := Nat.and_le_right
  have hM : 2 * M1 < 2 ^ 256 := by unfold M1; decide
  exact Nat.mod_eq_of_lt (by omega)

/-- The sums of the digit quadruples, in 9 lanes of 16 bits. -/
def sumQuads (dg : U256) : U256 :=
  add (bitwiseAnd (sumPairs dg) 0xff00ff00ff00ff00ff00ff00ff00ff00ff#256)
    (bitwiseAnd (bitwiseShr 8#256 (sumPairs dg)) 0xff00ff00ff00ff00ff00ff00ff00ff00ff#256)

theorem toNat_sumQuads (dg : U256) :
    (sumQuads dg).toNat = ((sumPairs dg).toNat &&& M2) + ((sumPairs dg).toNat / 2 ^ 8 &&& M2) := by
  unfold sumQuads add bitwiseAnd
  rw [BitVec.toNat_add, BitVec.toNat_and, BitVec.toNat_and, toNat_bitwiseShr (by decide), toNat_m2]
  have hA : ((sumPairs dg).toNat &&& M2) ≤ M2 := Nat.and_le_right
  have hB : ((sumPairs dg).toNat / 2 ^ 8 &&& M2) ≤ M2 := Nat.and_le_right
  have hM : 2 * M2 < 2 ^ 256 := by unfold M2; decide
  exact Nat.mod_eq_of_lt (by omega)

/-- The word that the code compares with 340: the sum in lane 8 of the product by the ones. -/
def digitSum (dg : U256) : U256 :=
  bitwiseAnd (bitwiseShr 128#256 (mul (sumQuads dg) 0x100010001000100010001000100010001#256))
    0xffff#256

theorem okWord_eq (dg : U256) : okWord dg = equal (digitSum dg) 340#256 := rfl

theorem toNat_digitSum (dg : U256) :
    (digitSum dg).toNat =
      ((List.range 36).map fun i => dg.toNat / 2 ^ (256 - 4 * (i + 1)) % 16).sum := by
  rw [← swar_sum dg.toNat]
  unfold digitSum mul bitwiseAnd
  rw [BitVec.toNat_and, toNat_bitwiseShr (by decide), BitVec.toNat_mul, toNat_k, toNat_ffff,
    Nat.and_two_pow_sub_one_eq_mod, toNat_sumQuads, toNat_sumPairs]

/-- **The flag is nonzero exactly when the 36 top digits of the word sum to 340.** -/
theorem okWord_ne_zero (dg : U256) :
    okWord dg ≠ 0 ↔
      ((List.range 36).map fun i => dg.toNat / 2 ^ (256 - 4 * (i + 1)) % 16).sum = 340 := by
  rw [okWord_eq, ← toNat_digitSum]
  unfold equal
  by_cases h : digitSum dg = 340#256
  · rw [ite_eq_left h, h]
    simp
  · rw [ite_eq_right h]
    simp only [ne_eq, not_true_eq_false, false_iff]
    intro h'
    exact h (BitVec.eq_of_toNat_eq (by rw [h']; rfl))

end LeanSphincsFv
