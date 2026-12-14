module

public import LeanSphincsFv.Body.Words
public import LeanSphincsFv.Body.Decode

/-!
# The word that the body returns

- The code returns 1 when the root it reached is the root of the key and the padding is zero.
-/

@[expose] public section

namespace LeanSphincsFv

open leanSphincs
open EthLib.Base (U256)
open EthLib.Execution.Evm

/-- Bytes are all zero exactly when their number is zero. -/
theorem zeros_iff (l : List UInt8) : zeros l = true ↔ Spec.toNat l = 0 := by
  induction l using List.reverseRecOn with
  | nil => simp [zeros, Spec.toNat]
  | append_singleton l b ih =>
    rw [specToNat_eq_ofBE, EthLib.Base.ByteOrder.ofBE_append_singleton, ← specToNat_eq_ofBE]
    simp only [zeros, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true, beq_iff_eq] at ih ⊢
    rw [ih]
    constructor
    · rintro ⟨h1, rfl⟩; simp [h1]
    · intro h
      refine ⟨by omega, ?_⟩
      apply UInt8.toNat_inj.mp
      simp only [UInt8.toNat_zero]
      omega

/-- The bytes of a word after the first `k` are zero exactly when `256 ^ (32 - k)` divides it. -/
theorem zeros_drop (w : U256) {k : Nat} (hk : k ≤ 32) :
    zeros ((wordBytes w).data.toList.drop k) = true ↔ w.toNat % 256 ^ (32 - k) = 0 := by
  rw [wordBytes_toList, show 32 = k + (32 - k) by omega, be_add,
    List.drop_left' (length_be _ _), zeros_iff, toNat_be, Nat.add_sub_cancel_left]

/-- The first 20 bytes of a word are those of its high 160 bits. -/
theorem take20_wordBytes (w : U256) :
    (wordBytes w).data.toList.take 20 = Spec.be 20 (w.toNat / 2 ^ 96) := by
  rw [wordBytes_toList, show 32 = 20 + 12 from rfl, be_add, List.take_left' (length_be _ _)]
  rfl

/-- AND of two flag words is the flag of both conditions. -/
theorem flag_and {a b : Prop} [Decidable a] [Decidable b] :
    bitwiseAnd (if a then 1 else 0) (if b then 1 else 0) = (if a ∧ b then 1 else 0 : U256) := by
  by_cases ha : a <;> by_cases hb : b <;> simp [ha, hb, bitwiseAnd]

/-- The masked root is the key word exactly when the key word has no padding and they agree. -/
theorem mask_eq_iff (r root : U256) :
    bitwiseAnd r MASK20 = root ↔
      root.toNat % 2 ^ 96 = 0 ∧ r.toNat / 2 ^ 96 = root.toNat / 2 ^ 96 := by
  rw [← BitVec.toNat_inj, bitwiseAnd, BitVec.toNat_and,
    show (MASK20 : U256).toNat = (2 ^ 160 - 1) * 2 ^ 96 from rfl, and_mask]
  have := r.isLt
  have := root.isLt
  simp only [Nat.reducePow] at *
  omega

/-- The padding word is zero exactly when the 12 low bytes of `P` and 24 of `m1` are zero. -/
theorem pad_eq_iff (Pw m1 : U256) :
    bitwiseOr (bitwiseShl 160#256 Pw) (bitwiseShl 64#256 m1) = 0 ↔
      Pw.toNat % 2 ^ 96 = 0 ∧ m1.toNat % 2 ^ 192 = 0 := by
  rw [← BitVec.toNat_inj, toNat_bitwiseOr, toNat_bitwiseShl,
    show (160#256 : U256).toNat = 160 from rfl,
    toNat_bitwiseShl, show (64#256 : U256).toNat = 64 from rfl,
    show (0 : U256).toNat = 0 from rfl, Nat.or_eq_zero_iff]
  have := Pw.isLt
  have := m1.isLt
  simp only [Nat.reducePow] at *
  omega

/-- Two words have the same 20 high bytes exactly when their high 160 bits agree. -/
theorem take20_eq_iff (r root : U256) :
    (wordBytes r).data.toList.take 20 = (wordBytes root).data.toList.take 20 ↔
      r.toNat / 2 ^ 96 = root.toNat / 2 ^ 96 := by
  rw [take20_wordBytes, take20_wordBytes]
  constructor
  · intro h
    have h' := congrArg Spec.toNat h
    rw [toNat_be, toNat_be] at h'
    have := r.isLt
    have := root.isLt
    simp only [Nat.reducePow] at *
    omega
  · intro h
    rw [h]

/-- **The word that the code returns** is the flag of the padding checks and of the root. -/
theorem answerWord_eq (r Pw root m1 : U256) :
    answerWord r Pw root m1 =
      if (zeros ((wordBytes Pw).data.toList.drop 20) && zeros ((wordBytes root).data.toList.drop 20)
        && zeros ((wordBytes m1).data.toList.drop 8) &&
        ((wordBytes r).data.toList.take 20 == (wordBytes root).data.toList.take 20)) then 1
      else 0 := by
  rw [answerWord, equal, isZero, flag_and]
  refine if_congr ?_ rfl rfl
  rw [mask_eq_iff, pad_eq_iff]
  simp only [Bool.and_eq_true, beq_iff_eq, zeros_drop _ (show 20 ≤ 32 by decide),
    zeros_drop _ (show 8 ≤ 32 by decide), take20_eq_iff, Nat.reduceSub, Nat.reducePow]
  tauto

end LeanSphincsFv
