module

public import LeanSphincsFv.Body.Words
public import LeanSphincsFv.Body.Decode

/-!
# The word that the body returns

The code returns 1 exactly when the root it reached is the second word of the key, and the
padding of `P`, of the root and of `m1` is zero.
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
    rw [toNat_eq_ofBE, EthLib.Base.ByteOrder.ofBE_append_singleton, ← toNat_eq_ofBE]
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

/-- The bytes of a word after the first `k` are zero exactly when the word is zero modulo
`256 ^ (32 - k)`. -/
theorem zeros_drop (w : U256) {k : Nat} (hk : k ≤ 32) :
    zeros ((wordBytes w).data.toList.drop k) = true ↔ w.toNat % 256 ^ (32 - k) = 0 := by
  rw [wordBytes_toList, show 32 = k + (32 - k) by omega, be_add,
    List.drop_left' (length_be _ _), zeros_iff, toNat_be, Nat.add_sub_cancel_left]

/-- The first 18 bytes of a word are those of its high 144 bits. -/
theorem take18_wordBytes (w : U256) :
    (wordBytes w).data.toList.take 18 = Spec.be 18 (w.toNat / 2 ^ 112) := by
  rw [wordBytes_toList, show 32 = 18 + 14 from rfl, be_add, List.take_left' (length_be _ _)]
  rfl

/-- AND of two flag words is the flag of both conditions. -/
theorem flag_and {a b : Prop} [Decidable a] [Decidable b] :
    bitwiseAnd (if a then 1 else 0) (if b then 1 else 0) = (if a ∧ b then 1 else 0 : U256) := by
  by_cases ha : a <;> by_cases hb : b <;> simp [ha, hb, bitwiseAnd]

/-- The root reached, masked to its 18 high bytes, is the key word exactly when the key word has
no padding and the high bytes agree. -/
theorem mask_eq_iff (r root : U256) :
    bitwiseAnd r MASK18 = root ↔
      root.toNat % 2 ^ 112 = 0 ∧ r.toNat / 2 ^ 112 = root.toNat / 2 ^ 112 := by
  rw [← BitVec.toNat_inj, bitwiseAnd, BitVec.toNat_and,
    show (MASK18 : U256).toNat = (2 ^ 144 - 1) * 2 ^ 112 from rfl, and_mask]
  have := r.isLt
  have := root.isLt
  simp only [Nat.reducePow] at *
  omega

/-- The padding word is zero exactly when the 14 low bytes of `P` and the 28 low bytes of `m1`
are zero. -/
theorem pad_eq_iff (Pw m1 : U256) :
    bitwiseOr (bitwiseShl 144#256 Pw) (bitwiseShl 32#256 m1) = 0 ↔
      Pw.toNat % 2 ^ 112 = 0 ∧ m1.toNat % 2 ^ 224 = 0 := by
  rw [← BitVec.toNat_inj, toNat_bitwiseOr, toNat_bitwiseShl (by decide),
    toNat_bitwiseShl (by decide), show (0 : U256).toNat = 0 from rfl, Nat.or_eq_zero_iff]
  have := Pw.isLt
  have := m1.isLt
  simp only [Nat.reducePow] at *
  omega

/-- Two words have the same 18 high bytes exactly when their high 144 bits agree. -/
theorem take18_eq_iff (r root : U256) :
    (wordBytes r).data.toList.take 18 = (wordBytes root).data.toList.take 18 ↔
      r.toNat / 2 ^ 112 = root.toNat / 2 ^ 112 := by
  rw [take18_wordBytes, take18_wordBytes]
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
      if (zeros ((wordBytes Pw).data.toList.drop 18) && zeros ((wordBytes root).data.toList.drop 18)
        && zeros ((wordBytes m1).data.toList.drop 4) &&
        ((wordBytes r).data.toList.take 18 == (wordBytes root).data.toList.take 18)) then 1
      else 0 := by
  rw [answerWord, equal, isZero, flag_and]
  refine if_congr ?_ rfl rfl
  rw [mask_eq_iff, pad_eq_iff]
  simp only [Bool.and_eq_true, beq_iff_eq, zeros_drop _ (show 18 ≤ 32 by decide),
    zeros_drop _ (show 4 ≤ 32 by decide), take18_eq_iff, Nat.reduceSub, Nat.reducePow]
  tauto

end LeanSphincsFv
