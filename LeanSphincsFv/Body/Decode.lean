module

public import LeanSphincsFv.Spec
public import LeanSphincsFv.Wots.Words
public import LeanSphincsFv.Wots.Flag

/-!
# The checks of the decoder, as numbers

Each check of the dispatcher compares words of the calldata.

On calldata shorter than `2 ^ 64` bytes, each comparison is the comparison of numbers that
`decode` makes.
-/

@[expose] public section

namespace LeanSphincsFv

open EthLib.Base (Fork U256)
open EthLib.Base.ByteOrder (ofBE ofBE_lt)
open EthLib.Execution.Evm
open leanSphincs

variable {fork : Fork} {message : Message fork}

/-- The word that CALLDATALOAD reads is the number of the 32 bytes that `word` reads. -/
theorem toNat_loadWord (data : ByteArray) (s : Nat) :
    (loadWord data s 32).toNat = Spec.toNat (word data s) := by
  have h := ofBE_lt (bufferRead data s 32)
  rw [bufferRead_length] at h
  rw [loadWord, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simpa using h), toNat_eq_ofBE, word]

/-- The size of the calldata, as a word. -/
theorem toNat_size (hn : message.data.size < 2 ^ 64) :
    (BitVec.ofNat 256 message.data.size).toNat = message.data.size := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)

/-- A word below `2 ^ 255` reads as itself in two's complement. -/
theorem toSigned_of_lt {w : U256} (h : w.toNat < 2 ^ 255) : U256.toSigned w = w.toNat := by
  rw [U256.toSigned, ite_eq_left h]

/-- The selector of the calldata: the top 4 bytes of the first word. -/
theorem toNat_selector (data : ByteArray) :
    (bitwiseShr 224#256 (loadWord data 0 32)).toNat = Spec.toNat (bufferRead data 0 4) := by
  rw [toNat_bitwiseShr (k := 224) (by decide), toNat_loadWord, word,
    show (32 : Nat) = 4 + 28 from rfl, bufferRead_add, toNat_eq_ofBE, toNat_eq_ofBE,
    EthLib.Base.ByteOrder.ofBE_append, bufferRead_length]
  have h := ofBE_lt (bufferRead data (0 + 4) 28)
  rw [bufferRead_length] at h
  rw [show (256 : Nat) ^ 28 = 2 ^ 224 by norm_num] at h ⊢
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt h, Nat.zero_add]

/-- A flag word is zero exactly when its condition fails. -/
theorem flag_eq_zero {c : Prop} [Decidable c] : ((if c then 1 else 0 : U256) = 0) ↔ ¬c := by
  by_cases h : c
  · rw [ite_eq_left h]; exact ⟨fun h1 => absurd h1 (by decide), fun hn => absurd h hn⟩
  · rw [ite_eq_right h]; exact ⟨fun _ => h, fun _ => rfl⟩

/-- A flag word is not zero exactly when its condition holds. -/
theorem flag_ne_zero {c : Prop} [Decidable c] : ((if c then 1 else 0 : U256) ≠ 0) ↔ c := by
  rw [ne_eq, flag_eq_zero, Classical.not_not]

/-- The first check: the calldata holds a selector. -/
theorem check1 (hn : message.data.size < 2 ^ 64) :
    isZero (lessThan (BitVec.ofNat 256 message.data.size) 4#256) ≠ 0 ↔ 4 ≤ message.data.size := by
  rw [isZero, flag_ne_zero, lessThan, flag_eq_zero, toNat_size hn]
  exact ⟨fun h => by have : (4#256 : U256).toNat = 4 := rfl; omega,
    fun h => by have : (4#256 : U256).toNat = 4 := rfl; omega⟩

/-- The second check: the selector is that of `verify`. -/
theorem check2 :
    equal 4076699288#256 (bitwiseShr 224#256 (loadWord message.data 0 32)) ≠ 0 ↔
      Spec.toNat (bufferRead message.data 0 4) = SELECTOR := by
  rw [equal, flag_ne_zero, ← toNat_selector, SELECTOR]
  constructor
  · intro h; rw [← h]; rfl
  · intro h; exact (BitVec.eq_of_toNat_eq (by rw [h]; rfl))

/-- The third check: the head of five words follows the selector. -/
theorem check4 (hn : message.data.size < 2 ^ 64) (h4 : 4 ≤ message.data.size) :
    signedLessThan (add (BitVec.ofNat 256 message.data.size)
      115792089237316195423570985008687907853269984665640564039457584007913129639932#256)
      160#256 = 0 ↔ 4 + 5 * 32 ≤ message.data.size := by
  have ha : (add (BitVec.ofNat 256 message.data.size)
      115792089237316195423570985008687907853269984665640564039457584007913129639932#256).toNat =
      message.data.size - 4 := by
    rw [add, BitVec.toNat_add, toNat_size hn, BitVec.toNat_ofNat]
    omega
  have h160 : (160#256 : U256).toNat = 160 := rfl
  rw [signedLessThan, flag_eq_zero, toSigned_of_lt (w := 160#256) (by rw [h160]; omega),
    toSigned_of_lt (w := add _ _) (by rw [ha]; omega), ha, h160]
  omega

/-- A word is at most `2 ^ 64 - 1` exactly when it is below `2 ^ 64`. -/
theorem check_le (w : U256) :
    greaterThan w 18446744073709551615#256 = 0 ↔ w.toNat < 2 ^ 64 := by
  have h : (18446744073709551615#256 : U256).toNat = 2 ^ 64 - 1 := rfl
  rw [greaterThan, flag_eq_zero, h]
  omega

/-- The fourth check: the length word of `sig` lies inside the calldata. -/
theorem check6 (hn : message.data.size < 2 ^ 64) {w : U256} (hw : w.toNat < 2 ^ 64) :
    isZero (signedLessThan (add w 35#256) (BitVec.ofNat 256 message.data.size)) = 0 ↔
      w.toNat + 35 < message.data.size := by
  have ha : (add w 35#256).toNat = w.toNat + 35 := by
    rw [add, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [isZero, flag_eq_zero, signedLessThan, flag_eq_zero, Classical.not_not,
    toSigned_of_lt (w := add w 35#256) (by rw [ha]; omega),
    toSigned_of_lt (w := BitVec.ofNat 256 message.data.size) (by rw [toNat_size hn]; omega), ha,
    toNat_size hn]
  omega

/-- The offset of the length word, counted from the start of the calldata. -/
theorem toNat_add4 {w : U256} (hw : w.toNat < 2 ^ 64) : (add 4#256 w).toNat = 4 + w.toNat := by
  rw [add, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-- The last check: the bytes of `sig` end inside the calldata. -/
theorem check8 (hn : message.data.size < 2 ^ 64) {o l : U256} (ho : o.toNat < 2 ^ 64)
    (hl : l.toNat < 2 ^ 64) :
    greaterThan (add (add o l) 36#256) (BitVec.ofNat 256 message.data.size) = 0 ↔
      o.toNat + l.toNat + 36 ≤ message.data.size := by
  have ha : (add (add o l) 36#256).toNat = o.toNat + l.toNat + 36 := by
    rw [add, add, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [greaterThan, flag_eq_zero, ha, toNat_size hn]
  omega

end LeanSphincsFv
