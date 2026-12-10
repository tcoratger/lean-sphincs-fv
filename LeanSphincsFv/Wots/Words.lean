module

public import LeanSphincsFv.Wots.Round
public import EthLib.Execution.Proofs.Evm.Machine.Memory
public import EthLib.Base.Proofs.ByteOrder

/-!
# Bytes of the words of the one-time key subroutine

The words that the subroutine reads, shifts and combines, as the byte strings of the scheme.
-/

@[expose] public section

namespace LeanSphincsFv

open EthLib.Base (U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open leanSphincs

/-- The scheme's number of bytes is EthLib's big-endian number. -/
theorem toNat_eq_ofBE (bytes : List UInt8) :
    Spec.toNat bytes = EthLib.Base.ByteOrder.ofBE bytes := by
  rw [EthLib.Base.ByteOrder.ofBE_eq_foldl]
  rfl

/-- The number of the 32 bytes of a word is the word. -/
theorem toNat_wordBytes (w : U256) : Spec.toNat (wordBytes w).data.toList = w.toNat := by
  rw [wordBytes_toList, toNat_eq_ofBE, ← toList_toBE, EthLib.Base.ByteOrder.ofBE_toBE]
  exact Nat.mod_eq_of_lt w.isLt

/-- The bytes of the word that CALLDATALOAD reads are the 32 bytes it reads. -/
theorem wordBytes_loadWord_toList (data : ByteArray) (o : Nat) :
    (wordBytes (loadWord data o 32)).data.toList = bufferRead data o 32 := by
  have hlen : (bufferRead data o 32).length = 32 := bufferRead_length data o 32
  have h := EthLib.Base.ByteOrder.ofBE_lt (bufferRead data o 32)
  rw [hlen] at h
  rw [wordBytes_toList, ← toList_toBE]
  simp only [loadWord, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by simpa using h)]
  exact EthLib.Base.ByteOrder.toList_toBE_ofBE_of_length hlen

/-- The first bytes of a read are the read of fewer bytes. -/
theorem take_bufferRead (data : ByteArray) (o : Nat) {k n : Nat} (h : k ≤ n) :
    (bufferRead data o n).take k = bufferRead data o k := by
  rw [show n = k + (n - k) by omega, bufferRead_add, List.take_left' (bufferRead_length _ _ _)]

/-- The bytes of a read after the first ones are the read from further on. -/
theorem drop_bufferRead (data : ByteArray) (o : Nat) {k n : Nat} (h : k ≤ n) :
    (bufferRead data o n).drop k = bufferRead data (o + k) (n - k) := by
  rw [show n = k + (n - k) by omega, bufferRead_add, List.drop_left' (bufferRead_length _ _ _)]
  congr 1
  omega

/-- The 18 high bytes of the word read at `p + c` are the 18 bytes of the calldata there. -/
theorem take_wordBytes_cdWord (data : ByteArray) {p : U256} {c : Nat}
    (h : p.toNat + c < 2 ^ 256) :
    (wordBytes (cdWord data p c)).data.toList.take 18 = bufferRead data (p.toNat + c) 18 := by
  have hp : (add p (BitVec.ofNat 256 c)).toNat = p.toNat + c := by
    simp only [add, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.add_mod_mod, Nat.mod_eq_of_lt h]
  rw [cdWord, hp, wordBytes_loadWord_toList, take_bufferRead _ _ (by omega)]

/-- The digit of chain `k`: digit `k` of the word of the digits, the most significant first. -/
theorem digit_dShift (dg : U256) {k : Nat} (hk : k < 36) :
    digit (dShift dg k) = dg.toNat / 2 ^ (256 - 4 * (k + 1)) % 16 := by
  unfold digit dShift
  split
  · subst_vars
    have := dg.isLt
    rw [Nat.mod_eq_of_lt (by omega)]
  · apply Nat.eq_of_testBit_eq
    intro i
    have hs : (BitVec.ofNat 256 (4 * k)).toNat = 4 * k := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    simp only [bitwiseShl, hs, show 4 * k < 256 by omega, ↓reduceIte, BitVec.toNat_shiftLeft,
      Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow, Nat.shiftLeft_eq,
      Nat.testBit_mul_two_pow]
    rw [show (16 : Nat) = 2 ^ 4 by rfl, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    by_cases hi : i < 4
    · simp only [hi, decide_true, Bool.true_and, show i + 252 < 256 by omega,
        show 4 * k ≤ i + 252 by omega]
      congr 1
      omega
    · simp only [hi, decide_false, Bool.false_and, show ¬ i + 252 < 256 by omega]

/-- The bytes of an OR are the ORs of the bytes. -/
theorem be_or (n x y : Nat) :
    Spec.be n (x ||| y) = List.zipWith (· ||| ·) (Spec.be n x) (Spec.be n y) := by
  unfold Spec.be
  rw [List.zipWith_map, List.zipWith_self]
  apply List.map_congr_left
  intro i _
  apply UInt8.toNat_inj.mp
  simp only [UInt8.toNat_or, Nat.toUInt8_eq, UInt8.toNat_ofNat']
  apply Nat.eq_of_testBit_eq
  intro j
  rw [show (256 : Nat) ^ i = 2 ^ (8 * i) by rw [Nat.pow_mul]]
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_or]
  cases decide (j < 8) <;> simp

/-- OR with zeros keeps the bytes. -/
theorem zipWith_or_zeros : ∀ L : List UInt8,
    List.zipWith (· ||| ·) L (List.replicate L.length 0) = L
  | [] => rfl
  | a :: L => by simp [List.replicate_succ, zipWith_or_zeros L]

/-- The address word with another type: OR of the type at byte 19 of a word whose type is 0. -/
theorem wordBytes_or_type {base : U256} {pre : List UInt8} {layer tree leaf typ : Nat}
    (hpre : pre.length = 10) (htyp : typ < 256)
    (hbase : (wordBytes base).data.toList = pre ++ Spec.adrs layer tree 0 leaf) :
    (wordBytes (bitwiseOr base (BitVec.ofNat 256 (typ * 2 ^ 96)))).data.toList =
      pre ++ Spec.adrs layer tree typ leaf := by
  have hc : (BitVec.ofNat 256 (typ * 2 ^ 96)).toNat = typ * 2 ^ 96 := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hbe : Spec.be 32 (typ * 2 ^ 96) =
      List.replicate 19 0 ++ [typ.toUInt8] ++ List.replicate 12 0 := by
    open EthLib.Base.ByteOrder in
    rw [← toList_toBE, show 32 = 19 + (1 + 12) by rfl, toList_toBE_add, toList_toBE_add,
      ← toBE_mod 12 (typ * 2 ^ 96)]
    have h13 : typ * 2 ^ 96 / 256 ^ (1 + 12) = 0 := Nat.div_eq_of_lt (by omega)
    have h12 : typ * 2 ^ 96 / 256 ^ 12 = typ := by
      rw [show (256 : Nat) ^ 12 = 2 ^ 96 by rfl, Nat.mul_div_cancel _ (by positivity)]
    have hm : typ * 2 ^ 96 % 256 ^ 12 = 0 := by
      rw [show (256 : Nat) ^ 12 = 2 ^ 96 by rfl, Nat.mul_mod_left]
    rw [h13, h12, hm, toList_toBE_zero_right, toList_toBE_zero_right, toList_toBE]
    simp [Spec.be]
  rw [wordBytes_toList, bitwiseOr, BitVec.toNat_or, hc, be_or, ← wordBytes_toList, hbase, hbe]
  have hA : (pre ++ Spec.be 1 layer ++ Spec.be 8 tree).length = 19 := by
    simp [length_be, hpre]
  have hB : (Spec.be 4 leaf ++ Spec.be 4 0 ++ Spec.be 4 0).length = 12 := by simp [length_be]
  have e0 : pre ++ Spec.adrs layer tree 0 leaf =
      (pre ++ Spec.be 1 layer ++ Spec.be 8 tree) ++ [0] ++
        (Spec.be 4 leaf ++ Spec.be 4 0 ++ Spec.be 4 0) := by
    simp [Spec.adrs, Spec.be]
  have e1 : pre ++ Spec.adrs layer tree typ leaf =
      (pre ++ Spec.be 1 layer ++ Spec.be 8 tree) ++ [typ.toUInt8] ++
        (Spec.be 4 leaf ++ Spec.be 4 0 ++ Spec.be 4 0) := by
    simp [Spec.adrs, Spec.be]
  rw [e0, e1, List.zipWith_append (by simp [length_be, hpre]),
    List.zipWith_append (by simp [length_be, hpre]), ← hA, ← hB,
    zipWith_or_zeros, zipWith_or_zeros]
  simp

end LeanSphincsFv
