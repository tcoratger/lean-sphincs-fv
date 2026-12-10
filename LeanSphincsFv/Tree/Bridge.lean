module

public import LeanSphincsFv.Tree.Level
public import LeanSphincsFv.Keccak

/-!
# From the words of the code to the scheme

The hash that KECCAK256 pushes, cut to its 18 high bytes, is the tweakable hash `th` of the scheme.

The address word that a level writes at 8 holds the low 22 bytes of the address of the scheme,
with the height in word 2 and the shifted index in word 3.
-/

@[expose] public section

namespace LeanSphincsFv

open EthLib.Base (U256)
open EthLib.Base.ByteOrder (ofBE toBE)
open EthLib.Execution.Evm
open leanSphincs

/-! ## Runs of the scheme -/

open OracleComp OracleSpec in
/-- A run of a mapped computation maps the run. -/
theorem run_map {α β : Type} (f : α → β) (x : Spec.Perm α) : run (f <$> x) = f (run x) := by
  simp only [run, simulateQ_map]
  rfl

open OracleComp OracleSpec in
/-- A run of a bound computation runs the second on the result of the first. -/
theorem run_bind {α β : Type} (x : Spec.Perm α) (f : α → Spec.Perm β) :
    run (x >>= f) = run (f (run x)) := by
  simp only [run, simulateQ_bind]
  rfl

open OracleComp OracleSpec in
/-- A run of a pure computation is its value. -/
theorem run_pure {α : Type} (a : α) : run (pure a : Spec.Perm α) = a := by
  simp only [run, simulateQ_pure]
  rfl

/-! ## Bytes -/

/-- Bytes are the bytes of their list. -/
theorem byteArray_toList (B : ByteArray) : (⟨B.toList.toArray⟩ : ByteArray) = B := by
  rw [EthLib.Base.toList_eq_data_toList]

/-- The list of joined bytes joins the lists. -/
theorem toList_append (A B : ByteArray) : (A ++ B).toList = A.toList ++ B.toList := by
  simp only [EthLib.Base.toList_eq_data_toList, ByteArray.data_append, Array.toList_append]

/-- The list of bytes made from a list is that list. -/
theorem toList_mk (l : List UInt8) : (⟨l.toArray⟩ : ByteArray).toList = l := by
  rw [EthLib.Base.toList_eq_data_toList]

/-- The bytes of a word, as a list, are its 32 big-endian bytes. -/
theorem toList_wordBytes (w : U256) : (wordBytes w).toList = (toBE 32 w.toNat).toList := by
  rw [EthLib.Base.toList_eq_data_toList]
  simp [wordBytes, EthLib.Base.U256.toBeBytes]
  rfl

/-- A word has 32 bytes. -/
theorem length_toList_wordBytes (w : U256) : (wordBytes w).toList.length = 32 := by
  rw [toList_wordBytes]; simp

/-- The bytes of a word read back big-endian as the word. -/
theorem ofBE_wordBytes (w : U256) : ofBE (wordBytes w).toList = w.toNat := by
  rw [toList_wordBytes, EthLib.Base.ByteOrder.ofBE_toBE_of_lt w.isLt]

/-- The bytes of the word that KECCAK256 pushes are the digest. -/
theorem toList_wordBytes_keccak (B : ByteArray) :
    (wordBytes (keccak B)).toList = (EthLib.Cryptography.Hash.Keccak.keccak256 B).toList := by
  rw [toList_wordBytes]
  exact EthLib.Base.U256.toBE_toNat_fromBeBytes (EthLib.Cryptography.Hash.Keccak.keccak256 B)

/-- The 18 high bytes of the hash that KECCAK256 pushes are the tweakable hash of the scheme. -/
theorem th_eq_keccak (P a x : List UInt8) :
    run (Spec.th P a x) = (wordBytes (keccak ⟨(P ++ a ++ x).toArray⟩)).toList.take 18 := by
  rw [Spec.th, run_map, run_keccak256, toList_wordBytes_keccak, keccak256_eq]
  rfl

/-! ## Numbers of bytes -/

/-- `x` on `w` big-endian bytes reads back as `x` modulo `256 ^ w`. -/
theorem ofBE_be (w x : Nat) : ofBE (Spec.be w x) = x % 256 ^ w := by
  induction w with
  | zero => simp [Spec.be, Nat.mod_one]
  | succ w ih =>
    have h : Spec.be (w + 1) x = UInt8.ofNat (x / 256 ^ w) :: Spec.be w x := by
      simp [Spec.be, List.range_succ, Nat.toUInt8]
    have hm := Nat.mod_mul (x := x) (a := 256 ^ w) (b := 256)
    have e : (UInt8.ofNat (x / 256 ^ w)).toNat = x / 256 ^ w % 256 := UInt8.toNat_ofNat'
    rw [h, EthLib.Base.ByteOrder.ofBE_cons, ih, Spec.be, List.length_map, List.length_reverse,
      List.length_range, e, show 256 ^ (w + 1) = 256 ^ w * 256 from Nat.pow_succ .., hm]
    rw [Nat.mul_comm (256 ^ w)]
    omega

/-- The number of the bytes `pre` followed by two numbers of 4 bytes. -/
theorem ofBE_words (pre : List UInt8) {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    ofBE (pre ++ Spec.be 4 a ++ Spec.be 4 b) = 2 ^ 64 * ofBE pre + 2 ^ 32 * a + b := by
  rw [EthLib.Base.ByteOrder.ofBE_append, EthLib.Base.ByteOrder.ofBE_append, ofBE_be, ofBE_be]
  simp only [Spec.be, List.length_map, List.length_reverse, List.length_range]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

/-- A word whose number is `2 ^ 64 * ofBE pre + 2 ^ 32 * a + b` has the bytes `pre` followed by
`a` and `b` on 4 bytes each. -/
theorem wordBytes_words {w : U256} {pre : List UInt8} (hpre : pre.length = 24) {a b : Nat}
    (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (hw : w.toNat = 2 ^ 64 * ofBE pre + 2 ^ 32 * a + b) :
    (wordBytes w).toList = pre ++ Spec.be 4 a ++ Spec.be 4 b := by
  apply EthLib.Base.ByteOrder.ofBE_inj
  · rw [length_toList_wordBytes]; simp [hpre, Spec.be]
  · rw [ofBE_wordBytes, ofBE_words pre ha hb, hw]

/-- The disjoint bits of a high part, a middle part and a low part add up. -/
theorem or_three {H z s : Nat} (hz : z < 2 ^ 32) (hs : s < 2 ^ 32) :
    2 ^ 64 * H ||| s ||| 2 ^ 32 * z = 2 ^ 64 * H + 2 ^ 32 * z + s := by
  have h1 : 2 ^ 64 * H = 2 ^ 32 * (2 ^ 32 * H) := by rw [← Nat.mul_assoc, ← Nat.pow_add]
  rw [h1, ← Nat.two_pow_add_eq_or_of_lt hs, Nat.or_comm,
    show 2 ^ 32 * z ||| 2 ^ 32 * (2 ^ 32 * H) + s = 2 ^ 32 * z ||| (2 ^ 32 * (2 ^ 32 * H) ||| s)
      by rw [Nat.two_pow_add_eq_or_of_lt hs], ← Nat.or_assoc,
    show 2 ^ 32 * z ||| 2 ^ 32 * (2 ^ 32 * H) = 2 ^ 32 * (2 ^ 32 * H + z) by
      rw [Nat.two_pow_add_eq_or_of_lt hz, Nat.or_comm]
      simp only [← Nat.shiftLeft_eq, Nat.mul_comm (2 ^ 32), Nat.shiftLeft_or_distrib],
    ← Nat.two_pow_add_eq_or_of_lt hs]
  ring_nf

end LeanSphincsFv
