module

public import LeanSphincsFv.Wots.HashStep
public import LeanSphincsFv.Keccak
public import LeanSphincsFv.Spec
public import EthLib.Base.Proofs.U256

/-!
# The words of a chain are the values of the scheme's chain

A step hashes the 39 bytes before the index, the index, and the 18 high bytes of the value.

Those are the bytes that the scheme's tweakable hash hashes at the step's address.
-/

@[expose] public section

namespace LeanSphincsFv

open EthLib.Base (U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open leanSphincs

/-! ## Running the scheme over Keccak-f[1600] -/

/-- Running a bind runs the computation, then the continuation on its value. -/
theorem run_bind {α β : Type} (x : Spec.Perm α) (f : α → Spec.Perm β) :
    run (x >>= f) = run (f (run x)) := by
  simp only [run, simulateQ_bind]
  rfl

/-- Running a map maps the value. -/
theorem run_map {α β : Type} (x : Spec.Perm α) (f : α → β) :
    run (f <$> x) = f (run x) := by
  simp only [run, simulateQ_map]
  rfl

/-- Running a pure computation gives its value. -/
theorem run_pure {α : Type} (a : α) : run (pure a : Spec.Perm α) = a := by
  simp only [run, simulateQ_pure]
  rfl

/-! ## Bytes of words -/

/-- The bytes of the word pushed by KECCAK256 are the scheme's Keccak-256 of the bytes hashed. -/
theorem wordBytes_keccak (B : ByteArray) :
    (wordBytes (keccak B)).data.toList = run (Spec.keccak256 B.data.toList) := by
  rw [run_keccak256, ← keccak256_eq]
  simp only [wordBytes, keccak]
  exact congrArg (fun x => x.toArray.toList)
    (EthLib.Base.U256.toBeBytes_fromBeBytes (EthLib.Cryptography.Hash.Keccak.keccak256 B))

/-- The bytes of a read of memory. -/
theorem toList_memoryReadBytes (b : ByteArray) (s n : Nat) :
    (memoryReadBytes b s n).data.toList = (b.data.toList.drop s).take n := by
  unfold memoryReadBytes
  split
  · subst_vars
    simp
  · simp [ByteArray.data_extract, Array.toList_extract, List.extract]

/-- EthLib's big-endian bytes of a number are the scheme's. -/
theorem toList_toBE (n x : Nat) : (EthLib.Base.ByteOrder.toBE n x).toList = Spec.be n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [show n + 1 = 1 + n by omega, EthLib.Base.ByteOrder.toList_toBE_add, ih]
    simp [Spec.be, List.range_succ, EthLib.Base.ByteOrder.toList_toBE_succ, Nat.add_comm 1 n]
    exact @UInt8.ofNat_mod_size (x / 256 ^ n)

/-- The bytes of a word are the scheme's big-endian bytes of its number. -/
theorem wordBytes_toList (w : U256) : (wordBytes w).data.toList = Spec.be 32 w.toNat := by
  simp only [wordBytes]
  rw [← toList_toBE, ← EthLib.Base.U256.toList_toBeBytes]
  rfl

/-- The scheme's big-endian bytes have the width they are written on. -/
theorem length_be (n x : Nat) : (Spec.be n x).length = n := by
  simp [Spec.be]

/-- The first byte of the index word of `j` is `j`. -/
theorem take_be_indexWord {j : Nat} (hj : j < 256) :
    (Spec.be 32 (indexWord j).toNat).take 1 = [j.toUInt8] := by
  have h : (indexWord j).toNat = j * 2 ^ 248 := by
    simp only [indexWord, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  rw [h]
  simp [Spec.be, List.range_succ]

/-- An address with the last word `j` is the first 21 bytes of the address with 0 there, then
the byte `j`. -/
theorem adrs_word3 (layer tree typ keypair word2 : Nat) {j : Nat} (hj : j < 256) :
    Spec.adrs layer tree typ keypair word2 j =
      (Spec.adrs layer tree typ keypair word2 0).take 21 ++ [j.toUInt8] := by
  simp [Spec.adrs, Spec.be, List.range_succ]
  simp [Nat.div_eq_of_lt (show j < 16777216 by omega), Nat.div_eq_of_lt (show j < 65536 by omega),
    Nat.div_eq_of_lt hj]

/-- The bytes of the word of a step: the scheme's Keccak-256 of `A`, the byte `j` and the value. -/
theorem stepWord_toList (A : ByteArray) {j : Nat} (hj : j < 256) (v : U256) :
    (wordBytes (stepWord A j v)).data.toList =
      run (Spec.keccak256 (A.data.toList ++ [j.toUInt8] ++ (Spec.be 32 v.toNat).take 18)) := by
  rw [stepWord, wordBytes_keccak]
  simp only [ByteArray.data_append, Array.toList_append, toList_memoryReadBytes, wordBytes_toList,
    List.drop_zero, take_be_indexWord hj, List.append_assoc, List.singleton_append]

/-- The tweakable hash, run: the first 18 bytes of Keccak-256. -/
theorem run_th (P a x : List UInt8) :
    run (Spec.th P a x) = (run (Spec.keccak256 (P ++ a ++ x))).take Spec.N := by
  rw [Spec.th, run_map]

/-- The words of `n` steps of a chain from index `x` are the values of the scheme's chain.

The 39 bytes before the index are `P`, then the first 21 bytes of the address of the chain. -/
theorem ladder_values {A : ByteArray} {P : List UInt8} {layer tree leaf i : Nat}
    (hA : A.data.toList = P ++ (Spec.adrs layer tree Spec.CHAIN leaf i 0).take 21) :
    ∀ (n x : Nat) (v : U256), x + n ≤ 15 →
      (Spec.be 32 (ladder A x n v).toNat).take 18 =
        run ((List.range' x n).foldlM
          (fun value j => Spec.th P (Spec.adrs layer tree Spec.CHAIN leaf i j) value)
          ((Spec.be 32 v.toNat).take 18))
  | 0, x, v, _ => by simp [ladder, run_pure]
  | n + 1, x, v, h => by
    rw [List.range'_succ, List.foldlM_cons, run_bind, run_th, adrs_word3 _ _ _ _ _ (by omega),
      ← List.append_assoc, ← hA, ← stepWord_toList A (by omega) v, wordBytes_toList]
    exact ladder_values hA n (x + 1) (stepWord A x v) (by omega)

/-- The word of the chain subroutine at digit `x` is the end of the scheme's chain from `x`. -/
theorem ladder_chain {A : ByteArray} {P : List UInt8} {layer tree leaf i : Nat}
    (hA : A.data.toList = P ++ (Spec.adrs layer tree Spec.CHAIN leaf i 0).take 21) {x : Nat}
    (hx : x ≤ 15) (v : U256) :
    (wordBytes (ladder A x (15 - x) v)).data.toList.take 18 =
      run (Spec.chain P layer tree leaf i ((wordBytes v).data.toList.take 18) x 15) := by
  rw [wordBytes_toList, wordBytes_toList, Spec.chain]
  exact ladder_values hA (15 - x) x v (by omega)

end LeanSphincsFv
