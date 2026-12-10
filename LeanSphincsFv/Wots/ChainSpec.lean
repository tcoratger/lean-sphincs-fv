module

public import LeanSphincsFv.Wots.HashStep
public import LeanSphincsFv.Run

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

/-- The first byte of the index word of `j` is `j`. -/
theorem take_be_indexWord {j : Nat} (hj : j < 256) :
    (Spec.be 32 (indexWord j).toNat).take 1 = [j.toUInt8] := by
  have h : (indexWord j).toNat = j * 2 ^ 248 := by
    simp only [indexWord, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  rw [h]
  simp [Spec.be, List.range_succ]

/-- An address with last word `j` is the first 21 bytes of the address with 0 there, then `j`. -/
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

/-- The words of `n` steps of a chain from index `x` are the values of the scheme's chain. -/
theorem ladder_values {A : ByteArray} {P : List UInt8} {layer tree leaf i : Nat}
    -- The 39 bytes before the index: `P`, then the first 21 bytes of the address of the chain.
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
