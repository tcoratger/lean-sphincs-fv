module

public import LeanSphincsFv.Body.Top
public import LeanSphincsFv.Body.Keys

/-!
# The word of the body is the answer of the verifier

- On a signature of 6,772 bytes, the layers return 1 exactly when the verifier accepts.
-/

@[expose] public section

namespace LeanSphincsFv

open EthLib.Base (U256)
open EthLib.Execution.Evm
open leanSphincs

/-- The flag of the padding and of the chain of the layers is the word of the layers. -/
theorem accept_shape (V0 : Option (List UInt8)) (F1 F2 : List UInt8 → Option (List UInt8))
    (Z : Bool) (RT : List UInt8) :
    (if (Z && match V0 with
      | none => false
      | some M1 => match F1 M1 with
        | none => false
        | some M2 => match F2 M2 with
          | none => false
          | some M3 => M3 == RT) = true then (1 : U256) else 0) =
      layerWord V0 (fun M1 => layerWord (F1 M1) fun M2 => topWord (F2 M2) Z RT) := by
  rcases V0 with _ | M1
  · simp [layerWord]
  rcases h1 : F1 M1 with _ | M2
  · simp [layerWord, h1]
  rcases h2 : F2 M2 with _ | M3
  · simp [layerWord, topWord, h1, h2]
  · simp [layerWord, topWord, h1, h2]

/-- **The word of the layers is the verifier's verdict**, from the digest word and the FORS key. -/
theorem accepts_word {data : ByteArray} {Pw root m0 m1 p d K : U256}
    (hd : (wordBytes d).data.toList = run (Spec.keccak256 (bufferRead data p.toNat 20 ++ PL Pw ++
      (wordBytes root).data.toList.take 20 ++ Spec.FRAME ++
      ((wordBytes m0).data.toList ++ (wordBytes m1).data.toList.take 8))))
    (hK : (wordBytes K).data.toList.take 20 =
      run (Spec.forsPkFromSig (PL Pw) (tree0 d) (leaf0 d) ((List.range 17).map (forsIdx d))
        (((bufferRead data p.toNat 6772).drop 20).take 3740))) :
    (if accepts ⟨(wordBytes Pw).data.toList, (wordBytes root).data.toList,
        (wordBytes m0).data.toList, (wordBytes m1).data.toList, bufferRead data p.toNat 6772⟩
      then (1 : U256) else 0) =
      layerWord (run (Spec.verifyLayer (PL Pw) (idx d) 0 ((wordBytes K).data.toList.take 20)
        (bufferRead data (p.toNat + 3760) 904)))
        fun M1 => layerWord (run (Spec.verifyLayer (PL Pw) (idx d) 1 M1
          (bufferRead data (p.toNat + 4664) 904)))
        fun M2 => topWord (run (Spec.verifyLayer (PL Pw) (idx d) 2 M2
          (bufferRead data (p.toNat + 5568) 1204))) (padOk Pw root m1)
          ((wordBytes root).data.toList.take 20) := by
  have hdig : run (Spec.digest ((bufferRead data p.toNat 6772).take 20) (PL Pw)
      ((wordBytes root).data.toList.take 20)
      ((wordBytes m0).data.toList ++ (wordBytes m1).data.toList.take 8)) =
      (idx d, (List.range 17).map (forsIdx d)) := by
    rw [take_bufferRead _ _ (by decide)]
    exact run_digest hd.symm
  have hK' : run (Spec.forsPkFromSig (PL Pw) (Spec.position (idx d) 0).1
      (Spec.position (idx d) 0).2 ((List.range 17).map (forsIdx d))
      (((bufferRead data p.toNat 6772).drop 20).take 3740)) =
      (wordBytes K).data.toList.take 20 := by
    rw [position0, hK]
  have hv := run_verify (length_PL Pw) (by simp [wordBytes_toList, length_be])
    (by simp [wordBytes_toList, length_be]) (bufferRead_length _ _ _) hdig hK'
  rw [drop_bufferRead _ _ (by decide), take_bufferRead _ _ (by decide),
    drop_bufferRead _ _ (by decide), take_bufferRead _ _ (by decide),
    drop_bufferRead _ _ (by decide)] at hv
  simp only [Nat.reduceSub] at hv
  have hacc : accepts ⟨(wordBytes Pw).data.toList, (wordBytes root).data.toList,
      (wordBytes m0).data.toList, (wordBytes m1).data.toList, bufferRead data p.toNat 6772⟩ =
      (padOk Pw root m1 && run (Spec.verify (PL Pw ++ (wordBytes root).data.toList.take 20)
        ((wordBytes m0).data.toList ++ (wordBytes m1).data.toList.take 8)
        (bufferRead data p.toNat 6772))) := by
    simp only [accepts, padOk, show Spec.N = 20 from rfl, PL, Bool.and_assoc]
  rw [hacc, hv]
  exact accept_shape _ (fun M => run (Spec.verifyLayer (PL Pw) (idx d) 1 M
    (bufferRead data (p.toNat + 4664) 904))) (fun M => run (Spec.verifyLayer (PL Pw) (idx d) 2 M
    (bufferRead data (p.toNat + 5568) 1204))) _ _

end LeanSphincsFv
