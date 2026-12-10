module

public import LeanSphincsFv.Body.Top
public import LeanSphincsFv.Body.Keys

/-!
# The word of the body is the answer of the verifier

On a signature of 5,646 bytes, the word that the layers return is 1 exactly when the verifier
accepts the arguments of the call.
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

/-- **The word of the layers is the flag of `accepts`**, from the digest word `d` and the word `K`
of the FORS key. -/
theorem accepts_word {data : ByteArray} {Pw root m0 m1 p d K : U256}
    (hd : (wordBytes d).data.toList = run (Spec.keccak256 (bufferRead data p.toNat 18 ++ PL Pw ++
      (wordBytes root).data.toList.take 18 ++ Spec.FRAME ++
      ((wordBytes m0).data.toList ++ (wordBytes m1).data.toList.take 4))))
    (hK : (wordBytes K).data.toList.take 18 =
      run (Spec.forsPkFromSig (PL Pw) (tree0 d) (leaf0 d) ((List.range 16).map (forsIdx d))
        (((bufferRead data p.toNat 5646).drop 18).take 3168))) :
    (if accepts ⟨(wordBytes Pw).data.toList, (wordBytes root).data.toList,
        (wordBytes m0).data.toList, (wordBytes m1).data.toList, bufferRead data p.toNat 5646⟩
      then (1 : U256) else 0) =
      layerWord (run (Spec.verifyLayer (PL Pw) (idx d) 0 ((wordBytes K).data.toList.take 18)
        (bufferRead data (p.toNat + 3186) 742)))
        fun M1 => layerWord (run (Spec.verifyLayer (PL Pw) (idx d) 1 M1
          (bufferRead data (p.toNat + 3928) 742)))
        fun M2 => topWord (run (Spec.verifyLayer (PL Pw) (idx d) 2 M2
          (bufferRead data (p.toNat + 4670) 976))) (padOk Pw root m1)
          ((wordBytes root).data.toList.take 18) := by
  have hdig : run (Spec.digest ((bufferRead data p.toNat 5646).take 18) (PL Pw)
      ((wordBytes root).data.toList.take 18)
      ((wordBytes m0).data.toList ++ (wordBytes m1).data.toList.take 4)) =
      (idx d, (List.range 16).map (forsIdx d)) := by
    rw [take_bufferRead _ _ (by decide)]
    exact run_digest hd.symm
  have hK' : run (Spec.forsPkFromSig (PL Pw) (Spec.position (idx d) 0).1
      (Spec.position (idx d) 0).2 ((List.range 16).map (forsIdx d))
      (((bufferRead data p.toNat 5646).drop 18).take 3168)) =
      (wordBytes K).data.toList.take 18 := by
    rw [position0, hK]
  have hv := run_verify (length_PL Pw) (by simp [wordBytes_toList, length_be])
    (by simp [wordBytes_toList, length_be]) (bufferRead_length _ _ _) hdig hK'
  rw [drop_bufferRead _ _ (by decide), take_bufferRead _ _ (by decide),
    drop_bufferRead _ _ (by decide), take_bufferRead _ _ (by decide),
    drop_bufferRead _ _ (by decide)] at hv
  simp only [Nat.reduceSub] at hv
  have hacc : accepts ⟨(wordBytes Pw).data.toList, (wordBytes root).data.toList,
      (wordBytes m0).data.toList, (wordBytes m1).data.toList, bufferRead data p.toNat 5646⟩ =
      (padOk Pw root m1 && run (Spec.verify (PL Pw ++ (wordBytes root).data.toList.take 18)
        ((wordBytes m0).data.toList ++ (wordBytes m1).data.toList.take 4)
        (bufferRead data p.toNat 5646))) := by
    simp only [accepts, padOk, show Spec.N = 18 from rfl, PL, Bool.and_assoc]
  rw [hacc, hv]
  exact accept_shape _ (fun M => run (Spec.verifyLayer (PL Pw) (idx d) 1 M
    (bufferRead data (p.toNat + 3928) 742))) (fun M => run (Spec.verifyLayer (PL Pw) (idx d) 2 M
    (bufferRead data (p.toNat + 4670) 976))) _ _

end LeanSphincsFv
