module

public import LeanSphincsFv.Body.Fors
public import LeanSphincsFv.Body.Roots

/-!
# The FORS key of the body

- The first 20 bytes of the hash of the 17 stored roots are the scheme's FORS key.
-/

@[expose] public section

namespace LeanSphincsFv

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open leanSphincs

variable {fork : Fork} {message : Message fork}

/-- The bytes of the stored roots: the 20 high bytes of each root, in order. -/
theorem rootsBytes_toList (rs : List U256) :
    (rootsBytes rs).data.toList = (rs.map fun r => (wordBytes r).data.toList.take 20).flatten := by
  induction rs using List.reverseRecOn with
  | nil => rfl
  | append_singleton rs r ih =>
    rw [rootsBytes_concat, ByteArray.data_append, Array.toList_append, ih, toList_memoryReadBytes,
      List.drop_zero, List.map_append, List.flatten_append]
    simp

/-- **The FORS key.** The hash of the stored roots, cut to 20 bytes, is the scheme's FORS key.

The hash covers `P[0..10]`, the address of the FORS roots and the 17 roots. -/
theorem forsKey {Pw d p : U256} {rs : List U256} (hrs : rs.length = 17)
    (hok : RootsOk message Pw d p rs) :
    (wordBytes (keccak (rootsPreimage Pw (rootsWord Pw d) rs))).data.toList.take 20 =
      run (Spec.forsPkFromSig (PL Pw) (tree0 d) (leaf0 d) ((List.range 17).map (forsIdx d))
        (((bufferRead message.data p.toNat 6772).drop 20).take 3740)) := by
  rw [run_forsPkFromSig _ _ _ _ _ (by simp [bufferRead_length]), run_th, wordBytes_keccak,
    show Spec.N = 20 from rfl]
  refine congrArg (fun x => List.take 20 (run (Spec.keccak256 x))) ?_
  have hW : (wordBytes (rootsWord Pw d)).data.toList =
      (PL Pw).drop 10 ++ Spec.adrs 0 (tree0 d) Spec.FORS_ROOTS (leaf0 d) 0 0 :=
    wordBytes_adrs Pw (by decide) (by simp only [tree0]; omega) (by decide)
      (by simp only [leaf0]; omega)
      (by rw [toNat_rootsWord, show Spec.FORS_ROOTS = 4 from rfl]; omega)
  have hP10 : (P10 Pw).data.toList = (PL Pw).take 10 := by
    rw [P10, toList_memoryReadBytes, List.drop_zero, PL, List.take_take]; rfl
  have hR : (rs.map fun r => (wordBytes r).data.toList.take 20) =
      (List.range 17).map fun c => run (do
        let l ← Spec.forsNode (PL Pw) (tree0 d) (leaf0 d) c 0 (forsIdx d c)
          ((((((bufferRead message.data p.toNat 6772).drop 20).take 3740).drop (c * 220)).take
            220).take 20)
        Spec.climb (Spec.forsNode (PL Pw) (tree0 d) (leaf0 d) c) l (forsIdx d c)
          (Spec.chunks ((((((bufferRead message.data p.toNat 6772).drop 20).take 3740).drop
            (c * 220)).take 220).drop 20) 20)) := by
    refine List.ext_getElem (by simp [hrs]) fun i h1 h2 => ?_
    rw [List.length_map] at h1
    rw [List.getElem_map, List.getElem_map, List.getElem_range]
    have hi := hok i h1
    rw [hi, forsRoot]
    have hi17 : i < 17 := by omega
    have hslice : (((((bufferRead message.data p.toNat 6772).drop 20).take 3740).drop
        (i * 220)).take 220) = bufferRead message.data (p.toNat + 20 + 220 * i) 220 := by
      rw [drop_bufferRead _ _ (by omega), take_bufferRead _ _ (by omega),
        drop_bufferRead _ _ (by omega), take_bufferRead _ _ (by omega),
        show p.toNat + 20 + i * 220 = p.toNat + 20 + 220 * i by ring]
    rw [hslice]
  rw [rootsPreimage, ByteArray.data_append, ByteArray.data_append, Array.toList_append,
    Array.toList_append, hP10, hW, rootsBytes_toList, hR, ← List.append_assoc,
    ← List.append_assoc, List.take_append_drop]

end LeanSphincsFv
