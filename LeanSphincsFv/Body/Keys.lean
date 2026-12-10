module

public import LeanSphincsFv.Body.Fors
public import LeanSphincsFv.Body.Roots

/-!
# The FORS key of the body

The hash of the 16 stored roots, cut to 18 bytes, is the FORS key that the scheme computes from
the signature.
-/

@[expose] public section

namespace LeanSphincsFv

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open leanSphincs

variable {fork : Fork} {message : Message fork}

/-- The bytes of the stored roots: the 18 high bytes of each root, in order. -/
theorem rootsBytes_toList (rs : List U256) :
    (rootsBytes rs).data.toList = (rs.map fun r => (wordBytes r).data.toList.take 18).flatten := by
  induction rs using List.reverseRecOn with
  | nil => rfl
  | append_singleton rs r ih =>
    rw [rootsBytes_concat, ByteArray.data_append, Array.toList_append, ih, toList_memoryReadBytes,
      List.drop_zero, List.map_append, List.flatten_append]
    simp

/-- **The FORS key.** The hash of `P[0..8]`, the address of the FORS roots and the 16 roots stored,
cut to 18 bytes, is the FORS key of the scheme from the signature. -/
theorem forsKey {Pw d p : U256} {rs : List U256} (hrs : rs.length = 16)
    (hok : RootsOk message Pw d p rs) :
    (wordBytes (keccak (rootsPreimage Pw (rootsWord Pw d) rs))).data.toList.take 18 =
      run (Spec.forsPkFromSig (PL Pw) (tree0 d) (leaf0 d) ((List.range 16).map (forsIdx d))
        (((bufferRead message.data p.toNat 5646).drop 18).take 3168)) := by
  rw [run_forsPkFromSig _ _ _ _ _ (by simp [bufferRead_length]), run_th, wordBytes_keccak]
  congr 2
  have hW : (wordBytes (rootsWord Pw d)).data.toList =
      (PL Pw).drop 8 ++ Spec.adrs 0 (tree0 d) Spec.FORS_ROOTS (leaf0 d) 0 0 :=
    wordBytes_adrs Pw (by decide) (by simp only [tree0]; omega) (by decide)
      (by simp only [leaf0]; omega)
      (by rw [toNat_rootsWord, show Spec.FORS_ROOTS = 4 from rfl]; omega)
  have hP8 : (P8 Pw).data.toList = (PL Pw).take 8 := by
    rw [P8, toList_memoryReadBytes, List.drop_zero, PL, List.take_take]; rfl
  have hR : (rs.map fun r => (wordBytes r).data.toList.take 18) =
      (List.range 16).map fun c => run (do
        let l ← Spec.forsNode (PL Pw) (tree0 d) (leaf0 d) c 0 (forsIdx d c)
          ((((((bufferRead message.data p.toNat 5646).drop 18).take 3168).drop (c * 198)).take
            198).take 18)
        Spec.climb (Spec.forsNode (PL Pw) (tree0 d) (leaf0 d) c) l (forsIdx d c)
          (Spec.chunks ((((((bufferRead message.data p.toNat 5646).drop 18).take 3168).drop
            (c * 198)).take 198).drop 18) 18)) := by
    refine List.ext_getElem (by simp [hrs]) fun i h1 h2 => ?_
    rw [List.length_map] at h1
    rw [List.getElem_map, List.getElem_map, List.getElem_range]
    have hi := hok i h1
    rw [← EthLib.Base.toList_eq_data_toList, hi, forsRoot]
    have hi16 : i < 16 := by omega
    have hslice : (((((bufferRead message.data p.toNat 5646).drop 18).take 3168).drop
        (i * 198)).take 198) = bufferRead message.data (p.toNat + 18 + 198 * i) 198 := by
      rw [drop_bufferRead _ _ (by omega), take_bufferRead _ _ (by omega),
        drop_bufferRead _ _ (by omega), take_bufferRead _ _ (by omega),
        show p.toNat + 18 + i * 198 = p.toNat + 18 + 198 * i by ring]
    rw [hslice]
  rw [rootsPreimage, ByteArray.data_append, ByteArray.data_append, Array.toList_append,
    Array.toList_append, hP8, hW, rootsBytes_toList, hR, ← List.append_assoc,
    ← List.append_assoc, List.take_append_drop]

end LeanSphincsFv
