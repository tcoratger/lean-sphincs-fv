module

public import LeanSphincsFv.Body.Frames

/-!
# The scheme's verifier, run, in the order of the code

- The digest, the 17 FORS roots and their hash, then the three layers.
-/

@[expose] public section

namespace LeanSphincsFv

open leanSphincs
open EthLib.Base (U256)
open EthLib.Execution.Evm

/-- The FORS key from a signature, run: the hash of the 17 roots that the trees climb to. -/
theorem run_forsPkFromSig (P : List UInt8) (tree leaf : Nat) (idx : Nat → Nat)
    (sig : List UInt8) (hsig : sig.length = 17 * 220) :
    run (Spec.forsPkFromSig P tree leaf ((List.range 17).map idx) sig) =
      run (Spec.th P (Spec.adrs 0 tree Spec.FORS_ROOTS leaf)
        ((List.range 17).map fun c => run (do
          let l ← Spec.forsNode P tree leaf c 0 (idx c) (((sig.drop (c * 220)).take 220).take 20)
          Spec.climb (Spec.forsNode P tree leaf c) l (idx c)
            (Spec.chunks (((sig.drop (c * 220)).take 220).drop 20) 20))).flatten) := by
  rw [Spec.forsPkFromSig, run_bind, show (Spec.A + 1) * Spec.N = 220 from rfl, Spec.chunks,
    toChunks_mul 220 (by decide) 17 sig hsig, List.zip_map', zipIdx_map_range, run_mapM,
    List.map_map]
  rfl

/-! ## The digest -/

/-- The digest, run, from its hash word: the index of the hypertree leaf and 17 FORS indices. -/
theorem run_digest {R P root m : List UInt8} {dw : U256}
    (h : run (Spec.keccak256 (R ++ P ++ root ++ Spec.FRAME ++ m)) = (wordBytes dw).data.toList) :
    run (Spec.digest R P root m) =
      (dw.toNat / 2 ^ 48 % 2 ^ 25 * 2 ^ 5 + dw.toNat / 2 ^ 40 % 2 ^ 5,
        (List.range 17).map fun c => dw.toNat / 2 ^ (246 - 10 * c) % 2 ^ 10) := by
  rw [Spec.digest, run_bind, h, run_pure, wordBytes_toList]
  have hD := dw.isLt
  have e1 : Spec.be 32 dw.toNat = Spec.be 22 (dw.toNat / 2 ^ 80) ++
      (Spec.be 4 (dw.toNat / 2 ^ 48) ++ Spec.be 6 dw.toNat) := by
    rw [show 32 = 22 + 10 from rfl, be_add, show 10 = 4 + 6 from rfl, be_add]
    rfl
  have l22 : (Spec.be 22 (dw.toNat / 2 ^ 80)).length = 22 := length_be _ _
  have l4 : (Spec.be 4 (dw.toNat / 2 ^ 48)).length = 4 := length_be _ _
  rw [e1, List.take_left' l22, List.drop_left' l22, List.take_left' l4, toNat_be, toNat_be]
  have hget : ((Spec.be 22 (dw.toNat / 2 ^ 80) ++ (Spec.be 4 (dw.toNat / 2 ^ 48) ++
      Spec.be 6 dw.toNat)).getD 26 0).toNat = dw.toNat / 2 ^ 40 % 256 := by
    rw [show 6 = 1 + 5 from rfl, be_add]
    simp [List.getD_eq_getElem?_getD, Spec.be,
      UInt8.toNat_ofNat']
  rw [hget]
  refine Prod.ext ?_ ?_
  · dsimp only
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 25 ∣ 256 ^ 4),
      Nat.mod_mod_of_dvd _ (by decide : 2 ^ 5 ∣ 256)]
  · dsimp only
    rw [show Spec.K = 17 from rfl, show Spec.A = 10 from rfl]
    refine List.map_congr_left fun c hc => ?_
    rw [List.mem_range] at hc
    rw [Nat.mod_eq_of_lt (show dw.toNat / 2 ^ 80 < 256 ^ 22 by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]; norm_num; omega), Nat.div_div_eq_div_mul,
      ← Nat.pow_add, show 80 + (176 - 10 * (c + 1)) = 246 - 10 * c by omega]

/-- One layer of the verifier, run: the one-time key, then the climb of the tree from it. -/
theorem run_verifyLayer (P M s : List UInt8) (index layer : Nat) :
    run (Spec.verifyLayer P index layer M s) =
      (run (Spec.wotsPkFromSig P layer (Spec.position index layer).1
        (Spec.position index layer).2 M (s.take 804))).map fun k =>
          run (Spec.climb (Spec.treeNode P layer (Spec.position index layer).1) k
            (Spec.position index layer).2 (Spec.chunks (s.drop 804) 20)) := by
  rw [Spec.verifyLayer, show 4 + Spec.V * Spec.N = 804 from rfl]
  dsimp only
  rw [run_bind]
  cases run (Spec.wotsPkFromSig P layer (Spec.position index layer).1
    (Spec.position index layer).2 M (s.take 804)) with
  | none => exact run_pure _
  | some k => exact run_map _ _

section Verify

variable {P root m sig : List UInt8} {index : Nat} {indices : List Nat} {M0 : List UInt8}

/-- The verifier, run, on keys and messages of the right lengths, up to the bottom layer. -/
theorem run_verify (hP : P.length = 20) (hroot : root.length = 20) (hm : m.length = 40)
    (hsig : sig.length = 6772)
    (hd : run (Spec.digest (sig.take 20) P root m) = (index, indices))
    (hK : run (Spec.forsPkFromSig P (Spec.position index 0).1 (Spec.position index 0).2 indices
      ((sig.drop 20).take 3740)) = M0) :
    run (Spec.verify (P ++ root) m sig) =
      match run (Spec.verifyLayer P index 0 M0 ((sig.drop 3760).take 904)) with
      | none => false
      | some M1 =>
        match run (Spec.verifyLayer P index 1 M1 ((sig.drop 4664).take 904)) with
        | none => false
        | some M2 =>
          match run (Spec.verifyLayer P index 2 M2 (sig.drop 5568)) with
          | none => false
          | some M3 => M3 == root := by
  have hSIG : Spec.SIG = 6772 := by decide
  have hlen : ¬((P ++ root).length ≠ 2 * Spec.N ∨ m.length ≠ Spec.MSG_LEN ∨
      sig.length ≠ Spec.SIG) := by
    simp [hP, hroot, hm, hsig, hSIG, Spec.N, Spec.MSG_LEN]
  rw [Spec.verify, ite_eq_right hlen]
  simp only [show Spec.N = 20 from rfl, show Spec.K * (Spec.A + 1) * 20 = 3740 from rfl,
    show 4 + Spec.V * 20 + 5 * 20 = 904 from rfl, List.take_left' hP, List.drop_left' hP,
    List.drop_drop, Nat.reduceAdd]
  rw [run_bind, hd]
  dsimp only
  rw [run_bind, hK, run_bind]
  cases run (Spec.verifyLayer P index 0 M0 (List.take 904 (List.drop 3760 sig))) with
  | none => exact run_pure _
  | some M1 =>
    dsimp only
    rw [run_bind]
    cases run (Spec.verifyLayer P index 1 M1 (List.take 904 (List.drop 4664 sig))) with
    | none => exact run_pure _
    | some M2 =>
      dsimp only
      rw [run_bind]
      cases run (Spec.verifyLayer P index 2 M2 (List.drop 5568 sig)) with
      | none => exact run_pure _
      | some M3 => exact run_pure _

end Verify

end LeanSphincsFv
