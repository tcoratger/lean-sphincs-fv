module

public import LeanSphincsFv.Body.Frames

/-!
# The scheme's verifier, run, in the order of the code

Run over Keccak-f[1600], each computation of the verifier is a value, so the verifier is a
composition of values: the digest, the 16 FORS roots and their hash, then the three layers.
-/

@[expose] public section

namespace LeanSphincsFv

open leanSphincs
open EthLib.Base (U256)
open EthLib.Execution.Evm

/-- The FORS key from a signature, run: the hash of the 16 roots that the trees climb to. -/
theorem run_forsPkFromSig (P : List UInt8) (tree leaf : Nat) (idx : Nat → Nat)
    (sig : List UInt8) (hsig : sig.length = 16 * 198) :
    run (Spec.forsPkFromSig P tree leaf ((List.range 16).map idx) sig) =
      run (Spec.th P (Spec.adrs 0 tree Spec.FORS_ROOTS leaf)
        ((List.range 16).map fun c => run (do
          let l ← Spec.forsNode P tree leaf c 0 (idx c) (((sig.drop (c * 198)).take 198).take 18)
          Spec.climb (Spec.forsNode P tree leaf c) l (idx c)
            (Spec.chunks (((sig.drop (c * 198)).take 198).drop 18) 18))).flatten) := by
  rw [Spec.forsPkFromSig, run_bind, show (Spec.A + 1) * Spec.N = 198 from rfl, Spec.chunks,
    toChunks_mul 198 (by decide) 16 sig hsig, List.zip_map', zipIdx_map_range, run_mapM,
    List.map_map]
  rfl

/-! ## Bytes of numbers -/

/-- Writing on `a + b` bytes writes the high part on `a` bytes, then the low part on `b`. -/
theorem be_add (a b x : Nat) : Spec.be (a + b) x = Spec.be a (x / 256 ^ b) ++ Spec.be b x := by
  rw [← toList_toBE, EthLib.Base.ByteOrder.toList_toBE_add, toList_toBE, toList_toBE]

/-- The number of bytes written on `w` bytes is the number modulo `256 ^ w`. -/
theorem toNat_be (w x : Nat) : Spec.toNat (Spec.be w x) = x % 256 ^ w := by
  rw [toNat_eq_ofBE, ofBE_be]

/-! ## The digest -/

/-- The digest of the scheme, run, from the word of its hash: the index of the hypertree leaf
and the 16 FORS indices. -/
theorem run_digest {R P root m : List UInt8} {dw : U256}
    (h : run (Spec.keccak256 (R ++ P ++ root ++ Spec.FRAME ++ m)) = (wordBytes dw).data.toList) :
    run (Spec.digest R P root m) =
      (dw.toNat / 2 ^ 72 % 2 ^ 23 * 2 ^ 5 + dw.toNat / 2 ^ 64 % 2 ^ 5,
        (List.range 16).map fun c => dw.toNat / 2 ^ (246 - 10 * c) % 2 ^ 10) := by
  rw [Spec.digest, run_bind, h, run_pure, wordBytes_toList]
  have hD := dw.isLt
  have e1 : Spec.be 32 dw.toNat = Spec.be 20 (dw.toNat / 2 ^ 96) ++
      (Spec.be 3 (dw.toNat / 2 ^ 72) ++ Spec.be 9 dw.toNat) := by
    rw [show 32 = 20 + 12 from rfl, be_add, show 12 = 3 + 9 from rfl, be_add]
    rfl
  have l20 : (Spec.be 20 (dw.toNat / 2 ^ 96)).length = 20 := length_be _ _
  have l3 : (Spec.be 3 (dw.toNat / 2 ^ 72)).length = 3 := length_be _ _
  rw [e1, List.take_left' l20, List.drop_left' l20, List.take_left' l3, toNat_be, toNat_be]
  have hget : ((Spec.be 20 (dw.toNat / 2 ^ 96) ++ (Spec.be 3 (dw.toNat / 2 ^ 72) ++
      Spec.be 9 dw.toNat)).getD 23 0).toNat = dw.toNat / 2 ^ 64 % 256 := by
    rw [show 9 = 1 + 8 from rfl, be_add]
    simp [List.getD_eq_getElem?_getD, Spec.be,
      UInt8.toNat_ofNat']
  rw [hget]
  refine Prod.ext ?_ ?_
  · dsimp only
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 23 ∣ 256 ^ 3),
      Nat.mod_mod_of_dvd _ (by decide : 2 ^ 5 ∣ 256)]
  · dsimp only
    rw [show Spec.K = 16 from rfl, show Spec.A = 10 from rfl]
    refine List.map_congr_left fun c hc => ?_
    rw [List.mem_range] at hc
    rw [Nat.mod_eq_of_lt (show dw.toNat / 2 ^ 96 < 256 ^ 20 by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]; norm_num; omega), Nat.div_div_eq_div_mul,
      ← Nat.pow_add, show 96 + (160 - 10 * (c + 1)) = 246 - 10 * c by omega]

/-- One layer of the verifier, run: the one-time key from the signature, then the climb of the
tree from it. -/
theorem run_verifyLayer (P M s : List UInt8) (index layer : Nat) :
    run (Spec.verifyLayer P index layer M s) =
      (run (Spec.wotsPkFromSig P layer (Spec.position index layer).1
        (Spec.position index layer).2 M (s.take 652))).map fun k =>
          run (Spec.climb (Spec.treeNode P layer (Spec.position index layer).1) k
            (Spec.position index layer).2 (Spec.chunks (s.drop 652) 18)) := by
  rw [Spec.verifyLayer, show 4 + Spec.V * Spec.N = 652 from rfl]
  dsimp only
  rw [run_bind]
  cases run (Spec.wotsPkFromSig P layer (Spec.position index layer).1
    (Spec.position index layer).2 M (s.take 652)) with
  | none => exact run_pure _
  | some k => exact run_map _ _

section Verify

variable {P root m sig : List UInt8} {index : Nat} {indices : List Nat} {M0 : List UInt8}

/-- The verifier, run, on keys and messages of the right lengths, up to the bottom layer. -/
theorem run_verify (hP : P.length = 18) (hroot : root.length = 18) (hm : m.length = 36)
    (hsig : sig.length = 5646)
    (hd : run (Spec.digest (sig.take 18) P root m) = (index, indices))
    (hK : run (Spec.forsPkFromSig P (Spec.position index 0).1 (Spec.position index 0).2 indices
      ((sig.drop 18).take 3168)) = M0) :
    run (Spec.verify (P ++ root) m sig) =
      match run (Spec.verifyLayer P index 0 M0 ((sig.drop 3186).take 742)) with
      | none => false
      | some M1 =>
        match run (Spec.verifyLayer P index 1 M1 ((sig.drop 3928).take 742)) with
        | none => false
        | some M2 =>
          match run (Spec.verifyLayer P index 2 M2 (sig.drop 4670)) with
          | none => false
          | some M3 => M3 == root := by
  have hSIG : Spec.SIG = 5646 := by decide
  have hlen : ¬((P ++ root).length ≠ 2 * Spec.N ∨ m.length ≠ Spec.MSG_LEN ∨
      sig.length ≠ Spec.SIG) := by
    simp [hP, hroot, hm, hsig, hSIG, Spec.N, Spec.MSG_LEN]
  rw [Spec.verify, ite_eq_right hlen]
  simp only [show Spec.N = 18 from rfl, show Spec.K * (Spec.A + 1) * 18 = 3168 from rfl,
    show 4 + Spec.V * 18 + 5 * 18 = 742 from rfl, List.take_left' hP, List.drop_left' hP,
    List.drop_drop, Nat.reduceAdd]
  rw [run_bind, hd]
  dsimp only
  rw [run_bind, hK, run_bind]
  cases run (Spec.verifyLayer P index 0 M0 (List.take 742 (List.drop 3186 sig))) with
  | none => exact run_pure _
  | some M1 =>
    dsimp only
    rw [run_bind]
    cases run (Spec.verifyLayer P index 1 M1 (List.take 742 (List.drop 3928 sig))) with
    | none => exact run_pure _
    | some M2 =>
      dsimp only
      rw [run_bind]
      cases run (Spec.verifyLayer P index 2 M2 (List.drop 4670 sig)) with
      | none => exact run_pure _
      | some M3 => exact run_pure _

end Verify

end LeanSphincsFv
