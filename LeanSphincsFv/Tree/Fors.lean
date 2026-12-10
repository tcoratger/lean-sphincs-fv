module

public import LeanSphincsFv.Tree.Path

/-!
# The FORS trees

`fors` hashes the secret of an opening into its leaf, and climbs from it to the root of its FORS
tree over the 10 siblings that follow the secret in the calldata.
-/

@[expose] public section

namespace LeanSphincsFv

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open leanSphincs

variable {fork : Fork} {message : Message fork} {state : TransactionState} {substate : Substate}
  {returnData : ByteArray} {size gas : Nat} {rest : List U256}

/-- The word 3 of the address of a node of tree `c` at height `z` is the index `c * 2 ^ 10 + s`
of its leaf, shifted by `z`. -/
theorem fors_index {c s z : Nat} (hz : z ≤ 10) :
    (c * 2 ^ 10 + s) / 2 ^ z = c * 2 ^ (10 - z) + s / 2 ^ z := by
  have h : c * 2 ^ 10 = c * 2 ^ (10 - z) * 2 ^ z := by
    rw [Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel hz]
  rw [h, Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.add_comm]

/-- A FORS tree knows its address. -/
theorem treeFacts_fors {P : List UInt8} (hP : P.length = 18) {tree leaf c s : Nat}
    (hc : c < 16) (hs : s < 2 ^ 10) {base t : U256}
    (hbase : (wordBytes base).toList = P.drop 8 ++ Spec.adrs 0 tree Spec.FORS_TREE leaf 0 0)
    (ht : t.toNat = c * 2 ^ 10 + s) :
    TreeFacts ⟨(P.take 8).toArray⟩ (P.drop 8) base t 0 tree Spec.FORS_TREE leaf
      (Spec.forsNode P tree leaf c) s 10 where
  htail := by simp [hP]
  hbase := hbase
  hnode z x _ hz := by
    rw [toList_mk, List.take_append_drop, ht, fors_index hz]
    rfl
  hbit z hz := by
    rw [ht, fors_index (by omega)]
    obtain ⟨k, hk⟩ : ∃ k, 10 - z = k + 1 := ⟨9 - z, by omega⟩
    rw [hk, Nat.pow_succ, ← Nat.mul_assoc, Nat.add_comm, Nat.add_mul_mod_self_right]
  ht := by rw [ht]; omega
  hH := by decide

/-- The leaf of a FORS tree is the node of the scheme at height 0. -/
theorem forsLeaf_toList {P : List UInt8} (hP : P.length = 18) {tree leaf c s : Nat}
    (hc : c < 16) (hs : s < 2 ^ 10) {base t : U256}
    (hbase : (wordBytes base).toList = P.drop 8 ++ Spec.adrs 0 tree Spec.FORS_TREE leaf 0 0)
    (ht : t.toNat = c * 2 ^ 10 + s) (data : ByteArray) (q : Nat) :
    (memoryReadBytes (wordBytes (forsLeaf ⟨(P.take 8).toArray⟩ (bitwiseOr base t)
        (loadWord data q 32))) 0 18).toList =
      run (Spec.forsNode P tree leaf c 0 s (bufferRead data q 18)) := by
  have hT := treeFacts_fors hP hc hs hbase ht
  have hw : (wordBytes (bitwiseOr base t)).toList =
      P.drop 8 ++ Spec.adrs 0 tree Spec.FORS_TREE leaf 0 t.toNat := by
    have hadrs : ∀ a b, P.drop 8 ++ Spec.adrs 0 tree Spec.FORS_TREE leaf a b =
        (P.drop 8 ++ Spec.be 1 0 ++ Spec.be 8 tree ++ Spec.be 1 Spec.FORS_TREE ++ Spec.be 4 leaf) ++
          Spec.be 4 a ++ Spec.be 4 b := by
      intro a b
      simp [Spec.adrs, List.append_assoc]
    rw [hadrs]
    refine wordBytes_words (by simp [Spec.be, hP]) (by norm_num) (by rw [ht]; omega) ?_
    have hb := ofBE_wordBytes base
    rw [hbase, hadrs, ofBE_words _ (by norm_num) (by norm_num)] at hb
    simp only [bitwiseOr, BitVec.toNat_or, ← hb, Nat.mul_zero, Nat.add_zero]
    rw [← Nat.two_pow_add_eq_or_of_lt (by rw [ht]; omega)]
  have hv : (memoryReadBytes (wordBytes (loadWord data q 32)) 0 18).toList =
      bufferRead data q 18 := by
    rw [toList_memoryReadBytes_zero _ (by decide), toList_wordBytes, loadWord,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
        have := EthLib.Base.ByteOrder.ofBE_lt (bufferRead data q 32)
        rwa [bufferRead_length] at this),
      EthLib.Base.ByteOrder.toList_toBE_ofBE_of_length (bufferRead_length _ _ _),
      show 32 = 18 + 14 from rfl, bufferRead_add, List.take_left' (bufferRead_length _ _ _)]
  have hi : c * 2 ^ (10 - 0) + s = t.toNat := by rw [ht]
  show _ = run (Spec.th P (Spec.adrs 0 tree Spec.FORS_TREE leaf 0 (c * 2 ^ (10 - 0) + s)) _)
  rw [toList_memoryReadBytes_zero _ (by decide), forsLeaf, th_eq_keccak, hi,
    ← byteArray_toList (_ ++ _), toList_append, toList_append, hw, hv, toList_mk]
  conv => rhs; rw [← List.take_append_drop 8 P]
  rw [toList_mk]
  simp only [List.append_assoc, EthLib.Base.toList_eq_data_toList]

/-! ## The FORS tree of the code -/

/-- The positions of the regular levels of `fors`, and of its last level. -/
def FORS_LEVELS : List Nat := [0xf4, 0x139, 0x17f, 0x1c5, 0x20b, 0x251, 0x297, 0x2dd, 0x323]

/-- The gas of `fors`, from its entry to the jump back. -/
def FORS_GAS : Nat := FORS_START_GAS + 8 * LEVEL_GAS + LAST_GAS + ROOT_GAS

/-- `fors` at 0xaa hashes the secret of the opening at `p` in the calldata into the leaf `s` of
the FORS tree `c` of the leaf `leaf` of the hypertree tree `tree`, climbs over the 10 siblings
that follow the secret, and jumps back with the root.

`t` is `c * 2 ^ 10 + s`, and `base` holds the 10 bytes of `P` after the first 8, then the address
of the FORS trees with words 2 and 3 zero. -/
theorem fors (hfork : .shapella ≤ fork) {P : List UInt8} (hPlen : P.length = 18)
    {tree leaf c s : Nat} (hc : c < 16) (hs : s < 2 ^ 10) {t base p ret : U256}
    (ht : t.toNat = c * 2 ^ 10 + s)
    (hbase : (wordBytes base).toList = P.drop 8 ++ Spec.adrs 0 tree Spec.FORS_TREE leaf 0 0)
    (hp : p.toNat < 2 ^ 64) {F : List (Nat × ByteArray)} (hF : ∀ f ∈ F, Apart 8 0x52 f = true)
    (hsize : 0x60 ≤ size) (hrest : rest.length ≤ 800)
    (hret : isValidJumpDest (validJumpDestinations CODE) ret.toNat = true)
    (hgas : FORS_GAS ≤ gas) :
    Hoare fork (Known CODE message 0xaa (t :: base :: p :: ret :: rest) size
        ((0, ⟨(P.take 8).toArray⟩) :: F) gas state substate returnData)
      (fun evm => ∃ r : U256, (wordBytes r).toList.take 18 =
          run (do
            let l ← Spec.forsNode P tree leaf c 0 s
              ((bufferRead message.data p.toNat 198).take 18)
            Spec.climb (Spec.forsNode P tree leaf c) l s
              (Spec.chunks ((bufferRead message.data p.toNat 198).drop 18) 18)) ∧
        Known CODE message ret.toNat (r :: rest) size ((0, ⟨(P.take 8).toArray⟩) :: F)
          (gas - FORS_GAS) state substate returnData evm) := by
  unfold FORS_GAS FORS_START_GAS LEVEL_GAS LAST_GAS ROOT_GAS at hgas ⊢
  have hP8 : (⟨(P.take 8).toArray⟩ : ByteArray).size = 8 := by
    simp [ByteArray.size, hPlen]
  have hT := treeFacts_fors hPlen hc hs hbase ht
  -- The start hashes the leaf and writes the pair of the climb at height 1.
  refine Triple.seq (forsStart hfork (pc := 0xaa) (by decide +kernel) hP8 hF hsize (by omega)
    (by unfold FORS_START_GAS; omega)) ?_
  have h0p := pair_start (node := Spec.forsNode P tree leaf c) (idx := s)
    (sib := fun z => bufferRead message.data (p.toNat + 18 + 18 * z) 18) (t := t)
    (V := memoryReadBytes (wordBytes (forsLeaf ⟨(P.take 8).toArray⟩ (bitwiseOr base t)
      (loadWord message.data p.toNat 32))) 0 18)
    (S := sibling message.data p 0x12)
    (size_memoryReadBytes (by rw [size_wordBytes]; omega)) (size_sibling _ _ _)
    (by rw [sibling_toList (by omega)])
    (by
      have h := hT.hbit 0 (by decide)
      simp only [Nat.pow_zero, Nat.div_one] at h
      simp only [bit, h])
  rw [forsLeaf_toList hPlen hc hs hbase ht] at h0p
  -- The regular levels keep the pair of the climb.
  refine Triple.seq (levelsSem hfork hT (z0 := 0) (pcs := fun j => FORS_LEVELS.getD j 0)
    (os := fun j => 18 * (j + 2)) (p := p) (A := BitVec.ofNat 256 (10 * 2 ^ 32))
    (gas := gas - FORS_START_GAS) (rest := ret :: rest) hP8 hF hsize (by simp; omega) 8
    (by decide +kernel) (by decide) (fun j hj => by omega) (by omega) (fun j hj => by omega)
    (fun j hj => by ring_nf) (by unfold LEVEL_GAS FORS_START_GAS; omega) h0p) ?_
  refine Triple.exists_pre fun X => Triple.exists_pre fun Y => Triple.pure_pre fun hXY => ?_
  rw [Nat.zero_add] at hXY
  -- The last level keeps the pair of the climb.
  refine Triple.seq (lastSem hfork hT (z := 8) (o := 180) (p := p)
    (A := BitVec.ofNat 256 (10 * 2 ^ 32)) (rest := ret :: rest) (pc := 0x323) (by decide +kernel)
    (by omega) (by omega) (by omega) hP8 hF hsize (by simp; omega)
    (by unfold LAST_GAS LEVEL_GAS FORS_START_GAS; omega) (by omega) (by ring_nf) hXY) ?_
  refine Triple.exists_pre fun X' => Triple.exists_pre fun Y' => Triple.pure_pre fun hXY' => ?_
  -- The root hashes the last pair into the root of the climb.
  refine Triple.seq (rootSem hfork (z := 9) (pc := 0x368) hT (by decide +kernel) hP8 hF hsize
    (by omega) hret (by unfold ROOT_GAS LAST_GAS LEVEL_GAS FORS_START_GAS; omega) hXY') ?_
  refine Triple.of_imp fun _ ⟨r, hr, hk⟩ => ⟨r, ?_, ?_⟩
  · have hsplit := bufferRead_add message.data p.toNat 18 180
    rw [hr, climbTo, run_bind, show (198 : Nat) = 18 + 180 from rfl, hsplit,
      List.take_left' (bufferRead_length _ _ _), List.drop_left' (bufferRead_length _ _ _),
      show (180 : Nat) = 18 * 10 from rfl, chunks_bufferRead]
  · unfold ROOT_GAS LAST_GAS LEVEL_GAS FORS_START_GAS at hk
    rw [show gas - 132 - 8 * 128 - 125 - 82 = gas - (132 + 8 * 128 + 125 + 82) by omega] at hk
    exact hk

end LeanSphincsFv
