module

public import LeanSphincsFv.Tree.Climb

/-!
# The paths of the hypertree

`path5` and `path18` climb from a value to the root of a tree of the hypertree, over the 5 or 18
siblings of the path in the calldata.

Both are the same code: a start, regular levels, a last level and a root.
-/

@[expose] public section

namespace LeanSphincsFv

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open leanSphincs

/-! ## Reads in chunks -/

/-- A read of `a + b` bytes, cut after `a`, then to `b`, is the read of `b` bytes from `a` on. -/
theorem bufferRead_drop_take (data : ByteArray) (s a b n : Nat) (h : a + b ≤ n) :
    ((bufferRead data s n).drop a).take b = bufferRead data (s + a) b := by
  obtain ⟨m, rfl⟩ : ∃ m, n = a + b + m := ⟨n - (a + b), by omega⟩
  rw [bufferRead_add, bufferRead_add, List.append_assoc, List.drop_append_of_le_length
    (by rw [bufferRead_length]), List.drop_eq_nil_of_le (by rw [bufferRead_length]),
    List.nil_append, List.take_append_of_le_length (by rw [bufferRead_length]),
    List.take_of_length_le (by rw [bufferRead_length])]

/-- The `18 n` bytes from `q`, in chunks of 18, are the reads of 18 bytes from `q + 18 z`. -/
theorem chunks_bufferRead (data : ByteArray) (q n : Nat) :
    Spec.chunks (bufferRead data q (18 * n)) 18 =
      (List.range n).map fun z => bufferRead data (q + 18 * z) 18 := by
  rw [Spec.chunks, toChunks_mul 18 (by decide) n _ (by rw [bufferRead_length]; ring)]
  refine List.map_congr_left fun z hz => ?_
  rw [List.mem_range] at hz
  rw [bufferRead_drop_take data q (z * 18) 18 (18 * n) (by nlinarith), Nat.mul_comm z]

/-! ## The facts of a path -/

variable {fork : Fork} {message : Message fork} {state : TransactionState} {substate : Substate}
  {returnData : ByteArray} {size gas : Nat} {rest : List U256}

/-- A path of `layer` and `tree` knows its address. -/
theorem treeFacts_path {P : List UInt8} (hP : P.length = 18) {layer tree H : Nat} {base e : U256}
    (hbase : (wordBytes base).toList = P.drop 8 ++ Spec.adrs layer tree Spec.TREE 0 0 0)
    (he : e.toNat < 2 ^ 32) (hH : H < 256) :
    TreeFacts ⟨(P.take 8).toArray⟩ (P.drop 8) base e layer tree Spec.TREE 0
      (Spec.treeNode P layer tree) e.toNat H where
  htail := by simp [hP]
  hbase := hbase
  hnode z x _ _ := by rw [toList_mk, List.take_append_drop]; rfl
  hbit _ _ := rfl
  ht := he
  hH := hH

/-- The start of a tree writes the pair of the climb at height 1, from the value `V`. -/
theorem pair_start {node : Nat → Nat → Spec.Bytes → Spec.Perm Spec.Bytes} {idx : Nat}
    {sib : Nat → Spec.Bytes} {t : U256} {V S : ByteArray} (hV : V.size = 18) (hS : S.size = 18)
    (hs : S.toList = sib 0) (hb : bit t = decide (idx % 2 = 1)) :
    Pair node V.toList idx sib 0 (levelLeft (bit t) V S) (levelRight (bit t) V S) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold levelLeft; cases bit t <;> simp [hV, hS]
  · unfold levelRight; cases bit t <;> simp [hV, hS]
  · rw [hb, pairAt, climbTo_zero]
    unfold levelLeft levelRight
    by_cases h0 : idx % 2 = 0
    · simp [h0, hs]
    · have h1 : idx % 2 = 1 := by omega
      simp [h1, hs]

/-- The gas of a path with `m` regular levels. -/
def pathGas (m : Nat) : Nat := PATH_START_GAS + m * LEVEL_GAS + LAST_GAS + ROOT_GAS

/-- A path: a start, `m` regular levels at `pcs`, a last level and a root of height `m + 2`. -/
theorem pathTree (hfork : .shapella ≤ fork) {m pc0 pcR : Nat} {pcs : Nat → Nat}
    (hstart : CodeAt pc0 (pathStartBytes (m + 2))) (hpc0 : pc0 + 59 = pcs 0)
    (hlev : ∀ j < m, CodeAt (pcs j) (levelBytes (0 + j + 1) (18 * (j + 1))))
    (hnext : ∀ j < m, pcs j + (levelBytes (0 + j + 1) (18 * (j + 1))).length = pcs (j + 1))
    (hlast : CodeAt (pcs m) (lastBytes (m + 1) (18 * (m + 1))))
    (hpcR : pcs m + (lastBytes (m + 1) (18 * (m + 1))).length = pcR)
    (hroot : CodeAt pcR (rootBytes (m + 2))) (hm1 : 1 ≤ m) (hm : m < 200)
    {P : List UInt8} (hPlen : P.length = 18) {layer tree : Nat} {h0 e p base ret : U256}
    (hbase : (wordBytes base).toList = P.drop 8 ++ Spec.adrs layer tree Spec.TREE 0 0 0)
    (he : e.toNat < 2 ^ 32) (hp : p.toNat < 2 ^ 64) {F : List (Nat × ByteArray)}
    (hF : ∀ f ∈ F, Apart 8 0x52 f = true) (hsize : 0x60 ≤ size) (hrest : rest.length ≤ 800)
    (hret : isValidJumpDest (validJumpDestinations CODE) ret.toNat = true)
    (hgas : pathGas m ≤ gas) :
    Hoare fork (Known CODE message pc0 (h0 :: e :: p :: base :: ret :: rest) size
        ((0, ⟨(P.take 8).toArray⟩) :: F) gas state substate returnData)
      (fun evm => ∃ r : U256, (wordBytes r).toList.take 18 =
          run (Spec.climb (Spec.treeNode P layer tree) ((wordBytes h0).toList.take 18) e.toNat
            (Spec.chunks (bufferRead message.data p.toNat (18 * (m + 2))) 18)) ∧
        Known CODE message ret.toNat (r :: rest) size ((0, ⟨(P.take 8).toArray⟩) :: F)
          (gas - pathGas m) state substate returnData evm) := by
  unfold pathGas PATH_START_GAS LEVEL_GAS LAST_GAS ROOT_GAS at hgas ⊢
  have hP8 : (⟨(P.take 8).toArray⟩ : ByteArray).size = 8 := by
    simp [ByteArray.size, hPlen]
  have hT := treeFacts_path hPlen hbase he (H := m + 2) (by omega)
  have hV : (memoryReadBytes (wordBytes h0) 0 18).toList = (wordBytes h0).toList.take 18 :=
    toList_memoryReadBytes_zero _ (by decide)
  -- The start writes the pair of the climb at height 1.
  refine Triple.seq (pathStart hstart (by omega) hP8 hF hsize (by omega)
    (by unfold PATH_START_GAS; omega)) ?_
  rw [hpc0]
  have h0p := pair_start (node := Spec.treeNode P layer tree) (idx := e.toNat)
    (sib := fun z => bufferRead message.data (p.toNat + 18 * z) 18) (t := e)
    (V := memoryReadBytes (wordBytes h0) 0 18)
    (S := ⟨(bufferRead message.data p.toNat 18).toArray⟩)
    (size_memoryReadBytes (by rw [size_wordBytes]; omega)) (size_bufferRead _ _ _)
    (by rw [toList_mk]; simp) (by simp [bit])
  rw [hV] at h0p
  -- The regular levels keep the pair of the climb.
  refine Triple.seq (levelsSem hfork hT (z0 := 0) (pcs := pcs) (os := fun j => 18 * (j + 1))
    (p := p) (A := BitVec.ofNat 256 ((m + 2) * 2 ^ 32)) (gas := gas - PATH_START_GAS)
    (rest := ret :: rest) hP8 hF hsize (by simp; omega) m hlev hnext (fun j hj => by omega)
    (by omega) (fun j hj => by omega)
    (fun j hj => by ring_nf) (by unfold LEVEL_GAS PATH_START_GAS; omega) h0p) ?_
  refine Triple.exists_pre fun X => Triple.exists_pre fun Y => Triple.pure_pre fun hXY => ?_
  rw [Nat.zero_add] at hXY
  -- The last level keeps the pair of the climb.
  refine Triple.seq (lastSem hfork hT (z := m) (o := 18 * (m + 1)) (p := p)
    (A := BitVec.ofNat 256 ((m + 2) * 2 ^ 32)) (rest := ret :: rest) hlast (by omega) (by omega)
    (by omega) hP8 hF hsize (by simp; omega) (by unfold LAST_GAS LEVEL_GAS PATH_START_GAS; omega)
    (by omega) rfl hXY) ?_
  refine Triple.exists_pre fun X' => Triple.exists_pre fun Y' => Triple.pure_pre fun hXY' => ?_
  rw [hpcR]
  -- The root hashes the last pair into the root of the climb.
  refine Triple.seq (rootSem hfork (z := m + 1) hT hroot hP8 hF hsize (by omega) hret
    (by unfold ROOT_GAS LAST_GAS LEVEL_GAS PATH_START_GAS; omega) hXY') ?_
  refine Triple.of_imp fun _ ⟨r, hr, hk⟩ => ⟨r, ?_, ?_⟩
  · rw [hr, climbTo, chunks_bufferRead]
  · unfold ROOT_GAS LAST_GAS LEVEL_GAS PATH_START_GAS at hk
    rw [show gas - 58 - m * 128 - 125 - 82 = gas - (58 + m * 128 + 125 + 82) by omega] at hk
    exact hk

/-! ## The two paths of the code -/

/-- The positions of the regular levels of `path5`. -/
def PATH5_LEVELS : List Nat := [0x22c9, 0x230d, 0x2353, 0x2399]

/-- The positions of the regular levels of `path18`. -/
def PATH18_LEVELS : List Nat :=
  [0x2427, 0x246b, 0x24b1, 0x24f7, 0x253d, 0x2583, 0x25c9, 0x260f, 0x2655, 0x269b, 0x26e1, 0x2727,
    0x276d, 0x27b3, 0x27f9, 0x2840, 0x2887]

/-- The gas of `path5`, from its entry to the jump back. -/
def PATH5_GAS : Nat := pathGas 3

/-- The gas of `path18`, from its entry to the jump back. -/
def PATH18_GAS : Nat := pathGas 16

/-- `path5` at 0x228e climbs from the value `h0` at the leaf `e` of a tree of the layer `layer`
over the 5 siblings at `p` in the calldata, and jumps back with the root.

`base` holds the 10 bytes of `P` after the first 8, then the address of the tree. -/
theorem path5 (hfork : .shapella ≤ fork) {P : List UInt8} (hPlen : P.length = 18)
    {layer tree : Nat} {h0 e p base ret : U256}
    (hbase : (wordBytes base).toList = P.drop 8 ++ Spec.adrs layer tree Spec.TREE 0 0 0)
    (he : e.toNat < 2 ^ 32) (hp : p.toNat < 2 ^ 64) {F : List (Nat × ByteArray)}
    (hF : ∀ f ∈ F, Apart 8 0x52 f = true) (hsize : 0x60 ≤ size) (hrest : rest.length ≤ 800)
    (hret : isValidJumpDest (validJumpDestinations CODE) ret.toNat = true)
    (hgas : PATH5_GAS ≤ gas) :
    Hoare fork (Known CODE message 0x228e (h0 :: e :: p :: base :: ret :: rest) size
        ((0, ⟨(P.take 8).toArray⟩) :: F) gas state substate returnData)
      (fun evm => ∃ r : U256, (wordBytes r).toList.take 18 =
          run (Spec.climb (Spec.treeNode P layer tree) ((wordBytes h0).toList.take 18) e.toNat
            (Spec.chunks (bufferRead message.data p.toNat 90) 18)) ∧
        Known CODE message ret.toNat (r :: rest) size ((0, ⟨(P.take 8).toArray⟩) :: F)
          (gas - PATH5_GAS) state substate returnData evm) :=
  pathTree (m := 3) (pcs := fun j => PATH5_LEVELS.getD j 0) (pcR := 0x23de) hfork
    (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide +kernel)
    (by decide) (by decide +kernel) (by decide) (by decide) hPlen hbase he hp hF hsize hrest hret
    hgas

/-- `path18` at 0x23ec climbs from the value `h0` at the leaf `e` of a tree of the layer `layer`
over the 18 siblings at `p` in the calldata, and jumps back with the root.

`base` holds the 10 bytes of `P` after the first 8, then the address of the tree. -/
theorem path18 (hfork : .shapella ≤ fork) {P : List UInt8} (hPlen : P.length = 18)
    {layer tree : Nat} {h0 e p base ret : U256}
    (hbase : (wordBytes base).toList = P.drop 8 ++ Spec.adrs layer tree Spec.TREE 0 0 0)
    (he : e.toNat < 2 ^ 32) (hp : p.toNat < 2 ^ 64) {F : List (Nat × ByteArray)}
    (hF : ∀ f ∈ F, Apart 8 0x52 f = true) (hsize : 0x60 ≤ size) (hrest : rest.length ≤ 800)
    (hret : isValidJumpDest (validJumpDestinations CODE) ret.toNat = true)
    (hgas : PATH18_GAS ≤ gas) :
    Hoare fork (Known CODE message 0x23ec (h0 :: e :: p :: base :: ret :: rest) size
        ((0, ⟨(P.take 8).toArray⟩) :: F) gas state substate returnData)
      (fun evm => ∃ r : U256, (wordBytes r).toList.take 18 =
          run (Spec.climb (Spec.treeNode P layer tree) ((wordBytes h0).toList.take 18) e.toNat
            (Spec.chunks (bufferRead message.data p.toNat 324) 18)) ∧
        Known CODE message ret.toNat (r :: rest) size ((0, ⟨(P.take 8).toArray⟩) :: F)
          (gas - PATH18_GAS) state substate returnData evm) :=
  pathTree (m := 16) (pcs := fun j => PATH18_LEVELS.getD j 0) (pcR := 0x28cd) hfork
    (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide +kernel)
    (by decide) (by decide +kernel) (by decide) (by decide) hPlen hbase he hp hF hsize hrest hret
    hgas

end LeanSphincsFv
