module

public import LeanSphincsFv.Body.Calls
public import LeanSphincsFv.Body.Final

/-!
# The layers of the body against the scheme

- Each layer runs its one-time key, which returns 0 unless its digits sum to 375.
- The layer then climbs its tree, and the top layer returns the word of the final checks.
-/

@[expose] public section

namespace LeanSphincsFv

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks.SystemContract (Answer)
open leanSphincs

variable {fork : Fork} {message : Message fork} {state : TransactionState} {substate : Substate}
  {returnData : ByteArray}

/-- The index of the hypertree leaf, from the digest. -/
abbrev idx (d : U256) : Nat := d.toNat / 2 ^ 48 % 2 ^ 25 * 2 ^ 5 + d.toNat / 2 ^ 40 % 2 ^ 5

/-- The tree and the leaf of the bottom layer. -/
theorem position0 (d : U256) : Spec.position (idx d) 0 = (tree0 d, leaf0 d) := by
  simp only [Spec.position, Spec.LAYERS, idx, tree0, leaf0]
  simp only [List.take_zero, List.sum_nil, List.getD_cons_zero, Nat.pow_zero, Nat.div_one]
  refine Prod.ext ?_ ?_ <;> dsimp only <;> omega

/-- The tree and the leaf of the middle layer. -/
theorem position1 (d : U256) : Spec.position (idx d) 1 = (tree1 d, leaf1 d) := by
  simp only [Spec.position, Spec.LAYERS, idx, tree1, leaf1]
  simp only [List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil,
    List.getD_cons_succ, List.getD_cons_zero]
  refine Prod.ext ?_ ?_ <;> dsimp only <;> omega

/-- The tree and the leaf of the top layer: its tree is 0. -/
theorem position2 (d : U256) : Spec.position (idx d) 2 = (0, tree1 d) := by
  have h2 : d.toNat / 2 ^ 53 % 2 ^ 20 = d.toNat / 2 ^ 48 % 2 ^ 25 / 32 := by
    rw [show (2 : Nat) ^ 25 = 32 * 2 ^ 20 by norm_num, Nat.mod_mul_right_div_self,
      Nat.div_div_eq_div_mul]
    norm_num
  have ht : d.toNat / 2 ^ 48 % 2 ^ 25 < 2 ^ 25 := Nat.mod_lt _ (by positivity)
  have hl : d.toNat / 2 ^ 40 % 2 ^ 5 < 2 ^ 5 := Nat.mod_lt _ (by positivity)
  simp only [Spec.position, Spec.LAYERS, idx, tree1, h2]
  generalize d.toNat / 2 ^ 48 % 2 ^ 25 = t at ht ⊢
  generalize d.toNat / 2 ^ 40 % 2 ^ 5 = l at hl ⊢
  simp only [List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil,
    List.getD_cons_succ, List.getD_cons_zero, Nat.reduceAdd, Nat.reducePow] at ht hl ⊢
  refine Prod.ext ?_ ?_ <;> dsimp only <;> omega

/-- The first 10 bytes of the word of `P` are those of `P`. -/
theorem take10_PL (Pw : U256) : (wordBytes Pw).data.toList.take 10 = (PL Pw).take 10 := by
  rw [PL, List.take_take]; rfl

/-- The padding of `P`, of the root and of `m1` is zero. -/
abbrev padOk (Pw root m1 : U256) : Bool :=
  zeros ((wordBytes Pw).data.toList.drop 20) && zeros ((wordBytes root).data.toList.drop 20) &&
    zeros ((wordBytes m1).data.toList.drop 8)

/-- The word that the verifier answers from the root of the top layer, if any. -/
def topWord (V : Option (List UInt8)) (Z : Bool) (RT : List UInt8) : U256 :=
  match V with
  | none => 0
  | some M3 => if Z && (M3 == RT) then 1 else 0

/-- The gas of the top layer after the one-time key: the path and the answer. -/
def TOP_GAS : Nat := 39 + PATH20_GAS + 37 + 10

/-- The gas of the top layer from its one-time key, at digits that sum to 375. -/
def LAYER2_GAS : Nat := WOTS_PASS_BODY_GAS + TOP_GAS

/-- One layer of the verifier, run, from the bytes of its signature in the calldata. -/
theorem run_verifyLayer_calldata (data : ByteArray) (P M : List UInt8) (index layer o n : Nat)
    (hn : 804 ≤ n) :
    run (Spec.verifyLayer P index layer M (bufferRead data o n)) =
      (run (Spec.wotsPkFromSig P layer (Spec.position index layer).1
        (Spec.position index layer).2 M (bufferRead data o 804))).map fun k =>
          run (Spec.climb (Spec.treeNode P layer (Spec.position index layer).1) k
            (Spec.position index layer).2
            (Spec.chunks (bufferRead data (o + 804) (n - 804)) 20)) := by
  rw [run_verifyLayer, take_bufferRead _ _ hn, drop_bufferRead _ _ hn]

/-- **The top layer.** Its one-time key, then its path and the final checks. -/
theorem layer2 (hfork : .shapella ≤ fork) {Pw d p root m1 M : U256} {budget : Nat}
    {facts : List (Nat × ByteArray)} (hp : p.toNat + 6772 < 2 ^ 64) (h0 : (0, P10 Pw) ∈ facts)
    (h60 : (0x60, P10 Pw) ∈ facts) (hgas : LAYER2_GAS ≤ budget) :
    Spec fork (Grown CODE message 0x19f1 [M, add p 5568#256, leafWord2 (tailWord Pw) d,
        11828#256, PATH2, 6372#256, 1048575#256, tailWord Pw, d, p, 11843#256, Pw, MASK20, root, m1]
        0xa0 WOTS_TOP facts budget state substate returnData)
      (fun evm => Answer state (some (topWord (run (Spec.verifyLayer (PL Pw) (idx d) 2
        ((wordBytes M).data.toList.take 20) (bufferRead message.data (p.toNat + 5568) 1204)))
        (padOk Pw root m1) ((wordBytes root).data.toList.take 20))) evm ∧
        evm.substate = substate) := by
  unfold LAYER2_GAS TOP_GAS at hgas
  have hpp : (add p 5568#256).toNat = p.toNat + 5568 := toNat_addp (by omega)
  have ht1 : tree1 d < 2 ^ 20 := Nat.mod_lt _ (by positivity)
  have hbase : (wordBytes (leafWord2 (tailWord Pw) d)).data.toList =
      (PL Pw).drop 10 ++ Spec.adrs 2 0 0 (tree1 d) 0 0 :=
    wordBytes_adrs Pw (by decide) (by decide) (by decide) (by omega)
      (by rw [toNat_leafWord2]; omega)
  have hW := wotsPkFromSig_wots (data := message.data) (M := M) (p := add p 5568#256)
    (length_PL Pw) (take10_PL Pw) hbase (by omega)
  rw [hpp] at hW
  rw [run_verifyLayer_calldata _ _ _ _ _ _ _ (by decide), position2]
  dsimp only
  rw [hW]
  by_cases hok : gapWord (wotsDigits message.data Pw (leafWord2 (tailWord Pw) d) M
      (add p 5568#256)) = 0
  swap
  · -- Digits that do not sum to 375 return the word 0.
    rw [ite_eq_right hok]
    exact wotsG_fail hfork h0 h60 (by simp) hok
      (by unfold WOTS_FAIL_GAS WOTS_PASS_BODY_GAS at *; omega)
  rw [ite_eq_left hok]
  have hw' := wotsGas_le_pass hok
  refine Spec.seq (wotsG hfork h0 h60 (by simp) (valid_dest (by decide)) hok (by omega)) ?_
  have hbP : (wordBytes (pathWord2 (tailWord Pw))).data.toList =
      (PL Pw).drop 10 ++ Spec.adrs 2 0 Spec.TREE 0 0 0 := by
    exact wordBytes_adrs Pw (by decide) (by decide) (by decide) (by decide)
      (by rw [toNat_pathWord2, show Spec.TREE = 2 from rfl]; omega)
  have he : (leafIndex2 d).toNat = tree1 d := by
    rw [leafIndex2, bitwiseAnd, BitVec.toNat_and, toNat_bitwiseShr,
      show (53#256 : U256).toNat = 53 from rfl,
      show (1048575#256 : U256).toNat = 2 ^ 20 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have hpp' : (add p 6372#256).toNat = p.toNat + 6372 := toNat_addp (by omega)
  refine Spec.seq (Grown.lift (cost := 39) (fun size gas _ hg => after2 hfork hg)
    (by omega)) ?_
  refine Spec.seq (path20G hfork hbP (by rw [he]; omega) (by rw [hpp']; omega) (by simp)
    (valid_dest (by decide)) (by omega)) ?_
  refine Triple.exists_pre fun r => Triple.pure_pre fun hr => ?_
  refine Spec.seq (Grown.lift (cost := 37) (fun size gas _ hg => afterPath2 hfork hg)
    (by omega)) ?_
  intro evm hG
  obtain ⟨size, gas, hlo, hb, hk⟩ := hG.known
  refine (returnWord hfork (by simp) (by omega) (by omega)).consequence (fun _ h => h) ?_ evm hk
  intro evm' ⟨ha, hs⟩
  refine ⟨?_, hs⟩
  convert ha using 3
  simp only [topWord, Option.map_some]
  rw [answerWord_eq]
  simp only [he, hpp'] at hr
  rw [hr, show p.toNat + 5568 + 804 = p.toNat + 6372 by omega,
    show (1204 : Nat) - 804 = 400 from rfl]

/-- The word of a layer: 0 when the layer reaches no root, else the word from its root. -/
def layerWord (V : Option (List UInt8)) (k : List UInt8 → U256) : U256 :=
  match V with
  | none => 0
  | some M => k M

/-- The gas of the middle layer after the one-time key: its path and the call of the top. -/
def MID_GAS : Nat := 51 + PATH5_GAS + 54

/-- The gas of the middle layer from its one-time key, at digits that sum to 375 in each layer. -/
def LAYER1_GAS : Nat := WOTS_PASS_BODY_GAS + MID_GAS + LAYER2_GAS

/-- **The middle layer.** Its one-time key, then its path and the top layer. -/
theorem layer1 (hfork : .shapella ≤ fork) {Pw d p root m1 M : U256} {budget : Nat}
    {facts : List (Nat × ByteArray)} (hp : p.toNat + 6772 < 2 ^ 64) (h0 : (0, P10 Pw) ∈ facts)
    (h60 : (0x60, P10 Pw) ∈ facts) (hgas : LAYER1_GAS ≤ budget) :
    Spec fork (Grown CODE message 0x19f1 [M, add p 4664#256, leafWord1 (tailWord Pw) d,
        11751#256, PATH1, treeWord1 (tailWord Pw) d, 11773#256, 11828#256, PATH2, 6372#256,
        1048575#256, tailWord Pw, d, p, 11843#256, Pw, MASK20, root, m1] 0xa0 WOTS_TOP facts
        budget state substate returnData)
      (fun evm => Answer state (some (layerWord (run (Spec.verifyLayer (PL Pw) (idx d) 1
        ((wordBytes M).data.toList.take 20) (bufferRead message.data (p.toNat + 4664) 904)))
        fun M2 => topWord (run (Spec.verifyLayer (PL Pw) (idx d) 2 M2
          (bufferRead message.data (p.toNat + 5568) 1204))) (padOk Pw root m1)
          ((wordBytes root).data.toList.take 20))) evm ∧ evm.substate = substate) := by
  unfold LAYER1_GAS MID_GAS at hgas
  have hpp : (add p 4664#256).toNat = p.toNat + 4664 := toNat_addp (by omega)
  have ht1 : tree1 d < 2 ^ 20 := Nat.mod_lt _ (by positivity)
  have hl1 : leaf1 d < 2 ^ 5 := Nat.mod_lt _ (by positivity)
  have hbase : (wordBytes (leafWord1 (tailWord Pw) d)).data.toList =
      (PL Pw).drop 10 ++ Spec.adrs 1 (tree1 d) 0 (leaf1 d) 0 0 :=
    wordBytes_adrs Pw (by decide) (by omega) (by decide) (by omega)
      (by rw [toNat_leafWord1]; omega)
  have hW := wotsPkFromSig_wots (data := message.data) (M := M) (p := add p 4664#256)
    (length_PL Pw) (take10_PL Pw) hbase (by omega)
  rw [hpp] at hW
  rw [run_verifyLayer_calldata _ _ _ _ _ _ _ (by decide), position1]
  dsimp only
  rw [hW]
  by_cases hok : gapWord (wotsDigits message.data Pw (leafWord1 (tailWord Pw) d) M
      (add p 4664#256)) = 0
  swap
  · -- Digits that do not sum to 375 return the word 0.
    rw [ite_eq_right hok]
    exact wotsG_fail hfork h0 h60 (by simp) hok
      (by unfold WOTS_FAIL_GAS WOTS_PASS_BODY_GAS at *; omega)
  rw [ite_eq_left hok]
  have hw' := wotsGas_le_pass hok
  refine Spec.seq (wotsG hfork h0 h60 (by simp) (valid_dest (by decide)) hok (by omega)) ?_
  have hbP : (wordBytes (pathWord1 (treeWord1 (tailWord Pw) d))).data.toList =
      (PL Pw).drop 10 ++ Spec.adrs 1 (tree1 d) Spec.TREE 0 0 0 := by
    exact wordBytes_adrs Pw (by decide) (by omega) (by decide) (by decide)
      (by rw [toNat_pathWord1, show Spec.TREE = 2 from rfl]; omega)
  have he : (leafIndex1 d).toNat = leaf1 d := by
    rw [leafIndex1, bitwiseAnd, BitVec.toNat_and, toNat_bitwiseShr,
      show (48#256 : U256).toNat = 48 from rfl,
      show (31#256 : U256).toNat = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have hpp' : (add p 5468#256).toNat = p.toNat + 5468 := toNat_addp (by omega)
  refine Spec.seq (Grown.lift (cost := 51) (fun size gas _ hg => after1 hfork hg)
    (by omega)) ?_
  refine Spec.seq (path5G hfork hbP (by rw [he]; omega) (by rw [hpp']; omega) (by simp)
    (valid_dest (by decide)) (by omega)) ?_
  refine Triple.exists_pre fun r => Triple.pure_pre fun hr => ?_
  refine Spec.seq (Grown.lift (cost := 54) (fun size gas _ hg => afterPath1 hfork hg)
    (by omega)) ?_
  simp only [he, hpp'] at hr
  rw [Option.map_some, layerWord.eq_2, show p.toNat + 4664 + 804 = p.toNat + 5468 by omega,
    show (904 : Nat) - 804 = 100 from rfl, ← hr]
  exact layer2 hfork hp (by simp) (by simp) (by omega)

/-- The gas of the bottom layer after the one-time key: its path and the call of the middle. -/
def BOT_GAS : Nat := 51 + PATH5_GAS + 84

/-- The gas of the bottom layer from its one-time key, at digits that sum to 375 in each layer. -/
def LAYER0_GAS : Nat := WOTS_PASS_BODY_GAS + BOT_GAS + LAYER1_GAS

/-- **The bottom layer.** Its one-time key, then its path and the next layer. -/
theorem layer0 (hfork : .shapella ≤ fork) {Pw d p root m1 M : U256} {budget : Nat}
    {facts : List (Nat × ByteArray)} (hp : p.toNat + 6772 < 2 ^ 64) (h0 : (0, P10 Pw) ∈ facts)
    (h60 : (0x60, P10 Pw) ∈ facts) (hgas : LAYER0_GAS ≤ budget) :
    Spec fork (Grown CODE message 0x19f1 [M, add p 3760#256, leafWord0 Pw d, 11625#256, PATH0,
        treeWord0 Pw d, 11647#256, 11773#256, 11828#256, PATH2, 6372#256, 1048575#256, tailWord Pw,
        d, p, 11843#256, Pw, MASK20, root, m1] 0xa0 WOTS_TOP facts budget state substate
        returnData)
      (fun evm => Answer state (some (layerWord (run (Spec.verifyLayer (PL Pw) (idx d) 0
        ((wordBytes M).data.toList.take 20) (bufferRead message.data (p.toNat + 3760) 904)))
        fun M1 => layerWord (run (Spec.verifyLayer (PL Pw) (idx d) 1 M1
          (bufferRead message.data (p.toNat + 4664) 904)))
        fun M2 => topWord (run (Spec.verifyLayer (PL Pw) (idx d) 2 M2
          (bufferRead message.data (p.toNat + 5568) 1204))) (padOk Pw root m1)
          ((wordBytes root).data.toList.take 20))) evm ∧ evm.substate = substate) := by
  unfold LAYER0_GAS BOT_GAS at hgas
  have hpp : (add p 3760#256).toNat = p.toNat + 3760 := toNat_addp (by omega)
  have ht0 : tree0 d < 2 ^ 25 := Nat.mod_lt _ (by positivity)
  have hl0 : leaf0 d < 2 ^ 5 := Nat.mod_lt _ (by positivity)
  have hbase : (wordBytes (leafWord0 Pw d)).data.toList =
      (PL Pw).drop 10 ++ Spec.adrs 0 (tree0 d) 0 (leaf0 d) 0 0 :=
    wordBytes_adrs Pw (by decide) (by omega) (by decide) (by omega)
      (by rw [toNat_leafWord0]; omega)
  have hW := wotsPkFromSig_wots (data := message.data) (M := M) (p := add p 3760#256)
    (length_PL Pw) (take10_PL Pw) hbase (by omega)
  rw [hpp] at hW
  rw [run_verifyLayer_calldata _ _ _ _ _ _ _ (by decide), position0]
  dsimp only
  rw [hW]
  by_cases hok : gapWord (wotsDigits message.data Pw (leafWord0 Pw d) M (add p 3760#256)) = 0
  swap
  · -- Digits that do not sum to 375 return the word 0.
    rw [ite_eq_right hok]
    exact wotsG_fail hfork h0 h60 (by simp) hok
      (by unfold WOTS_FAIL_GAS WOTS_PASS_BODY_GAS at *; omega)
  rw [ite_eq_left hok]
  have hw' := wotsGas_le_pass hok
  refine Spec.seq (wotsG hfork h0 h60 (by simp) (valid_dest (by decide)) hok (by omega)) ?_
  have hbP : (wordBytes (pathWord0 (treeWord0 Pw d))).data.toList =
      (PL Pw).drop 10 ++ Spec.adrs 0 (tree0 d) Spec.TREE 0 0 0 := by
    exact wordBytes_adrs Pw (by decide) (by omega) (by decide) (by decide)
      (by rw [toNat_pathWord0, show Spec.TREE = 2 from rfl]; omega)
  have he : (leafIndex0 d).toNat = leaf0 d := by
    rw [leafIndex0, bitwiseAnd, BitVec.toNat_and, toNat_bitwiseShr,
      show (40#256 : U256).toNat = 40 from rfl,
      show (31#256 : U256).toNat = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have hpp' : (add p 4564#256).toNat = p.toNat + 4564 := toNat_addp (by omega)
  refine Spec.seq (Grown.lift (cost := 51) (fun size gas _ hg => after0 hfork hg)
    (by omega)) ?_
  refine Spec.seq (path5G hfork hbP (by rw [he]; omega) (by rw [hpp']; omega) (by simp)
    (valid_dest (by decide)) (by omega)) ?_
  refine Triple.exists_pre fun r => Triple.pure_pre fun hr => ?_
  refine Spec.seq (Grown.lift (cost := 84) (fun size gas _ hg => afterPath0 hfork hg)
    (by omega)) ?_
  simp only [he, hpp'] at hr
  rw [Option.map_some, layerWord.eq_2, show p.toNat + 3760 + 804 = p.toNat + 4564 by omega,
    show (904 : Nat) - 804 = 100 from rfl, ← hr]
  exact layer1 hfork hp (by simp) (by simp) (by omega)

end LeanSphincsFv
