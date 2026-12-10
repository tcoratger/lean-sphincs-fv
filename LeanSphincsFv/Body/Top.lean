module

public import LeanSphincsFv.Body.Calls
public import LeanSphincsFv.Body.Final

/-!
# The layers of the body against the scheme

Each layer calls the one-time key subroutine, returns the word 0 on a zero flag, and otherwise
climbs its tree.

The top layer then returns the word of the checks of the root and of the padding.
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
abbrev idx (d : U256) : Nat := d.toNat / 2 ^ 72 % 2 ^ 23 * 2 ^ 5 + d.toNat / 2 ^ 64 % 2 ^ 5

theorem position0 (d : U256) : Spec.position (idx d) 0 = (tree0 d, leaf0 d) := by
  simp only [Spec.position, Spec.LAYERS, idx, tree0, leaf0]
  simp only [List.take_zero, List.sum_nil, List.getD_cons_zero, Nat.pow_zero, Nat.div_one]
  refine Prod.ext ?_ ?_ <;> dsimp only <;> omega

theorem position1 (d : U256) : Spec.position (idx d) 1 = (tree1 d, leaf1 d) := by
  simp only [Spec.position, Spec.LAYERS, idx, tree1, leaf1]
  simp only [List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil,
    List.getD_cons_succ, List.getD_cons_zero]
  refine Prod.ext ?_ ?_ <;> dsimp only <;> omega

theorem position2 (d : U256) : Spec.position (idx d) 2 = (0, tree1 d) := by
  have h2 : d.toNat / 2 ^ 77 % 2 ^ 18 = d.toNat / 2 ^ 72 % 2 ^ 23 / 32 := by
    rw [show (2 : Nat) ^ 23 = 32 * 2 ^ 18 by norm_num, Nat.mod_mul_right_div_self,
      Nat.div_div_eq_div_mul]
    norm_num
  have ht : d.toNat / 2 ^ 72 % 2 ^ 23 < 2 ^ 23 := Nat.mod_lt _ (by positivity)
  have hl : d.toNat / 2 ^ 64 % 2 ^ 5 < 2 ^ 5 := Nat.mod_lt _ (by positivity)
  simp only [Spec.position, Spec.LAYERS, idx, tree1, h2]
  generalize d.toNat / 2 ^ 72 % 2 ^ 23 = t at ht ⊢
  generalize d.toNat / 2 ^ 64 % 2 ^ 5 = l at hl ⊢
  simp only [List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil,
    List.getD_cons_succ, List.getD_cons_zero, Nat.reduceAdd, Nat.reducePow] at ht hl ⊢
  refine Prod.ext ?_ ?_ <;> dsimp only <;> omega

/-- The first 8 bytes of the word of `P` are those of `P`. -/
theorem take8_PL (Pw : U256) : (wordBytes Pw).data.toList.take 8 = (PL Pw).take 8 := by
  rw [PL, List.take_take]; rfl

/-- The padding of `P`, of the root and of `m1` is zero. -/
abbrev padOk (Pw root m1 : U256) : Bool :=
  zeros ((wordBytes Pw).data.toList.drop 18) && zeros ((wordBytes root).data.toList.drop 18) &&
    zeros ((wordBytes m1).data.toList.drop 4)

/-- The word that the verifier answers from the root of the top layer, if any. -/
def topWord (V : Option (List UInt8)) (Z : Bool) (RT : List UInt8) : U256 :=
  match V with
  | none => 0
  | some M3 => if Z && (M3 == RT) then 1 else 0

/-- The gas of the top layer after the one-time key: the path and the answer. -/
def TOP_GAS : Nat := 82 + PATH18_GAS + 37 + 10

/-- One layer of the verifier, run, from the bytes of its signature in the calldata. -/
theorem run_verifyLayer_calldata (data : ByteArray) (P M : List UInt8) (index layer o n : Nat)
    (hn : 652 ≤ n) :
    run (Spec.verifyLayer P index layer M (bufferRead data o n)) =
      (run (Spec.wotsPkFromSig P layer (Spec.position index layer).1
        (Spec.position index layer).2 M (bufferRead data o 652))).map fun k =>
          run (Spec.climb (Spec.treeNode P layer (Spec.position index layer).1) k
            (Spec.position index layer).2 (Spec.chunks (bufferRead data (o + 652) (n - 652)) 18)) := by
  rw [run_verifyLayer, take_bufferRead _ _ hn, drop_bufferRead _ _ hn]

/-- **The top layer.** The one-time key of the top layer, then on a nonzero flag its path and the
checks of the root and of the padding. -/
theorem layer2 (hfork : .shapella ≤ fork) {Pw d p root m1 M : U256} {budget : Nat}
    {facts : List (Nat × ByteArray)} (hp : p.toNat + 5646 < 2 ^ 64) (h0 : (0, P8 Pw) ∈ facts)
    (h60 : (0x60, P8 Pw) ∈ facts) (hgas : WOTS_GAS + TOP_GAS ≤ budget) :
    Spec fork (Grown CODE message 0x19f2 [M, add p 4670#256, leafWord2 (tailWord Pw) d,
        11409#256, p, tailWord Pw, Pw, d, root, m1] 0xa0 WOTS_TOP facts budget state substate
        returnData)
      (fun evm => Answer state (some (topWord (run (Spec.verifyLayer (PL Pw) (idx d) 2
        ((wordBytes M).data.toList.take 18) (bufferRead message.data (p.toNat + 4670) 976)))
        (padOk Pw root m1) ((wordBytes root).data.toList.take 18))) evm ∧
        evm.substate = substate) := by
  unfold TOP_GAS at hgas
  have hpp : (add p 4670#256).toNat = p.toNat + 4670 := toNat_addp (by omega)
  have ht1 : tree1 d < 2 ^ 18 := Nat.mod_lt _ (by positivity)
  have hbase : (wordBytes (leafWord2 (tailWord Pw) d)).data.toList =
      (PL Pw).drop 8 ++ Spec.adrs 2 0 0 (tree1 d) 0 0 :=
    wordBytes_adrs Pw (by decide) (by decide) (by decide) (by omega)
      (by rw [toNat_leafWord2]; omega)
  have hW := wotsPkFromSig_wots (data := message.data) (M := M) (p := add p 4670#256)
    (length_PL Pw) (take8_PL Pw) hbase (by omega)
  rw [hpp] at hW
  rw [run_verifyLayer_calldata _ _ _ _ _ _ _ (by decide), position2]
  dsimp only
  rw [hW]
  refine Spec.seq (wotsG hfork h0 h60 (by simp) (valid_dest (by decide)) (by omega)) ?_
  by_cases hok : okWord (wotsDigits message.data Pw (leafWord2 (tailWord Pw) d) M
      (add p 4670#256)) = 0
  · -- A zero flag returns the word 0.
    rw [ite_eq_right (not_not.mpr hok)]
    have hz : isZero (okWord (wotsDigits message.data Pw (leafWord2 (tailWord Pw) d) M
        (add p 4670#256))) ≠ 0 := by simp [isZero, hok]
    intro evm hG
    obtain ⟨size, gas, hlo, hb, hk⟩ := hG.known
    exact fail2 hfork hz (by omega) (by omega) evm hk
  · rw [ite_eq_left hok]
    have hz : isZero (okWord (wotsDigits message.data Pw (leafWord2 (tailWord Pw) d) M
        (add p 4670#256))) = 0 := by rw [isZero, ite_eq_right hok]
    have hbP : (wordBytes (pathWord2 (tailWord Pw))).toList =
        (PL Pw).drop 8 ++ Spec.adrs 2 0 Spec.TREE 0 0 0 := by
      rw [EthLib.Base.toList_eq_data_toList]
      exact wordBytes_adrs Pw (by decide) (by decide) (by decide) (by decide)
        (by rw [toNat_pathWord2, show Spec.TREE = 2 from rfl]; omega)
    have he : (leafIndex2 d).toNat = tree1 d := by
      rw [leafIndex2, bitwiseAnd, BitVec.toNat_and, toNat_bitwiseShr (by decide),
        show (262143#256 : U256).toNat = 2 ^ 18 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    have hpp' : (add p 5322#256).toNat = p.toNat + 5322 := toNat_addp (by omega)
    refine Spec.seq (Grown.lift (cost := 82) (fun size gas _ hg => after2 hfork hz hg)
      (by omega)) ?_
    refine Spec.seq (path18G hfork hbP (by rw [he]; omega) (by rw [hpp']; omega) (by simp)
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
    simp only [EthLib.Base.toList_eq_data_toList, he, hpp'] at hr
    rw [hr, show p.toNat + 4670 + 652 = p.toNat + 5322 by omega,
      show (976 : Nat) - 652 = 324 from rfl]

end LeanSphincsFv
