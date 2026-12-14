module

public import LeanSphincsFv.Tree
public import LeanSphincsFv.Wots.Main

/-!
# Frames of the body

- The body runs over frames whose memory may grow, up to the top of the one-time key subroutine.
- A FORS round climbs a tree, stores its root after the others, and runs on.
-/

@[expose] public section

namespace LeanSphincsFv

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open leanSphincs

variable {fork : Fork} {message : Message fork} {state : TransactionState} {substate : Substate}
  {returnData : ByteArray}

/-! ## The bytes of `P` -/

/-- The 20 bytes of `P`: the high bytes of its word. -/
abbrev PL (Pw : U256) : List UInt8 := (wordBytes Pw).data.toList.take 20

/-- `P` has 20 bytes. -/
theorem length_PL (Pw : U256) : (PL Pw).length = 20 := by
  simp [PL, wordBytes_toList, length_be]

/-- The first 10 bytes of `P`, as `fors` and the paths know them, are those of its word. -/
theorem P10_eq (Pw : U256) : (⟨((PL Pw).take 10).toArray⟩ : ByteArray) = P10 Pw := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  rw [P10, toList_memoryReadBytes]
  simp [PL, List.take_take]

/-! ## The FORS rounds -/

/-- The root of the FORS tree `c` that `fors` climbs to from an opening of 220 bytes. -/
def forsRoot (Pw : U256) (tree leaf c s : Nat) (opening : List UInt8) : List UInt8 :=
  run (do
    let l ← Spec.forsNode (PL Pw) tree leaf c 0 s (opening.take 20)
    Spec.climb (Spec.forsNode (PL Pw) tree leaf c) l s (Spec.chunks (opening.drop 20) 20))

/-- The roots stored so far, 20 bytes each, in order. -/
def rootsBytes (rs : List U256) : ByteArray :=
  rs.foldl (fun E r => E ++ memoryReadBytes (wordBytes r) 0 20) .empty

/-- One more root adds its 20 bytes after the others. -/
theorem rootsBytes_concat (rs : List U256) (r : U256) :
    rootsBytes (rs ++ [r]) = rootsBytes rs ++ memoryReadBytes (wordBytes r) 0 20 := by
  simp [rootsBytes, List.foldl_append]

/-- The roots stored so far take 20 bytes each. -/
theorem size_rootsBytes : ∀ rs : List U256, (rootsBytes rs).size = 20 * rs.length := by
  intro rs
  induction rs using List.reverseRecOn with
  | nil => rfl
  | append_singleton rs r ih =>
    rw [rootsBytes_concat, ByteArray.size_append, ih,
      size_memoryReadBytes (by rw [size_wordBytes]; omega)]
    simp only [List.length_append, List.length_singleton]
    ring

/-- The facts of the FORS rounds: `P[0..10]` at 0 and 0x60, the address at 0x6a, roots at 0x8a. -/
abbrev forsFacts (Pw W : U256) (rs : List U256) : List (Nat × ByteArray) :=
  [(0, P10 Pw), (0, P10 Pw), (0x60, P10 Pw), (0x6a, wordBytes W), (0x8a, rootsBytes rs)]

/-- One FORS round: the code climbs tree `c`, stores its root after the others, and runs on. -/
theorem forsRound (hfork : .shapella ≤ fork) {Pw W F t pp : U256} {S SN : List U256}
    {rs : List U256} {pcRet pcStore pcN G budget tree leaf c s : Nat}
    (hc : c < 17) (hs : s < 2 ^ 10) (ht : t.toNat = c * 2 ^ 10 + s)
    (hbase : (wordBytes F).data.toList =
      (PL Pw).drop 10 ++ Spec.adrs 0 tree Spec.FORS_TREE leaf 0 0)
    (hpp : pp.toNat < 2 ^ 64) (hS : S.length ≤ 790) (hpcRet : pcRet < 2 ^ 16)
    (hretd : isValidJumpDest (validJumpDestinations CODE) pcRet = true)
    (hret : ∀ size gas facts r, 4 ≤ gas →
      Hoare fork (Known CODE message pcRet (r :: S) size facts gas state substate returnData)
        (Known CODE message pcStore (BitVec.ofNat 256 (0x8a + 20 * rs.length) :: r :: S) size
          facts (gas - 4) state substate returnData))
    (hlt : pcStore < CODE.size) (hbyte : CODE[pcStore] = 0x52)
    (hnext : ∀ size gas facts, G ≤ gas →
      Hoare fork (Known CODE message (pcStore + 1) S size facts gas state substate returnData)
        (Known CODE message pcN SN size facts (gas - G) state substate returnData))
    (hlen : rs.length < 17) (hgas : FORS_GAS + 4 + 3 + G ≤ budget) :
    Hoare fork (Grown CODE message 0xa9 (t :: F :: pp :: BitVec.ofNat 256 pcRet :: S) 0xa0
        WOTS_TOP (forsFacts Pw W rs) budget state substate returnData)
      (fun evm => ∃ r, (wordBytes r).data.toList.take 20 =
          forsRoot Pw tree leaf c s (bufferRead message.data pp.toNat 220) ∧
        Grown CODE message pcN SN 0xa0 WOTS_TOP (forsFacts Pw W (rs ++ [r]))
          (budget - (FORS_GAS + 4 + 3 + G)) state substate returnData evm) := by
  have hP10 : (P10 Pw).size = 10 := size_P10 Pw
  have hpcRet' : (BitVec.ofNat 256 pcRet).toNat = pcRet := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  -- `fors` climbs to the root.
  refine Triple.seq (Grown.liftEx (cost := FORS_GAS) (stack' := S) (pc' := pcRet)
    (facts' := forsFacts Pw W rs)
    (Q := fun r => (wordBytes r).data.toList.take 20 =
      forsRoot Pw tree leaf c s (bufferRead message.data pp.toNat 220))
    (fun size gas hlo hg => ?_) (by omega)) ?_
  · have h := fors (message := message) (state := state) (substate := substate)
      (returnData := returnData) (size := size) (gas := gas) (rest := S) hfork (length_PL Pw) hc
      hs ht hbase hpp
      (F := [(0, P10 Pw), (0x60, P10 Pw), (0x6a, wordBytes W), (0x8a, rootsBytes rs)])
      (by
        intro f hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl <;> simp [Apart, hP10])
      (by omega) (by omega) (by rw [hpcRet']; exact hretd) hg
    rw [P10_eq, hpcRet'] at h
    exact h
  refine Triple.exists_pre fun r => Triple.pure_pre fun hr => ?_
  -- The code stores the root after the roots before it.
  refine Triple.seq (Grown.lift (fun size gas _ hg => hret size gas _ r hg) (by omega)) ?_
  refine Triple.seq (storeEnd hlt hbyte (s := 0x8a + 20 * rs.length) (by rw [hP10]; omega)
    (by rw [hP10]; omega) hP10 (size_wordBytes _) (by rw [size_rootsBytes])
    (by unfold WOTS_TOP; omega)
    (by omega)) ?_
  refine (Grown.lift (fun size gas _ hg => hnext size gas _ hg) (by omega)).consequence
    (fun _ h => h) fun evm h => ⟨r, hr, ?_⟩
  rw [forsFacts, rootsBytes_concat]
  exact Grown.weaken h (fun f hf => hf) (Nat.le_refl _) (by omega)

end LeanSphincsFv
