module

public import LeanSphincsFv.Tree
public import LeanSphincsFv.Wots.Main

/-!
# Frames of the body

The body runs over frames whose memory may still grow, up to the top of the one-time key
subroutine.

A FORS round calls `fors`, stores the root it returns after the roots before it, and runs on.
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

/-- The 18 bytes of `P`: the high bytes of its word. -/
abbrev PL (Pw : U256) : List UInt8 := (wordBytes Pw).data.toList.take 18

/-- `P` has 18 bytes. -/
theorem length_PL (Pw : U256) : (PL Pw).length = 18 := by
  simp [PL, wordBytes_toList, length_be]

/-- The first 8 bytes of `P`, as `fors` and the paths know them, are those of its word. -/
theorem P8_eq (Pw : U256) : (⟨((PL Pw).take 8).toArray⟩ : ByteArray) = P8 Pw := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  rw [P8, toList_memoryReadBytes]
  simp [PL, List.take_take]

/-! ## Lifting rules with a named result -/

variable {code : ByteArray} {pc pc' : Nat} {stack stack' : List U256} {lo top budget : Nat}
  {facts facts' : List (Nat × ByteArray)}

/-- A rule over known frames of every size from `lo` that keeps the size, pays `cost` and names a
word on top of the stack, pays `cost` from the budget. -/
theorem Grown.liftEx {cost : Nat} {Q : U256 → Prop}
    (h : ∀ size gas, lo ≤ size → cost ≤ gas →
      Hoare fork (Known code message pc stack size facts gas state substate returnData)
        (fun evm => ∃ r, Q r ∧ Known code message pc' (r :: stack') size facts' (gas - cost)
          state substate returnData evm))
    (hc : cost ≤ budget) :
    Hoare fork (Grown code message pc stack lo top facts budget state substate returnData)
      (fun evm => ∃ r, Q r ∧ Grown code message pc' (r :: stack') lo top facts' (budget - cost)
        state substate returnData evm) := by
  rintro evm ⟨size, gas, hlo, hb, hk⟩
  have := EthLib.Execution.Evm.memoryGasCost_mono (Nat.le_max_left size top)
  obtain ⟨after, hr, r, hq, ha⟩ := h size gas hlo (by omega) evm hk
  exact ⟨after, hr, r, hq, size, gas - cost, hlo, by omega, ha⟩

/-! ## The FORS rounds -/

/-- The root of the FORS tree `c` that `fors` climbs to from an opening of 198 bytes. -/
def forsRoot (Pw : U256) (tree leaf c s : Nat) (opening : List UInt8) : List UInt8 :=
  run (do
    let l ← Spec.forsNode (PL Pw) tree leaf c 0 s (opening.take 18)
    Spec.climb (Spec.forsNode (PL Pw) tree leaf c) l s (Spec.chunks (opening.drop 18) 18))

/-- The roots stored so far, 18 bytes each, in order. -/
def rootsBytes (rs : List U256) : ByteArray :=
  rs.foldl (fun E r => E ++ memoryReadBytes (wordBytes r) 0 18) .empty

/-- One more root adds its 18 bytes after the others. -/
theorem rootsBytes_concat (rs : List U256) (r : U256) :
    rootsBytes (rs ++ [r]) = rootsBytes rs ++ memoryReadBytes (wordBytes r) 0 18 := by
  simp [rootsBytes, List.foldl_append]

/-- The roots stored so far take 18 bytes each. -/
theorem size_rootsBytes : ∀ rs : List U256, (rootsBytes rs).size = 18 * rs.length := by
  intro rs
  induction rs using List.reverseRecOn with
  | nil => rfl
  | append_singleton rs r ih =>
    rw [rootsBytes_concat, ByteArray.size_append, ih,
      size_memoryReadBytes (by rw [size_wordBytes]; omega)]
    simp only [List.length_append, List.length_singleton]
    ring

/-- The facts of the FORS rounds: `P[0..8]` at 0 and at 0x60, the address word at 0x68, and the
roots so far from 0x88. -/
abbrev forsFacts (Pw W : U256) (rs : List U256) : List (Nat × ByteArray) :=
  [(0, P8 Pw), (0, P8 Pw), (0x60, P8 Pw), (0x68, wordBytes W), (0x88, rootsBytes rs)]

/-- One FORS round: `fors` climbs to the root of tree `c`, the code stores it after the roots
before it, and runs on to `pcN`. -/
theorem forsRound (hfork : .shapella ≤ fork) {Pw W F t pp : U256} {S SN : List U256}
    {rs : List U256} {pcRet pcStore pcN G budget tree leaf c s : Nat}
    (hc : c < 16) (hs : s < 2 ^ 10) (ht : t.toNat = c * 2 ^ 10 + s)
    (hbase : (wordBytes F).toList = (PL Pw).drop 8 ++ Spec.adrs 0 tree Spec.FORS_TREE leaf 0 0)
    (hpp : pp.toNat < 2 ^ 64) (hS : S.length ≤ 790) (hpcRet : pcRet < 2 ^ 16)
    (hretd : isValidJumpDest (validJumpDestinations CODE) pcRet = true)
    (hret : ∀ size gas facts r, 4 ≤ gas →
      Hoare fork (Known CODE message pcRet (r :: S) size facts gas state substate returnData)
        (Known CODE message pcStore (BitVec.ofNat 256 (0x88 + 18 * rs.length) :: r :: S) size
          facts (gas - 4) state substate returnData))
    (hlt : pcStore < CODE.size) (hbyte : CODE[pcStore] = 0x52)
    (hnext : ∀ size gas facts, G ≤ gas →
      Hoare fork (Known CODE message (pcStore + 1) S size facts gas state substate returnData)
        (Known CODE message pcN SN size facts (gas - G) state substate returnData))
    (hlen : rs.length < 16) (hgas : FORS_GAS + 4 + 3 + G ≤ budget) :
    Hoare fork (Grown CODE message 0xaa (t :: F :: pp :: BitVec.ofNat 256 pcRet :: S) 0xa0
        WOTS_TOP (forsFacts Pw W rs) budget state substate returnData)
      (fun evm => ∃ r, (wordBytes r).toList.take 18 =
          forsRoot Pw tree leaf c s (bufferRead message.data pp.toNat 198) ∧
        Grown CODE message pcN SN 0xa0 WOTS_TOP (forsFacts Pw W (rs ++ [r]))
          (budget - (FORS_GAS + 4 + 3 + G)) state substate returnData evm) := by
  have hP8 : (P8 Pw).size = 8 := size_P8 Pw
  have hpcRet' : (BitVec.ofNat 256 pcRet).toNat = pcRet := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  -- `fors` climbs to the root.
  refine Triple.seq (Grown.liftEx (cost := FORS_GAS) (stack' := S) (pc' := pcRet)
    (facts' := forsFacts Pw W rs)
    (Q := fun r => (wordBytes r).toList.take 18 =
      forsRoot Pw tree leaf c s (bufferRead message.data pp.toNat 198))
    (fun size gas hlo hg => ?_) (by omega)) ?_
  · have h := fors (message := message) (state := state) (substate := substate)
      (returnData := returnData) (size := size) (gas := gas) (rest := S) hfork (length_PL Pw) hc
      hs ht hbase hpp (F := [(0, P8 Pw), (0x60, P8 Pw), (0x68, wordBytes W), (0x88, rootsBytes rs)])
      (by
        intro f hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl <;> simp [Apart, hP8])
      (by omega) (by omega) (by rw [hpcRet']; exact hretd) hg
    rw [P8_eq, hpcRet'] at h
    exact h
  refine Triple.exists_pre fun r => Triple.pure_pre fun hr => ?_
  -- The code stores the root after the roots before it.
  refine Triple.seq (Grown.lift (fun size gas _ hg => hret size gas _ r hg) (by omega)) ?_
  refine Triple.seq (storeEnd hlt hbyte (s := 0x88 + 18 * rs.length) (by rw [hP8]; omega)
    (by rw [hP8]; omega) hP8 (size_wordBytes _) (by rw [size_rootsBytes])
    (by unfold WOTS_TOP; omega)
    (by omega)) ?_
  refine (Grown.lift (fun size gas _ hg => hnext size gas _ hg) (by omega)).consequence
    (fun _ h => h) fun evm h => ⟨r, hr, ?_⟩
  rw [forsFacts, rootsBytes_concat]
  exact Grown.weaken h (fun f hf => hf) (Nat.le_refl _) (by omega)

end LeanSphincsFv
