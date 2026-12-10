module

public import LeanSphincsFv.Body.Accept
public import LeanSphincsFv.Body.ForsPhase
public import LeanSphincsFv.Body.Layers

/-!
# The body of the verifier

- From 0x28da, the code returns 1 when the verifier accepts the arguments, and 0 otherwise.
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
  {returnData : ByteArray} {gas : Nat}

/-- The growth of memory from 0xa0 to the top of the one-time key subroutine. -/
def GROWTH_GAS : Nat := 61

/-- The frame before the call of `fors` for tree 0 is a frame of the FORS phase with no root. -/
theorem toForsAt {stack : List U256} {Pw d p : U256} (hgas : GROWTH_GAS ≤ gas) :
    Hoare fork (Known CODE message 0xa9 stack 160 [(0x68, wordBytes (rootsWord Pw d)),
        (0x60, P8 Pw), (0, wordBytes Pw)] gas state substate returnData)
      (ForsAt message 0xa9 stack Pw d p 0 (gas - GROWTH_GAS) state substate returnData) := by
  refine Triple.of_imp fun evm h => ⟨[], rfl, fun i h => absurd h (by simp), 160, gas,
    Nat.le_refl _, ?_, ?_⟩
  · have h1 : memoryGasCost (max 160 WOTS_TOP) = 76 := by decide
    have h2 : memoryGasCost 160 = 15 := by decide
    unfold GROWTH_GAS at hgas ⊢
    omega
  · have h1 := h.read (start := 0) (offset := 0) (length := 8) (bytes := wordBytes Pw)
      (by simp) (by rw [size_wordBytes]; omega)
    have h2 := known_addEmpty (s := 0x88) h1 (by omega)
    refine h2.mono fun f hf => ?_
    simp only [forsFacts, List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inl rfl)
    · simp
    · simp
    · exact Or.inl rfl

/-- The 42 bytes that the code writes from 0x36: the frame of the context. -/
theorem frame_bytes : (memoryReadBytes (wordBytes C31) 0 10).data.toList ++
    (wordBytes C32).data.toList = Spec.FRAME := by
  decide +kernel

/-- The bytes of the digest are those that the scheme hashes. -/
theorem preimage_toList (data : ByteArray) (p Pw root m0 m1 : U256) :
    (preimage (loadWord data p.toNat 32) Pw root m0 m1).data.toList =
      bufferRead data p.toNat 18 ++ PL Pw ++ (wordBytes root).data.toList.take 18 ++
        Spec.FRAME ++ ((wordBytes m0).data.toList ++ (wordBytes m1).data.toList.take 4) := by
  simp only [preimage, ByteArray.data_append, Array.toList_append, toList_memoryReadBytes,
    List.drop_zero, wordBytes_loadWord_toList, take_bufferRead _ _ (show 18 ≤ 32 by decide)]
  rw [← frame_bytes, toList_memoryReadBytes, List.drop_zero]
  simp only [PL, List.append_assoc]

/-- The gas of the body from 0x28da: the start, the FORS phase, the roots and the layers. -/
def BODY_GAS : Nat := 35 + 133 + 92 + 47 + GROWTH_GAS + FORS_PHASE_GAS + 125 + LAYER0_GAS

/-- The gas of the body from 0x28da when the verifier accepts: the three layers pass. -/
def ACCEPT_BODY_GAS : Nat :=
  35 + 133 + 92 + 47 + GROWTH_GAS + FORS_PHASE_GAS + 125 + LAYER0_PASS_GAS

/-- A signature of another length than 5,646 bytes is not accepted. -/
theorem accepts_of_length {c : Call} (h : c.sig.length ≠ 5646) : accepts c = false := by
  have hSIG : Spec.SIG = 5646 := by decide
  have hv : run (Spec.verify (c.P.take Spec.N ++ c.root.take Spec.N) (c.m0 ++ c.m1.take 4)
      c.sig) = false := by
    rw [Spec.verify, ite_eq_left (Or.inr (Or.inr (by rw [hSIG]; exact h)))]
    exact run_pure _
  simp [accepts, hv]

/-- **The body.** From 0x28da, the code returns 1 when the verifier accepts, and 0 otherwise.

The state it ends with reads as the start state, and it keeps the substate. -/
theorem body (hfork : .shapella ≤ fork) {Pw root m0 m1 p len : U256}
    (hpl : p.toNat + len.toNat < 2 ^ 64)
    -- Enough gas for an accepted signature, and for every path when the verifier rejects.
    (hpass : ACCEPT_BODY_GAS ≤ gas)
    (hgas : accepts ⟨(wordBytes Pw).data.toList, (wordBytes root).data.toList,
      (wordBytes m0).data.toList, (wordBytes m1).data.toList,
      bufferRead message.data p.toNat len.toNat⟩ = false → BODY_GAS ≤ gas) :
    Spec fork (Known CODE message 0x28da [Pw, root, m0, m1, p, len] 96 FREE gas state substate
        returnData)
      (fun evm => Answer state (some (if accepts ⟨(wordBytes Pw).data.toList,
        (wordBytes root).data.toList, (wordBytes m0).data.toList, (wordBytes m1).data.toList,
        bufferRead message.data p.toNat len.toNat⟩ then 1 else 0)) evm ∧
        evm.substate = substate) := by
  unfold BODY_GAS at hgas
  unfold ACCEPT_BODY_GAS at hpass
  by_cases hl : sub 5646#256 len = 0
  swap
  · -- Another length returns the word 0.
    have hne : len.toNat ≠ 5646 := fun h => hl (by
      rw [sub, show len = 5646#256 from BitVec.eq_of_toNat_eq (by rw [h]; rfl)]; rfl)
    rw [accepts_of_length (by simpa [bufferRead_length] using hne)]
    exact lenBad hfork hl (by unfold GROWTH_GAS at hpass; omega)
  have hlen : len.toNat = 5646 := by
    have h := congrArg (· + len) hl
    simp only [sub, BitVec.sub_add_cancel] at h
    rw [show (0 : U256) + len = len from BitVec.zero_add len] at h
    rw [← h]; rfl
  rw [hlen] at hgas ⊢
  have hp : p.toNat + 5646 < 2 ^ 64 := by omega
  -- Phase: the length check, the digest and the address words.
  refine Spec.seq (lenOk hl (by omega)) ?_
  refine Spec.seq (digest hfork (by omega)) ?_
  refine Spec.seq (setupA hfork (by omega)) ?_
  -- Phase: the 16 FORS trees, whose roots are stored from 0x88.
  refine Spec.seq (forsCall_0 hfork (by omega)) ?_
  refine Spec.seq (toForsAt (p := p) (by omega)) ?_
  refine Spec.seq (forsPhase hfork hp (by unfold GROWTH_GAS at hpass ⊢; omega)) ?_
  refine Triple.exists_pre fun rs => Triple.pure_pre fun hrs => Triple.pure_pre fun hok => ?_
  -- Phase: the hash of the roots, then the three layers.
  refine Spec.seq (Grown.lift (cost := 125) (fun size gas _ hg => hashRoots hrs hg)
    (by unfold GROWTH_GAS at hpass ⊢; omega)) ?_
  -- Why: the word of the layers is the verdict of the scheme on the FORS key that the code hashed.
  have hw := accepts_word (root := root) (m0 := m0) (m1 := m1)
    (by rw [wordBytes_keccak, preimage_toList]) (forsKey hrs hok)
  rw [hw]
  refine layer0 hfork hp (by simp) (by simp) (by unfold GROWTH_GAS at hpass ⊢; omega)
    fun h => ?_
  rw [← hw] at h
  have := hgas (by simpa using h)
  unfold GROWTH_GAS at hpass this ⊢
  omega

end LeanSphincsFv
