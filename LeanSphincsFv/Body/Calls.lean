module

public import LeanSphincsFv.Body.Fors

/-!
# The subroutine calls of the layers, over frames whose memory may grow

- The body keeps `P[0..10]` at 0 and at 0x60 across each call.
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

/-- The facts that the calls of the layers keep: `P[0..10]` at 0 and at 0x60. -/
abbrev layerFacts (Pw : U256) : List (Nat × ByteArray) := [(0, P10 Pw), (0x60, P10 Pw)]

/-- The one-time key subroutine on digits that sum to 375, from a frame whose memory may grow. -/
theorem wotsG (hfork : .shapella ≤ fork) {M pp base ret Pw : U256} {rest : List U256}
    {facts : List (Nat × ByteArray)} {budget : Nat} (h0 : (0, P10 Pw) ∈ facts)
    (h60 : (0x60, P10 Pw) ∈ facts) (hrest : rest.length ≤ 990)
    (hret : isValidJumpDest (validJumpDestinations CODE) ret.toNat = true)
    (hgap : gapWord (wotsDigits message.data Pw base M pp) = 0)
    (hgas : wotsGas (wotsDigits message.data Pw base M pp) ≤ budget) :
    Hoare fork (Grown CODE message 0x19f1 (M :: pp :: base :: ret :: rest) 0xa0 WOTS_TOP facts
        budget state substate returnData)
      (Grown CODE message ret.toNat
        (wotsKey message.data Pw base M pp :: rest) 0xa0 WOTS_TOP (layerFacts Pw)
        (budget - wotsGas (wotsDigits message.data Pw base M pp)) state substate returnData) := by
  refine Triple.seq (Triple.of_imp fun _ h => Grown.weaken (facts' := layerFacts Pw) h
    (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact h0
      · exact h60) (Nat.le_refl _) (Nat.le_refl _)) ?_
  refine (wots_grown hfork hrest hret hgap hgas).consequence (fun _ h => h) ?_
  rintro evm ⟨size, gas, hlo, hb, hk⟩
  refine ⟨size, gas, hlo, hb, ?_⟩
  have hQ : memoryReadBytes (chainQ Pw base) 0 10 = P10 Pw := by
    apply ByteArray.ext
    apply Array.toList_inj.mp
    have hl : (P10 Pw).data.toList.length = 10 := by
      rw [Array.length_toList]; exact size_P10 Pw
    rw [toList_memoryReadBytes, ByteArray.data_append, Array.toList_append, List.drop_zero,
      List.take_left' hl]
  have h1 := hk.read (start := 0) (offset := 0) (length := 10) (bytes := chainQ Pw base)
    (by simp) (by rw [ByteArray.size_append, size_P10]; omega)
  rw [hQ] at h1
  exact h1.mono fun f hf => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact List.mem_cons_self
    · simp

/-- The one-time key subroutine on digits that do not sum to 375: the frame returns the word 0. -/
theorem wotsG_fail (hfork : .shapella ≤ fork) {M pp base ret Pw : U256} {rest : List U256}
    {facts : List (Nat × ByteArray)} {budget : Nat} (h0 : (0, P10 Pw) ∈ facts)
    (h60 : (0x60, P10 Pw) ∈ facts) (hrest : rest.length ≤ 990)
    (hgap : gapWord (wotsDigits message.data Pw base M pp) ≠ 0) (hgas : WOTS_FAIL_GAS ≤ budget) :
    Spec fork (Grown CODE message 0x19f1 (M :: pp :: base :: ret :: rest) 0xa0 WOTS_TOP facts
        budget state substate returnData)
      (fun evm => Answer state (some 0) evm ∧ evm.substate = substate) :=
  Spec.seq (Triple.of_imp fun _ h => Grown.weaken (facts' := [(0, P10 Pw), (0x60, P10 Pw)]) h
    (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact h0
      · exact h60) (Nat.le_refl _) (Nat.le_refl _)) (wots_grown_fail hfork hrest hgap hgas)

/-- `path5`, from a frame whose memory may grow. -/
theorem path5G (hfork : .shapella ≤ fork) {h0 e pp base ret Pw : U256} {rest : List U256}
    {layer tree budget : Nat}
    (hbase : (wordBytes base).data.toList = (PL Pw).drop 10 ++ Spec.adrs layer tree Spec.TREE 0 0 0)
    (he : e.toNat < 2 ^ 32) (hpp : pp.toNat < 2 ^ 64) (hrest : rest.length ≤ 800)
    (hret : isValidJumpDest (validJumpDestinations CODE) ret.toNat = true)
    (hgas : PATH5_GAS ≤ budget) :
    Hoare fork (Grown CODE message 0x238a (h0 :: e :: pp :: base :: ret :: rest) 0xa0 WOTS_TOP
        (layerFacts Pw) budget state substate returnData)
      (fun evm => ∃ r, (wordBytes r).data.toList.take 20 =
          run (Spec.climb (Spec.treeNode (PL Pw) layer tree) ((wordBytes h0).data.toList.take 20)
            e.toNat (Spec.chunks (bufferRead message.data pp.toNat 100) 20)) ∧
        Grown CODE message ret.toNat (r :: rest) 0xa0 WOTS_TOP (layerFacts Pw)
          (budget - PATH5_GAS) state substate returnData evm) := by
  refine Grown.liftEx (fun size gas hlo hg => ?_) hgas
  have h := path5 (message := message) (state := state) (substate := substate)
    (returnData := returnData) (size := size) (gas := gas) (rest := rest) (h0 := h0) hfork
    (length_PL Pw)
    hbase he hpp (F := [(0x60, P10 Pw)]) (by simp [Apart, size_P10]) (by omega) hrest hret hg
  rw [P10_eq] at h
  exact h

/-- `path20`, from a frame whose memory may grow. -/
theorem path20G (hfork : .shapella ≤ fork) {h0 e pp base ret Pw : U256} {rest : List U256}
    {layer tree budget : Nat}
    (hbase : (wordBytes base).data.toList = (PL Pw).drop 10 ++ Spec.adrs layer tree Spec.TREE 0 0 0)
    (he : e.toNat < 2 ^ 32) (hpp : pp.toNat < 2 ^ 64) (hrest : rest.length ≤ 800)
    (hret : isValidJumpDest (validJumpDestinations CODE) ret.toNat = true)
    (hgas : PATH20_GAS ≤ budget) :
    Hoare fork (Grown CODE message 0x24e8 (h0 :: e :: pp :: base :: ret :: rest) 0xa0 WOTS_TOP
        (layerFacts Pw) budget state substate returnData)
      (fun evm => ∃ r, (wordBytes r).data.toList.take 20 =
          run (Spec.climb (Spec.treeNode (PL Pw) layer tree) ((wordBytes h0).data.toList.take 20)
            e.toNat (Spec.chunks (bufferRead message.data pp.toNat 400) 20)) ∧
        Grown CODE message ret.toNat (r :: rest) 0xa0 WOTS_TOP (layerFacts Pw)
          (budget - PATH20_GAS) state substate returnData evm) := by
  refine Grown.liftEx (fun size gas hlo hg => ?_) hgas
  have h := path20 (message := message) (state := state) (substate := substate)
    (returnData := returnData) (size := size) (gas := gas) (rest := rest) (h0 := h0) hfork
    (length_PL Pw)
    hbase he hpp (F := [(0x60, P10 Pw)]) (by simp [Apart, size_P10]) (by omega) hrest hret hg
  rw [P10_eq] at h
  exact h

end LeanSphincsFv
