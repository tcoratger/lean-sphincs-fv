module

public import LeanSphincsFv.Body.Fors

/-!
# The subroutine calls of the layers, over frames whose memory may grow

The one-time key subroutine and the paths run over known frames.

The body calls them from frames whose memory may grow, and keeps `P[0..8]` at 0 and at 0x60.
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

/-- The facts that the calls of the layers keep: `P[0..8]` at 0 and at 0x60. -/
abbrev layerFacts (Pw : U256) : List (Nat × ByteArray) := [(0, P8 Pw), (0x60, P8 Pw)]

/-- The one-time key subroutine, from a frame whose memory may grow, back to a frame that knows
`P[0..8]` at 0 and at 0x60. -/
theorem wotsG (hfork : .shapella ≤ fork) {M pp base ret Pw : U256} {rest : List U256}
    {facts : List (Nat × ByteArray)} {budget : Nat} (h0 : (0, P8 Pw) ∈ facts)
    (h60 : (0x60, P8 Pw) ∈ facts) (hrest : rest.length ≤ 990)
    (hret : isValidJumpDest (validJumpDestinations CODE) ret.toNat = true)
    (hgas : WOTS_GAS ≤ budget) :
    Hoare fork (Grown CODE message 0x19f2 (M :: pp :: base :: ret :: rest) 0xa0 WOTS_TOP facts
        budget state substate returnData)
      (Grown CODE message ret.toNat
        (okWord (wotsDigits message.data Pw base M pp) :: wotsKey message.data Pw base M pp ::
          rest) 0xa0 WOTS_TOP (layerFacts Pw) (budget - WOTS_GAS) state substate returnData) := by
  rintro evm ⟨size, gas, hlo, hb, hk⟩
  have := EthLib.Execution.Evm.memoryGasCost_mono (Nat.le_max_left size WOTS_TOP)
  obtain ⟨after, hr, size', gas', hlo', hb', hk'⟩ :=
    wots (k := budget - WOTS_GAS) hfork hlo hrest hret (by omega) evm
      (hk.mono fun f hf => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl
        · exact h0
        · exact h60)
  refine ⟨after, hr, size', gas', hlo', hb', ?_⟩
  have hQ : memoryReadBytes (chainQ Pw base) 0 8 = P8 Pw := by
    apply ByteArray.ext
    apply Array.toList_inj.mp
    have hl : (P8 Pw).data.toList.length = 8 := by
      rw [Array.length_toList]; exact size_P8 Pw
    rw [toList_memoryReadBytes, ByteArray.data_append, Array.toList_append, List.drop_zero,
      List.take_left' hl]
  have h1 := hk'.read (start := 0) (offset := 0) (length := 8) (bytes := chainQ Pw base)
    (by simp) (by rw [ByteArray.size_append, size_P8]; omega)
  rw [hQ] at h1
  exact h1.mono fun f hf => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact List.mem_cons_self
    · simp

/-- `path5`, from a frame whose memory may grow. -/
theorem path5G (hfork : .shapella ≤ fork) {h0 e pp base ret Pw : U256} {rest : List U256}
    {layer tree budget : Nat}
    (hbase : (wordBytes base).toList = (PL Pw).drop 8 ++ Spec.adrs layer tree Spec.TREE 0 0 0)
    (he : e.toNat < 2 ^ 32) (hpp : pp.toNat < 2 ^ 64) (hrest : rest.length ≤ 800)
    (hret : isValidJumpDest (validJumpDestinations CODE) ret.toNat = true)
    (hgas : PATH5_GAS ≤ budget) :
    Hoare fork (Grown CODE message 0x228e (h0 :: e :: pp :: base :: ret :: rest) 0xa0 WOTS_TOP
        (layerFacts Pw) budget state substate returnData)
      (fun evm => ∃ r, (wordBytes r).toList.take 18 =
          run (Spec.climb (Spec.treeNode (PL Pw) layer tree) ((wordBytes h0).toList.take 18)
            e.toNat (Spec.chunks (bufferRead message.data pp.toNat 90) 18)) ∧
        Grown CODE message ret.toNat (r :: rest) 0xa0 WOTS_TOP (layerFacts Pw)
          (budget - PATH5_GAS) state substate returnData evm) := by
  refine Grown.liftEx (fun size gas hlo hg => ?_) hgas
  have h := path5 (message := message) (state := state) (substate := substate)
    (returnData := returnData) (size := size) (gas := gas) (rest := rest) (h0 := h0) hfork
    (length_PL Pw)
    hbase he hpp (F := [(0x60, P8 Pw)]) (by simp [Apart, size_P8]) (by omega) hrest hret hg
  rw [P8_eq] at h
  exact h

/-- `path18`, from a frame whose memory may grow. -/
theorem path18G (hfork : .shapella ≤ fork) {h0 e pp base ret Pw : U256} {rest : List U256}
    {layer tree budget : Nat}
    (hbase : (wordBytes base).toList = (PL Pw).drop 8 ++ Spec.adrs layer tree Spec.TREE 0 0 0)
    (he : e.toNat < 2 ^ 32) (hpp : pp.toNat < 2 ^ 64) (hrest : rest.length ≤ 800)
    (hret : isValidJumpDest (validJumpDestinations CODE) ret.toNat = true)
    (hgas : PATH18_GAS ≤ budget) :
    Hoare fork (Grown CODE message 0x23ec (h0 :: e :: pp :: base :: ret :: rest) 0xa0 WOTS_TOP
        (layerFacts Pw) budget state substate returnData)
      (fun evm => ∃ r, (wordBytes r).toList.take 18 =
          run (Spec.climb (Spec.treeNode (PL Pw) layer tree) ((wordBytes h0).toList.take 18)
            e.toNat (Spec.chunks (bufferRead message.data pp.toNat 324) 18)) ∧
        Grown CODE message ret.toNat (r :: rest) 0xa0 WOTS_TOP (layerFacts Pw)
          (budget - PATH18_GAS) state substate returnData evm) := by
  refine Grown.liftEx (fun size gas hlo hg => ?_) hgas
  have h := path18 (message := message) (state := state) (substate := substate)
    (returnData := returnData) (size := size) (gas := gas) (rest := rest) (h0 := h0) hfork
    (length_PL Pw)
    hbase he hpp (F := [(0x60, P8 Pw)]) (by simp [Apart, size_P8]) (by omega) hrest hret hg
  rw [P8_eq] at h
  exact h

end LeanSphincsFv
