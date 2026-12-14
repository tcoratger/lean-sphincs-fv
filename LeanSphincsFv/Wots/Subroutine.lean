module

public import LeanSphincsFv.Wots.Loop

/-!
# The one-time key subroutine, from its entry to its return

- From 0x19f1, the subroutine returns the hash of the public key when the digits sum to 375.
- When they do not, it returns the word 0 from the frame, before any chain.
-/

@[expose] public section

namespace LeanSphincsFv

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks.SystemContract (Answer)

variable {fork : Fork} {message : Message fork} {state : TransactionState} {substate : Substate}
  {returnData : ByteArray}

/-- The word of the digits of a call: from the message word and the 4 bytes of the counter. -/
abbrev callDigits (message : Message fork) (Pw base M p : U256) : U256 :=
  digitsWord Pw base M ⟨(bufferRead message.data p.toNat 4).toArray⟩

/-- The gas of the subroutine once memory has grown, from the word of the digits. -/
def wotsGas (dg : U256) : Nat :=
  93 + 132 + 37 + chainGas (digit dg) + roundsGas dg 38 +
    (roundGas 39 + chainGas (digit (dShift dg 39))) + 216

/-- The subroutine on digits that sum to 375, over frames whose memory may grow to 0x3c0. -/
theorem wots_grown (hfork : .shapella ≤ fork) {M p base ret : U256} {rest : List U256}
    {Pw : U256} {budget : Nat} (hrest : rest.length ≤ 990)
    (hret : isValidJumpDest (validJumpDestinations CODE) ret.toNat = true)
    (hgap : gapWord (callDigits message Pw base M p) = 0)
    (hb : wotsGas (callDigits message Pw base M p) ≤ budget) :
    Hoare fork (Grown CODE message 0x19f1 (M :: p :: base :: ret :: rest) 0xa0 WOTS_TOP
        [(0, P10 Pw), (0x60, P10 Pw)] budget state substate returnData)
      (Grown CODE message ret.toNat
        (keccak (P10 Pw ++ (wordBytes (pkWord base) ++
            ends message.data (chainQ Pw base) (callDigits message Pw base M p) p 40)) :: rest)
        0xa0 WOTS_TOP
        [(0, chainA (chainQ Pw base) 39), (0, chainQ Pw base), (0x60, P10 Pw),
          (0x6a, wordBytes (pkWord base)),
          (0x8a, ends message.data (chainQ Pw base) (callDigits message Pw base M p) p 40)]
        (budget - wotsGas (callDigits message Pw base M p)) state substate returnData) := by
  have hQ : (chainQ Pw base).size = 37 := by
    rw [ByteArray.size_append, size_P10, size_memoryReadBytes (by rw [size_wordBytes]; omega)]
  have hA : ∀ i, (chainA (chainQ Pw base) i).size = 41 := fun i => by
    rw [ByteArray.size_append, hQ, size_memoryReadBytes (by rw [size_wordBytes]; omega)]
  have h39 : roundGas 39 = 42 := rfl
  unfold wotsGas at hb
  refine Triple.seq (Grown.lift (cost := 93) (fun size gas hs hg =>
    wots_hash hfork hs (by omega) hg) (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := 132) (fun size gas hs hg =>
    wots_sum hfork hs (by omega) hgap hg) (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := 37) (fun size gas hs hg =>
    wots_call0 hfork hs (by omega) hg) (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := chainGas (digit (callDigits message Pw base M p)))
    (fun size gas hs hg => chain hfork (hA 0) ?hF (by omega)
      (by simp only [List.length_cons]; omega) (valid_dest (by decide)) hg) (by omega)) ?_
  case hF =>
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> simp [Apart, hQ, size_P10]
  have hr := wots_rounds (message := message) (state := state) (substate := substate)
    (returnData := returnData) (dg := callDigits message Pw base M p) (p := p)
    (ret := ret) (rest := rest)
    (W := wordBytes (pkWord base)) hfork rfl hQ (size_P10 Pw) (size_wordBytes _) hrest 38 (by omega)
    (budget - 93 - 132 - 37 - chainGas (digit (callDigits message Pw base M p))) (by omega)
  refine Triple.seq hr ?_
  refine Triple.seq (wots_round_39 (W := wordBytes (pkWord base)) hfork rfl hQ (size_P10 Pw)
    (size_wordBytes _) hrest
    (by omega)) ?_
  refine (wots_final (hA 39) hQ (size_P10 Pw) (size_wordBytes _) (by rw [size_ends])
    (by omega) hret (by omega)).consequence (fun _ h => h) ?_
  intro _ h
  refine Grown.weaken h (fun f hf => hf) (Nat.le_refl _) ?_
  unfold wotsGas
  omega

/-- The gas of the subroutine on digits that do not sum to 375, once memory has grown. -/
def WOTS_FAIL_GAS : Nat := 93 + 137

/-- The subroutine on digits that do not sum to 375: the frame returns the word 0. -/
theorem wots_grown_fail (hfork : .shapella ≤ fork) {M p base ret : U256} {rest : List U256}
    {Pw : U256} {budget : Nat} (hrest : rest.length ≤ 990)
    (hgap : gapWord (callDigits message Pw base M p) ≠ 0) (hb : WOTS_FAIL_GAS ≤ budget) :
    Spec fork (Grown CODE message 0x19f1 (M :: p :: base :: ret :: rest) 0xa0 WOTS_TOP
        [(0, P10 Pw), (0x60, P10 Pw)] budget state substate returnData)
      (fun evm => Answer state (some 0) evm ∧ evm.substate = substate) := by
  unfold WOTS_FAIL_GAS at hb
  refine Spec.seq (Grown.lift (cost := 93) (fun size gas hs hg =>
    wots_hash hfork hs (by omega) hg) (by omega)) ?_
  intro evm hG
  obtain ⟨size, gas, hlo, hg, hk⟩ := hG.known
  exact wots_fail hfork hlo hrest hgap (by omega) evm hk

end LeanSphincsFv
