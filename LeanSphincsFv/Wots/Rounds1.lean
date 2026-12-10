module

public import LeanSphincsFv.Wots.Round

/-!
# The rounds 19 to 35 of the one-time key subroutine

- `tools/generate-wots.py` writes this file from the bytecode, and its `--check` checks it.
-/

@[expose] public section

-- The steps rewrite with one simp set, whose rules each segment uses only in part.
set_option linter.unusedSimpArgs false

namespace LeanSphincsFv

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {message : Message fork} {state : TransactionState}
  {substate : Substate} {returnData : ByteArray}

/-- Round 19: the index of chain 19 at 0x23, then the call of the chain. -/
theorem wots_seg_19 (hfork : .shapella ≤ fork) {dg p ok ret : U256}
    {rest : List U256} {size : Nat} {Q P8 W E : ByteArray} {gas : Nat}
    (hQ : Q.size = 35) (hsize : 0xa0 ≤ size) (hrest : rest.length ≤ 1000)
    (hgas : 44 ≤ gas) :
    Hoare fork (Known CODE message 0x1eb2 (p :: 0x27a :: dg :: 0x2280 :: ok :: ret :: rest) size
        [(0, chainA Q 18), (0, Q), (0x60, P8), (0x68, W), (0x88, E)] gas state
        substate returnData)
      (Known CODE message 0x375
        (dShift dg 19 :: cdWord message.data p (4 + 18 * 19) :: 0x1ee7 ::
          p :: 0x27a :: dg :: 0x2280 :: ok :: ret :: rest) size
        [(0, chainA Q 19), (0, Q), (0x60, P8), (0x68, W), (0x88, E)]
        (gas - 44) state substate returnData) := by
  iterate 13 sp_stepK [hQ]
  refine Triple.of_imp fun _ h => ?_
  have h1 := h.mono (fewer := [(0x23, wordBytes (indexWord 19)), (0, Q), (0x60, P8),
    (0x68, W), (0x88, E)]) (by simp [indexWord])
  have h2 := h1.readFacts (start := 0) (length := 39) (readFacts_chainA hQ)
  exact h2.mono (by simp)

/-- Round 19: the end of chain 18 is stored, then chain 19 runs. -/
theorem wots_round_19 (hfork : .shapella ≤ fork) {dg p ok ret : U256}
    {rest : List U256} {data Q P8 W : ByteArray} {budget : Nat}
    (hdata : data = message.data) (hQ : Q.size = 35) (hP8 : P8.size = 8)
    (hW : W.size = 32) (hrest : rest.length ≤ 990)
    (hb : 51 + chainGas (digit (dShift dg 19)) ≤ budget) :
    Hoare fork (WotsPre message 0x1ead (endWord data Q dg p 18)
        (p :: 0x27a :: dg :: 0x2280 :: ok :: ret :: rest) (chainA Q 18) Q P8 W
        (ends data Q dg p 18) budget state substate returnData)
      (WotsPre message 0x1ee7 (endWord data Q dg p 19)
        (p :: 0x27a :: dg :: 0x2280 :: ok :: ret :: rest) (chainA Q 19) Q P8 W (ends data Q dg p 19)
        (budget - (51 + chainGas (digit (dShift dg 19)))) state substate
        returnData) := by
  subst hdata
  have hA : ∀ i, (chainA Q i).size = 39 := fun i => by
    rw [ByteArray.size_append, hQ, size_memoryReadBytes (by rw [size_wordBytes]; omega)]
  unfold WotsPre
  refine Triple.seq (Grown.lift (cost := 4) (fun size gas hs hg => by
    sp_stepK
    sp_stepK
    exact Triple.of_imp fun _ h => h) (by omega)) ?_
  refine Triple.seq (storeEnd (pc := 0x1eb1) (by sp_code) (by sp_code)
    (by rw [hA]; omega) (by omega) hP8 hW (by rw [size_ends]) (by unfold WOTS_TOP; omega)
    (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := 44) (fun size gas hs hg =>
    wots_seg_19 hfork hQ (by omega) (by omega) hg) (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := chainGas (digit (dShift dg 19)))
    (fun size gas hs hg => chain hfork (hA _) ?hF (by omega)
      (by simp only [List.length_cons]; omega) (valid_dest (by decide)) hg) (by omega)) ?_
  case hF =>
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> simp [Apart, hQ, hP8, hW]
  exact Triple.of_imp fun _ h => Grown.weaken h (fun f hf => hf) (Nat.le_refl _) (by omega)

/-- Round 20: the index of chain 20 at 0x23, then the call of the chain. -/
theorem wots_seg_20 (hfork : .shapella ≤ fork) {dg p ok ret : U256}
    {rest : List U256} {size : Nat} {Q P8 W E : ByteArray} {gas : Nat}
    (hQ : Q.size = 35) (hsize : 0xa0 ≤ size) (hrest : rest.length ≤ 1000)
    (hgas : 44 ≤ gas) :
    Hoare fork (Known CODE message 0x1eec (p :: 0x27a :: dg :: 0x2280 :: ok :: ret :: rest) size
        [(0, chainA Q 19), (0, Q), (0x60, P8), (0x68, W), (0x88, E)] gas state
        substate returnData)
      (Known CODE message 0x375
        (dShift dg 20 :: cdWord message.data p (4 + 18 * 20) :: 0x1f21 ::
          p :: 0x27a :: dg :: 0x2280 :: ok :: ret :: rest) size
        [(0, chainA Q 20), (0, Q), (0x60, P8), (0x68, W), (0x88, E)]
        (gas - 44) state substate returnData) := by
  iterate 13 sp_stepK [hQ]
  refine Triple.of_imp fun _ h => ?_
  have h1 := h.mono (fewer := [(0x23, wordBytes (indexWord 20)), (0, Q), (0x60, P8),
    (0x68, W), (0x88, E)]) (by simp [indexWord])
  have h2 := h1.readFacts (start := 0) (length := 39) (readFacts_chainA hQ)
  exact h2.mono (by simp)

/-- Round 20: the end of chain 19 is stored, then chain 20 runs. -/
theorem wots_round_20 (hfork : .shapella ≤ fork) {dg p ok ret : U256}
    {rest : List U256} {data Q P8 W : ByteArray} {budget : Nat}
    (hdata : data = message.data) (hQ : Q.size = 35) (hP8 : P8.size = 8)
    (hW : W.size = 32) (hrest : rest.length ≤ 990)
    (hb : 51 + chainGas (digit (dShift dg 20)) ≤ budget) :
    Hoare fork (WotsPre message 0x1ee7 (endWord data Q dg p 19)
        (p :: 0x27a :: dg :: 0x2280 :: ok :: ret :: rest) (chainA Q 19) Q P8 W
        (ends data Q dg p 19) budget state substate returnData)
      (WotsPre message 0x1f21 (endWord data Q dg p 20)
        (p :: 0x27a :: dg :: 0x2280 :: ok :: ret :: rest) (chainA Q 20) Q P8 W (ends data Q dg p 20)
        (budget - (51 + chainGas (digit (dShift dg 20)))) state substate
        returnData) := by
  subst hdata
  have hA : ∀ i, (chainA Q i).size = 39 := fun i => by
    rw [ByteArray.size_append, hQ, size_memoryReadBytes (by rw [size_wordBytes]; omega)]
  unfold WotsPre
  refine Triple.seq (Grown.lift (cost := 4) (fun size gas hs hg => by
    sp_stepK
    sp_stepK
    exact Triple.of_imp fun _ h => h) (by omega)) ?_
  refine Triple.seq (storeEnd (pc := 0x1eeb) (by sp_code) (by sp_code)
    (by rw [hA]; omega) (by omega) hP8 hW (by rw [size_ends]) (by unfold WOTS_TOP; omega)
    (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := 44) (fun size gas hs hg =>
    wots_seg_20 hfork hQ (by omega) (by omega) hg) (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := chainGas (digit (dShift dg 20)))
    (fun size gas hs hg => chain hfork (hA _) ?hF (by omega)
      (by simp only [List.length_cons]; omega) (valid_dest (by decide)) hg) (by omega)) ?_
  case hF =>
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> simp [Apart, hQ, hP8, hW]
  exact Triple.of_imp fun _ h => Grown.weaken h (fun f hf => hf) (Nat.le_refl _) (by omega)

/-- Round 21: the index of chain 21 at 0x23, then the call of the chain. -/
theorem wots_seg_21 (hfork : .shapella ≤ fork) {dg p ok ret : U256}
    {rest : List U256} {size : Nat} {Q P8 W E : ByteArray} {gas : Nat}
    (hQ : Q.size = 35) (hsize : 0xa0 ≤ size) (hrest : rest.length ≤ 1000)
    (hgas : 44 ≤ gas) :
    Hoare fork (Known CODE message 0x1f26 (p :: 0x27a :: dg :: 0x2280 :: ok :: ret :: rest) size
        [(0, chainA Q 20), (0, Q), (0x60, P8), (0x68, W), (0x88, E)] gas state
        substate returnData)
      (Known CODE message 0x375
        (dShift dg 21 :: cdWord message.data p (4 + 18 * 21) :: 0x1f5b ::
          p :: 0x27a :: dg :: 0x2280 :: ok :: ret :: rest) size
        [(0, chainA Q 21), (0, Q), (0x60, P8), (0x68, W), (0x88, E)]
        (gas - 44) state substate returnData) := by
  iterate 13 sp_stepK [hQ]
  refine Triple.of_imp fun _ h => ?_
  have h1 := h.mono (fewer := [(0x23, wordBytes (indexWord 21)), (0, Q), (0x60, P8),
    (0x68, W), (0x88, E)]) (by simp [indexWord])
  have h2 := h1.readFacts (start := 0) (length := 39) (readFacts_chainA hQ)
  exact h2.mono (by simp)

/-- Round 21: the end of chain 20 is stored, then chain 21 runs. -/
theorem wots_round_21 (hfork : .shapella ≤ fork) {dg p ok ret : U256}
    {rest : List U256} {data Q P8 W : ByteArray} {budget : Nat}
    (hdata : data = message.data) (hQ : Q.size = 35) (hP8 : P8.size = 8)
    (hW : W.size = 32) (hrest : rest.length ≤ 990)
    (hb : 51 + chainGas (digit (dShift dg 21)) ≤ budget) :
    Hoare fork (WotsPre message 0x1f21 (endWord data Q dg p 20)
        (p :: 0x27a :: dg :: 0x2280 :: ok :: ret :: rest) (chainA Q 20) Q P8 W
        (ends data Q dg p 20) budget state substate returnData)
      (WotsPre message 0x1f5b (endWord data Q dg p 21)
        (p :: 0x27a :: dg :: 0x2280 :: ok :: ret :: rest) (chainA Q 21) Q P8 W (ends data Q dg p 21)
        (budget - (51 + chainGas (digit (dShift dg 21)))) state substate
        returnData) := by
  subst hdata
  have hA : ∀ i, (chainA Q i).size = 39 := fun i => by
    rw [ByteArray.size_append, hQ, size_memoryReadBytes (by rw [size_wordBytes]; omega)]
  unfold WotsPre
  refine Triple.seq (Grown.lift (cost := 4) (fun size gas hs hg => by
    sp_stepK
    sp_stepK
    exact Triple.of_imp fun _ h => h) (by omega)) ?_
  refine Triple.seq (storeEnd (pc := 0x1f25) (by sp_code) (by sp_code)
    (by rw [hA]; omega) (by omega) hP8 hW (by rw [size_ends]) (by unfold WOTS_TOP; omega)
    (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := 44) (fun size gas hs hg =>
    wots_seg_21 hfork hQ (by omega) (by omega) hg) (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := chainGas (digit (dShift dg 21)))
    (fun size gas hs hg => chain hfork (hA _) ?hF (by omega)
      (by simp only [List.length_cons]; omega) (valid_dest (by decide)) hg) (by omega)) ?_
  case hF =>
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> simp [Apart, hQ, hP8, hW]
  exact Triple.of_imp fun _ h => Grown.weaken h (fun f hf => hf) (Nat.le_refl _) (by omega)

/-- Round 22: the index of chain 22 at 0x23, then the call of the chain. -/
theorem wots_seg_22 (hfork : .shapella ≤ fork) {dg p ok ret : U256}
    {rest : List U256} {size : Nat} {Q P8 W E : ByteArray} {gas : Nat}
    (hQ : Q.size = 35) (hsize : 0xa0 ≤ size) (hrest : rest.length ≤ 1000)
    (hgas : 44 ≤ gas) :
    Hoare fork (Known CODE message 0x1f60 (p :: 0x27a :: dg :: 0x2280 :: ok :: ret :: rest) size
        [(0, chainA Q 21), (0, Q), (0x60, P8), (0x68, W), (0x88, E)] gas state
        substate returnData)
      (Known CODE message 0x375
        (dShift dg 22 :: cdWord message.data p (4 + 18 * 22) :: 0x1f95 ::
          p :: 0x27a :: dg :: 0x2280 :: ok :: ret :: rest) size
        [(0, chainA Q 22), (0, Q), (0x60, P8), (0x68, W), (0x88, E)]
        (gas - 44) state substate returnData) := by
  iterate 13 sp_stepK [hQ]
  refine Triple.of_imp fun _ h => ?_
  have h1 := h.mono (fewer := [(0x23, wordBytes (indexWord 22)), (0, Q), (0x60, P8),
    (0x68, W), (0x88, E)]) (by simp [indexWord])
  have h2 := h1.readFacts (start := 0) (length := 39) (readFacts_chainA hQ)
  exact h2.mono (by simp)

/-- Round 22: the end of chain 21 is stored, then chain 22 runs. -/
theorem wots_round_22 (hfork : .shapella ≤ fork) {dg p ok ret : U256}
    {rest : List U256} {data Q P8 W : ByteArray} {budget : Nat}
    (hdata : data = message.data) (hQ : Q.size = 35) (hP8 : P8.size = 8)
    (hW : W.size = 32) (hrest : rest.length ≤ 990)
    (hb : 51 + chainGas (digit (dShift dg 22)) ≤ budget) :
    Hoare fork (WotsPre message 0x1f5b (endWord data Q dg p 21)
        (p :: 0x27a :: dg :: 0x2280 :: ok :: ret :: rest) (chainA Q 21) Q P8 W
        (ends data Q dg p 21) budget state substate returnData)
      (WotsPre message 0x1f95 (endWord data Q dg p 22)
        (p :: 0x27a :: dg :: 0x2280 :: ok :: ret :: rest) (chainA Q 22) Q P8 W (ends data Q dg p 22)
        (budget - (51 + chainGas (digit (dShift dg 22)))) state substate
        returnData) := by
  subst hdata
  have hA : ∀ i, (chainA Q i).size = 39 := fun i => by
    rw [ByteArray.size_append, hQ, size_memoryReadBytes (by rw [size_wordBytes]; omega)]
  unfold WotsPre
  refine Triple.seq (Grown.lift (cost := 4) (fun size gas hs hg => by
    sp_stepK
    sp_stepK
    exact Triple.of_imp fun _ h => h) (by omega)) ?_
  refine Triple.seq (storeEnd (pc := 0x1f5f) (by sp_code) (by sp_code)
    (by rw [hA]; omega) (by omega) hP8 hW (by rw [size_ends]) (by unfold WOTS_TOP; omega)
    (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := 44) (fun size gas hs hg =>
    wots_seg_22 hfork hQ (by omega) (by omega) hg) (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := chainGas (digit (dShift dg 22)))
    (fun size gas hs hg => chain hfork (hA _) ?hF (by omega)
      (by simp only [List.length_cons]; omega) (valid_dest (by decide)) hg) (by omega)) ?_
  case hF =>
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> simp [Apart, hQ, hP8, hW]
  exact Triple.of_imp fun _ h => Grown.weaken h (fun f hf => hf) (Nat.le_refl _) (by omega)

/-- Round 23: the index of chain 23 at 0x23, then the call of the chain. -/
theorem wots_seg_23 (hfork : .shapella ≤ fork) {dg p ok ret : U256}
    {rest : List U256} {size : Nat} {Q P8 W E : ByteArray} {gas : Nat}
    (hQ : Q.size = 35) (hsize : 0xa0 ≤ size) (hrest : rest.length ≤ 1000)
    (hgas : 44 ≤ gas) :
    Hoare fork (Known CODE message 0x1f9a (p :: 0x27a :: dg :: 0x2280 :: ok :: ret :: rest) size
        [(0, chainA Q 22), (0, Q), (0x60, P8), (0x68, W), (0x88, E)] gas state
        substate returnData)
      (Known CODE message 0x375
        (dShift dg 23 :: cdWord message.data p (4 + 18 * 23) :: 0x1fcf ::
          p :: 0x27a :: dg :: 0x2280 :: ok :: ret :: rest) size
        [(0, chainA Q 23), (0, Q), (0x60, P8), (0x68, W), (0x88, E)]
        (gas - 44) state substate returnData) := by
  iterate 13 sp_stepK [hQ]
  refine Triple.of_imp fun _ h => ?_
  have h1 := h.mono (fewer := [(0x23, wordBytes (indexWord 23)), (0, Q), (0x60, P8),
    (0x68, W), (0x88, E)]) (by simp [indexWord])
  have h2 := h1.readFacts (start := 0) (length := 39) (readFacts_chainA hQ)
  exact h2.mono (by simp)

/-- Round 23: the end of chain 22 is stored, then chain 23 runs. -/
theorem wots_round_23 (hfork : .shapella ≤ fork) {dg p ok ret : U256}
    {rest : List U256} {data Q P8 W : ByteArray} {budget : Nat}
    (hdata : data = message.data) (hQ : Q.size = 35) (hP8 : P8.size = 8)
    (hW : W.size = 32) (hrest : rest.length ≤ 990)
    (hb : 51 + chainGas (digit (dShift dg 23)) ≤ budget) :
    Hoare fork (WotsPre message 0x1f95 (endWord data Q dg p 22)
        (p :: 0x27a :: dg :: 0x2280 :: ok :: ret :: rest) (chainA Q 22) Q P8 W
        (ends data Q dg p 22) budget state substate returnData)
      (WotsPre message 0x1fcf (endWord data Q dg p 23)
        (p :: 0x27a :: dg :: 0x2280 :: ok :: ret :: rest) (chainA Q 23) Q P8 W (ends data Q dg p 23)
        (budget - (51 + chainGas (digit (dShift dg 23)))) state substate
        returnData) := by
  subst hdata
  have hA : ∀ i, (chainA Q i).size = 39 := fun i => by
    rw [ByteArray.size_append, hQ, size_memoryReadBytes (by rw [size_wordBytes]; omega)]
  unfold WotsPre
  refine Triple.seq (Grown.lift (cost := 4) (fun size gas hs hg => by
    sp_stepK
    sp_stepK
    exact Triple.of_imp fun _ h => h) (by omega)) ?_
  refine Triple.seq (storeEnd (pc := 0x1f99) (by sp_code) (by sp_code)
    (by rw [hA]; omega) (by omega) hP8 hW (by rw [size_ends]) (by unfold WOTS_TOP; omega)
    (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := 44) (fun size gas hs hg =>
    wots_seg_23 hfork hQ (by omega) (by omega) hg) (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := chainGas (digit (dShift dg 23)))
    (fun size gas hs hg => chain hfork (hA _) ?hF (by omega)
      (by simp only [List.length_cons]; omega) (valid_dest (by decide)) hg) (by omega)) ?_
  case hF =>
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> simp [Apart, hQ, hP8, hW]
  exact Triple.of_imp fun _ h => Grown.weaken h (fun f hf => hf) (Nat.le_refl _) (by omega)

/-- Round 24: the index of chain 24 at 0x23, then the call of the chain. -/
theorem wots_seg_24 (hfork : .shapella ≤ fork) {dg p ok ret : U256}
    {rest : List U256} {size : Nat} {Q P8 W E : ByteArray} {gas : Nat}
    (hQ : Q.size = 35) (hsize : 0xa0 ≤ size) (hrest : rest.length ≤ 1000)
    (hgas : 44 ≤ gas) :
    Hoare fork (Known CODE message 0x1fd4 (p :: 0x27a :: dg :: 0x2280 :: ok :: ret :: rest) size
        [(0, chainA Q 23), (0, Q), (0x60, P8), (0x68, W), (0x88, E)] gas state
        substate returnData)
      (Known CODE message 0x375
        (dShift dg 24 :: cdWord message.data p (4 + 18 * 24) :: 0x2009 ::
          p :: 0x27a :: dg :: 0x2280 :: ok :: ret :: rest) size
        [(0, chainA Q 24), (0, Q), (0x60, P8), (0x68, W), (0x88, E)]
        (gas - 44) state substate returnData) := by
  iterate 13 sp_stepK [hQ]
  refine Triple.of_imp fun _ h => ?_
  have h1 := h.mono (fewer := [(0x23, wordBytes (indexWord 24)), (0, Q), (0x60, P8),
    (0x68, W), (0x88, E)]) (by simp [indexWord])
  have h2 := h1.readFacts (start := 0) (length := 39) (readFacts_chainA hQ)
  exact h2.mono (by simp)

/-- Round 24: the end of chain 23 is stored, then chain 24 runs. -/
theorem wots_round_24 (hfork : .shapella ≤ fork) {dg p ok ret : U256}
    {rest : List U256} {data Q P8 W : ByteArray} {budget : Nat}
    (hdata : data = message.data) (hQ : Q.size = 35) (hP8 : P8.size = 8)
    (hW : W.size = 32) (hrest : rest.length ≤ 990)
    (hb : 51 + chainGas (digit (dShift dg 24)) ≤ budget) :
    Hoare fork (WotsPre message 0x1fcf (endWord data Q dg p 23)
        (p :: 0x27a :: dg :: 0x2280 :: ok :: ret :: rest) (chainA Q 23) Q P8 W
        (ends data Q dg p 23) budget state substate returnData)
      (WotsPre message 0x2009 (endWord data Q dg p 24)
        (p :: 0x27a :: dg :: 0x2280 :: ok :: ret :: rest) (chainA Q 24) Q P8 W (ends data Q dg p 24)
        (budget - (51 + chainGas (digit (dShift dg 24)))) state substate
        returnData) := by
  subst hdata
  have hA : ∀ i, (chainA Q i).size = 39 := fun i => by
    rw [ByteArray.size_append, hQ, size_memoryReadBytes (by rw [size_wordBytes]; omega)]
  unfold WotsPre
  refine Triple.seq (Grown.lift (cost := 4) (fun size gas hs hg => by
    sp_stepK
    sp_stepK
    exact Triple.of_imp fun _ h => h) (by omega)) ?_
  refine Triple.seq (storeEnd (pc := 0x1fd3) (by sp_code) (by sp_code)
    (by rw [hA]; omega) (by omega) hP8 hW (by rw [size_ends]) (by unfold WOTS_TOP; omega)
    (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := 44) (fun size gas hs hg =>
    wots_seg_24 hfork hQ (by omega) (by omega) hg) (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := chainGas (digit (dShift dg 24)))
    (fun size gas hs hg => chain hfork (hA _) ?hF (by omega)
      (by simp only [List.length_cons]; omega) (valid_dest (by decide)) hg) (by omega)) ?_
  case hF =>
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> simp [Apart, hQ, hP8, hW]
  exact Triple.of_imp fun _ h => Grown.weaken h (fun f hf => hf) (Nat.le_refl _) (by omega)

/-- Round 25: the index of chain 25 at 0x23, then the call of the chain. -/
theorem wots_seg_25 (hfork : .shapella ≤ fork) {dg p ok ret : U256}
    {rest : List U256} {size : Nat} {Q P8 W E : ByteArray} {gas : Nat}
    (hQ : Q.size = 35) (hsize : 0xa0 ≤ size) (hrest : rest.length ≤ 1000)
    (hgas : 44 ≤ gas) :
    Hoare fork (Known CODE message 0x200e (p :: 0x27a :: dg :: 0x2280 :: ok :: ret :: rest) size
        [(0, chainA Q 24), (0, Q), (0x60, P8), (0x68, W), (0x88, E)] gas state
        substate returnData)
      (Known CODE message 0x375
        (dShift dg 25 :: cdWord message.data p (4 + 18 * 25) :: 0x2043 ::
          p :: 0x27a :: dg :: 0x2280 :: ok :: ret :: rest) size
        [(0, chainA Q 25), (0, Q), (0x60, P8), (0x68, W), (0x88, E)]
        (gas - 44) state substate returnData) := by
  iterate 13 sp_stepK [hQ]
  refine Triple.of_imp fun _ h => ?_
  have h1 := h.mono (fewer := [(0x23, wordBytes (indexWord 25)), (0, Q), (0x60, P8),
    (0x68, W), (0x88, E)]) (by simp [indexWord])
  have h2 := h1.readFacts (start := 0) (length := 39) (readFacts_chainA hQ)
  exact h2.mono (by simp)

/-- Round 25: the end of chain 24 is stored, then chain 25 runs. -/
theorem wots_round_25 (hfork : .shapella ≤ fork) {dg p ok ret : U256}
    {rest : List U256} {data Q P8 W : ByteArray} {budget : Nat}
    (hdata : data = message.data) (hQ : Q.size = 35) (hP8 : P8.size = 8)
    (hW : W.size = 32) (hrest : rest.length ≤ 990)
    (hb : 51 + chainGas (digit (dShift dg 25)) ≤ budget) :
    Hoare fork (WotsPre message 0x2009 (endWord data Q dg p 24)
        (p :: 0x27a :: dg :: 0x2280 :: ok :: ret :: rest) (chainA Q 24) Q P8 W
        (ends data Q dg p 24) budget state substate returnData)
      (WotsPre message 0x2043 (endWord data Q dg p 25)
        (p :: 0x27a :: dg :: 0x2280 :: ok :: ret :: rest) (chainA Q 25) Q P8 W (ends data Q dg p 25)
        (budget - (51 + chainGas (digit (dShift dg 25)))) state substate
        returnData) := by
  subst hdata
  have hA : ∀ i, (chainA Q i).size = 39 := fun i => by
    rw [ByteArray.size_append, hQ, size_memoryReadBytes (by rw [size_wordBytes]; omega)]
  unfold WotsPre
  refine Triple.seq (Grown.lift (cost := 4) (fun size gas hs hg => by
    sp_stepK
    sp_stepK
    exact Triple.of_imp fun _ h => h) (by omega)) ?_
  refine Triple.seq (storeEnd (pc := 0x200d) (by sp_code) (by sp_code)
    (by rw [hA]; omega) (by omega) hP8 hW (by rw [size_ends]) (by unfold WOTS_TOP; omega)
    (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := 44) (fun size gas hs hg =>
    wots_seg_25 hfork hQ (by omega) (by omega) hg) (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := chainGas (digit (dShift dg 25)))
    (fun size gas hs hg => chain hfork (hA _) ?hF (by omega)
      (by simp only [List.length_cons]; omega) (valid_dest (by decide)) hg) (by omega)) ?_
  case hF =>
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> simp [Apart, hQ, hP8, hW]
  exact Triple.of_imp fun _ h => Grown.weaken h (fun f hf => hf) (Nat.le_refl _) (by omega)

/-- Round 26: the index of chain 26 at 0x23, then the call of the chain. -/
theorem wots_seg_26 (hfork : .shapella ≤ fork) {dg p ok ret : U256}
    {rest : List U256} {size : Nat} {Q P8 W E : ByteArray} {gas : Nat}
    (hQ : Q.size = 35) (hsize : 0xa0 ≤ size) (hrest : rest.length ≤ 1000)
    (hgas : 44 ≤ gas) :
    Hoare fork (Known CODE message 0x2048 (p :: 0x27a :: dg :: 0x2280 :: ok :: ret :: rest) size
        [(0, chainA Q 25), (0, Q), (0x60, P8), (0x68, W), (0x88, E)] gas state
        substate returnData)
      (Known CODE message 0x375
        (dShift dg 26 :: cdWord message.data p (4 + 18 * 26) :: 0x207d ::
          p :: 0x27a :: dg :: 0x2280 :: ok :: ret :: rest) size
        [(0, chainA Q 26), (0, Q), (0x60, P8), (0x68, W), (0x88, E)]
        (gas - 44) state substate returnData) := by
  iterate 13 sp_stepK [hQ]
  refine Triple.of_imp fun _ h => ?_
  have h1 := h.mono (fewer := [(0x23, wordBytes (indexWord 26)), (0, Q), (0x60, P8),
    (0x68, W), (0x88, E)]) (by simp [indexWord])
  have h2 := h1.readFacts (start := 0) (length := 39) (readFacts_chainA hQ)
  exact h2.mono (by simp)

/-- Round 26: the end of chain 25 is stored, then chain 26 runs. -/
theorem wots_round_26 (hfork : .shapella ≤ fork) {dg p ok ret : U256}
    {rest : List U256} {data Q P8 W : ByteArray} {budget : Nat}
    (hdata : data = message.data) (hQ : Q.size = 35) (hP8 : P8.size = 8)
    (hW : W.size = 32) (hrest : rest.length ≤ 990)
    (hb : 51 + chainGas (digit (dShift dg 26)) ≤ budget) :
    Hoare fork (WotsPre message 0x2043 (endWord data Q dg p 25)
        (p :: 0x27a :: dg :: 0x2280 :: ok :: ret :: rest) (chainA Q 25) Q P8 W
        (ends data Q dg p 25) budget state substate returnData)
      (WotsPre message 0x207d (endWord data Q dg p 26)
        (p :: 0x27a :: dg :: 0x2280 :: ok :: ret :: rest) (chainA Q 26) Q P8 W (ends data Q dg p 26)
        (budget - (51 + chainGas (digit (dShift dg 26)))) state substate
        returnData) := by
  subst hdata
  have hA : ∀ i, (chainA Q i).size = 39 := fun i => by
    rw [ByteArray.size_append, hQ, size_memoryReadBytes (by rw [size_wordBytes]; omega)]
  unfold WotsPre
  refine Triple.seq (Grown.lift (cost := 4) (fun size gas hs hg => by
    sp_stepK
    sp_stepK
    exact Triple.of_imp fun _ h => h) (by omega)) ?_
  refine Triple.seq (storeEnd (pc := 0x2047) (by sp_code) (by sp_code)
    (by rw [hA]; omega) (by omega) hP8 hW (by rw [size_ends]) (by unfold WOTS_TOP; omega)
    (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := 44) (fun size gas hs hg =>
    wots_seg_26 hfork hQ (by omega) (by omega) hg) (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := chainGas (digit (dShift dg 26)))
    (fun size gas hs hg => chain hfork (hA _) ?hF (by omega)
      (by simp only [List.length_cons]; omega) (valid_dest (by decide)) hg) (by omega)) ?_
  case hF =>
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> simp [Apart, hQ, hP8, hW]
  exact Triple.of_imp fun _ h => Grown.weaken h (fun f hf => hf) (Nat.le_refl _) (by omega)

/-- Round 27: the index of chain 27 at 0x23, then the call of the chain. -/
theorem wots_seg_27 (hfork : .shapella ≤ fork) {dg p ok ret : U256}
    {rest : List U256} {size : Nat} {Q P8 W E : ByteArray} {gas : Nat}
    (hQ : Q.size = 35) (hsize : 0xa0 ≤ size) (hrest : rest.length ≤ 1000)
    (hgas : 44 ≤ gas) :
    Hoare fork (Known CODE message 0x2082 (p :: 0x27a :: dg :: 0x2280 :: ok :: ret :: rest) size
        [(0, chainA Q 26), (0, Q), (0x60, P8), (0x68, W), (0x88, E)] gas state
        substate returnData)
      (Known CODE message 0x375
        (dShift dg 27 :: cdWord message.data p (4 + 18 * 27) :: 0x20b7 ::
          p :: 0x27a :: dg :: 0x2280 :: ok :: ret :: rest) size
        [(0, chainA Q 27), (0, Q), (0x60, P8), (0x68, W), (0x88, E)]
        (gas - 44) state substate returnData) := by
  iterate 13 sp_stepK [hQ]
  refine Triple.of_imp fun _ h => ?_
  have h1 := h.mono (fewer := [(0x23, wordBytes (indexWord 27)), (0, Q), (0x60, P8),
    (0x68, W), (0x88, E)]) (by simp [indexWord])
  have h2 := h1.readFacts (start := 0) (length := 39) (readFacts_chainA hQ)
  exact h2.mono (by simp)

/-- Round 27: the end of chain 26 is stored, then chain 27 runs. -/
theorem wots_round_27 (hfork : .shapella ≤ fork) {dg p ok ret : U256}
    {rest : List U256} {data Q P8 W : ByteArray} {budget : Nat}
    (hdata : data = message.data) (hQ : Q.size = 35) (hP8 : P8.size = 8)
    (hW : W.size = 32) (hrest : rest.length ≤ 990)
    (hb : 51 + chainGas (digit (dShift dg 27)) ≤ budget) :
    Hoare fork (WotsPre message 0x207d (endWord data Q dg p 26)
        (p :: 0x27a :: dg :: 0x2280 :: ok :: ret :: rest) (chainA Q 26) Q P8 W
        (ends data Q dg p 26) budget state substate returnData)
      (WotsPre message 0x20b7 (endWord data Q dg p 27)
        (p :: 0x27a :: dg :: 0x2280 :: ok :: ret :: rest) (chainA Q 27) Q P8 W (ends data Q dg p 27)
        (budget - (51 + chainGas (digit (dShift dg 27)))) state substate
        returnData) := by
  subst hdata
  have hA : ∀ i, (chainA Q i).size = 39 := fun i => by
    rw [ByteArray.size_append, hQ, size_memoryReadBytes (by rw [size_wordBytes]; omega)]
  unfold WotsPre
  refine Triple.seq (Grown.lift (cost := 4) (fun size gas hs hg => by
    sp_stepK
    sp_stepK
    exact Triple.of_imp fun _ h => h) (by omega)) ?_
  refine Triple.seq (storeEnd (pc := 0x2081) (by sp_code) (by sp_code)
    (by rw [hA]; omega) (by omega) hP8 hW (by rw [size_ends]) (by unfold WOTS_TOP; omega)
    (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := 44) (fun size gas hs hg =>
    wots_seg_27 hfork hQ (by omega) (by omega) hg) (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := chainGas (digit (dShift dg 27)))
    (fun size gas hs hg => chain hfork (hA _) ?hF (by omega)
      (by simp only [List.length_cons]; omega) (valid_dest (by decide)) hg) (by omega)) ?_
  case hF =>
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> simp [Apart, hQ, hP8, hW]
  exact Triple.of_imp fun _ h => Grown.weaken h (fun f hf => hf) (Nat.le_refl _) (by omega)

/-- Round 28: the index of chain 28 at 0x23, then the call of the chain. -/
theorem wots_seg_28 (hfork : .shapella ≤ fork) {dg p ok ret : U256}
    {rest : List U256} {size : Nat} {Q P8 W E : ByteArray} {gas : Nat}
    (hQ : Q.size = 35) (hsize : 0xa0 ≤ size) (hrest : rest.length ≤ 1000)
    (hgas : 44 ≤ gas) :
    Hoare fork (Known CODE message 0x20bc (p :: 0x27a :: dg :: 0x2280 :: ok :: ret :: rest) size
        [(0, chainA Q 27), (0, Q), (0x60, P8), (0x68, W), (0x88, E)] gas state
        substate returnData)
      (Known CODE message 0x375
        (dShift dg 28 :: cdWord message.data p (4 + 18 * 28) :: 0x20f1 ::
          p :: 0x27a :: dg :: 0x2280 :: ok :: ret :: rest) size
        [(0, chainA Q 28), (0, Q), (0x60, P8), (0x68, W), (0x88, E)]
        (gas - 44) state substate returnData) := by
  iterate 13 sp_stepK [hQ]
  refine Triple.of_imp fun _ h => ?_
  have h1 := h.mono (fewer := [(0x23, wordBytes (indexWord 28)), (0, Q), (0x60, P8),
    (0x68, W), (0x88, E)]) (by simp [indexWord])
  have h2 := h1.readFacts (start := 0) (length := 39) (readFacts_chainA hQ)
  exact h2.mono (by simp)

/-- Round 28: the end of chain 27 is stored, then chain 28 runs. -/
theorem wots_round_28 (hfork : .shapella ≤ fork) {dg p ok ret : U256}
    {rest : List U256} {data Q P8 W : ByteArray} {budget : Nat}
    (hdata : data = message.data) (hQ : Q.size = 35) (hP8 : P8.size = 8)
    (hW : W.size = 32) (hrest : rest.length ≤ 990)
    (hb : 51 + chainGas (digit (dShift dg 28)) ≤ budget) :
    Hoare fork (WotsPre message 0x20b7 (endWord data Q dg p 27)
        (p :: 0x27a :: dg :: 0x2280 :: ok :: ret :: rest) (chainA Q 27) Q P8 W
        (ends data Q dg p 27) budget state substate returnData)
      (WotsPre message 0x20f1 (endWord data Q dg p 28)
        (p :: 0x27a :: dg :: 0x2280 :: ok :: ret :: rest) (chainA Q 28) Q P8 W (ends data Q dg p 28)
        (budget - (51 + chainGas (digit (dShift dg 28)))) state substate
        returnData) := by
  subst hdata
  have hA : ∀ i, (chainA Q i).size = 39 := fun i => by
    rw [ByteArray.size_append, hQ, size_memoryReadBytes (by rw [size_wordBytes]; omega)]
  unfold WotsPre
  refine Triple.seq (Grown.lift (cost := 4) (fun size gas hs hg => by
    sp_stepK
    sp_stepK
    exact Triple.of_imp fun _ h => h) (by omega)) ?_
  refine Triple.seq (storeEnd (pc := 0x20bb) (by sp_code) (by sp_code)
    (by rw [hA]; omega) (by omega) hP8 hW (by rw [size_ends]) (by unfold WOTS_TOP; omega)
    (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := 44) (fun size gas hs hg =>
    wots_seg_28 hfork hQ (by omega) (by omega) hg) (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := chainGas (digit (dShift dg 28)))
    (fun size gas hs hg => chain hfork (hA _) ?hF (by omega)
      (by simp only [List.length_cons]; omega) (valid_dest (by decide)) hg) (by omega)) ?_
  case hF =>
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> simp [Apart, hQ, hP8, hW]
  exact Triple.of_imp fun _ h => Grown.weaken h (fun f hf => hf) (Nat.le_refl _) (by omega)

/-- Round 29: the index of chain 29 at 0x23, then the call of the chain. -/
theorem wots_seg_29 (hfork : .shapella ≤ fork) {dg p ok ret : U256}
    {rest : List U256} {size : Nat} {Q P8 W E : ByteArray} {gas : Nat}
    (hQ : Q.size = 35) (hsize : 0xa0 ≤ size) (hrest : rest.length ≤ 1000)
    (hgas : 44 ≤ gas) :
    Hoare fork (Known CODE message 0x20f6 (p :: 0x27a :: dg :: 0x2280 :: ok :: ret :: rest) size
        [(0, chainA Q 28), (0, Q), (0x60, P8), (0x68, W), (0x88, E)] gas state
        substate returnData)
      (Known CODE message 0x375
        (dShift dg 29 :: cdWord message.data p (4 + 18 * 29) :: 0x212b ::
          p :: 0x27a :: dg :: 0x2280 :: ok :: ret :: rest) size
        [(0, chainA Q 29), (0, Q), (0x60, P8), (0x68, W), (0x88, E)]
        (gas - 44) state substate returnData) := by
  iterate 13 sp_stepK [hQ]
  refine Triple.of_imp fun _ h => ?_
  have h1 := h.mono (fewer := [(0x23, wordBytes (indexWord 29)), (0, Q), (0x60, P8),
    (0x68, W), (0x88, E)]) (by simp [indexWord])
  have h2 := h1.readFacts (start := 0) (length := 39) (readFacts_chainA hQ)
  exact h2.mono (by simp)

/-- Round 29: the end of chain 28 is stored, then chain 29 runs. -/
theorem wots_round_29 (hfork : .shapella ≤ fork) {dg p ok ret : U256}
    {rest : List U256} {data Q P8 W : ByteArray} {budget : Nat}
    (hdata : data = message.data) (hQ : Q.size = 35) (hP8 : P8.size = 8)
    (hW : W.size = 32) (hrest : rest.length ≤ 990)
    (hb : 51 + chainGas (digit (dShift dg 29)) ≤ budget) :
    Hoare fork (WotsPre message 0x20f1 (endWord data Q dg p 28)
        (p :: 0x27a :: dg :: 0x2280 :: ok :: ret :: rest) (chainA Q 28) Q P8 W
        (ends data Q dg p 28) budget state substate returnData)
      (WotsPre message 0x212b (endWord data Q dg p 29)
        (p :: 0x27a :: dg :: 0x2280 :: ok :: ret :: rest) (chainA Q 29) Q P8 W (ends data Q dg p 29)
        (budget - (51 + chainGas (digit (dShift dg 29)))) state substate
        returnData) := by
  subst hdata
  have hA : ∀ i, (chainA Q i).size = 39 := fun i => by
    rw [ByteArray.size_append, hQ, size_memoryReadBytes (by rw [size_wordBytes]; omega)]
  unfold WotsPre
  refine Triple.seq (Grown.lift (cost := 4) (fun size gas hs hg => by
    sp_stepK
    sp_stepK
    exact Triple.of_imp fun _ h => h) (by omega)) ?_
  refine Triple.seq (storeEnd (pc := 0x20f5) (by sp_code) (by sp_code)
    (by rw [hA]; omega) (by omega) hP8 hW (by rw [size_ends]) (by unfold WOTS_TOP; omega)
    (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := 44) (fun size gas hs hg =>
    wots_seg_29 hfork hQ (by omega) (by omega) hg) (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := chainGas (digit (dShift dg 29)))
    (fun size gas hs hg => chain hfork (hA _) ?hF (by omega)
      (by simp only [List.length_cons]; omega) (valid_dest (by decide)) hg) (by omega)) ?_
  case hF =>
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> simp [Apart, hQ, hP8, hW]
  exact Triple.of_imp fun _ h => Grown.weaken h (fun f hf => hf) (Nat.le_refl _) (by omega)

/-- Round 30: the index of chain 30 at 0x23, then the call of the chain. -/
theorem wots_seg_30 (hfork : .shapella ≤ fork) {dg p ok ret : U256}
    {rest : List U256} {size : Nat} {Q P8 W E : ByteArray} {gas : Nat}
    (hQ : Q.size = 35) (hsize : 0xa0 ≤ size) (hrest : rest.length ≤ 1000)
    (hgas : 44 ≤ gas) :
    Hoare fork (Known CODE message 0x2130 (p :: 0x27a :: dg :: 0x2280 :: ok :: ret :: rest) size
        [(0, chainA Q 29), (0, Q), (0x60, P8), (0x68, W), (0x88, E)] gas state
        substate returnData)
      (Known CODE message 0x375
        (dShift dg 30 :: cdWord message.data p (4 + 18 * 30) :: 0x2165 ::
          p :: 0x27a :: dg :: 0x2280 :: ok :: ret :: rest) size
        [(0, chainA Q 30), (0, Q), (0x60, P8), (0x68, W), (0x88, E)]
        (gas - 44) state substate returnData) := by
  iterate 13 sp_stepK [hQ]
  refine Triple.of_imp fun _ h => ?_
  have h1 := h.mono (fewer := [(0x23, wordBytes (indexWord 30)), (0, Q), (0x60, P8),
    (0x68, W), (0x88, E)]) (by simp [indexWord])
  have h2 := h1.readFacts (start := 0) (length := 39) (readFacts_chainA hQ)
  exact h2.mono (by simp)

/-- Round 30: the end of chain 29 is stored, then chain 30 runs. -/
theorem wots_round_30 (hfork : .shapella ≤ fork) {dg p ok ret : U256}
    {rest : List U256} {data Q P8 W : ByteArray} {budget : Nat}
    (hdata : data = message.data) (hQ : Q.size = 35) (hP8 : P8.size = 8)
    (hW : W.size = 32) (hrest : rest.length ≤ 990)
    (hb : 51 + chainGas (digit (dShift dg 30)) ≤ budget) :
    Hoare fork (WotsPre message 0x212b (endWord data Q dg p 29)
        (p :: 0x27a :: dg :: 0x2280 :: ok :: ret :: rest) (chainA Q 29) Q P8 W
        (ends data Q dg p 29) budget state substate returnData)
      (WotsPre message 0x2165 (endWord data Q dg p 30)
        (p :: 0x27a :: dg :: 0x2280 :: ok :: ret :: rest) (chainA Q 30) Q P8 W (ends data Q dg p 30)
        (budget - (51 + chainGas (digit (dShift dg 30)))) state substate
        returnData) := by
  subst hdata
  have hA : ∀ i, (chainA Q i).size = 39 := fun i => by
    rw [ByteArray.size_append, hQ, size_memoryReadBytes (by rw [size_wordBytes]; omega)]
  unfold WotsPre
  refine Triple.seq (Grown.lift (cost := 4) (fun size gas hs hg => by
    sp_stepK
    sp_stepK
    exact Triple.of_imp fun _ h => h) (by omega)) ?_
  refine Triple.seq (storeEnd (pc := 0x212f) (by sp_code) (by sp_code)
    (by rw [hA]; omega) (by omega) hP8 hW (by rw [size_ends]) (by unfold WOTS_TOP; omega)
    (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := 44) (fun size gas hs hg =>
    wots_seg_30 hfork hQ (by omega) (by omega) hg) (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := chainGas (digit (dShift dg 30)))
    (fun size gas hs hg => chain hfork (hA _) ?hF (by omega)
      (by simp only [List.length_cons]; omega) (valid_dest (by decide)) hg) (by omega)) ?_
  case hF =>
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> simp [Apart, hQ, hP8, hW]
  exact Triple.of_imp fun _ h => Grown.weaken h (fun f hf => hf) (Nat.le_refl _) (by omega)

/-- Round 31: the index of chain 31 at 0x23, then the call of the chain. -/
theorem wots_seg_31 (hfork : .shapella ≤ fork) {dg p ok ret : U256}
    {rest : List U256} {size : Nat} {Q P8 W E : ByteArray} {gas : Nat}
    (hQ : Q.size = 35) (hsize : 0xa0 ≤ size) (hrest : rest.length ≤ 1000)
    (hgas : 44 ≤ gas) :
    Hoare fork (Known CODE message 0x216a (p :: 0x27a :: dg :: 0x2280 :: ok :: ret :: rest) size
        [(0, chainA Q 30), (0, Q), (0x60, P8), (0x68, W), (0x88, E)] gas state
        substate returnData)
      (Known CODE message 0x375
        (dShift dg 31 :: cdWord message.data p (4 + 18 * 31) :: 0x219f ::
          p :: 0x27a :: dg :: 0x2280 :: ok :: ret :: rest) size
        [(0, chainA Q 31), (0, Q), (0x60, P8), (0x68, W), (0x88, E)]
        (gas - 44) state substate returnData) := by
  iterate 13 sp_stepK [hQ]
  refine Triple.of_imp fun _ h => ?_
  have h1 := h.mono (fewer := [(0x23, wordBytes (indexWord 31)), (0, Q), (0x60, P8),
    (0x68, W), (0x88, E)]) (by simp [indexWord])
  have h2 := h1.readFacts (start := 0) (length := 39) (readFacts_chainA hQ)
  exact h2.mono (by simp)

/-- Round 31: the end of chain 30 is stored, then chain 31 runs. -/
theorem wots_round_31 (hfork : .shapella ≤ fork) {dg p ok ret : U256}
    {rest : List U256} {data Q P8 W : ByteArray} {budget : Nat}
    (hdata : data = message.data) (hQ : Q.size = 35) (hP8 : P8.size = 8)
    (hW : W.size = 32) (hrest : rest.length ≤ 990)
    (hb : 51 + chainGas (digit (dShift dg 31)) ≤ budget) :
    Hoare fork (WotsPre message 0x2165 (endWord data Q dg p 30)
        (p :: 0x27a :: dg :: 0x2280 :: ok :: ret :: rest) (chainA Q 30) Q P8 W
        (ends data Q dg p 30) budget state substate returnData)
      (WotsPre message 0x219f (endWord data Q dg p 31)
        (p :: 0x27a :: dg :: 0x2280 :: ok :: ret :: rest) (chainA Q 31) Q P8 W (ends data Q dg p 31)
        (budget - (51 + chainGas (digit (dShift dg 31)))) state substate
        returnData) := by
  subst hdata
  have hA : ∀ i, (chainA Q i).size = 39 := fun i => by
    rw [ByteArray.size_append, hQ, size_memoryReadBytes (by rw [size_wordBytes]; omega)]
  unfold WotsPre
  refine Triple.seq (Grown.lift (cost := 4) (fun size gas hs hg => by
    sp_stepK
    sp_stepK
    exact Triple.of_imp fun _ h => h) (by omega)) ?_
  refine Triple.seq (storeEnd (pc := 0x2169) (by sp_code) (by sp_code)
    (by rw [hA]; omega) (by omega) hP8 hW (by rw [size_ends]) (by unfold WOTS_TOP; omega)
    (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := 44) (fun size gas hs hg =>
    wots_seg_31 hfork hQ (by omega) (by omega) hg) (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := chainGas (digit (dShift dg 31)))
    (fun size gas hs hg => chain hfork (hA _) ?hF (by omega)
      (by simp only [List.length_cons]; omega) (valid_dest (by decide)) hg) (by omega)) ?_
  case hF =>
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> simp [Apart, hQ, hP8, hW]
  exact Triple.of_imp fun _ h => Grown.weaken h (fun f hf => hf) (Nat.le_refl _) (by omega)

/-- Round 32: the index of chain 32 at 0x23, then the call of the chain. -/
theorem wots_seg_32 (hfork : .shapella ≤ fork) {dg p ok ret : U256}
    {rest : List U256} {size : Nat} {Q P8 W E : ByteArray} {gas : Nat}
    (hQ : Q.size = 35) (hsize : 0xa0 ≤ size) (hrest : rest.length ≤ 1000)
    (hgas : 44 ≤ gas) :
    Hoare fork (Known CODE message 0x21a4 (p :: 0x27a :: dg :: 0x2280 :: ok :: ret :: rest) size
        [(0, chainA Q 31), (0, Q), (0x60, P8), (0x68, W), (0x88, E)] gas state
        substate returnData)
      (Known CODE message 0x375
        (dShift dg 32 :: cdWord message.data p (4 + 18 * 32) :: 0x21d9 ::
          p :: 0x27a :: dg :: 0x2280 :: ok :: ret :: rest) size
        [(0, chainA Q 32), (0, Q), (0x60, P8), (0x68, W), (0x88, E)]
        (gas - 44) state substate returnData) := by
  iterate 13 sp_stepK [hQ]
  refine Triple.of_imp fun _ h => ?_
  have h1 := h.mono (fewer := [(0x23, wordBytes (indexWord 32)), (0, Q), (0x60, P8),
    (0x68, W), (0x88, E)]) (by simp [indexWord])
  have h2 := h1.readFacts (start := 0) (length := 39) (readFacts_chainA hQ)
  exact h2.mono (by simp)

/-- Round 32: the end of chain 31 is stored, then chain 32 runs. -/
theorem wots_round_32 (hfork : .shapella ≤ fork) {dg p ok ret : U256}
    {rest : List U256} {data Q P8 W : ByteArray} {budget : Nat}
    (hdata : data = message.data) (hQ : Q.size = 35) (hP8 : P8.size = 8)
    (hW : W.size = 32) (hrest : rest.length ≤ 990)
    (hb : 51 + chainGas (digit (dShift dg 32)) ≤ budget) :
    Hoare fork (WotsPre message 0x219f (endWord data Q dg p 31)
        (p :: 0x27a :: dg :: 0x2280 :: ok :: ret :: rest) (chainA Q 31) Q P8 W
        (ends data Q dg p 31) budget state substate returnData)
      (WotsPre message 0x21d9 (endWord data Q dg p 32)
        (p :: 0x27a :: dg :: 0x2280 :: ok :: ret :: rest) (chainA Q 32) Q P8 W (ends data Q dg p 32)
        (budget - (51 + chainGas (digit (dShift dg 32)))) state substate
        returnData) := by
  subst hdata
  have hA : ∀ i, (chainA Q i).size = 39 := fun i => by
    rw [ByteArray.size_append, hQ, size_memoryReadBytes (by rw [size_wordBytes]; omega)]
  unfold WotsPre
  refine Triple.seq (Grown.lift (cost := 4) (fun size gas hs hg => by
    sp_stepK
    sp_stepK
    exact Triple.of_imp fun _ h => h) (by omega)) ?_
  refine Triple.seq (storeEnd (pc := 0x21a3) (by sp_code) (by sp_code)
    (by rw [hA]; omega) (by omega) hP8 hW (by rw [size_ends]) (by unfold WOTS_TOP; omega)
    (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := 44) (fun size gas hs hg =>
    wots_seg_32 hfork hQ (by omega) (by omega) hg) (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := chainGas (digit (dShift dg 32)))
    (fun size gas hs hg => chain hfork (hA _) ?hF (by omega)
      (by simp only [List.length_cons]; omega) (valid_dest (by decide)) hg) (by omega)) ?_
  case hF =>
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> simp [Apart, hQ, hP8, hW]
  exact Triple.of_imp fun _ h => Grown.weaken h (fun f hf => hf) (Nat.le_refl _) (by omega)

/-- Round 33: the index of chain 33 at 0x23, then the call of the chain. -/
theorem wots_seg_33 (hfork : .shapella ≤ fork) {dg p ok ret : U256}
    {rest : List U256} {size : Nat} {Q P8 W E : ByteArray} {gas : Nat}
    (hQ : Q.size = 35) (hsize : 0xa0 ≤ size) (hrest : rest.length ≤ 1000)
    (hgas : 44 ≤ gas) :
    Hoare fork (Known CODE message 0x21de (p :: 0x27a :: dg :: 0x2280 :: ok :: ret :: rest) size
        [(0, chainA Q 32), (0, Q), (0x60, P8), (0x68, W), (0x88, E)] gas state
        substate returnData)
      (Known CODE message 0x375
        (dShift dg 33 :: cdWord message.data p (4 + 18 * 33) :: 0x2213 ::
          p :: 0x27a :: dg :: 0x2280 :: ok :: ret :: rest) size
        [(0, chainA Q 33), (0, Q), (0x60, P8), (0x68, W), (0x88, E)]
        (gas - 44) state substate returnData) := by
  iterate 13 sp_stepK [hQ]
  refine Triple.of_imp fun _ h => ?_
  have h1 := h.mono (fewer := [(0x23, wordBytes (indexWord 33)), (0, Q), (0x60, P8),
    (0x68, W), (0x88, E)]) (by simp [indexWord])
  have h2 := h1.readFacts (start := 0) (length := 39) (readFacts_chainA hQ)
  exact h2.mono (by simp)

/-- Round 33: the end of chain 32 is stored, then chain 33 runs. -/
theorem wots_round_33 (hfork : .shapella ≤ fork) {dg p ok ret : U256}
    {rest : List U256} {data Q P8 W : ByteArray} {budget : Nat}
    (hdata : data = message.data) (hQ : Q.size = 35) (hP8 : P8.size = 8)
    (hW : W.size = 32) (hrest : rest.length ≤ 990)
    (hb : 51 + chainGas (digit (dShift dg 33)) ≤ budget) :
    Hoare fork (WotsPre message 0x21d9 (endWord data Q dg p 32)
        (p :: 0x27a :: dg :: 0x2280 :: ok :: ret :: rest) (chainA Q 32) Q P8 W
        (ends data Q dg p 32) budget state substate returnData)
      (WotsPre message 0x2213 (endWord data Q dg p 33)
        (p :: 0x27a :: dg :: 0x2280 :: ok :: ret :: rest) (chainA Q 33) Q P8 W (ends data Q dg p 33)
        (budget - (51 + chainGas (digit (dShift dg 33)))) state substate
        returnData) := by
  subst hdata
  have hA : ∀ i, (chainA Q i).size = 39 := fun i => by
    rw [ByteArray.size_append, hQ, size_memoryReadBytes (by rw [size_wordBytes]; omega)]
  unfold WotsPre
  refine Triple.seq (Grown.lift (cost := 4) (fun size gas hs hg => by
    sp_stepK
    sp_stepK
    exact Triple.of_imp fun _ h => h) (by omega)) ?_
  refine Triple.seq (storeEnd (pc := 0x21dd) (by sp_code) (by sp_code)
    (by rw [hA]; omega) (by omega) hP8 hW (by rw [size_ends]) (by unfold WOTS_TOP; omega)
    (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := 44) (fun size gas hs hg =>
    wots_seg_33 hfork hQ (by omega) (by omega) hg) (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := chainGas (digit (dShift dg 33)))
    (fun size gas hs hg => chain hfork (hA _) ?hF (by omega)
      (by simp only [List.length_cons]; omega) (valid_dest (by decide)) hg) (by omega)) ?_
  case hF =>
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> simp [Apart, hQ, hP8, hW]
  exact Triple.of_imp fun _ h => Grown.weaken h (fun f hf => hf) (Nat.le_refl _) (by omega)

/-- Round 34: the index of chain 34 at 0x23, then the call of the chain. -/
theorem wots_seg_34 (hfork : .shapella ≤ fork) {dg p ok ret : U256}
    {rest : List U256} {size : Nat} {Q P8 W E : ByteArray} {gas : Nat}
    (hQ : Q.size = 35) (hsize : 0xa0 ≤ size) (hrest : rest.length ≤ 1000)
    (hgas : 44 ≤ gas) :
    Hoare fork (Known CODE message 0x2218 (p :: 0x27a :: dg :: 0x2280 :: ok :: ret :: rest) size
        [(0, chainA Q 33), (0, Q), (0x60, P8), (0x68, W), (0x88, E)] gas state
        substate returnData)
      (Known CODE message 0x375
        (dShift dg 34 :: cdWord message.data p (4 + 18 * 34) :: 0x224d ::
          p :: 0x27a :: dg :: 0x2280 :: ok :: ret :: rest) size
        [(0, chainA Q 34), (0, Q), (0x60, P8), (0x68, W), (0x88, E)]
        (gas - 44) state substate returnData) := by
  iterate 13 sp_stepK [hQ]
  refine Triple.of_imp fun _ h => ?_
  have h1 := h.mono (fewer := [(0x23, wordBytes (indexWord 34)), (0, Q), (0x60, P8),
    (0x68, W), (0x88, E)]) (by simp [indexWord])
  have h2 := h1.readFacts (start := 0) (length := 39) (readFacts_chainA hQ)
  exact h2.mono (by simp)

/-- Round 34: the end of chain 33 is stored, then chain 34 runs. -/
theorem wots_round_34 (hfork : .shapella ≤ fork) {dg p ok ret : U256}
    {rest : List U256} {data Q P8 W : ByteArray} {budget : Nat}
    (hdata : data = message.data) (hQ : Q.size = 35) (hP8 : P8.size = 8)
    (hW : W.size = 32) (hrest : rest.length ≤ 990)
    (hb : 51 + chainGas (digit (dShift dg 34)) ≤ budget) :
    Hoare fork (WotsPre message 0x2213 (endWord data Q dg p 33)
        (p :: 0x27a :: dg :: 0x2280 :: ok :: ret :: rest) (chainA Q 33) Q P8 W
        (ends data Q dg p 33) budget state substate returnData)
      (WotsPre message 0x224d (endWord data Q dg p 34)
        (p :: 0x27a :: dg :: 0x2280 :: ok :: ret :: rest) (chainA Q 34) Q P8 W (ends data Q dg p 34)
        (budget - (51 + chainGas (digit (dShift dg 34)))) state substate
        returnData) := by
  subst hdata
  have hA : ∀ i, (chainA Q i).size = 39 := fun i => by
    rw [ByteArray.size_append, hQ, size_memoryReadBytes (by rw [size_wordBytes]; omega)]
  unfold WotsPre
  refine Triple.seq (Grown.lift (cost := 4) (fun size gas hs hg => by
    sp_stepK
    sp_stepK
    exact Triple.of_imp fun _ h => h) (by omega)) ?_
  refine Triple.seq (storeEnd (pc := 0x2217) (by sp_code) (by sp_code)
    (by rw [hA]; omega) (by omega) hP8 hW (by rw [size_ends]) (by unfold WOTS_TOP; omega)
    (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := 44) (fun size gas hs hg =>
    wots_seg_34 hfork hQ (by omega) (by omega) hg) (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := chainGas (digit (dShift dg 34)))
    (fun size gas hs hg => chain hfork (hA _) ?hF (by omega)
      (by simp only [List.length_cons]; omega) (valid_dest (by decide)) hg) (by omega)) ?_
  case hF =>
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> simp [Apart, hQ, hP8, hW]
  exact Triple.of_imp fun _ h => Grown.weaken h (fun f hf => hf) (Nat.le_refl _) (by omega)

/-- Round 35: the index of chain 35 at 0x23, then the call of the chain. -/
theorem wots_seg_35 (hfork : .shapella ≤ fork) {dg p ok ret : U256}
    {rest : List U256} {size : Nat} {Q P8 W E : ByteArray} {gas : Nat}
    (hQ : Q.size = 35) (hsize : 0xa0 ≤ size) (hrest : rest.length ≤ 1000)
    (hgas : 35 ≤ gas) :
    Hoare fork (Known CODE message 0x2252 (p :: 0x27a :: dg :: 0x2280 :: ok :: ret :: rest) size
        [(0, chainA Q 34), (0, Q), (0x60, P8), (0x68, W), (0x88, E)] gas state
        substate returnData)
      (Known CODE message 0x375
        (dShift dg 35 :: cdWord message.data p (4 + 18 * 35) :: 0x2280 ::
          ok :: ret :: rest) size
        [(0, chainA Q 35), (0, Q), (0x60, P8), (0x68, W), (0x88, E)]
        (gas - 35) state substate returnData) := by
  iterate 10 sp_stepK [hQ]
  refine Triple.of_imp fun _ h => ?_
  have h1 := h.mono (fewer := [(0x23, wordBytes (indexWord 35)), (0, Q), (0x60, P8),
    (0x68, W), (0x88, E)]) (by simp [indexWord])
  have h2 := h1.readFacts (start := 0) (length := 39) (readFacts_chainA hQ)
  exact h2.mono (by simp)

/-- Round 35: the end of chain 34 is stored, then chain 35 runs. -/
theorem wots_round_35 (hfork : .shapella ≤ fork) {dg p ok ret : U256}
    {rest : List U256} {data Q P8 W : ByteArray} {budget : Nat}
    (hdata : data = message.data) (hQ : Q.size = 35) (hP8 : P8.size = 8)
    (hW : W.size = 32) (hrest : rest.length ≤ 990)
    (hb : 42 + chainGas (digit (dShift dg 35)) ≤ budget) :
    Hoare fork (WotsPre message 0x224d (endWord data Q dg p 34)
        (p :: 0x27a :: dg :: 0x2280 :: ok :: ret :: rest) (chainA Q 34) Q P8 W
        (ends data Q dg p 34) budget state substate returnData)
      (WotsPre message 0x2280 (endWord data Q dg p 35)
        (ok :: ret :: rest) (chainA Q 35) Q P8 W (ends data Q dg p 35)
        (budget - (42 + chainGas (digit (dShift dg 35)))) state substate
        returnData) := by
  subst hdata
  have hA : ∀ i, (chainA Q i).size = 39 := fun i => by
    rw [ByteArray.size_append, hQ, size_memoryReadBytes (by rw [size_wordBytes]; omega)]
  unfold WotsPre
  refine Triple.seq (Grown.lift (cost := 4) (fun size gas hs hg => by
    sp_stepK
    sp_stepK
    exact Triple.of_imp fun _ h => h) (by omega)) ?_
  refine Triple.seq (storeEnd (pc := 0x2251) (by sp_code) (by sp_code)
    (by rw [hA]; omega) (by omega) hP8 hW (by rw [size_ends]) (by unfold WOTS_TOP; omega)
    (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := 35) (fun size gas hs hg =>
    wots_seg_35 hfork hQ (by omega) (by omega) hg) (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := chainGas (digit (dShift dg 35)))
    (fun size gas hs hg => chain hfork (hA _) ?hF (by omega)
      (by simp only [List.length_cons]; omega) (valid_dest (by decide)) hg) (by omega)) ?_
  case hF =>
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> simp [Apart, hQ, hP8, hW]
  exact Triple.of_imp fun _ h => Grown.weaken h (fun f hf => hf) (Nat.le_refl _) (by omega)

end LeanSphincsFv
