module

public import LeanSphincsFv.Wots.Round

/-!
# The rounds 21 to 39 of the one-time key subroutine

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

/-- Round 21: the index of chain 21 at 0x25, then the call of the chain. -/
theorem wots_seg_21 (hfork : .shapella ≤ fork) {dg p ret : U256}
    {rest : List U256} {size : Nat} {Q P10 W E : ByteArray} {gas : Nat}
    (hQ : Q.size = 37) (hsize : 0xa0 ≤ size) (hrest : rest.length ≤ 1000)
    (hgas : 44 ≤ gas) :
    Hoare fork (Known CODE message 0x1f33 (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) size
        [(0, chainA Q 20), (0, Q), (0x60, P10), (0x6a, W), (0x8a, E)] gas state
        substate returnData)
      (Known CODE message 0x375
        (dShift dg 21 :: cdWord message.data p (4 + 20 * 21) :: 0x1f68 ::
          p :: 0x310 :: dg :: 0x2375 :: ret :: rest) size
        [(0, chainA Q 21), (0, Q), (0x60, P10), (0x6a, W), (0x8a, E)]
        (gas - 44) state substate returnData) := by
  iterate 13 sp_stepK [hQ]
  refine Triple.of_imp fun _ h => ?_
  have h1 := h.mono (fewer := [(0x25, wordBytes (indexWord 21)), (0, Q), (0x60, P10),
    (0x6a, W), (0x8a, E)]) (by simp [indexWord])
  have h2 := h1.readFacts (start := 0) (length := 41) (readFacts_chainA hQ)
  exact h2.mono (by simp)

/-- Round 21: the end of chain 20 is stored, then chain 21 runs. -/
theorem wots_round_21 (hfork : .shapella ≤ fork) {dg p ret : U256}
    {rest : List U256} {data Q P10 W : ByteArray} {budget : Nat}
    (hdata : data = message.data) (hQ : Q.size = 37) (hP10 : P10.size = 10)
    (hW : W.size = 32) (hrest : rest.length ≤ 990)
    (hb : 51 + chainGas (digit (dShift dg 21)) ≤ budget) :
    Hoare fork (WotsPre message 0x1f2e (endWord data Q dg p 20)
        (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) (chainA Q 20) Q P10 W
        (ends data Q dg p 20) budget state substate returnData)
      (WotsPre message 0x1f68 (endWord data Q dg p 21)
        (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) (chainA Q 21) Q P10 W (ends data Q dg p 21)
        (budget - (51 + chainGas (digit (dShift dg 21)))) state substate
        returnData) := by
  subst hdata
  have hA : ∀ i, (chainA Q i).size = 41 := fun i => by
    rw [ByteArray.size_append, hQ, size_memoryReadBytes (by rw [size_wordBytes]; omega)]
  unfold WotsPre
  refine Triple.seq (Grown.lift (cost := 4) (fun size gas hs hg => by
    sp_stepK
    sp_stepK
    exact Triple.of_imp fun _ h => h) (by omega)) ?_
  refine Triple.seq (storeEnd (pc := 0x1f32) (by sp_code) (by sp_code)
    (by rw [hA]; omega) (by omega) hP10 hW (by rw [size_ends]) (by unfold WOTS_TOP; omega)
    (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := 44) (fun size gas hs hg =>
    wots_seg_21 hfork hQ (by omega) (by omega) hg) (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := chainGas (digit (dShift dg 21)))
    (fun size gas hs hg => chain hfork (hA _) ?hF (by omega)
      (by simp only [List.length_cons]; omega) (valid_dest (by decide)) hg) (by omega)) ?_
  case hF =>
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> simp [Apart, hQ, hP10, hW]
  exact Triple.of_imp fun _ h => Grown.weaken h (fun f hf => hf) (Nat.le_refl _) (by omega)

/-- Round 22: the index of chain 22 at 0x25, then the call of the chain. -/
theorem wots_seg_22 (hfork : .shapella ≤ fork) {dg p ret : U256}
    {rest : List U256} {size : Nat} {Q P10 W E : ByteArray} {gas : Nat}
    (hQ : Q.size = 37) (hsize : 0xa0 ≤ size) (hrest : rest.length ≤ 1000)
    (hgas : 44 ≤ gas) :
    Hoare fork (Known CODE message 0x1f6d (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) size
        [(0, chainA Q 21), (0, Q), (0x60, P10), (0x6a, W), (0x8a, E)] gas state
        substate returnData)
      (Known CODE message 0x375
        (dShift dg 22 :: cdWord message.data p (4 + 20 * 22) :: 0x1fa2 ::
          p :: 0x310 :: dg :: 0x2375 :: ret :: rest) size
        [(0, chainA Q 22), (0, Q), (0x60, P10), (0x6a, W), (0x8a, E)]
        (gas - 44) state substate returnData) := by
  iterate 13 sp_stepK [hQ]
  refine Triple.of_imp fun _ h => ?_
  have h1 := h.mono (fewer := [(0x25, wordBytes (indexWord 22)), (0, Q), (0x60, P10),
    (0x6a, W), (0x8a, E)]) (by simp [indexWord])
  have h2 := h1.readFacts (start := 0) (length := 41) (readFacts_chainA hQ)
  exact h2.mono (by simp)

/-- Round 22: the end of chain 21 is stored, then chain 22 runs. -/
theorem wots_round_22 (hfork : .shapella ≤ fork) {dg p ret : U256}
    {rest : List U256} {data Q P10 W : ByteArray} {budget : Nat}
    (hdata : data = message.data) (hQ : Q.size = 37) (hP10 : P10.size = 10)
    (hW : W.size = 32) (hrest : rest.length ≤ 990)
    (hb : 51 + chainGas (digit (dShift dg 22)) ≤ budget) :
    Hoare fork (WotsPre message 0x1f68 (endWord data Q dg p 21)
        (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) (chainA Q 21) Q P10 W
        (ends data Q dg p 21) budget state substate returnData)
      (WotsPre message 0x1fa2 (endWord data Q dg p 22)
        (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) (chainA Q 22) Q P10 W (ends data Q dg p 22)
        (budget - (51 + chainGas (digit (dShift dg 22)))) state substate
        returnData) := by
  subst hdata
  have hA : ∀ i, (chainA Q i).size = 41 := fun i => by
    rw [ByteArray.size_append, hQ, size_memoryReadBytes (by rw [size_wordBytes]; omega)]
  unfold WotsPre
  refine Triple.seq (Grown.lift (cost := 4) (fun size gas hs hg => by
    sp_stepK
    sp_stepK
    exact Triple.of_imp fun _ h => h) (by omega)) ?_
  refine Triple.seq (storeEnd (pc := 0x1f6c) (by sp_code) (by sp_code)
    (by rw [hA]; omega) (by omega) hP10 hW (by rw [size_ends]) (by unfold WOTS_TOP; omega)
    (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := 44) (fun size gas hs hg =>
    wots_seg_22 hfork hQ (by omega) (by omega) hg) (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := chainGas (digit (dShift dg 22)))
    (fun size gas hs hg => chain hfork (hA _) ?hF (by omega)
      (by simp only [List.length_cons]; omega) (valid_dest (by decide)) hg) (by omega)) ?_
  case hF =>
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> simp [Apart, hQ, hP10, hW]
  exact Triple.of_imp fun _ h => Grown.weaken h (fun f hf => hf) (Nat.le_refl _) (by omega)

/-- Round 23: the index of chain 23 at 0x25, then the call of the chain. -/
theorem wots_seg_23 (hfork : .shapella ≤ fork) {dg p ret : U256}
    {rest : List U256} {size : Nat} {Q P10 W E : ByteArray} {gas : Nat}
    (hQ : Q.size = 37) (hsize : 0xa0 ≤ size) (hrest : rest.length ≤ 1000)
    (hgas : 44 ≤ gas) :
    Hoare fork (Known CODE message 0x1fa7 (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) size
        [(0, chainA Q 22), (0, Q), (0x60, P10), (0x6a, W), (0x8a, E)] gas state
        substate returnData)
      (Known CODE message 0x375
        (dShift dg 23 :: cdWord message.data p (4 + 20 * 23) :: 0x1fdc ::
          p :: 0x310 :: dg :: 0x2375 :: ret :: rest) size
        [(0, chainA Q 23), (0, Q), (0x60, P10), (0x6a, W), (0x8a, E)]
        (gas - 44) state substate returnData) := by
  iterate 13 sp_stepK [hQ]
  refine Triple.of_imp fun _ h => ?_
  have h1 := h.mono (fewer := [(0x25, wordBytes (indexWord 23)), (0, Q), (0x60, P10),
    (0x6a, W), (0x8a, E)]) (by simp [indexWord])
  have h2 := h1.readFacts (start := 0) (length := 41) (readFacts_chainA hQ)
  exact h2.mono (by simp)

/-- Round 23: the end of chain 22 is stored, then chain 23 runs. -/
theorem wots_round_23 (hfork : .shapella ≤ fork) {dg p ret : U256}
    {rest : List U256} {data Q P10 W : ByteArray} {budget : Nat}
    (hdata : data = message.data) (hQ : Q.size = 37) (hP10 : P10.size = 10)
    (hW : W.size = 32) (hrest : rest.length ≤ 990)
    (hb : 51 + chainGas (digit (dShift dg 23)) ≤ budget) :
    Hoare fork (WotsPre message 0x1fa2 (endWord data Q dg p 22)
        (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) (chainA Q 22) Q P10 W
        (ends data Q dg p 22) budget state substate returnData)
      (WotsPre message 0x1fdc (endWord data Q dg p 23)
        (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) (chainA Q 23) Q P10 W (ends data Q dg p 23)
        (budget - (51 + chainGas (digit (dShift dg 23)))) state substate
        returnData) := by
  subst hdata
  have hA : ∀ i, (chainA Q i).size = 41 := fun i => by
    rw [ByteArray.size_append, hQ, size_memoryReadBytes (by rw [size_wordBytes]; omega)]
  unfold WotsPre
  refine Triple.seq (Grown.lift (cost := 4) (fun size gas hs hg => by
    sp_stepK
    sp_stepK
    exact Triple.of_imp fun _ h => h) (by omega)) ?_
  refine Triple.seq (storeEnd (pc := 0x1fa6) (by sp_code) (by sp_code)
    (by rw [hA]; omega) (by omega) hP10 hW (by rw [size_ends]) (by unfold WOTS_TOP; omega)
    (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := 44) (fun size gas hs hg =>
    wots_seg_23 hfork hQ (by omega) (by omega) hg) (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := chainGas (digit (dShift dg 23)))
    (fun size gas hs hg => chain hfork (hA _) ?hF (by omega)
      (by simp only [List.length_cons]; omega) (valid_dest (by decide)) hg) (by omega)) ?_
  case hF =>
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> simp [Apart, hQ, hP10, hW]
  exact Triple.of_imp fun _ h => Grown.weaken h (fun f hf => hf) (Nat.le_refl _) (by omega)

/-- Round 24: the index of chain 24 at 0x25, then the call of the chain. -/
theorem wots_seg_24 (hfork : .shapella ≤ fork) {dg p ret : U256}
    {rest : List U256} {size : Nat} {Q P10 W E : ByteArray} {gas : Nat}
    (hQ : Q.size = 37) (hsize : 0xa0 ≤ size) (hrest : rest.length ≤ 1000)
    (hgas : 44 ≤ gas) :
    Hoare fork (Known CODE message 0x1fe1 (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) size
        [(0, chainA Q 23), (0, Q), (0x60, P10), (0x6a, W), (0x8a, E)] gas state
        substate returnData)
      (Known CODE message 0x375
        (dShift dg 24 :: cdWord message.data p (4 + 20 * 24) :: 0x2016 ::
          p :: 0x310 :: dg :: 0x2375 :: ret :: rest) size
        [(0, chainA Q 24), (0, Q), (0x60, P10), (0x6a, W), (0x8a, E)]
        (gas - 44) state substate returnData) := by
  iterate 13 sp_stepK [hQ]
  refine Triple.of_imp fun _ h => ?_
  have h1 := h.mono (fewer := [(0x25, wordBytes (indexWord 24)), (0, Q), (0x60, P10),
    (0x6a, W), (0x8a, E)]) (by simp [indexWord])
  have h2 := h1.readFacts (start := 0) (length := 41) (readFacts_chainA hQ)
  exact h2.mono (by simp)

/-- Round 24: the end of chain 23 is stored, then chain 24 runs. -/
theorem wots_round_24 (hfork : .shapella ≤ fork) {dg p ret : U256}
    {rest : List U256} {data Q P10 W : ByteArray} {budget : Nat}
    (hdata : data = message.data) (hQ : Q.size = 37) (hP10 : P10.size = 10)
    (hW : W.size = 32) (hrest : rest.length ≤ 990)
    (hb : 51 + chainGas (digit (dShift dg 24)) ≤ budget) :
    Hoare fork (WotsPre message 0x1fdc (endWord data Q dg p 23)
        (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) (chainA Q 23) Q P10 W
        (ends data Q dg p 23) budget state substate returnData)
      (WotsPre message 0x2016 (endWord data Q dg p 24)
        (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) (chainA Q 24) Q P10 W (ends data Q dg p 24)
        (budget - (51 + chainGas (digit (dShift dg 24)))) state substate
        returnData) := by
  subst hdata
  have hA : ∀ i, (chainA Q i).size = 41 := fun i => by
    rw [ByteArray.size_append, hQ, size_memoryReadBytes (by rw [size_wordBytes]; omega)]
  unfold WotsPre
  refine Triple.seq (Grown.lift (cost := 4) (fun size gas hs hg => by
    sp_stepK
    sp_stepK
    exact Triple.of_imp fun _ h => h) (by omega)) ?_
  refine Triple.seq (storeEnd (pc := 0x1fe0) (by sp_code) (by sp_code)
    (by rw [hA]; omega) (by omega) hP10 hW (by rw [size_ends]) (by unfold WOTS_TOP; omega)
    (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := 44) (fun size gas hs hg =>
    wots_seg_24 hfork hQ (by omega) (by omega) hg) (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := chainGas (digit (dShift dg 24)))
    (fun size gas hs hg => chain hfork (hA _) ?hF (by omega)
      (by simp only [List.length_cons]; omega) (valid_dest (by decide)) hg) (by omega)) ?_
  case hF =>
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> simp [Apart, hQ, hP10, hW]
  exact Triple.of_imp fun _ h => Grown.weaken h (fun f hf => hf) (Nat.le_refl _) (by omega)

/-- Round 25: the index of chain 25 at 0x25, then the call of the chain. -/
theorem wots_seg_25 (hfork : .shapella ≤ fork) {dg p ret : U256}
    {rest : List U256} {size : Nat} {Q P10 W E : ByteArray} {gas : Nat}
    (hQ : Q.size = 37) (hsize : 0xa0 ≤ size) (hrest : rest.length ≤ 1000)
    (hgas : 44 ≤ gas) :
    Hoare fork (Known CODE message 0x201b (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) size
        [(0, chainA Q 24), (0, Q), (0x60, P10), (0x6a, W), (0x8a, E)] gas state
        substate returnData)
      (Known CODE message 0x375
        (dShift dg 25 :: cdWord message.data p (4 + 20 * 25) :: 0x2050 ::
          p :: 0x310 :: dg :: 0x2375 :: ret :: rest) size
        [(0, chainA Q 25), (0, Q), (0x60, P10), (0x6a, W), (0x8a, E)]
        (gas - 44) state substate returnData) := by
  iterate 13 sp_stepK [hQ]
  refine Triple.of_imp fun _ h => ?_
  have h1 := h.mono (fewer := [(0x25, wordBytes (indexWord 25)), (0, Q), (0x60, P10),
    (0x6a, W), (0x8a, E)]) (by simp [indexWord])
  have h2 := h1.readFacts (start := 0) (length := 41) (readFacts_chainA hQ)
  exact h2.mono (by simp)

/-- Round 25: the end of chain 24 is stored, then chain 25 runs. -/
theorem wots_round_25 (hfork : .shapella ≤ fork) {dg p ret : U256}
    {rest : List U256} {data Q P10 W : ByteArray} {budget : Nat}
    (hdata : data = message.data) (hQ : Q.size = 37) (hP10 : P10.size = 10)
    (hW : W.size = 32) (hrest : rest.length ≤ 990)
    (hb : 51 + chainGas (digit (dShift dg 25)) ≤ budget) :
    Hoare fork (WotsPre message 0x2016 (endWord data Q dg p 24)
        (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) (chainA Q 24) Q P10 W
        (ends data Q dg p 24) budget state substate returnData)
      (WotsPre message 0x2050 (endWord data Q dg p 25)
        (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) (chainA Q 25) Q P10 W (ends data Q dg p 25)
        (budget - (51 + chainGas (digit (dShift dg 25)))) state substate
        returnData) := by
  subst hdata
  have hA : ∀ i, (chainA Q i).size = 41 := fun i => by
    rw [ByteArray.size_append, hQ, size_memoryReadBytes (by rw [size_wordBytes]; omega)]
  unfold WotsPre
  refine Triple.seq (Grown.lift (cost := 4) (fun size gas hs hg => by
    sp_stepK
    sp_stepK
    exact Triple.of_imp fun _ h => h) (by omega)) ?_
  refine Triple.seq (storeEnd (pc := 0x201a) (by sp_code) (by sp_code)
    (by rw [hA]; omega) (by omega) hP10 hW (by rw [size_ends]) (by unfold WOTS_TOP; omega)
    (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := 44) (fun size gas hs hg =>
    wots_seg_25 hfork hQ (by omega) (by omega) hg) (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := chainGas (digit (dShift dg 25)))
    (fun size gas hs hg => chain hfork (hA _) ?hF (by omega)
      (by simp only [List.length_cons]; omega) (valid_dest (by decide)) hg) (by omega)) ?_
  case hF =>
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> simp [Apart, hQ, hP10, hW]
  exact Triple.of_imp fun _ h => Grown.weaken h (fun f hf => hf) (Nat.le_refl _) (by omega)

/-- Round 26: the index of chain 26 at 0x25, then the call of the chain. -/
theorem wots_seg_26 (hfork : .shapella ≤ fork) {dg p ret : U256}
    {rest : List U256} {size : Nat} {Q P10 W E : ByteArray} {gas : Nat}
    (hQ : Q.size = 37) (hsize : 0xa0 ≤ size) (hrest : rest.length ≤ 1000)
    (hgas : 44 ≤ gas) :
    Hoare fork (Known CODE message 0x2055 (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) size
        [(0, chainA Q 25), (0, Q), (0x60, P10), (0x6a, W), (0x8a, E)] gas state
        substate returnData)
      (Known CODE message 0x375
        (dShift dg 26 :: cdWord message.data p (4 + 20 * 26) :: 0x208a ::
          p :: 0x310 :: dg :: 0x2375 :: ret :: rest) size
        [(0, chainA Q 26), (0, Q), (0x60, P10), (0x6a, W), (0x8a, E)]
        (gas - 44) state substate returnData) := by
  iterate 13 sp_stepK [hQ]
  refine Triple.of_imp fun _ h => ?_
  have h1 := h.mono (fewer := [(0x25, wordBytes (indexWord 26)), (0, Q), (0x60, P10),
    (0x6a, W), (0x8a, E)]) (by simp [indexWord])
  have h2 := h1.readFacts (start := 0) (length := 41) (readFacts_chainA hQ)
  exact h2.mono (by simp)

/-- Round 26: the end of chain 25 is stored, then chain 26 runs. -/
theorem wots_round_26 (hfork : .shapella ≤ fork) {dg p ret : U256}
    {rest : List U256} {data Q P10 W : ByteArray} {budget : Nat}
    (hdata : data = message.data) (hQ : Q.size = 37) (hP10 : P10.size = 10)
    (hW : W.size = 32) (hrest : rest.length ≤ 990)
    (hb : 51 + chainGas (digit (dShift dg 26)) ≤ budget) :
    Hoare fork (WotsPre message 0x2050 (endWord data Q dg p 25)
        (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) (chainA Q 25) Q P10 W
        (ends data Q dg p 25) budget state substate returnData)
      (WotsPre message 0x208a (endWord data Q dg p 26)
        (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) (chainA Q 26) Q P10 W (ends data Q dg p 26)
        (budget - (51 + chainGas (digit (dShift dg 26)))) state substate
        returnData) := by
  subst hdata
  have hA : ∀ i, (chainA Q i).size = 41 := fun i => by
    rw [ByteArray.size_append, hQ, size_memoryReadBytes (by rw [size_wordBytes]; omega)]
  unfold WotsPre
  refine Triple.seq (Grown.lift (cost := 4) (fun size gas hs hg => by
    sp_stepK
    sp_stepK
    exact Triple.of_imp fun _ h => h) (by omega)) ?_
  refine Triple.seq (storeEnd (pc := 0x2054) (by sp_code) (by sp_code)
    (by rw [hA]; omega) (by omega) hP10 hW (by rw [size_ends]) (by unfold WOTS_TOP; omega)
    (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := 44) (fun size gas hs hg =>
    wots_seg_26 hfork hQ (by omega) (by omega) hg) (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := chainGas (digit (dShift dg 26)))
    (fun size gas hs hg => chain hfork (hA _) ?hF (by omega)
      (by simp only [List.length_cons]; omega) (valid_dest (by decide)) hg) (by omega)) ?_
  case hF =>
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> simp [Apart, hQ, hP10, hW]
  exact Triple.of_imp fun _ h => Grown.weaken h (fun f hf => hf) (Nat.le_refl _) (by omega)

/-- Round 27: the index of chain 27 at 0x25, then the call of the chain. -/
theorem wots_seg_27 (hfork : .shapella ≤ fork) {dg p ret : U256}
    {rest : List U256} {size : Nat} {Q P10 W E : ByteArray} {gas : Nat}
    (hQ : Q.size = 37) (hsize : 0xa0 ≤ size) (hrest : rest.length ≤ 1000)
    (hgas : 44 ≤ gas) :
    Hoare fork (Known CODE message 0x208f (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) size
        [(0, chainA Q 26), (0, Q), (0x60, P10), (0x6a, W), (0x8a, E)] gas state
        substate returnData)
      (Known CODE message 0x375
        (dShift dg 27 :: cdWord message.data p (4 + 20 * 27) :: 0x20c4 ::
          p :: 0x310 :: dg :: 0x2375 :: ret :: rest) size
        [(0, chainA Q 27), (0, Q), (0x60, P10), (0x6a, W), (0x8a, E)]
        (gas - 44) state substate returnData) := by
  iterate 13 sp_stepK [hQ]
  refine Triple.of_imp fun _ h => ?_
  have h1 := h.mono (fewer := [(0x25, wordBytes (indexWord 27)), (0, Q), (0x60, P10),
    (0x6a, W), (0x8a, E)]) (by simp [indexWord])
  have h2 := h1.readFacts (start := 0) (length := 41) (readFacts_chainA hQ)
  exact h2.mono (by simp)

/-- Round 27: the end of chain 26 is stored, then chain 27 runs. -/
theorem wots_round_27 (hfork : .shapella ≤ fork) {dg p ret : U256}
    {rest : List U256} {data Q P10 W : ByteArray} {budget : Nat}
    (hdata : data = message.data) (hQ : Q.size = 37) (hP10 : P10.size = 10)
    (hW : W.size = 32) (hrest : rest.length ≤ 990)
    (hb : 51 + chainGas (digit (dShift dg 27)) ≤ budget) :
    Hoare fork (WotsPre message 0x208a (endWord data Q dg p 26)
        (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) (chainA Q 26) Q P10 W
        (ends data Q dg p 26) budget state substate returnData)
      (WotsPre message 0x20c4 (endWord data Q dg p 27)
        (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) (chainA Q 27) Q P10 W (ends data Q dg p 27)
        (budget - (51 + chainGas (digit (dShift dg 27)))) state substate
        returnData) := by
  subst hdata
  have hA : ∀ i, (chainA Q i).size = 41 := fun i => by
    rw [ByteArray.size_append, hQ, size_memoryReadBytes (by rw [size_wordBytes]; omega)]
  unfold WotsPre
  refine Triple.seq (Grown.lift (cost := 4) (fun size gas hs hg => by
    sp_stepK
    sp_stepK
    exact Triple.of_imp fun _ h => h) (by omega)) ?_
  refine Triple.seq (storeEnd (pc := 0x208e) (by sp_code) (by sp_code)
    (by rw [hA]; omega) (by omega) hP10 hW (by rw [size_ends]) (by unfold WOTS_TOP; omega)
    (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := 44) (fun size gas hs hg =>
    wots_seg_27 hfork hQ (by omega) (by omega) hg) (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := chainGas (digit (dShift dg 27)))
    (fun size gas hs hg => chain hfork (hA _) ?hF (by omega)
      (by simp only [List.length_cons]; omega) (valid_dest (by decide)) hg) (by omega)) ?_
  case hF =>
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> simp [Apart, hQ, hP10, hW]
  exact Triple.of_imp fun _ h => Grown.weaken h (fun f hf => hf) (Nat.le_refl _) (by omega)

/-- Round 28: the index of chain 28 at 0x25, then the call of the chain. -/
theorem wots_seg_28 (hfork : .shapella ≤ fork) {dg p ret : U256}
    {rest : List U256} {size : Nat} {Q P10 W E : ByteArray} {gas : Nat}
    (hQ : Q.size = 37) (hsize : 0xa0 ≤ size) (hrest : rest.length ≤ 1000)
    (hgas : 44 ≤ gas) :
    Hoare fork (Known CODE message 0x20c9 (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) size
        [(0, chainA Q 27), (0, Q), (0x60, P10), (0x6a, W), (0x8a, E)] gas state
        substate returnData)
      (Known CODE message 0x375
        (dShift dg 28 :: cdWord message.data p (4 + 20 * 28) :: 0x20fe ::
          p :: 0x310 :: dg :: 0x2375 :: ret :: rest) size
        [(0, chainA Q 28), (0, Q), (0x60, P10), (0x6a, W), (0x8a, E)]
        (gas - 44) state substate returnData) := by
  iterate 13 sp_stepK [hQ]
  refine Triple.of_imp fun _ h => ?_
  have h1 := h.mono (fewer := [(0x25, wordBytes (indexWord 28)), (0, Q), (0x60, P10),
    (0x6a, W), (0x8a, E)]) (by simp [indexWord])
  have h2 := h1.readFacts (start := 0) (length := 41) (readFacts_chainA hQ)
  exact h2.mono (by simp)

/-- Round 28: the end of chain 27 is stored, then chain 28 runs. -/
theorem wots_round_28 (hfork : .shapella ≤ fork) {dg p ret : U256}
    {rest : List U256} {data Q P10 W : ByteArray} {budget : Nat}
    (hdata : data = message.data) (hQ : Q.size = 37) (hP10 : P10.size = 10)
    (hW : W.size = 32) (hrest : rest.length ≤ 990)
    (hb : 51 + chainGas (digit (dShift dg 28)) ≤ budget) :
    Hoare fork (WotsPre message 0x20c4 (endWord data Q dg p 27)
        (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) (chainA Q 27) Q P10 W
        (ends data Q dg p 27) budget state substate returnData)
      (WotsPre message 0x20fe (endWord data Q dg p 28)
        (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) (chainA Q 28) Q P10 W (ends data Q dg p 28)
        (budget - (51 + chainGas (digit (dShift dg 28)))) state substate
        returnData) := by
  subst hdata
  have hA : ∀ i, (chainA Q i).size = 41 := fun i => by
    rw [ByteArray.size_append, hQ, size_memoryReadBytes (by rw [size_wordBytes]; omega)]
  unfold WotsPre
  refine Triple.seq (Grown.lift (cost := 4) (fun size gas hs hg => by
    sp_stepK
    sp_stepK
    exact Triple.of_imp fun _ h => h) (by omega)) ?_
  refine Triple.seq (storeEnd (pc := 0x20c8) (by sp_code) (by sp_code)
    (by rw [hA]; omega) (by omega) hP10 hW (by rw [size_ends]) (by unfold WOTS_TOP; omega)
    (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := 44) (fun size gas hs hg =>
    wots_seg_28 hfork hQ (by omega) (by omega) hg) (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := chainGas (digit (dShift dg 28)))
    (fun size gas hs hg => chain hfork (hA _) ?hF (by omega)
      (by simp only [List.length_cons]; omega) (valid_dest (by decide)) hg) (by omega)) ?_
  case hF =>
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> simp [Apart, hQ, hP10, hW]
  exact Triple.of_imp fun _ h => Grown.weaken h (fun f hf => hf) (Nat.le_refl _) (by omega)

/-- Round 29: the index of chain 29 at 0x25, then the call of the chain. -/
theorem wots_seg_29 (hfork : .shapella ≤ fork) {dg p ret : U256}
    {rest : List U256} {size : Nat} {Q P10 W E : ByteArray} {gas : Nat}
    (hQ : Q.size = 37) (hsize : 0xa0 ≤ size) (hrest : rest.length ≤ 1000)
    (hgas : 44 ≤ gas) :
    Hoare fork (Known CODE message 0x2103 (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) size
        [(0, chainA Q 28), (0, Q), (0x60, P10), (0x6a, W), (0x8a, E)] gas state
        substate returnData)
      (Known CODE message 0x375
        (dShift dg 29 :: cdWord message.data p (4 + 20 * 29) :: 0x2138 ::
          p :: 0x310 :: dg :: 0x2375 :: ret :: rest) size
        [(0, chainA Q 29), (0, Q), (0x60, P10), (0x6a, W), (0x8a, E)]
        (gas - 44) state substate returnData) := by
  iterate 13 sp_stepK [hQ]
  refine Triple.of_imp fun _ h => ?_
  have h1 := h.mono (fewer := [(0x25, wordBytes (indexWord 29)), (0, Q), (0x60, P10),
    (0x6a, W), (0x8a, E)]) (by simp [indexWord])
  have h2 := h1.readFacts (start := 0) (length := 41) (readFacts_chainA hQ)
  exact h2.mono (by simp)

/-- Round 29: the end of chain 28 is stored, then chain 29 runs. -/
theorem wots_round_29 (hfork : .shapella ≤ fork) {dg p ret : U256}
    {rest : List U256} {data Q P10 W : ByteArray} {budget : Nat}
    (hdata : data = message.data) (hQ : Q.size = 37) (hP10 : P10.size = 10)
    (hW : W.size = 32) (hrest : rest.length ≤ 990)
    (hb : 51 + chainGas (digit (dShift dg 29)) ≤ budget) :
    Hoare fork (WotsPre message 0x20fe (endWord data Q dg p 28)
        (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) (chainA Q 28) Q P10 W
        (ends data Q dg p 28) budget state substate returnData)
      (WotsPre message 0x2138 (endWord data Q dg p 29)
        (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) (chainA Q 29) Q P10 W (ends data Q dg p 29)
        (budget - (51 + chainGas (digit (dShift dg 29)))) state substate
        returnData) := by
  subst hdata
  have hA : ∀ i, (chainA Q i).size = 41 := fun i => by
    rw [ByteArray.size_append, hQ, size_memoryReadBytes (by rw [size_wordBytes]; omega)]
  unfold WotsPre
  refine Triple.seq (Grown.lift (cost := 4) (fun size gas hs hg => by
    sp_stepK
    sp_stepK
    exact Triple.of_imp fun _ h => h) (by omega)) ?_
  refine Triple.seq (storeEnd (pc := 0x2102) (by sp_code) (by sp_code)
    (by rw [hA]; omega) (by omega) hP10 hW (by rw [size_ends]) (by unfold WOTS_TOP; omega)
    (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := 44) (fun size gas hs hg =>
    wots_seg_29 hfork hQ (by omega) (by omega) hg) (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := chainGas (digit (dShift dg 29)))
    (fun size gas hs hg => chain hfork (hA _) ?hF (by omega)
      (by simp only [List.length_cons]; omega) (valid_dest (by decide)) hg) (by omega)) ?_
  case hF =>
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> simp [Apart, hQ, hP10, hW]
  exact Triple.of_imp fun _ h => Grown.weaken h (fun f hf => hf) (Nat.le_refl _) (by omega)

/-- Round 30: the index of chain 30 at 0x25, then the call of the chain. -/
theorem wots_seg_30 (hfork : .shapella ≤ fork) {dg p ret : U256}
    {rest : List U256} {size : Nat} {Q P10 W E : ByteArray} {gas : Nat}
    (hQ : Q.size = 37) (hsize : 0xa0 ≤ size) (hrest : rest.length ≤ 1000)
    (hgas : 44 ≤ gas) :
    Hoare fork (Known CODE message 0x213d (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) size
        [(0, chainA Q 29), (0, Q), (0x60, P10), (0x6a, W), (0x8a, E)] gas state
        substate returnData)
      (Known CODE message 0x375
        (dShift dg 30 :: cdWord message.data p (4 + 20 * 30) :: 0x2172 ::
          p :: 0x310 :: dg :: 0x2375 :: ret :: rest) size
        [(0, chainA Q 30), (0, Q), (0x60, P10), (0x6a, W), (0x8a, E)]
        (gas - 44) state substate returnData) := by
  iterate 13 sp_stepK [hQ]
  refine Triple.of_imp fun _ h => ?_
  have h1 := h.mono (fewer := [(0x25, wordBytes (indexWord 30)), (0, Q), (0x60, P10),
    (0x6a, W), (0x8a, E)]) (by simp [indexWord])
  have h2 := h1.readFacts (start := 0) (length := 41) (readFacts_chainA hQ)
  exact h2.mono (by simp)

/-- Round 30: the end of chain 29 is stored, then chain 30 runs. -/
theorem wots_round_30 (hfork : .shapella ≤ fork) {dg p ret : U256}
    {rest : List U256} {data Q P10 W : ByteArray} {budget : Nat}
    (hdata : data = message.data) (hQ : Q.size = 37) (hP10 : P10.size = 10)
    (hW : W.size = 32) (hrest : rest.length ≤ 990)
    (hb : 51 + chainGas (digit (dShift dg 30)) ≤ budget) :
    Hoare fork (WotsPre message 0x2138 (endWord data Q dg p 29)
        (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) (chainA Q 29) Q P10 W
        (ends data Q dg p 29) budget state substate returnData)
      (WotsPre message 0x2172 (endWord data Q dg p 30)
        (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) (chainA Q 30) Q P10 W (ends data Q dg p 30)
        (budget - (51 + chainGas (digit (dShift dg 30)))) state substate
        returnData) := by
  subst hdata
  have hA : ∀ i, (chainA Q i).size = 41 := fun i => by
    rw [ByteArray.size_append, hQ, size_memoryReadBytes (by rw [size_wordBytes]; omega)]
  unfold WotsPre
  refine Triple.seq (Grown.lift (cost := 4) (fun size gas hs hg => by
    sp_stepK
    sp_stepK
    exact Triple.of_imp fun _ h => h) (by omega)) ?_
  refine Triple.seq (storeEnd (pc := 0x213c) (by sp_code) (by sp_code)
    (by rw [hA]; omega) (by omega) hP10 hW (by rw [size_ends]) (by unfold WOTS_TOP; omega)
    (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := 44) (fun size gas hs hg =>
    wots_seg_30 hfork hQ (by omega) (by omega) hg) (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := chainGas (digit (dShift dg 30)))
    (fun size gas hs hg => chain hfork (hA _) ?hF (by omega)
      (by simp only [List.length_cons]; omega) (valid_dest (by decide)) hg) (by omega)) ?_
  case hF =>
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> simp [Apart, hQ, hP10, hW]
  exact Triple.of_imp fun _ h => Grown.weaken h (fun f hf => hf) (Nat.le_refl _) (by omega)

/-- Round 31: the index of chain 31 at 0x25, then the call of the chain. -/
theorem wots_seg_31 (hfork : .shapella ≤ fork) {dg p ret : U256}
    {rest : List U256} {size : Nat} {Q P10 W E : ByteArray} {gas : Nat}
    (hQ : Q.size = 37) (hsize : 0xa0 ≤ size) (hrest : rest.length ≤ 1000)
    (hgas : 44 ≤ gas) :
    Hoare fork (Known CODE message 0x2177 (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) size
        [(0, chainA Q 30), (0, Q), (0x60, P10), (0x6a, W), (0x8a, E)] gas state
        substate returnData)
      (Known CODE message 0x375
        (dShift dg 31 :: cdWord message.data p (4 + 20 * 31) :: 0x21ac ::
          p :: 0x310 :: dg :: 0x2375 :: ret :: rest) size
        [(0, chainA Q 31), (0, Q), (0x60, P10), (0x6a, W), (0x8a, E)]
        (gas - 44) state substate returnData) := by
  iterate 13 sp_stepK [hQ]
  refine Triple.of_imp fun _ h => ?_
  have h1 := h.mono (fewer := [(0x25, wordBytes (indexWord 31)), (0, Q), (0x60, P10),
    (0x6a, W), (0x8a, E)]) (by simp [indexWord])
  have h2 := h1.readFacts (start := 0) (length := 41) (readFacts_chainA hQ)
  exact h2.mono (by simp)

/-- Round 31: the end of chain 30 is stored, then chain 31 runs. -/
theorem wots_round_31 (hfork : .shapella ≤ fork) {dg p ret : U256}
    {rest : List U256} {data Q P10 W : ByteArray} {budget : Nat}
    (hdata : data = message.data) (hQ : Q.size = 37) (hP10 : P10.size = 10)
    (hW : W.size = 32) (hrest : rest.length ≤ 990)
    (hb : 51 + chainGas (digit (dShift dg 31)) ≤ budget) :
    Hoare fork (WotsPre message 0x2172 (endWord data Q dg p 30)
        (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) (chainA Q 30) Q P10 W
        (ends data Q dg p 30) budget state substate returnData)
      (WotsPre message 0x21ac (endWord data Q dg p 31)
        (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) (chainA Q 31) Q P10 W (ends data Q dg p 31)
        (budget - (51 + chainGas (digit (dShift dg 31)))) state substate
        returnData) := by
  subst hdata
  have hA : ∀ i, (chainA Q i).size = 41 := fun i => by
    rw [ByteArray.size_append, hQ, size_memoryReadBytes (by rw [size_wordBytes]; omega)]
  unfold WotsPre
  refine Triple.seq (Grown.lift (cost := 4) (fun size gas hs hg => by
    sp_stepK
    sp_stepK
    exact Triple.of_imp fun _ h => h) (by omega)) ?_
  refine Triple.seq (storeEnd (pc := 0x2176) (by sp_code) (by sp_code)
    (by rw [hA]; omega) (by omega) hP10 hW (by rw [size_ends]) (by unfold WOTS_TOP; omega)
    (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := 44) (fun size gas hs hg =>
    wots_seg_31 hfork hQ (by omega) (by omega) hg) (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := chainGas (digit (dShift dg 31)))
    (fun size gas hs hg => chain hfork (hA _) ?hF (by omega)
      (by simp only [List.length_cons]; omega) (valid_dest (by decide)) hg) (by omega)) ?_
  case hF =>
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> simp [Apart, hQ, hP10, hW]
  exact Triple.of_imp fun _ h => Grown.weaken h (fun f hf => hf) (Nat.le_refl _) (by omega)

/-- Round 32: the index of chain 32 at 0x25, then the call of the chain. -/
theorem wots_seg_32 (hfork : .shapella ≤ fork) {dg p ret : U256}
    {rest : List U256} {size : Nat} {Q P10 W E : ByteArray} {gas : Nat}
    (hQ : Q.size = 37) (hsize : 0xa0 ≤ size) (hrest : rest.length ≤ 1000)
    (hgas : 44 ≤ gas) :
    Hoare fork (Known CODE message 0x21b1 (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) size
        [(0, chainA Q 31), (0, Q), (0x60, P10), (0x6a, W), (0x8a, E)] gas state
        substate returnData)
      (Known CODE message 0x375
        (dShift dg 32 :: cdWord message.data p (4 + 20 * 32) :: 0x21e6 ::
          p :: 0x310 :: dg :: 0x2375 :: ret :: rest) size
        [(0, chainA Q 32), (0, Q), (0x60, P10), (0x6a, W), (0x8a, E)]
        (gas - 44) state substate returnData) := by
  iterate 13 sp_stepK [hQ]
  refine Triple.of_imp fun _ h => ?_
  have h1 := h.mono (fewer := [(0x25, wordBytes (indexWord 32)), (0, Q), (0x60, P10),
    (0x6a, W), (0x8a, E)]) (by simp [indexWord])
  have h2 := h1.readFacts (start := 0) (length := 41) (readFacts_chainA hQ)
  exact h2.mono (by simp)

/-- Round 32: the end of chain 31 is stored, then chain 32 runs. -/
theorem wots_round_32 (hfork : .shapella ≤ fork) {dg p ret : U256}
    {rest : List U256} {data Q P10 W : ByteArray} {budget : Nat}
    (hdata : data = message.data) (hQ : Q.size = 37) (hP10 : P10.size = 10)
    (hW : W.size = 32) (hrest : rest.length ≤ 990)
    (hb : 51 + chainGas (digit (dShift dg 32)) ≤ budget) :
    Hoare fork (WotsPre message 0x21ac (endWord data Q dg p 31)
        (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) (chainA Q 31) Q P10 W
        (ends data Q dg p 31) budget state substate returnData)
      (WotsPre message 0x21e6 (endWord data Q dg p 32)
        (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) (chainA Q 32) Q P10 W (ends data Q dg p 32)
        (budget - (51 + chainGas (digit (dShift dg 32)))) state substate
        returnData) := by
  subst hdata
  have hA : ∀ i, (chainA Q i).size = 41 := fun i => by
    rw [ByteArray.size_append, hQ, size_memoryReadBytes (by rw [size_wordBytes]; omega)]
  unfold WotsPre
  refine Triple.seq (Grown.lift (cost := 4) (fun size gas hs hg => by
    sp_stepK
    sp_stepK
    exact Triple.of_imp fun _ h => h) (by omega)) ?_
  refine Triple.seq (storeEnd (pc := 0x21b0) (by sp_code) (by sp_code)
    (by rw [hA]; omega) (by omega) hP10 hW (by rw [size_ends]) (by unfold WOTS_TOP; omega)
    (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := 44) (fun size gas hs hg =>
    wots_seg_32 hfork hQ (by omega) (by omega) hg) (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := chainGas (digit (dShift dg 32)))
    (fun size gas hs hg => chain hfork (hA _) ?hF (by omega)
      (by simp only [List.length_cons]; omega) (valid_dest (by decide)) hg) (by omega)) ?_
  case hF =>
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> simp [Apart, hQ, hP10, hW]
  exact Triple.of_imp fun _ h => Grown.weaken h (fun f hf => hf) (Nat.le_refl _) (by omega)

/-- Round 33: the index of chain 33 at 0x25, then the call of the chain. -/
theorem wots_seg_33 (hfork : .shapella ≤ fork) {dg p ret : U256}
    {rest : List U256} {size : Nat} {Q P10 W E : ByteArray} {gas : Nat}
    (hQ : Q.size = 37) (hsize : 0xa0 ≤ size) (hrest : rest.length ≤ 1000)
    (hgas : 44 ≤ gas) :
    Hoare fork (Known CODE message 0x21eb (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) size
        [(0, chainA Q 32), (0, Q), (0x60, P10), (0x6a, W), (0x8a, E)] gas state
        substate returnData)
      (Known CODE message 0x375
        (dShift dg 33 :: cdWord message.data p (4 + 20 * 33) :: 0x2220 ::
          p :: 0x310 :: dg :: 0x2375 :: ret :: rest) size
        [(0, chainA Q 33), (0, Q), (0x60, P10), (0x6a, W), (0x8a, E)]
        (gas - 44) state substate returnData) := by
  iterate 13 sp_stepK [hQ]
  refine Triple.of_imp fun _ h => ?_
  have h1 := h.mono (fewer := [(0x25, wordBytes (indexWord 33)), (0, Q), (0x60, P10),
    (0x6a, W), (0x8a, E)]) (by simp [indexWord])
  have h2 := h1.readFacts (start := 0) (length := 41) (readFacts_chainA hQ)
  exact h2.mono (by simp)

/-- Round 33: the end of chain 32 is stored, then chain 33 runs. -/
theorem wots_round_33 (hfork : .shapella ≤ fork) {dg p ret : U256}
    {rest : List U256} {data Q P10 W : ByteArray} {budget : Nat}
    (hdata : data = message.data) (hQ : Q.size = 37) (hP10 : P10.size = 10)
    (hW : W.size = 32) (hrest : rest.length ≤ 990)
    (hb : 51 + chainGas (digit (dShift dg 33)) ≤ budget) :
    Hoare fork (WotsPre message 0x21e6 (endWord data Q dg p 32)
        (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) (chainA Q 32) Q P10 W
        (ends data Q dg p 32) budget state substate returnData)
      (WotsPre message 0x2220 (endWord data Q dg p 33)
        (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) (chainA Q 33) Q P10 W (ends data Q dg p 33)
        (budget - (51 + chainGas (digit (dShift dg 33)))) state substate
        returnData) := by
  subst hdata
  have hA : ∀ i, (chainA Q i).size = 41 := fun i => by
    rw [ByteArray.size_append, hQ, size_memoryReadBytes (by rw [size_wordBytes]; omega)]
  unfold WotsPre
  refine Triple.seq (Grown.lift (cost := 4) (fun size gas hs hg => by
    sp_stepK
    sp_stepK
    exact Triple.of_imp fun _ h => h) (by omega)) ?_
  refine Triple.seq (storeEnd (pc := 0x21ea) (by sp_code) (by sp_code)
    (by rw [hA]; omega) (by omega) hP10 hW (by rw [size_ends]) (by unfold WOTS_TOP; omega)
    (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := 44) (fun size gas hs hg =>
    wots_seg_33 hfork hQ (by omega) (by omega) hg) (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := chainGas (digit (dShift dg 33)))
    (fun size gas hs hg => chain hfork (hA _) ?hF (by omega)
      (by simp only [List.length_cons]; omega) (valid_dest (by decide)) hg) (by omega)) ?_
  case hF =>
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> simp [Apart, hQ, hP10, hW]
  exact Triple.of_imp fun _ h => Grown.weaken h (fun f hf => hf) (Nat.le_refl _) (by omega)

/-- Round 34: the index of chain 34 at 0x25, then the call of the chain. -/
theorem wots_seg_34 (hfork : .shapella ≤ fork) {dg p ret : U256}
    {rest : List U256} {size : Nat} {Q P10 W E : ByteArray} {gas : Nat}
    (hQ : Q.size = 37) (hsize : 0xa0 ≤ size) (hrest : rest.length ≤ 1000)
    (hgas : 44 ≤ gas) :
    Hoare fork (Known CODE message 0x2225 (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) size
        [(0, chainA Q 33), (0, Q), (0x60, P10), (0x6a, W), (0x8a, E)] gas state
        substate returnData)
      (Known CODE message 0x375
        (dShift dg 34 :: cdWord message.data p (4 + 20 * 34) :: 0x225a ::
          p :: 0x310 :: dg :: 0x2375 :: ret :: rest) size
        [(0, chainA Q 34), (0, Q), (0x60, P10), (0x6a, W), (0x8a, E)]
        (gas - 44) state substate returnData) := by
  iterate 13 sp_stepK [hQ]
  refine Triple.of_imp fun _ h => ?_
  have h1 := h.mono (fewer := [(0x25, wordBytes (indexWord 34)), (0, Q), (0x60, P10),
    (0x6a, W), (0x8a, E)]) (by simp [indexWord])
  have h2 := h1.readFacts (start := 0) (length := 41) (readFacts_chainA hQ)
  exact h2.mono (by simp)

/-- Round 34: the end of chain 33 is stored, then chain 34 runs. -/
theorem wots_round_34 (hfork : .shapella ≤ fork) {dg p ret : U256}
    {rest : List U256} {data Q P10 W : ByteArray} {budget : Nat}
    (hdata : data = message.data) (hQ : Q.size = 37) (hP10 : P10.size = 10)
    (hW : W.size = 32) (hrest : rest.length ≤ 990)
    (hb : 51 + chainGas (digit (dShift dg 34)) ≤ budget) :
    Hoare fork (WotsPre message 0x2220 (endWord data Q dg p 33)
        (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) (chainA Q 33) Q P10 W
        (ends data Q dg p 33) budget state substate returnData)
      (WotsPre message 0x225a (endWord data Q dg p 34)
        (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) (chainA Q 34) Q P10 W (ends data Q dg p 34)
        (budget - (51 + chainGas (digit (dShift dg 34)))) state substate
        returnData) := by
  subst hdata
  have hA : ∀ i, (chainA Q i).size = 41 := fun i => by
    rw [ByteArray.size_append, hQ, size_memoryReadBytes (by rw [size_wordBytes]; omega)]
  unfold WotsPre
  refine Triple.seq (Grown.lift (cost := 4) (fun size gas hs hg => by
    sp_stepK
    sp_stepK
    exact Triple.of_imp fun _ h => h) (by omega)) ?_
  refine Triple.seq (storeEnd (pc := 0x2224) (by sp_code) (by sp_code)
    (by rw [hA]; omega) (by omega) hP10 hW (by rw [size_ends]) (by unfold WOTS_TOP; omega)
    (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := 44) (fun size gas hs hg =>
    wots_seg_34 hfork hQ (by omega) (by omega) hg) (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := chainGas (digit (dShift dg 34)))
    (fun size gas hs hg => chain hfork (hA _) ?hF (by omega)
      (by simp only [List.length_cons]; omega) (valid_dest (by decide)) hg) (by omega)) ?_
  case hF =>
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> simp [Apart, hQ, hP10, hW]
  exact Triple.of_imp fun _ h => Grown.weaken h (fun f hf => hf) (Nat.le_refl _) (by omega)

/-- Round 35: the index of chain 35 at 0x25, then the call of the chain. -/
theorem wots_seg_35 (hfork : .shapella ≤ fork) {dg p ret : U256}
    {rest : List U256} {size : Nat} {Q P10 W E : ByteArray} {gas : Nat}
    (hQ : Q.size = 37) (hsize : 0xa0 ≤ size) (hrest : rest.length ≤ 1000)
    (hgas : 44 ≤ gas) :
    Hoare fork (Known CODE message 0x225f (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) size
        [(0, chainA Q 34), (0, Q), (0x60, P10), (0x6a, W), (0x8a, E)] gas state
        substate returnData)
      (Known CODE message 0x375
        (dShift dg 35 :: cdWord message.data p (4 + 20 * 35) :: 0x2294 ::
          p :: 0x310 :: dg :: 0x2375 :: ret :: rest) size
        [(0, chainA Q 35), (0, Q), (0x60, P10), (0x6a, W), (0x8a, E)]
        (gas - 44) state substate returnData) := by
  iterate 13 sp_stepK [hQ]
  refine Triple.of_imp fun _ h => ?_
  have h1 := h.mono (fewer := [(0x25, wordBytes (indexWord 35)), (0, Q), (0x60, P10),
    (0x6a, W), (0x8a, E)]) (by simp [indexWord])
  have h2 := h1.readFacts (start := 0) (length := 41) (readFacts_chainA hQ)
  exact h2.mono (by simp)

/-- Round 35: the end of chain 34 is stored, then chain 35 runs. -/
theorem wots_round_35 (hfork : .shapella ≤ fork) {dg p ret : U256}
    {rest : List U256} {data Q P10 W : ByteArray} {budget : Nat}
    (hdata : data = message.data) (hQ : Q.size = 37) (hP10 : P10.size = 10)
    (hW : W.size = 32) (hrest : rest.length ≤ 990)
    (hb : 51 + chainGas (digit (dShift dg 35)) ≤ budget) :
    Hoare fork (WotsPre message 0x225a (endWord data Q dg p 34)
        (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) (chainA Q 34) Q P10 W
        (ends data Q dg p 34) budget state substate returnData)
      (WotsPre message 0x2294 (endWord data Q dg p 35)
        (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) (chainA Q 35) Q P10 W (ends data Q dg p 35)
        (budget - (51 + chainGas (digit (dShift dg 35)))) state substate
        returnData) := by
  subst hdata
  have hA : ∀ i, (chainA Q i).size = 41 := fun i => by
    rw [ByteArray.size_append, hQ, size_memoryReadBytes (by rw [size_wordBytes]; omega)]
  unfold WotsPre
  refine Triple.seq (Grown.lift (cost := 4) (fun size gas hs hg => by
    sp_stepK
    sp_stepK
    exact Triple.of_imp fun _ h => h) (by omega)) ?_
  refine Triple.seq (storeEnd (pc := 0x225e) (by sp_code) (by sp_code)
    (by rw [hA]; omega) (by omega) hP10 hW (by rw [size_ends]) (by unfold WOTS_TOP; omega)
    (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := 44) (fun size gas hs hg =>
    wots_seg_35 hfork hQ (by omega) (by omega) hg) (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := chainGas (digit (dShift dg 35)))
    (fun size gas hs hg => chain hfork (hA _) ?hF (by omega)
      (by simp only [List.length_cons]; omega) (valid_dest (by decide)) hg) (by omega)) ?_
  case hF =>
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> simp [Apart, hQ, hP10, hW]
  exact Triple.of_imp fun _ h => Grown.weaken h (fun f hf => hf) (Nat.le_refl _) (by omega)

/-- Round 36: the index of chain 36 at 0x25, then the call of the chain. -/
theorem wots_seg_36 (hfork : .shapella ≤ fork) {dg p ret : U256}
    {rest : List U256} {size : Nat} {Q P10 W E : ByteArray} {gas : Nat}
    (hQ : Q.size = 37) (hsize : 0xa0 ≤ size) (hrest : rest.length ≤ 1000)
    (hgas : 44 ≤ gas) :
    Hoare fork (Known CODE message 0x2299 (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) size
        [(0, chainA Q 35), (0, Q), (0x60, P10), (0x6a, W), (0x8a, E)] gas state
        substate returnData)
      (Known CODE message 0x375
        (dShift dg 36 :: cdWord message.data p (4 + 20 * 36) :: 0x22ce ::
          p :: 0x310 :: dg :: 0x2375 :: ret :: rest) size
        [(0, chainA Q 36), (0, Q), (0x60, P10), (0x6a, W), (0x8a, E)]
        (gas - 44) state substate returnData) := by
  iterate 13 sp_stepK [hQ]
  refine Triple.of_imp fun _ h => ?_
  have h1 := h.mono (fewer := [(0x25, wordBytes (indexWord 36)), (0, Q), (0x60, P10),
    (0x6a, W), (0x8a, E)]) (by simp [indexWord])
  have h2 := h1.readFacts (start := 0) (length := 41) (readFacts_chainA hQ)
  exact h2.mono (by simp)

/-- Round 36: the end of chain 35 is stored, then chain 36 runs. -/
theorem wots_round_36 (hfork : .shapella ≤ fork) {dg p ret : U256}
    {rest : List U256} {data Q P10 W : ByteArray} {budget : Nat}
    (hdata : data = message.data) (hQ : Q.size = 37) (hP10 : P10.size = 10)
    (hW : W.size = 32) (hrest : rest.length ≤ 990)
    (hb : 51 + chainGas (digit (dShift dg 36)) ≤ budget) :
    Hoare fork (WotsPre message 0x2294 (endWord data Q dg p 35)
        (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) (chainA Q 35) Q P10 W
        (ends data Q dg p 35) budget state substate returnData)
      (WotsPre message 0x22ce (endWord data Q dg p 36)
        (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) (chainA Q 36) Q P10 W (ends data Q dg p 36)
        (budget - (51 + chainGas (digit (dShift dg 36)))) state substate
        returnData) := by
  subst hdata
  have hA : ∀ i, (chainA Q i).size = 41 := fun i => by
    rw [ByteArray.size_append, hQ, size_memoryReadBytes (by rw [size_wordBytes]; omega)]
  unfold WotsPre
  refine Triple.seq (Grown.lift (cost := 4) (fun size gas hs hg => by
    sp_stepK
    sp_stepK
    exact Triple.of_imp fun _ h => h) (by omega)) ?_
  refine Triple.seq (storeEnd (pc := 0x2298) (by sp_code) (by sp_code)
    (by rw [hA]; omega) (by omega) hP10 hW (by rw [size_ends]) (by unfold WOTS_TOP; omega)
    (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := 44) (fun size gas hs hg =>
    wots_seg_36 hfork hQ (by omega) (by omega) hg) (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := chainGas (digit (dShift dg 36)))
    (fun size gas hs hg => chain hfork (hA _) ?hF (by omega)
      (by simp only [List.length_cons]; omega) (valid_dest (by decide)) hg) (by omega)) ?_
  case hF =>
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> simp [Apart, hQ, hP10, hW]
  exact Triple.of_imp fun _ h => Grown.weaken h (fun f hf => hf) (Nat.le_refl _) (by omega)

/-- Round 37: the index of chain 37 at 0x25, then the call of the chain. -/
theorem wots_seg_37 (hfork : .shapella ≤ fork) {dg p ret : U256}
    {rest : List U256} {size : Nat} {Q P10 W E : ByteArray} {gas : Nat}
    (hQ : Q.size = 37) (hsize : 0xa0 ≤ size) (hrest : rest.length ≤ 1000)
    (hgas : 44 ≤ gas) :
    Hoare fork (Known CODE message 0x22d3 (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) size
        [(0, chainA Q 36), (0, Q), (0x60, P10), (0x6a, W), (0x8a, E)] gas state
        substate returnData)
      (Known CODE message 0x375
        (dShift dg 37 :: cdWord message.data p (4 + 20 * 37) :: 0x2308 ::
          p :: 0x310 :: dg :: 0x2375 :: ret :: rest) size
        [(0, chainA Q 37), (0, Q), (0x60, P10), (0x6a, W), (0x8a, E)]
        (gas - 44) state substate returnData) := by
  iterate 13 sp_stepK [hQ]
  refine Triple.of_imp fun _ h => ?_
  have h1 := h.mono (fewer := [(0x25, wordBytes (indexWord 37)), (0, Q), (0x60, P10),
    (0x6a, W), (0x8a, E)]) (by simp [indexWord])
  have h2 := h1.readFacts (start := 0) (length := 41) (readFacts_chainA hQ)
  exact h2.mono (by simp)

/-- Round 37: the end of chain 36 is stored, then chain 37 runs. -/
theorem wots_round_37 (hfork : .shapella ≤ fork) {dg p ret : U256}
    {rest : List U256} {data Q P10 W : ByteArray} {budget : Nat}
    (hdata : data = message.data) (hQ : Q.size = 37) (hP10 : P10.size = 10)
    (hW : W.size = 32) (hrest : rest.length ≤ 990)
    (hb : 51 + chainGas (digit (dShift dg 37)) ≤ budget) :
    Hoare fork (WotsPre message 0x22ce (endWord data Q dg p 36)
        (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) (chainA Q 36) Q P10 W
        (ends data Q dg p 36) budget state substate returnData)
      (WotsPre message 0x2308 (endWord data Q dg p 37)
        (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) (chainA Q 37) Q P10 W (ends data Q dg p 37)
        (budget - (51 + chainGas (digit (dShift dg 37)))) state substate
        returnData) := by
  subst hdata
  have hA : ∀ i, (chainA Q i).size = 41 := fun i => by
    rw [ByteArray.size_append, hQ, size_memoryReadBytes (by rw [size_wordBytes]; omega)]
  unfold WotsPre
  refine Triple.seq (Grown.lift (cost := 4) (fun size gas hs hg => by
    sp_stepK
    sp_stepK
    exact Triple.of_imp fun _ h => h) (by omega)) ?_
  refine Triple.seq (storeEnd (pc := 0x22d2) (by sp_code) (by sp_code)
    (by rw [hA]; omega) (by omega) hP10 hW (by rw [size_ends]) (by unfold WOTS_TOP; omega)
    (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := 44) (fun size gas hs hg =>
    wots_seg_37 hfork hQ (by omega) (by omega) hg) (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := chainGas (digit (dShift dg 37)))
    (fun size gas hs hg => chain hfork (hA _) ?hF (by omega)
      (by simp only [List.length_cons]; omega) (valid_dest (by decide)) hg) (by omega)) ?_
  case hF =>
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> simp [Apart, hQ, hP10, hW]
  exact Triple.of_imp fun _ h => Grown.weaken h (fun f hf => hf) (Nat.le_refl _) (by omega)

/-- Round 38: the index of chain 38 at 0x25, then the call of the chain. -/
theorem wots_seg_38 (hfork : .shapella ≤ fork) {dg p ret : U256}
    {rest : List U256} {size : Nat} {Q P10 W E : ByteArray} {gas : Nat}
    (hQ : Q.size = 37) (hsize : 0xa0 ≤ size) (hrest : rest.length ≤ 1000)
    (hgas : 44 ≤ gas) :
    Hoare fork (Known CODE message 0x230d (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) size
        [(0, chainA Q 37), (0, Q), (0x60, P10), (0x6a, W), (0x8a, E)] gas state
        substate returnData)
      (Known CODE message 0x375
        (dShift dg 38 :: cdWord message.data p (4 + 20 * 38) :: 0x2342 ::
          p :: 0x310 :: dg :: 0x2375 :: ret :: rest) size
        [(0, chainA Q 38), (0, Q), (0x60, P10), (0x6a, W), (0x8a, E)]
        (gas - 44) state substate returnData) := by
  iterate 13 sp_stepK [hQ]
  refine Triple.of_imp fun _ h => ?_
  have h1 := h.mono (fewer := [(0x25, wordBytes (indexWord 38)), (0, Q), (0x60, P10),
    (0x6a, W), (0x8a, E)]) (by simp [indexWord])
  have h2 := h1.readFacts (start := 0) (length := 41) (readFacts_chainA hQ)
  exact h2.mono (by simp)

/-- Round 38: the end of chain 37 is stored, then chain 38 runs. -/
theorem wots_round_38 (hfork : .shapella ≤ fork) {dg p ret : U256}
    {rest : List U256} {data Q P10 W : ByteArray} {budget : Nat}
    (hdata : data = message.data) (hQ : Q.size = 37) (hP10 : P10.size = 10)
    (hW : W.size = 32) (hrest : rest.length ≤ 990)
    (hb : 51 + chainGas (digit (dShift dg 38)) ≤ budget) :
    Hoare fork (WotsPre message 0x2308 (endWord data Q dg p 37)
        (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) (chainA Q 37) Q P10 W
        (ends data Q dg p 37) budget state substate returnData)
      (WotsPre message 0x2342 (endWord data Q dg p 38)
        (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) (chainA Q 38) Q P10 W (ends data Q dg p 38)
        (budget - (51 + chainGas (digit (dShift dg 38)))) state substate
        returnData) := by
  subst hdata
  have hA : ∀ i, (chainA Q i).size = 41 := fun i => by
    rw [ByteArray.size_append, hQ, size_memoryReadBytes (by rw [size_wordBytes]; omega)]
  unfold WotsPre
  refine Triple.seq (Grown.lift (cost := 4) (fun size gas hs hg => by
    sp_stepK
    sp_stepK
    exact Triple.of_imp fun _ h => h) (by omega)) ?_
  refine Triple.seq (storeEnd (pc := 0x230c) (by sp_code) (by sp_code)
    (by rw [hA]; omega) (by omega) hP10 hW (by rw [size_ends]) (by unfold WOTS_TOP; omega)
    (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := 44) (fun size gas hs hg =>
    wots_seg_38 hfork hQ (by omega) (by omega) hg) (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := chainGas (digit (dShift dg 38)))
    (fun size gas hs hg => chain hfork (hA _) ?hF (by omega)
      (by simp only [List.length_cons]; omega) (valid_dest (by decide)) hg) (by omega)) ?_
  case hF =>
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> simp [Apart, hQ, hP10, hW]
  exact Triple.of_imp fun _ h => Grown.weaken h (fun f hf => hf) (Nat.le_refl _) (by omega)

/-- Round 39: the index of chain 39 at 0x25, then the call of the chain. -/
theorem wots_seg_39 (hfork : .shapella ≤ fork) {dg p ret : U256}
    {rest : List U256} {size : Nat} {Q P10 W E : ByteArray} {gas : Nat}
    (hQ : Q.size = 37) (hsize : 0xa0 ≤ size) (hrest : rest.length ≤ 1000)
    (hgas : 35 ≤ gas) :
    Hoare fork (Known CODE message 0x2347 (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) size
        [(0, chainA Q 38), (0, Q), (0x60, P10), (0x6a, W), (0x8a, E)] gas state
        substate returnData)
      (Known CODE message 0x375
        (dShift dg 39 :: cdWord message.data p (4 + 20 * 39) :: 0x2375 ::
          ret :: rest) size
        [(0, chainA Q 39), (0, Q), (0x60, P10), (0x6a, W), (0x8a, E)]
        (gas - 35) state substate returnData) := by
  iterate 10 sp_stepK [hQ]
  refine Triple.of_imp fun _ h => ?_
  have h1 := h.mono (fewer := [(0x25, wordBytes (indexWord 39)), (0, Q), (0x60, P10),
    (0x6a, W), (0x8a, E)]) (by simp [indexWord])
  have h2 := h1.readFacts (start := 0) (length := 41) (readFacts_chainA hQ)
  exact h2.mono (by simp)

/-- Round 39: the end of chain 38 is stored, then chain 39 runs. -/
theorem wots_round_39 (hfork : .shapella ≤ fork) {dg p ret : U256}
    {rest : List U256} {data Q P10 W : ByteArray} {budget : Nat}
    (hdata : data = message.data) (hQ : Q.size = 37) (hP10 : P10.size = 10)
    (hW : W.size = 32) (hrest : rest.length ≤ 990)
    (hb : 42 + chainGas (digit (dShift dg 39)) ≤ budget) :
    Hoare fork (WotsPre message 0x2342 (endWord data Q dg p 38)
        (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) (chainA Q 38) Q P10 W
        (ends data Q dg p 38) budget state substate returnData)
      (WotsPre message 0x2375 (endWord data Q dg p 39)
        (ret :: rest) (chainA Q 39) Q P10 W (ends data Q dg p 39)
        (budget - (42 + chainGas (digit (dShift dg 39)))) state substate
        returnData) := by
  subst hdata
  have hA : ∀ i, (chainA Q i).size = 41 := fun i => by
    rw [ByteArray.size_append, hQ, size_memoryReadBytes (by rw [size_wordBytes]; omega)]
  unfold WotsPre
  refine Triple.seq (Grown.lift (cost := 4) (fun size gas hs hg => by
    sp_stepK
    sp_stepK
    exact Triple.of_imp fun _ h => h) (by omega)) ?_
  refine Triple.seq (storeEnd (pc := 0x2346) (by sp_code) (by sp_code)
    (by rw [hA]; omega) (by omega) hP10 hW (by rw [size_ends]) (by unfold WOTS_TOP; omega)
    (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := 35) (fun size gas hs hg =>
    wots_seg_39 hfork hQ (by omega) (by omega) hg) (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := chainGas (digit (dShift dg 39)))
    (fun size gas hs hg => chain hfork (hA _) ?hF (by omega)
      (by simp only [List.length_cons]; omega) (valid_dest (by decide)) hg) (by omega)) ?_
  case hF =>
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> simp [Apart, hQ, hP10, hW]
  exact Triple.of_imp fun _ h => Grown.weaken h (fun f hf => hf) (Nat.le_refl _) (by omega)

end LeanSphincsFv
