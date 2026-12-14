module

public import LeanSphincsFv.Wots.Round

/-!
# The rounds 1 to 20 of the one-time key subroutine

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

/-- Round 1: the index of chain 1 at 0x25, then the call of the chain. -/
theorem wots_seg_1 (hfork : .shapella ≤ fork) {dg p ret : U256}
    {rest : List U256} {size : Nat} {Q P10 W E : ByteArray} {gas : Nat}
    (hQ : Q.size = 37) (hsize : 0xa0 ≤ size) (hrest : rest.length ≤ 1000)
    (hgas : 44 ≤ gas) :
    Hoare fork (Known CODE message 0x1abc (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) size
        [(0, chainA Q 0), (0, Q), (0x60, P10), (0x6a, W), (0x8a, E)] gas state
        substate returnData)
      (Known CODE message 0x375
        (dShift dg 1 :: cdWord message.data p (4 + 20 * 1) :: 0x1af0 ::
          p :: 0x310 :: dg :: 0x2375 :: ret :: rest) size
        [(0, chainA Q 1), (0, Q), (0x60, P10), (0x6a, W), (0x8a, E)]
        (gas - 44) state substate returnData) := by
  iterate 13 sp_stepK [hQ]
  refine Triple.of_imp fun _ h => ?_
  have h1 := h.mono (fewer := [(0x25, wordBytes (indexWord 1)), (0, Q), (0x60, P10),
    (0x6a, W), (0x8a, E)]) (by simp [indexWord])
  have h2 := h1.readFacts (start := 0) (length := 41) (readFacts_chainA hQ)
  exact h2.mono (by simp)

/-- Round 1: the end of chain 0 is stored, then chain 1 runs. -/
theorem wots_round_1 (hfork : .shapella ≤ fork) {dg p ret : U256}
    {rest : List U256} {data Q P10 W : ByteArray} {budget : Nat}
    (hdata : data = message.data) (hQ : Q.size = 37) (hP10 : P10.size = 10)
    (hW : W.size = 32) (hrest : rest.length ≤ 990)
    (hb : 51 + chainGas (digit (dShift dg 1)) ≤ budget) :
    Hoare fork (WotsPre message 0x1ab8 (endWord data Q dg p 0)
        (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) (chainA Q 0) Q P10 W
        (ends data Q dg p 0) budget state substate returnData)
      (WotsPre message 0x1af0 (endWord data Q dg p 1)
        (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) (chainA Q 1) Q P10 W (ends data Q dg p 1)
        (budget - (51 + chainGas (digit (dShift dg 1)))) state substate
        returnData) := by
  subst hdata
  have hA : ∀ i, (chainA Q i).size = 41 := fun i => by
    rw [ByteArray.size_append, hQ, size_memoryReadBytes (by rw [size_wordBytes]; omega)]
  unfold WotsPre
  refine Triple.seq (Grown.lift (cost := 4) (fun size gas hs hg => by
    sp_stepK
    sp_stepK
    exact Triple.of_imp fun _ h => h) (by omega)) ?_
  refine Triple.seq (storeEnd (pc := 0x1abb) (by sp_code) (by sp_code)
    (by rw [hA]; omega) (by omega) hP10 hW (by rw [size_ends]) (by unfold WOTS_TOP; omega)
    (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := 44) (fun size gas hs hg =>
    wots_seg_1 hfork hQ (by omega) (by omega) hg) (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := chainGas (digit (dShift dg 1)))
    (fun size gas hs hg => chain hfork (hA _) ?hF (by omega)
      (by simp only [List.length_cons]; omega) (valid_dest (by decide)) hg) (by omega)) ?_
  case hF =>
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> simp [Apart, hQ, hP10, hW]
  exact Triple.of_imp fun _ h => Grown.weaken h (fun f hf => hf) (Nat.le_refl _) (by omega)

/-- Round 2: the index of chain 2 at 0x25, then the call of the chain. -/
theorem wots_seg_2 (hfork : .shapella ≤ fork) {dg p ret : U256}
    {rest : List U256} {size : Nat} {Q P10 W E : ByteArray} {gas : Nat}
    (hQ : Q.size = 37) (hsize : 0xa0 ≤ size) (hrest : rest.length ≤ 1000)
    (hgas : 44 ≤ gas) :
    Hoare fork (Known CODE message 0x1af4 (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) size
        [(0, chainA Q 1), (0, Q), (0x60, P10), (0x6a, W), (0x8a, E)] gas state
        substate returnData)
      (Known CODE message 0x375
        (dShift dg 2 :: cdWord message.data p (4 + 20 * 2) :: 0x1b28 ::
          p :: 0x310 :: dg :: 0x2375 :: ret :: rest) size
        [(0, chainA Q 2), (0, Q), (0x60, P10), (0x6a, W), (0x8a, E)]
        (gas - 44) state substate returnData) := by
  iterate 13 sp_stepK [hQ]
  refine Triple.of_imp fun _ h => ?_
  have h1 := h.mono (fewer := [(0x25, wordBytes (indexWord 2)), (0, Q), (0x60, P10),
    (0x6a, W), (0x8a, E)]) (by simp [indexWord])
  have h2 := h1.readFacts (start := 0) (length := 41) (readFacts_chainA hQ)
  exact h2.mono (by simp)

/-- Round 2: the end of chain 1 is stored, then chain 2 runs. -/
theorem wots_round_2 (hfork : .shapella ≤ fork) {dg p ret : U256}
    {rest : List U256} {data Q P10 W : ByteArray} {budget : Nat}
    (hdata : data = message.data) (hQ : Q.size = 37) (hP10 : P10.size = 10)
    (hW : W.size = 32) (hrest : rest.length ≤ 990)
    (hb : 51 + chainGas (digit (dShift dg 2)) ≤ budget) :
    Hoare fork (WotsPre message 0x1af0 (endWord data Q dg p 1)
        (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) (chainA Q 1) Q P10 W
        (ends data Q dg p 1) budget state substate returnData)
      (WotsPre message 0x1b28 (endWord data Q dg p 2)
        (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) (chainA Q 2) Q P10 W (ends data Q dg p 2)
        (budget - (51 + chainGas (digit (dShift dg 2)))) state substate
        returnData) := by
  subst hdata
  have hA : ∀ i, (chainA Q i).size = 41 := fun i => by
    rw [ByteArray.size_append, hQ, size_memoryReadBytes (by rw [size_wordBytes]; omega)]
  unfold WotsPre
  refine Triple.seq (Grown.lift (cost := 4) (fun size gas hs hg => by
    sp_stepK
    sp_stepK
    exact Triple.of_imp fun _ h => h) (by omega)) ?_
  refine Triple.seq (storeEnd (pc := 0x1af3) (by sp_code) (by sp_code)
    (by rw [hA]; omega) (by omega) hP10 hW (by rw [size_ends]) (by unfold WOTS_TOP; omega)
    (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := 44) (fun size gas hs hg =>
    wots_seg_2 hfork hQ (by omega) (by omega) hg) (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := chainGas (digit (dShift dg 2)))
    (fun size gas hs hg => chain hfork (hA _) ?hF (by omega)
      (by simp only [List.length_cons]; omega) (valid_dest (by decide)) hg) (by omega)) ?_
  case hF =>
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> simp [Apart, hQ, hP10, hW]
  exact Triple.of_imp fun _ h => Grown.weaken h (fun f hf => hf) (Nat.le_refl _) (by omega)

/-- Round 3: the index of chain 3 at 0x25, then the call of the chain. -/
theorem wots_seg_3 (hfork : .shapella ≤ fork) {dg p ret : U256}
    {rest : List U256} {size : Nat} {Q P10 W E : ByteArray} {gas : Nat}
    (hQ : Q.size = 37) (hsize : 0xa0 ≤ size) (hrest : rest.length ≤ 1000)
    (hgas : 44 ≤ gas) :
    Hoare fork (Known CODE message 0x1b2c (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) size
        [(0, chainA Q 2), (0, Q), (0x60, P10), (0x6a, W), (0x8a, E)] gas state
        substate returnData)
      (Known CODE message 0x375
        (dShift dg 3 :: cdWord message.data p (4 + 20 * 3) :: 0x1b60 ::
          p :: 0x310 :: dg :: 0x2375 :: ret :: rest) size
        [(0, chainA Q 3), (0, Q), (0x60, P10), (0x6a, W), (0x8a, E)]
        (gas - 44) state substate returnData) := by
  iterate 13 sp_stepK [hQ]
  refine Triple.of_imp fun _ h => ?_
  have h1 := h.mono (fewer := [(0x25, wordBytes (indexWord 3)), (0, Q), (0x60, P10),
    (0x6a, W), (0x8a, E)]) (by simp [indexWord])
  have h2 := h1.readFacts (start := 0) (length := 41) (readFacts_chainA hQ)
  exact h2.mono (by simp)

/-- Round 3: the end of chain 2 is stored, then chain 3 runs. -/
theorem wots_round_3 (hfork : .shapella ≤ fork) {dg p ret : U256}
    {rest : List U256} {data Q P10 W : ByteArray} {budget : Nat}
    (hdata : data = message.data) (hQ : Q.size = 37) (hP10 : P10.size = 10)
    (hW : W.size = 32) (hrest : rest.length ≤ 990)
    (hb : 51 + chainGas (digit (dShift dg 3)) ≤ budget) :
    Hoare fork (WotsPre message 0x1b28 (endWord data Q dg p 2)
        (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) (chainA Q 2) Q P10 W
        (ends data Q dg p 2) budget state substate returnData)
      (WotsPre message 0x1b60 (endWord data Q dg p 3)
        (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) (chainA Q 3) Q P10 W (ends data Q dg p 3)
        (budget - (51 + chainGas (digit (dShift dg 3)))) state substate
        returnData) := by
  subst hdata
  have hA : ∀ i, (chainA Q i).size = 41 := fun i => by
    rw [ByteArray.size_append, hQ, size_memoryReadBytes (by rw [size_wordBytes]; omega)]
  unfold WotsPre
  refine Triple.seq (Grown.lift (cost := 4) (fun size gas hs hg => by
    sp_stepK
    sp_stepK
    exact Triple.of_imp fun _ h => h) (by omega)) ?_
  refine Triple.seq (storeEnd (pc := 0x1b2b) (by sp_code) (by sp_code)
    (by rw [hA]; omega) (by omega) hP10 hW (by rw [size_ends]) (by unfold WOTS_TOP; omega)
    (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := 44) (fun size gas hs hg =>
    wots_seg_3 hfork hQ (by omega) (by omega) hg) (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := chainGas (digit (dShift dg 3)))
    (fun size gas hs hg => chain hfork (hA _) ?hF (by omega)
      (by simp only [List.length_cons]; omega) (valid_dest (by decide)) hg) (by omega)) ?_
  case hF =>
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> simp [Apart, hQ, hP10, hW]
  exact Triple.of_imp fun _ h => Grown.weaken h (fun f hf => hf) (Nat.le_refl _) (by omega)

/-- Round 4: the index of chain 4 at 0x25, then the call of the chain. -/
theorem wots_seg_4 (hfork : .shapella ≤ fork) {dg p ret : U256}
    {rest : List U256} {size : Nat} {Q P10 W E : ByteArray} {gas : Nat}
    (hQ : Q.size = 37) (hsize : 0xa0 ≤ size) (hrest : rest.length ≤ 1000)
    (hgas : 44 ≤ gas) :
    Hoare fork (Known CODE message 0x1b64 (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) size
        [(0, chainA Q 3), (0, Q), (0x60, P10), (0x6a, W), (0x8a, E)] gas state
        substate returnData)
      (Known CODE message 0x375
        (dShift dg 4 :: cdWord message.data p (4 + 20 * 4) :: 0x1b98 ::
          p :: 0x310 :: dg :: 0x2375 :: ret :: rest) size
        [(0, chainA Q 4), (0, Q), (0x60, P10), (0x6a, W), (0x8a, E)]
        (gas - 44) state substate returnData) := by
  iterate 13 sp_stepK [hQ]
  refine Triple.of_imp fun _ h => ?_
  have h1 := h.mono (fewer := [(0x25, wordBytes (indexWord 4)), (0, Q), (0x60, P10),
    (0x6a, W), (0x8a, E)]) (by simp [indexWord])
  have h2 := h1.readFacts (start := 0) (length := 41) (readFacts_chainA hQ)
  exact h2.mono (by simp)

/-- Round 4: the end of chain 3 is stored, then chain 4 runs. -/
theorem wots_round_4 (hfork : .shapella ≤ fork) {dg p ret : U256}
    {rest : List U256} {data Q P10 W : ByteArray} {budget : Nat}
    (hdata : data = message.data) (hQ : Q.size = 37) (hP10 : P10.size = 10)
    (hW : W.size = 32) (hrest : rest.length ≤ 990)
    (hb : 51 + chainGas (digit (dShift dg 4)) ≤ budget) :
    Hoare fork (WotsPre message 0x1b60 (endWord data Q dg p 3)
        (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) (chainA Q 3) Q P10 W
        (ends data Q dg p 3) budget state substate returnData)
      (WotsPre message 0x1b98 (endWord data Q dg p 4)
        (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) (chainA Q 4) Q P10 W (ends data Q dg p 4)
        (budget - (51 + chainGas (digit (dShift dg 4)))) state substate
        returnData) := by
  subst hdata
  have hA : ∀ i, (chainA Q i).size = 41 := fun i => by
    rw [ByteArray.size_append, hQ, size_memoryReadBytes (by rw [size_wordBytes]; omega)]
  unfold WotsPre
  refine Triple.seq (Grown.lift (cost := 4) (fun size gas hs hg => by
    sp_stepK
    sp_stepK
    exact Triple.of_imp fun _ h => h) (by omega)) ?_
  refine Triple.seq (storeEnd (pc := 0x1b63) (by sp_code) (by sp_code)
    (by rw [hA]; omega) (by omega) hP10 hW (by rw [size_ends]) (by unfold WOTS_TOP; omega)
    (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := 44) (fun size gas hs hg =>
    wots_seg_4 hfork hQ (by omega) (by omega) hg) (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := chainGas (digit (dShift dg 4)))
    (fun size gas hs hg => chain hfork (hA _) ?hF (by omega)
      (by simp only [List.length_cons]; omega) (valid_dest (by decide)) hg) (by omega)) ?_
  case hF =>
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> simp [Apart, hQ, hP10, hW]
  exact Triple.of_imp fun _ h => Grown.weaken h (fun f hf => hf) (Nat.le_refl _) (by omega)

/-- Round 5: the index of chain 5 at 0x25, then the call of the chain. -/
theorem wots_seg_5 (hfork : .shapella ≤ fork) {dg p ret : U256}
    {rest : List U256} {size : Nat} {Q P10 W E : ByteArray} {gas : Nat}
    (hQ : Q.size = 37) (hsize : 0xa0 ≤ size) (hrest : rest.length ≤ 1000)
    (hgas : 44 ≤ gas) :
    Hoare fork (Known CODE message 0x1b9c (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) size
        [(0, chainA Q 4), (0, Q), (0x60, P10), (0x6a, W), (0x8a, E)] gas state
        substate returnData)
      (Known CODE message 0x375
        (dShift dg 5 :: cdWord message.data p (4 + 20 * 5) :: 0x1bd0 ::
          p :: 0x310 :: dg :: 0x2375 :: ret :: rest) size
        [(0, chainA Q 5), (0, Q), (0x60, P10), (0x6a, W), (0x8a, E)]
        (gas - 44) state substate returnData) := by
  iterate 13 sp_stepK [hQ]
  refine Triple.of_imp fun _ h => ?_
  have h1 := h.mono (fewer := [(0x25, wordBytes (indexWord 5)), (0, Q), (0x60, P10),
    (0x6a, W), (0x8a, E)]) (by simp [indexWord])
  have h2 := h1.readFacts (start := 0) (length := 41) (readFacts_chainA hQ)
  exact h2.mono (by simp)

/-- Round 5: the end of chain 4 is stored, then chain 5 runs. -/
theorem wots_round_5 (hfork : .shapella ≤ fork) {dg p ret : U256}
    {rest : List U256} {data Q P10 W : ByteArray} {budget : Nat}
    (hdata : data = message.data) (hQ : Q.size = 37) (hP10 : P10.size = 10)
    (hW : W.size = 32) (hrest : rest.length ≤ 990)
    (hb : 51 + chainGas (digit (dShift dg 5)) ≤ budget) :
    Hoare fork (WotsPre message 0x1b98 (endWord data Q dg p 4)
        (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) (chainA Q 4) Q P10 W
        (ends data Q dg p 4) budget state substate returnData)
      (WotsPre message 0x1bd0 (endWord data Q dg p 5)
        (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) (chainA Q 5) Q P10 W (ends data Q dg p 5)
        (budget - (51 + chainGas (digit (dShift dg 5)))) state substate
        returnData) := by
  subst hdata
  have hA : ∀ i, (chainA Q i).size = 41 := fun i => by
    rw [ByteArray.size_append, hQ, size_memoryReadBytes (by rw [size_wordBytes]; omega)]
  unfold WotsPre
  refine Triple.seq (Grown.lift (cost := 4) (fun size gas hs hg => by
    sp_stepK
    sp_stepK
    exact Triple.of_imp fun _ h => h) (by omega)) ?_
  refine Triple.seq (storeEnd (pc := 0x1b9b) (by sp_code) (by sp_code)
    (by rw [hA]; omega) (by omega) hP10 hW (by rw [size_ends]) (by unfold WOTS_TOP; omega)
    (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := 44) (fun size gas hs hg =>
    wots_seg_5 hfork hQ (by omega) (by omega) hg) (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := chainGas (digit (dShift dg 5)))
    (fun size gas hs hg => chain hfork (hA _) ?hF (by omega)
      (by simp only [List.length_cons]; omega) (valid_dest (by decide)) hg) (by omega)) ?_
  case hF =>
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> simp [Apart, hQ, hP10, hW]
  exact Triple.of_imp fun _ h => Grown.weaken h (fun f hf => hf) (Nat.le_refl _) (by omega)

/-- Round 6: the index of chain 6 at 0x25, then the call of the chain. -/
theorem wots_seg_6 (hfork : .shapella ≤ fork) {dg p ret : U256}
    {rest : List U256} {size : Nat} {Q P10 W E : ByteArray} {gas : Nat}
    (hQ : Q.size = 37) (hsize : 0xa0 ≤ size) (hrest : rest.length ≤ 1000)
    (hgas : 44 ≤ gas) :
    Hoare fork (Known CODE message 0x1bd4 (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) size
        [(0, chainA Q 5), (0, Q), (0x60, P10), (0x6a, W), (0x8a, E)] gas state
        substate returnData)
      (Known CODE message 0x375
        (dShift dg 6 :: cdWord message.data p (4 + 20 * 6) :: 0x1c08 ::
          p :: 0x310 :: dg :: 0x2375 :: ret :: rest) size
        [(0, chainA Q 6), (0, Q), (0x60, P10), (0x6a, W), (0x8a, E)]
        (gas - 44) state substate returnData) := by
  iterate 13 sp_stepK [hQ]
  refine Triple.of_imp fun _ h => ?_
  have h1 := h.mono (fewer := [(0x25, wordBytes (indexWord 6)), (0, Q), (0x60, P10),
    (0x6a, W), (0x8a, E)]) (by simp [indexWord])
  have h2 := h1.readFacts (start := 0) (length := 41) (readFacts_chainA hQ)
  exact h2.mono (by simp)

/-- Round 6: the end of chain 5 is stored, then chain 6 runs. -/
theorem wots_round_6 (hfork : .shapella ≤ fork) {dg p ret : U256}
    {rest : List U256} {data Q P10 W : ByteArray} {budget : Nat}
    (hdata : data = message.data) (hQ : Q.size = 37) (hP10 : P10.size = 10)
    (hW : W.size = 32) (hrest : rest.length ≤ 990)
    (hb : 51 + chainGas (digit (dShift dg 6)) ≤ budget) :
    Hoare fork (WotsPre message 0x1bd0 (endWord data Q dg p 5)
        (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) (chainA Q 5) Q P10 W
        (ends data Q dg p 5) budget state substate returnData)
      (WotsPre message 0x1c08 (endWord data Q dg p 6)
        (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) (chainA Q 6) Q P10 W (ends data Q dg p 6)
        (budget - (51 + chainGas (digit (dShift dg 6)))) state substate
        returnData) := by
  subst hdata
  have hA : ∀ i, (chainA Q i).size = 41 := fun i => by
    rw [ByteArray.size_append, hQ, size_memoryReadBytes (by rw [size_wordBytes]; omega)]
  unfold WotsPre
  refine Triple.seq (Grown.lift (cost := 4) (fun size gas hs hg => by
    sp_stepK
    sp_stepK
    exact Triple.of_imp fun _ h => h) (by omega)) ?_
  refine Triple.seq (storeEnd (pc := 0x1bd3) (by sp_code) (by sp_code)
    (by rw [hA]; omega) (by omega) hP10 hW (by rw [size_ends]) (by unfold WOTS_TOP; omega)
    (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := 44) (fun size gas hs hg =>
    wots_seg_6 hfork hQ (by omega) (by omega) hg) (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := chainGas (digit (dShift dg 6)))
    (fun size gas hs hg => chain hfork (hA _) ?hF (by omega)
      (by simp only [List.length_cons]; omega) (valid_dest (by decide)) hg) (by omega)) ?_
  case hF =>
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> simp [Apart, hQ, hP10, hW]
  exact Triple.of_imp fun _ h => Grown.weaken h (fun f hf => hf) (Nat.le_refl _) (by omega)

/-- Round 7: the index of chain 7 at 0x25, then the call of the chain. -/
theorem wots_seg_7 (hfork : .shapella ≤ fork) {dg p ret : U256}
    {rest : List U256} {size : Nat} {Q P10 W E : ByteArray} {gas : Nat}
    (hQ : Q.size = 37) (hsize : 0xa0 ≤ size) (hrest : rest.length ≤ 1000)
    (hgas : 44 ≤ gas) :
    Hoare fork (Known CODE message 0x1c0d (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) size
        [(0, chainA Q 6), (0, Q), (0x60, P10), (0x6a, W), (0x8a, E)] gas state
        substate returnData)
      (Known CODE message 0x375
        (dShift dg 7 :: cdWord message.data p (4 + 20 * 7) :: 0x1c41 ::
          p :: 0x310 :: dg :: 0x2375 :: ret :: rest) size
        [(0, chainA Q 7), (0, Q), (0x60, P10), (0x6a, W), (0x8a, E)]
        (gas - 44) state substate returnData) := by
  iterate 13 sp_stepK [hQ]
  refine Triple.of_imp fun _ h => ?_
  have h1 := h.mono (fewer := [(0x25, wordBytes (indexWord 7)), (0, Q), (0x60, P10),
    (0x6a, W), (0x8a, E)]) (by simp [indexWord])
  have h2 := h1.readFacts (start := 0) (length := 41) (readFacts_chainA hQ)
  exact h2.mono (by simp)

/-- Round 7: the end of chain 6 is stored, then chain 7 runs. -/
theorem wots_round_7 (hfork : .shapella ≤ fork) {dg p ret : U256}
    {rest : List U256} {data Q P10 W : ByteArray} {budget : Nat}
    (hdata : data = message.data) (hQ : Q.size = 37) (hP10 : P10.size = 10)
    (hW : W.size = 32) (hrest : rest.length ≤ 990)
    (hb : 51 + chainGas (digit (dShift dg 7)) ≤ budget) :
    Hoare fork (WotsPre message 0x1c08 (endWord data Q dg p 6)
        (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) (chainA Q 6) Q P10 W
        (ends data Q dg p 6) budget state substate returnData)
      (WotsPre message 0x1c41 (endWord data Q dg p 7)
        (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) (chainA Q 7) Q P10 W (ends data Q dg p 7)
        (budget - (51 + chainGas (digit (dShift dg 7)))) state substate
        returnData) := by
  subst hdata
  have hA : ∀ i, (chainA Q i).size = 41 := fun i => by
    rw [ByteArray.size_append, hQ, size_memoryReadBytes (by rw [size_wordBytes]; omega)]
  unfold WotsPre
  refine Triple.seq (Grown.lift (cost := 4) (fun size gas hs hg => by
    sp_stepK
    sp_stepK
    exact Triple.of_imp fun _ h => h) (by omega)) ?_
  refine Triple.seq (storeEnd (pc := 0x1c0c) (by sp_code) (by sp_code)
    (by rw [hA]; omega) (by omega) hP10 hW (by rw [size_ends]) (by unfold WOTS_TOP; omega)
    (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := 44) (fun size gas hs hg =>
    wots_seg_7 hfork hQ (by omega) (by omega) hg) (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := chainGas (digit (dShift dg 7)))
    (fun size gas hs hg => chain hfork (hA _) ?hF (by omega)
      (by simp only [List.length_cons]; omega) (valid_dest (by decide)) hg) (by omega)) ?_
  case hF =>
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> simp [Apart, hQ, hP10, hW]
  exact Triple.of_imp fun _ h => Grown.weaken h (fun f hf => hf) (Nat.le_refl _) (by omega)

/-- Round 8: the index of chain 8 at 0x25, then the call of the chain. -/
theorem wots_seg_8 (hfork : .shapella ≤ fork) {dg p ret : U256}
    {rest : List U256} {size : Nat} {Q P10 W E : ByteArray} {gas : Nat}
    (hQ : Q.size = 37) (hsize : 0xa0 ≤ size) (hrest : rest.length ≤ 1000)
    (hgas : 44 ≤ gas) :
    Hoare fork (Known CODE message 0x1c46 (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) size
        [(0, chainA Q 7), (0, Q), (0x60, P10), (0x6a, W), (0x8a, E)] gas state
        substate returnData)
      (Known CODE message 0x375
        (dShift dg 8 :: cdWord message.data p (4 + 20 * 8) :: 0x1c7a ::
          p :: 0x310 :: dg :: 0x2375 :: ret :: rest) size
        [(0, chainA Q 8), (0, Q), (0x60, P10), (0x6a, W), (0x8a, E)]
        (gas - 44) state substate returnData) := by
  iterate 13 sp_stepK [hQ]
  refine Triple.of_imp fun _ h => ?_
  have h1 := h.mono (fewer := [(0x25, wordBytes (indexWord 8)), (0, Q), (0x60, P10),
    (0x6a, W), (0x8a, E)]) (by simp [indexWord])
  have h2 := h1.readFacts (start := 0) (length := 41) (readFacts_chainA hQ)
  exact h2.mono (by simp)

/-- Round 8: the end of chain 7 is stored, then chain 8 runs. -/
theorem wots_round_8 (hfork : .shapella ≤ fork) {dg p ret : U256}
    {rest : List U256} {data Q P10 W : ByteArray} {budget : Nat}
    (hdata : data = message.data) (hQ : Q.size = 37) (hP10 : P10.size = 10)
    (hW : W.size = 32) (hrest : rest.length ≤ 990)
    (hb : 51 + chainGas (digit (dShift dg 8)) ≤ budget) :
    Hoare fork (WotsPre message 0x1c41 (endWord data Q dg p 7)
        (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) (chainA Q 7) Q P10 W
        (ends data Q dg p 7) budget state substate returnData)
      (WotsPre message 0x1c7a (endWord data Q dg p 8)
        (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) (chainA Q 8) Q P10 W (ends data Q dg p 8)
        (budget - (51 + chainGas (digit (dShift dg 8)))) state substate
        returnData) := by
  subst hdata
  have hA : ∀ i, (chainA Q i).size = 41 := fun i => by
    rw [ByteArray.size_append, hQ, size_memoryReadBytes (by rw [size_wordBytes]; omega)]
  unfold WotsPre
  refine Triple.seq (Grown.lift (cost := 4) (fun size gas hs hg => by
    sp_stepK
    sp_stepK
    exact Triple.of_imp fun _ h => h) (by omega)) ?_
  refine Triple.seq (storeEnd (pc := 0x1c45) (by sp_code) (by sp_code)
    (by rw [hA]; omega) (by omega) hP10 hW (by rw [size_ends]) (by unfold WOTS_TOP; omega)
    (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := 44) (fun size gas hs hg =>
    wots_seg_8 hfork hQ (by omega) (by omega) hg) (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := chainGas (digit (dShift dg 8)))
    (fun size gas hs hg => chain hfork (hA _) ?hF (by omega)
      (by simp only [List.length_cons]; omega) (valid_dest (by decide)) hg) (by omega)) ?_
  case hF =>
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> simp [Apart, hQ, hP10, hW]
  exact Triple.of_imp fun _ h => Grown.weaken h (fun f hf => hf) (Nat.le_refl _) (by omega)

/-- Round 9: the index of chain 9 at 0x25, then the call of the chain. -/
theorem wots_seg_9 (hfork : .shapella ≤ fork) {dg p ret : U256}
    {rest : List U256} {size : Nat} {Q P10 W E : ByteArray} {gas : Nat}
    (hQ : Q.size = 37) (hsize : 0xa0 ≤ size) (hrest : rest.length ≤ 1000)
    (hgas : 44 ≤ gas) :
    Hoare fork (Known CODE message 0x1c7f (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) size
        [(0, chainA Q 8), (0, Q), (0x60, P10), (0x6a, W), (0x8a, E)] gas state
        substate returnData)
      (Known CODE message 0x375
        (dShift dg 9 :: cdWord message.data p (4 + 20 * 9) :: 0x1cb3 ::
          p :: 0x310 :: dg :: 0x2375 :: ret :: rest) size
        [(0, chainA Q 9), (0, Q), (0x60, P10), (0x6a, W), (0x8a, E)]
        (gas - 44) state substate returnData) := by
  iterate 13 sp_stepK [hQ]
  refine Triple.of_imp fun _ h => ?_
  have h1 := h.mono (fewer := [(0x25, wordBytes (indexWord 9)), (0, Q), (0x60, P10),
    (0x6a, W), (0x8a, E)]) (by simp [indexWord])
  have h2 := h1.readFacts (start := 0) (length := 41) (readFacts_chainA hQ)
  exact h2.mono (by simp)

/-- Round 9: the end of chain 8 is stored, then chain 9 runs. -/
theorem wots_round_9 (hfork : .shapella ≤ fork) {dg p ret : U256}
    {rest : List U256} {data Q P10 W : ByteArray} {budget : Nat}
    (hdata : data = message.data) (hQ : Q.size = 37) (hP10 : P10.size = 10)
    (hW : W.size = 32) (hrest : rest.length ≤ 990)
    (hb : 51 + chainGas (digit (dShift dg 9)) ≤ budget) :
    Hoare fork (WotsPre message 0x1c7a (endWord data Q dg p 8)
        (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) (chainA Q 8) Q P10 W
        (ends data Q dg p 8) budget state substate returnData)
      (WotsPre message 0x1cb3 (endWord data Q dg p 9)
        (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) (chainA Q 9) Q P10 W (ends data Q dg p 9)
        (budget - (51 + chainGas (digit (dShift dg 9)))) state substate
        returnData) := by
  subst hdata
  have hA : ∀ i, (chainA Q i).size = 41 := fun i => by
    rw [ByteArray.size_append, hQ, size_memoryReadBytes (by rw [size_wordBytes]; omega)]
  unfold WotsPre
  refine Triple.seq (Grown.lift (cost := 4) (fun size gas hs hg => by
    sp_stepK
    sp_stepK
    exact Triple.of_imp fun _ h => h) (by omega)) ?_
  refine Triple.seq (storeEnd (pc := 0x1c7e) (by sp_code) (by sp_code)
    (by rw [hA]; omega) (by omega) hP10 hW (by rw [size_ends]) (by unfold WOTS_TOP; omega)
    (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := 44) (fun size gas hs hg =>
    wots_seg_9 hfork hQ (by omega) (by omega) hg) (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := chainGas (digit (dShift dg 9)))
    (fun size gas hs hg => chain hfork (hA _) ?hF (by omega)
      (by simp only [List.length_cons]; omega) (valid_dest (by decide)) hg) (by omega)) ?_
  case hF =>
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> simp [Apart, hQ, hP10, hW]
  exact Triple.of_imp fun _ h => Grown.weaken h (fun f hf => hf) (Nat.le_refl _) (by omega)

/-- Round 10: the index of chain 10 at 0x25, then the call of the chain. -/
theorem wots_seg_10 (hfork : .shapella ≤ fork) {dg p ret : U256}
    {rest : List U256} {size : Nat} {Q P10 W E : ByteArray} {gas : Nat}
    (hQ : Q.size = 37) (hsize : 0xa0 ≤ size) (hrest : rest.length ≤ 1000)
    (hgas : 44 ≤ gas) :
    Hoare fork (Known CODE message 0x1cb8 (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) size
        [(0, chainA Q 9), (0, Q), (0x60, P10), (0x6a, W), (0x8a, E)] gas state
        substate returnData)
      (Known CODE message 0x375
        (dShift dg 10 :: cdWord message.data p (4 + 20 * 10) :: 0x1cec ::
          p :: 0x310 :: dg :: 0x2375 :: ret :: rest) size
        [(0, chainA Q 10), (0, Q), (0x60, P10), (0x6a, W), (0x8a, E)]
        (gas - 44) state substate returnData) := by
  iterate 13 sp_stepK [hQ]
  refine Triple.of_imp fun _ h => ?_
  have h1 := h.mono (fewer := [(0x25, wordBytes (indexWord 10)), (0, Q), (0x60, P10),
    (0x6a, W), (0x8a, E)]) (by simp [indexWord])
  have h2 := h1.readFacts (start := 0) (length := 41) (readFacts_chainA hQ)
  exact h2.mono (by simp)

/-- Round 10: the end of chain 9 is stored, then chain 10 runs. -/
theorem wots_round_10 (hfork : .shapella ≤ fork) {dg p ret : U256}
    {rest : List U256} {data Q P10 W : ByteArray} {budget : Nat}
    (hdata : data = message.data) (hQ : Q.size = 37) (hP10 : P10.size = 10)
    (hW : W.size = 32) (hrest : rest.length ≤ 990)
    (hb : 51 + chainGas (digit (dShift dg 10)) ≤ budget) :
    Hoare fork (WotsPre message 0x1cb3 (endWord data Q dg p 9)
        (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) (chainA Q 9) Q P10 W
        (ends data Q dg p 9) budget state substate returnData)
      (WotsPre message 0x1cec (endWord data Q dg p 10)
        (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) (chainA Q 10) Q P10 W (ends data Q dg p 10)
        (budget - (51 + chainGas (digit (dShift dg 10)))) state substate
        returnData) := by
  subst hdata
  have hA : ∀ i, (chainA Q i).size = 41 := fun i => by
    rw [ByteArray.size_append, hQ, size_memoryReadBytes (by rw [size_wordBytes]; omega)]
  unfold WotsPre
  refine Triple.seq (Grown.lift (cost := 4) (fun size gas hs hg => by
    sp_stepK
    sp_stepK
    exact Triple.of_imp fun _ h => h) (by omega)) ?_
  refine Triple.seq (storeEnd (pc := 0x1cb7) (by sp_code) (by sp_code)
    (by rw [hA]; omega) (by omega) hP10 hW (by rw [size_ends]) (by unfold WOTS_TOP; omega)
    (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := 44) (fun size gas hs hg =>
    wots_seg_10 hfork hQ (by omega) (by omega) hg) (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := chainGas (digit (dShift dg 10)))
    (fun size gas hs hg => chain hfork (hA _) ?hF (by omega)
      (by simp only [List.length_cons]; omega) (valid_dest (by decide)) hg) (by omega)) ?_
  case hF =>
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> simp [Apart, hQ, hP10, hW]
  exact Triple.of_imp fun _ h => Grown.weaken h (fun f hf => hf) (Nat.le_refl _) (by omega)

/-- Round 11: the index of chain 11 at 0x25, then the call of the chain. -/
theorem wots_seg_11 (hfork : .shapella ≤ fork) {dg p ret : U256}
    {rest : List U256} {size : Nat} {Q P10 W E : ByteArray} {gas : Nat}
    (hQ : Q.size = 37) (hsize : 0xa0 ≤ size) (hrest : rest.length ≤ 1000)
    (hgas : 44 ≤ gas) :
    Hoare fork (Known CODE message 0x1cf1 (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) size
        [(0, chainA Q 10), (0, Q), (0x60, P10), (0x6a, W), (0x8a, E)] gas state
        substate returnData)
      (Known CODE message 0x375
        (dShift dg 11 :: cdWord message.data p (4 + 20 * 11) :: 0x1d25 ::
          p :: 0x310 :: dg :: 0x2375 :: ret :: rest) size
        [(0, chainA Q 11), (0, Q), (0x60, P10), (0x6a, W), (0x8a, E)]
        (gas - 44) state substate returnData) := by
  iterate 13 sp_stepK [hQ]
  refine Triple.of_imp fun _ h => ?_
  have h1 := h.mono (fewer := [(0x25, wordBytes (indexWord 11)), (0, Q), (0x60, P10),
    (0x6a, W), (0x8a, E)]) (by simp [indexWord])
  have h2 := h1.readFacts (start := 0) (length := 41) (readFacts_chainA hQ)
  exact h2.mono (by simp)

/-- Round 11: the end of chain 10 is stored, then chain 11 runs. -/
theorem wots_round_11 (hfork : .shapella ≤ fork) {dg p ret : U256}
    {rest : List U256} {data Q P10 W : ByteArray} {budget : Nat}
    (hdata : data = message.data) (hQ : Q.size = 37) (hP10 : P10.size = 10)
    (hW : W.size = 32) (hrest : rest.length ≤ 990)
    (hb : 51 + chainGas (digit (dShift dg 11)) ≤ budget) :
    Hoare fork (WotsPre message 0x1cec (endWord data Q dg p 10)
        (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) (chainA Q 10) Q P10 W
        (ends data Q dg p 10) budget state substate returnData)
      (WotsPre message 0x1d25 (endWord data Q dg p 11)
        (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) (chainA Q 11) Q P10 W (ends data Q dg p 11)
        (budget - (51 + chainGas (digit (dShift dg 11)))) state substate
        returnData) := by
  subst hdata
  have hA : ∀ i, (chainA Q i).size = 41 := fun i => by
    rw [ByteArray.size_append, hQ, size_memoryReadBytes (by rw [size_wordBytes]; omega)]
  unfold WotsPre
  refine Triple.seq (Grown.lift (cost := 4) (fun size gas hs hg => by
    sp_stepK
    sp_stepK
    exact Triple.of_imp fun _ h => h) (by omega)) ?_
  refine Triple.seq (storeEnd (pc := 0x1cf0) (by sp_code) (by sp_code)
    (by rw [hA]; omega) (by omega) hP10 hW (by rw [size_ends]) (by unfold WOTS_TOP; omega)
    (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := 44) (fun size gas hs hg =>
    wots_seg_11 hfork hQ (by omega) (by omega) hg) (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := chainGas (digit (dShift dg 11)))
    (fun size gas hs hg => chain hfork (hA _) ?hF (by omega)
      (by simp only [List.length_cons]; omega) (valid_dest (by decide)) hg) (by omega)) ?_
  case hF =>
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> simp [Apart, hQ, hP10, hW]
  exact Triple.of_imp fun _ h => Grown.weaken h (fun f hf => hf) (Nat.le_refl _) (by omega)

/-- Round 12: the index of chain 12 at 0x25, then the call of the chain. -/
theorem wots_seg_12 (hfork : .shapella ≤ fork) {dg p ret : U256}
    {rest : List U256} {size : Nat} {Q P10 W E : ByteArray} {gas : Nat}
    (hQ : Q.size = 37) (hsize : 0xa0 ≤ size) (hrest : rest.length ≤ 1000)
    (hgas : 44 ≤ gas) :
    Hoare fork (Known CODE message 0x1d2a (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) size
        [(0, chainA Q 11), (0, Q), (0x60, P10), (0x6a, W), (0x8a, E)] gas state
        substate returnData)
      (Known CODE message 0x375
        (dShift dg 12 :: cdWord message.data p (4 + 20 * 12) :: 0x1d5e ::
          p :: 0x310 :: dg :: 0x2375 :: ret :: rest) size
        [(0, chainA Q 12), (0, Q), (0x60, P10), (0x6a, W), (0x8a, E)]
        (gas - 44) state substate returnData) := by
  iterate 13 sp_stepK [hQ]
  refine Triple.of_imp fun _ h => ?_
  have h1 := h.mono (fewer := [(0x25, wordBytes (indexWord 12)), (0, Q), (0x60, P10),
    (0x6a, W), (0x8a, E)]) (by simp [indexWord])
  have h2 := h1.readFacts (start := 0) (length := 41) (readFacts_chainA hQ)
  exact h2.mono (by simp)

/-- Round 12: the end of chain 11 is stored, then chain 12 runs. -/
theorem wots_round_12 (hfork : .shapella ≤ fork) {dg p ret : U256}
    {rest : List U256} {data Q P10 W : ByteArray} {budget : Nat}
    (hdata : data = message.data) (hQ : Q.size = 37) (hP10 : P10.size = 10)
    (hW : W.size = 32) (hrest : rest.length ≤ 990)
    (hb : 51 + chainGas (digit (dShift dg 12)) ≤ budget) :
    Hoare fork (WotsPre message 0x1d25 (endWord data Q dg p 11)
        (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) (chainA Q 11) Q P10 W
        (ends data Q dg p 11) budget state substate returnData)
      (WotsPre message 0x1d5e (endWord data Q dg p 12)
        (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) (chainA Q 12) Q P10 W (ends data Q dg p 12)
        (budget - (51 + chainGas (digit (dShift dg 12)))) state substate
        returnData) := by
  subst hdata
  have hA : ∀ i, (chainA Q i).size = 41 := fun i => by
    rw [ByteArray.size_append, hQ, size_memoryReadBytes (by rw [size_wordBytes]; omega)]
  unfold WotsPre
  refine Triple.seq (Grown.lift (cost := 4) (fun size gas hs hg => by
    sp_stepK
    sp_stepK
    exact Triple.of_imp fun _ h => h) (by omega)) ?_
  refine Triple.seq (storeEnd (pc := 0x1d29) (by sp_code) (by sp_code)
    (by rw [hA]; omega) (by omega) hP10 hW (by rw [size_ends]) (by unfold WOTS_TOP; omega)
    (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := 44) (fun size gas hs hg =>
    wots_seg_12 hfork hQ (by omega) (by omega) hg) (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := chainGas (digit (dShift dg 12)))
    (fun size gas hs hg => chain hfork (hA _) ?hF (by omega)
      (by simp only [List.length_cons]; omega) (valid_dest (by decide)) hg) (by omega)) ?_
  case hF =>
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> simp [Apart, hQ, hP10, hW]
  exact Triple.of_imp fun _ h => Grown.weaken h (fun f hf => hf) (Nat.le_refl _) (by omega)

/-- Round 13: the index of chain 13 at 0x25, then the call of the chain. -/
theorem wots_seg_13 (hfork : .shapella ≤ fork) {dg p ret : U256}
    {rest : List U256} {size : Nat} {Q P10 W E : ByteArray} {gas : Nat}
    (hQ : Q.size = 37) (hsize : 0xa0 ≤ size) (hrest : rest.length ≤ 1000)
    (hgas : 44 ≤ gas) :
    Hoare fork (Known CODE message 0x1d63 (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) size
        [(0, chainA Q 12), (0, Q), (0x60, P10), (0x6a, W), (0x8a, E)] gas state
        substate returnData)
      (Known CODE message 0x375
        (dShift dg 13 :: cdWord message.data p (4 + 20 * 13) :: 0x1d98 ::
          p :: 0x310 :: dg :: 0x2375 :: ret :: rest) size
        [(0, chainA Q 13), (0, Q), (0x60, P10), (0x6a, W), (0x8a, E)]
        (gas - 44) state substate returnData) := by
  iterate 13 sp_stepK [hQ]
  refine Triple.of_imp fun _ h => ?_
  have h1 := h.mono (fewer := [(0x25, wordBytes (indexWord 13)), (0, Q), (0x60, P10),
    (0x6a, W), (0x8a, E)]) (by simp [indexWord])
  have h2 := h1.readFacts (start := 0) (length := 41) (readFacts_chainA hQ)
  exact h2.mono (by simp)

/-- Round 13: the end of chain 12 is stored, then chain 13 runs. -/
theorem wots_round_13 (hfork : .shapella ≤ fork) {dg p ret : U256}
    {rest : List U256} {data Q P10 W : ByteArray} {budget : Nat}
    (hdata : data = message.data) (hQ : Q.size = 37) (hP10 : P10.size = 10)
    (hW : W.size = 32) (hrest : rest.length ≤ 990)
    (hb : 51 + chainGas (digit (dShift dg 13)) ≤ budget) :
    Hoare fork (WotsPre message 0x1d5e (endWord data Q dg p 12)
        (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) (chainA Q 12) Q P10 W
        (ends data Q dg p 12) budget state substate returnData)
      (WotsPre message 0x1d98 (endWord data Q dg p 13)
        (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) (chainA Q 13) Q P10 W (ends data Q dg p 13)
        (budget - (51 + chainGas (digit (dShift dg 13)))) state substate
        returnData) := by
  subst hdata
  have hA : ∀ i, (chainA Q i).size = 41 := fun i => by
    rw [ByteArray.size_append, hQ, size_memoryReadBytes (by rw [size_wordBytes]; omega)]
  unfold WotsPre
  refine Triple.seq (Grown.lift (cost := 4) (fun size gas hs hg => by
    sp_stepK
    sp_stepK
    exact Triple.of_imp fun _ h => h) (by omega)) ?_
  refine Triple.seq (storeEnd (pc := 0x1d62) (by sp_code) (by sp_code)
    (by rw [hA]; omega) (by omega) hP10 hW (by rw [size_ends]) (by unfold WOTS_TOP; omega)
    (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := 44) (fun size gas hs hg =>
    wots_seg_13 hfork hQ (by omega) (by omega) hg) (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := chainGas (digit (dShift dg 13)))
    (fun size gas hs hg => chain hfork (hA _) ?hF (by omega)
      (by simp only [List.length_cons]; omega) (valid_dest (by decide)) hg) (by omega)) ?_
  case hF =>
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> simp [Apart, hQ, hP10, hW]
  exact Triple.of_imp fun _ h => Grown.weaken h (fun f hf => hf) (Nat.le_refl _) (by omega)

/-- Round 14: the index of chain 14 at 0x25, then the call of the chain. -/
theorem wots_seg_14 (hfork : .shapella ≤ fork) {dg p ret : U256}
    {rest : List U256} {size : Nat} {Q P10 W E : ByteArray} {gas : Nat}
    (hQ : Q.size = 37) (hsize : 0xa0 ≤ size) (hrest : rest.length ≤ 1000)
    (hgas : 44 ≤ gas) :
    Hoare fork (Known CODE message 0x1d9d (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) size
        [(0, chainA Q 13), (0, Q), (0x60, P10), (0x6a, W), (0x8a, E)] gas state
        substate returnData)
      (Known CODE message 0x375
        (dShift dg 14 :: cdWord message.data p (4 + 20 * 14) :: 0x1dd2 ::
          p :: 0x310 :: dg :: 0x2375 :: ret :: rest) size
        [(0, chainA Q 14), (0, Q), (0x60, P10), (0x6a, W), (0x8a, E)]
        (gas - 44) state substate returnData) := by
  iterate 13 sp_stepK [hQ]
  refine Triple.of_imp fun _ h => ?_
  have h1 := h.mono (fewer := [(0x25, wordBytes (indexWord 14)), (0, Q), (0x60, P10),
    (0x6a, W), (0x8a, E)]) (by simp [indexWord])
  have h2 := h1.readFacts (start := 0) (length := 41) (readFacts_chainA hQ)
  exact h2.mono (by simp)

/-- Round 14: the end of chain 13 is stored, then chain 14 runs. -/
theorem wots_round_14 (hfork : .shapella ≤ fork) {dg p ret : U256}
    {rest : List U256} {data Q P10 W : ByteArray} {budget : Nat}
    (hdata : data = message.data) (hQ : Q.size = 37) (hP10 : P10.size = 10)
    (hW : W.size = 32) (hrest : rest.length ≤ 990)
    (hb : 51 + chainGas (digit (dShift dg 14)) ≤ budget) :
    Hoare fork (WotsPre message 0x1d98 (endWord data Q dg p 13)
        (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) (chainA Q 13) Q P10 W
        (ends data Q dg p 13) budget state substate returnData)
      (WotsPre message 0x1dd2 (endWord data Q dg p 14)
        (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) (chainA Q 14) Q P10 W (ends data Q dg p 14)
        (budget - (51 + chainGas (digit (dShift dg 14)))) state substate
        returnData) := by
  subst hdata
  have hA : ∀ i, (chainA Q i).size = 41 := fun i => by
    rw [ByteArray.size_append, hQ, size_memoryReadBytes (by rw [size_wordBytes]; omega)]
  unfold WotsPre
  refine Triple.seq (Grown.lift (cost := 4) (fun size gas hs hg => by
    sp_stepK
    sp_stepK
    exact Triple.of_imp fun _ h => h) (by omega)) ?_
  refine Triple.seq (storeEnd (pc := 0x1d9c) (by sp_code) (by sp_code)
    (by rw [hA]; omega) (by omega) hP10 hW (by rw [size_ends]) (by unfold WOTS_TOP; omega)
    (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := 44) (fun size gas hs hg =>
    wots_seg_14 hfork hQ (by omega) (by omega) hg) (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := chainGas (digit (dShift dg 14)))
    (fun size gas hs hg => chain hfork (hA _) ?hF (by omega)
      (by simp only [List.length_cons]; omega) (valid_dest (by decide)) hg) (by omega)) ?_
  case hF =>
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> simp [Apart, hQ, hP10, hW]
  exact Triple.of_imp fun _ h => Grown.weaken h (fun f hf => hf) (Nat.le_refl _) (by omega)

/-- Round 15: the index of chain 15 at 0x25, then the call of the chain. -/
theorem wots_seg_15 (hfork : .shapella ≤ fork) {dg p ret : U256}
    {rest : List U256} {size : Nat} {Q P10 W E : ByteArray} {gas : Nat}
    (hQ : Q.size = 37) (hsize : 0xa0 ≤ size) (hrest : rest.length ≤ 1000)
    (hgas : 44 ≤ gas) :
    Hoare fork (Known CODE message 0x1dd7 (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) size
        [(0, chainA Q 14), (0, Q), (0x60, P10), (0x6a, W), (0x8a, E)] gas state
        substate returnData)
      (Known CODE message 0x375
        (dShift dg 15 :: cdWord message.data p (4 + 20 * 15) :: 0x1e0c ::
          p :: 0x310 :: dg :: 0x2375 :: ret :: rest) size
        [(0, chainA Q 15), (0, Q), (0x60, P10), (0x6a, W), (0x8a, E)]
        (gas - 44) state substate returnData) := by
  iterate 13 sp_stepK [hQ]
  refine Triple.of_imp fun _ h => ?_
  have h1 := h.mono (fewer := [(0x25, wordBytes (indexWord 15)), (0, Q), (0x60, P10),
    (0x6a, W), (0x8a, E)]) (by simp [indexWord])
  have h2 := h1.readFacts (start := 0) (length := 41) (readFacts_chainA hQ)
  exact h2.mono (by simp)

/-- Round 15: the end of chain 14 is stored, then chain 15 runs. -/
theorem wots_round_15 (hfork : .shapella ≤ fork) {dg p ret : U256}
    {rest : List U256} {data Q P10 W : ByteArray} {budget : Nat}
    (hdata : data = message.data) (hQ : Q.size = 37) (hP10 : P10.size = 10)
    (hW : W.size = 32) (hrest : rest.length ≤ 990)
    (hb : 51 + chainGas (digit (dShift dg 15)) ≤ budget) :
    Hoare fork (WotsPre message 0x1dd2 (endWord data Q dg p 14)
        (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) (chainA Q 14) Q P10 W
        (ends data Q dg p 14) budget state substate returnData)
      (WotsPre message 0x1e0c (endWord data Q dg p 15)
        (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) (chainA Q 15) Q P10 W (ends data Q dg p 15)
        (budget - (51 + chainGas (digit (dShift dg 15)))) state substate
        returnData) := by
  subst hdata
  have hA : ∀ i, (chainA Q i).size = 41 := fun i => by
    rw [ByteArray.size_append, hQ, size_memoryReadBytes (by rw [size_wordBytes]; omega)]
  unfold WotsPre
  refine Triple.seq (Grown.lift (cost := 4) (fun size gas hs hg => by
    sp_stepK
    sp_stepK
    exact Triple.of_imp fun _ h => h) (by omega)) ?_
  refine Triple.seq (storeEnd (pc := 0x1dd6) (by sp_code) (by sp_code)
    (by rw [hA]; omega) (by omega) hP10 hW (by rw [size_ends]) (by unfold WOTS_TOP; omega)
    (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := 44) (fun size gas hs hg =>
    wots_seg_15 hfork hQ (by omega) (by omega) hg) (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := chainGas (digit (dShift dg 15)))
    (fun size gas hs hg => chain hfork (hA _) ?hF (by omega)
      (by simp only [List.length_cons]; omega) (valid_dest (by decide)) hg) (by omega)) ?_
  case hF =>
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> simp [Apart, hQ, hP10, hW]
  exact Triple.of_imp fun _ h => Grown.weaken h (fun f hf => hf) (Nat.le_refl _) (by omega)

/-- Round 16: the index of chain 16 at 0x25, then the call of the chain. -/
theorem wots_seg_16 (hfork : .shapella ≤ fork) {dg p ret : U256}
    {rest : List U256} {size : Nat} {Q P10 W E : ByteArray} {gas : Nat}
    (hQ : Q.size = 37) (hsize : 0xa0 ≤ size) (hrest : rest.length ≤ 1000)
    (hgas : 44 ≤ gas) :
    Hoare fork (Known CODE message 0x1e11 (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) size
        [(0, chainA Q 15), (0, Q), (0x60, P10), (0x6a, W), (0x8a, E)] gas state
        substate returnData)
      (Known CODE message 0x375
        (dShift dg 16 :: cdWord message.data p (4 + 20 * 16) :: 0x1e46 ::
          p :: 0x310 :: dg :: 0x2375 :: ret :: rest) size
        [(0, chainA Q 16), (0, Q), (0x60, P10), (0x6a, W), (0x8a, E)]
        (gas - 44) state substate returnData) := by
  iterate 13 sp_stepK [hQ]
  refine Triple.of_imp fun _ h => ?_
  have h1 := h.mono (fewer := [(0x25, wordBytes (indexWord 16)), (0, Q), (0x60, P10),
    (0x6a, W), (0x8a, E)]) (by simp [indexWord])
  have h2 := h1.readFacts (start := 0) (length := 41) (readFacts_chainA hQ)
  exact h2.mono (by simp)

/-- Round 16: the end of chain 15 is stored, then chain 16 runs. -/
theorem wots_round_16 (hfork : .shapella ≤ fork) {dg p ret : U256}
    {rest : List U256} {data Q P10 W : ByteArray} {budget : Nat}
    (hdata : data = message.data) (hQ : Q.size = 37) (hP10 : P10.size = 10)
    (hW : W.size = 32) (hrest : rest.length ≤ 990)
    (hb : 51 + chainGas (digit (dShift dg 16)) ≤ budget) :
    Hoare fork (WotsPre message 0x1e0c (endWord data Q dg p 15)
        (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) (chainA Q 15) Q P10 W
        (ends data Q dg p 15) budget state substate returnData)
      (WotsPre message 0x1e46 (endWord data Q dg p 16)
        (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) (chainA Q 16) Q P10 W (ends data Q dg p 16)
        (budget - (51 + chainGas (digit (dShift dg 16)))) state substate
        returnData) := by
  subst hdata
  have hA : ∀ i, (chainA Q i).size = 41 := fun i => by
    rw [ByteArray.size_append, hQ, size_memoryReadBytes (by rw [size_wordBytes]; omega)]
  unfold WotsPre
  refine Triple.seq (Grown.lift (cost := 4) (fun size gas hs hg => by
    sp_stepK
    sp_stepK
    exact Triple.of_imp fun _ h => h) (by omega)) ?_
  refine Triple.seq (storeEnd (pc := 0x1e10) (by sp_code) (by sp_code)
    (by rw [hA]; omega) (by omega) hP10 hW (by rw [size_ends]) (by unfold WOTS_TOP; omega)
    (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := 44) (fun size gas hs hg =>
    wots_seg_16 hfork hQ (by omega) (by omega) hg) (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := chainGas (digit (dShift dg 16)))
    (fun size gas hs hg => chain hfork (hA _) ?hF (by omega)
      (by simp only [List.length_cons]; omega) (valid_dest (by decide)) hg) (by omega)) ?_
  case hF =>
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> simp [Apart, hQ, hP10, hW]
  exact Triple.of_imp fun _ h => Grown.weaken h (fun f hf => hf) (Nat.le_refl _) (by omega)

/-- Round 17: the index of chain 17 at 0x25, then the call of the chain. -/
theorem wots_seg_17 (hfork : .shapella ≤ fork) {dg p ret : U256}
    {rest : List U256} {size : Nat} {Q P10 W E : ByteArray} {gas : Nat}
    (hQ : Q.size = 37) (hsize : 0xa0 ≤ size) (hrest : rest.length ≤ 1000)
    (hgas : 44 ≤ gas) :
    Hoare fork (Known CODE message 0x1e4b (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) size
        [(0, chainA Q 16), (0, Q), (0x60, P10), (0x6a, W), (0x8a, E)] gas state
        substate returnData)
      (Known CODE message 0x375
        (dShift dg 17 :: cdWord message.data p (4 + 20 * 17) :: 0x1e80 ::
          p :: 0x310 :: dg :: 0x2375 :: ret :: rest) size
        [(0, chainA Q 17), (0, Q), (0x60, P10), (0x6a, W), (0x8a, E)]
        (gas - 44) state substate returnData) := by
  iterate 13 sp_stepK [hQ]
  refine Triple.of_imp fun _ h => ?_
  have h1 := h.mono (fewer := [(0x25, wordBytes (indexWord 17)), (0, Q), (0x60, P10),
    (0x6a, W), (0x8a, E)]) (by simp [indexWord])
  have h2 := h1.readFacts (start := 0) (length := 41) (readFacts_chainA hQ)
  exact h2.mono (by simp)

/-- Round 17: the end of chain 16 is stored, then chain 17 runs. -/
theorem wots_round_17 (hfork : .shapella ≤ fork) {dg p ret : U256}
    {rest : List U256} {data Q P10 W : ByteArray} {budget : Nat}
    (hdata : data = message.data) (hQ : Q.size = 37) (hP10 : P10.size = 10)
    (hW : W.size = 32) (hrest : rest.length ≤ 990)
    (hb : 51 + chainGas (digit (dShift dg 17)) ≤ budget) :
    Hoare fork (WotsPre message 0x1e46 (endWord data Q dg p 16)
        (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) (chainA Q 16) Q P10 W
        (ends data Q dg p 16) budget state substate returnData)
      (WotsPre message 0x1e80 (endWord data Q dg p 17)
        (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) (chainA Q 17) Q P10 W (ends data Q dg p 17)
        (budget - (51 + chainGas (digit (dShift dg 17)))) state substate
        returnData) := by
  subst hdata
  have hA : ∀ i, (chainA Q i).size = 41 := fun i => by
    rw [ByteArray.size_append, hQ, size_memoryReadBytes (by rw [size_wordBytes]; omega)]
  unfold WotsPre
  refine Triple.seq (Grown.lift (cost := 4) (fun size gas hs hg => by
    sp_stepK
    sp_stepK
    exact Triple.of_imp fun _ h => h) (by omega)) ?_
  refine Triple.seq (storeEnd (pc := 0x1e4a) (by sp_code) (by sp_code)
    (by rw [hA]; omega) (by omega) hP10 hW (by rw [size_ends]) (by unfold WOTS_TOP; omega)
    (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := 44) (fun size gas hs hg =>
    wots_seg_17 hfork hQ (by omega) (by omega) hg) (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := chainGas (digit (dShift dg 17)))
    (fun size gas hs hg => chain hfork (hA _) ?hF (by omega)
      (by simp only [List.length_cons]; omega) (valid_dest (by decide)) hg) (by omega)) ?_
  case hF =>
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> simp [Apart, hQ, hP10, hW]
  exact Triple.of_imp fun _ h => Grown.weaken h (fun f hf => hf) (Nat.le_refl _) (by omega)

/-- Round 18: the index of chain 18 at 0x25, then the call of the chain. -/
theorem wots_seg_18 (hfork : .shapella ≤ fork) {dg p ret : U256}
    {rest : List U256} {size : Nat} {Q P10 W E : ByteArray} {gas : Nat}
    (hQ : Q.size = 37) (hsize : 0xa0 ≤ size) (hrest : rest.length ≤ 1000)
    (hgas : 44 ≤ gas) :
    Hoare fork (Known CODE message 0x1e85 (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) size
        [(0, chainA Q 17), (0, Q), (0x60, P10), (0x6a, W), (0x8a, E)] gas state
        substate returnData)
      (Known CODE message 0x375
        (dShift dg 18 :: cdWord message.data p (4 + 20 * 18) :: 0x1eba ::
          p :: 0x310 :: dg :: 0x2375 :: ret :: rest) size
        [(0, chainA Q 18), (0, Q), (0x60, P10), (0x6a, W), (0x8a, E)]
        (gas - 44) state substate returnData) := by
  iterate 13 sp_stepK [hQ]
  refine Triple.of_imp fun _ h => ?_
  have h1 := h.mono (fewer := [(0x25, wordBytes (indexWord 18)), (0, Q), (0x60, P10),
    (0x6a, W), (0x8a, E)]) (by simp [indexWord])
  have h2 := h1.readFacts (start := 0) (length := 41) (readFacts_chainA hQ)
  exact h2.mono (by simp)

/-- Round 18: the end of chain 17 is stored, then chain 18 runs. -/
theorem wots_round_18 (hfork : .shapella ≤ fork) {dg p ret : U256}
    {rest : List U256} {data Q P10 W : ByteArray} {budget : Nat}
    (hdata : data = message.data) (hQ : Q.size = 37) (hP10 : P10.size = 10)
    (hW : W.size = 32) (hrest : rest.length ≤ 990)
    (hb : 51 + chainGas (digit (dShift dg 18)) ≤ budget) :
    Hoare fork (WotsPre message 0x1e80 (endWord data Q dg p 17)
        (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) (chainA Q 17) Q P10 W
        (ends data Q dg p 17) budget state substate returnData)
      (WotsPre message 0x1eba (endWord data Q dg p 18)
        (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) (chainA Q 18) Q P10 W (ends data Q dg p 18)
        (budget - (51 + chainGas (digit (dShift dg 18)))) state substate
        returnData) := by
  subst hdata
  have hA : ∀ i, (chainA Q i).size = 41 := fun i => by
    rw [ByteArray.size_append, hQ, size_memoryReadBytes (by rw [size_wordBytes]; omega)]
  unfold WotsPre
  refine Triple.seq (Grown.lift (cost := 4) (fun size gas hs hg => by
    sp_stepK
    sp_stepK
    exact Triple.of_imp fun _ h => h) (by omega)) ?_
  refine Triple.seq (storeEnd (pc := 0x1e84) (by sp_code) (by sp_code)
    (by rw [hA]; omega) (by omega) hP10 hW (by rw [size_ends]) (by unfold WOTS_TOP; omega)
    (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := 44) (fun size gas hs hg =>
    wots_seg_18 hfork hQ (by omega) (by omega) hg) (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := chainGas (digit (dShift dg 18)))
    (fun size gas hs hg => chain hfork (hA _) ?hF (by omega)
      (by simp only [List.length_cons]; omega) (valid_dest (by decide)) hg) (by omega)) ?_
  case hF =>
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> simp [Apart, hQ, hP10, hW]
  exact Triple.of_imp fun _ h => Grown.weaken h (fun f hf => hf) (Nat.le_refl _) (by omega)

/-- Round 19: the index of chain 19 at 0x25, then the call of the chain. -/
theorem wots_seg_19 (hfork : .shapella ≤ fork) {dg p ret : U256}
    {rest : List U256} {size : Nat} {Q P10 W E : ByteArray} {gas : Nat}
    (hQ : Q.size = 37) (hsize : 0xa0 ≤ size) (hrest : rest.length ≤ 1000)
    (hgas : 44 ≤ gas) :
    Hoare fork (Known CODE message 0x1ebf (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) size
        [(0, chainA Q 18), (0, Q), (0x60, P10), (0x6a, W), (0x8a, E)] gas state
        substate returnData)
      (Known CODE message 0x375
        (dShift dg 19 :: cdWord message.data p (4 + 20 * 19) :: 0x1ef4 ::
          p :: 0x310 :: dg :: 0x2375 :: ret :: rest) size
        [(0, chainA Q 19), (0, Q), (0x60, P10), (0x6a, W), (0x8a, E)]
        (gas - 44) state substate returnData) := by
  iterate 13 sp_stepK [hQ]
  refine Triple.of_imp fun _ h => ?_
  have h1 := h.mono (fewer := [(0x25, wordBytes (indexWord 19)), (0, Q), (0x60, P10),
    (0x6a, W), (0x8a, E)]) (by simp [indexWord])
  have h2 := h1.readFacts (start := 0) (length := 41) (readFacts_chainA hQ)
  exact h2.mono (by simp)

/-- Round 19: the end of chain 18 is stored, then chain 19 runs. -/
theorem wots_round_19 (hfork : .shapella ≤ fork) {dg p ret : U256}
    {rest : List U256} {data Q P10 W : ByteArray} {budget : Nat}
    (hdata : data = message.data) (hQ : Q.size = 37) (hP10 : P10.size = 10)
    (hW : W.size = 32) (hrest : rest.length ≤ 990)
    (hb : 51 + chainGas (digit (dShift dg 19)) ≤ budget) :
    Hoare fork (WotsPre message 0x1eba (endWord data Q dg p 18)
        (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) (chainA Q 18) Q P10 W
        (ends data Q dg p 18) budget state substate returnData)
      (WotsPre message 0x1ef4 (endWord data Q dg p 19)
        (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) (chainA Q 19) Q P10 W (ends data Q dg p 19)
        (budget - (51 + chainGas (digit (dShift dg 19)))) state substate
        returnData) := by
  subst hdata
  have hA : ∀ i, (chainA Q i).size = 41 := fun i => by
    rw [ByteArray.size_append, hQ, size_memoryReadBytes (by rw [size_wordBytes]; omega)]
  unfold WotsPre
  refine Triple.seq (Grown.lift (cost := 4) (fun size gas hs hg => by
    sp_stepK
    sp_stepK
    exact Triple.of_imp fun _ h => h) (by omega)) ?_
  refine Triple.seq (storeEnd (pc := 0x1ebe) (by sp_code) (by sp_code)
    (by rw [hA]; omega) (by omega) hP10 hW (by rw [size_ends]) (by unfold WOTS_TOP; omega)
    (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := 44) (fun size gas hs hg =>
    wots_seg_19 hfork hQ (by omega) (by omega) hg) (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := chainGas (digit (dShift dg 19)))
    (fun size gas hs hg => chain hfork (hA _) ?hF (by omega)
      (by simp only [List.length_cons]; omega) (valid_dest (by decide)) hg) (by omega)) ?_
  case hF =>
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> simp [Apart, hQ, hP10, hW]
  exact Triple.of_imp fun _ h => Grown.weaken h (fun f hf => hf) (Nat.le_refl _) (by omega)

/-- Round 20: the index of chain 20 at 0x25, then the call of the chain. -/
theorem wots_seg_20 (hfork : .shapella ≤ fork) {dg p ret : U256}
    {rest : List U256} {size : Nat} {Q P10 W E : ByteArray} {gas : Nat}
    (hQ : Q.size = 37) (hsize : 0xa0 ≤ size) (hrest : rest.length ≤ 1000)
    (hgas : 44 ≤ gas) :
    Hoare fork (Known CODE message 0x1ef9 (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) size
        [(0, chainA Q 19), (0, Q), (0x60, P10), (0x6a, W), (0x8a, E)] gas state
        substate returnData)
      (Known CODE message 0x375
        (dShift dg 20 :: cdWord message.data p (4 + 20 * 20) :: 0x1f2e ::
          p :: 0x310 :: dg :: 0x2375 :: ret :: rest) size
        [(0, chainA Q 20), (0, Q), (0x60, P10), (0x6a, W), (0x8a, E)]
        (gas - 44) state substate returnData) := by
  iterate 13 sp_stepK [hQ]
  refine Triple.of_imp fun _ h => ?_
  have h1 := h.mono (fewer := [(0x25, wordBytes (indexWord 20)), (0, Q), (0x60, P10),
    (0x6a, W), (0x8a, E)]) (by simp [indexWord])
  have h2 := h1.readFacts (start := 0) (length := 41) (readFacts_chainA hQ)
  exact h2.mono (by simp)

/-- Round 20: the end of chain 19 is stored, then chain 20 runs. -/
theorem wots_round_20 (hfork : .shapella ≤ fork) {dg p ret : U256}
    {rest : List U256} {data Q P10 W : ByteArray} {budget : Nat}
    (hdata : data = message.data) (hQ : Q.size = 37) (hP10 : P10.size = 10)
    (hW : W.size = 32) (hrest : rest.length ≤ 990)
    (hb : 51 + chainGas (digit (dShift dg 20)) ≤ budget) :
    Hoare fork (WotsPre message 0x1ef4 (endWord data Q dg p 19)
        (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) (chainA Q 19) Q P10 W
        (ends data Q dg p 19) budget state substate returnData)
      (WotsPre message 0x1f2e (endWord data Q dg p 20)
        (p :: 0x310 :: dg :: 0x2375 :: ret :: rest) (chainA Q 20) Q P10 W (ends data Q dg p 20)
        (budget - (51 + chainGas (digit (dShift dg 20)))) state substate
        returnData) := by
  subst hdata
  have hA : ∀ i, (chainA Q i).size = 41 := fun i => by
    rw [ByteArray.size_append, hQ, size_memoryReadBytes (by rw [size_wordBytes]; omega)]
  unfold WotsPre
  refine Triple.seq (Grown.lift (cost := 4) (fun size gas hs hg => by
    sp_stepK
    sp_stepK
    exact Triple.of_imp fun _ h => h) (by omega)) ?_
  refine Triple.seq (storeEnd (pc := 0x1ef8) (by sp_code) (by sp_code)
    (by rw [hA]; omega) (by omega) hP10 hW (by rw [size_ends]) (by unfold WOTS_TOP; omega)
    (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := 44) (fun size gas hs hg =>
    wots_seg_20 hfork hQ (by omega) (by omega) hg) (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := chainGas (digit (dShift dg 20)))
    (fun size gas hs hg => chain hfork (hA _) ?hF (by omega)
      (by simp only [List.length_cons]; omega) (valid_dest (by decide)) hg) (by omega)) ?_
  case hF =>
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> simp [Apart, hQ, hP10, hW]
  exact Triple.of_imp fun _ h => Grown.weaken h (fun f hf => hf) (Nat.le_refl _) (by omega)

end LeanSphincsFv
