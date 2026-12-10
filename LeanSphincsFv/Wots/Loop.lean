module

public import LeanSphincsFv.Wots.Rounds

/-!
# The rounds one after the other, and the hash of the chain ends

After chain 0, the rounds 1 to 35 run each chain in turn, and the subroutine then hashes `P`, the
address of the public key and the 36 chain ends.
-/

@[expose] public section

namespace LeanSphincsFv

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {message : Message fork} {state : TransactionState} {substate : Substate}
  {returnData : ByteArray}

/-- The gas of the rounds 1 to `n`. -/
def roundsGas (dg : U256) : Nat → Nat
  | 0 => 0
  | n + 1 => roundsGas dg n + (roundGas (n + 1) + chainGas (digit (dShift dg (n + 1))))

/-- The rounds 1 to `n`, for `n` up to 34. -/
theorem wots_rounds (hfork : .shapella ≤ fork) {dg p ok ret : U256} {rest : List U256}
    {data Q P8 W : ByteArray} (hdata : data = message.data) (hQ : Q.size = 35)
    (hP8 : P8.size = 8) (hW : W.size = 32) (hrest : rest.length ≤ 990) :
    ∀ n, n ≤ 34 → ∀ budget, roundsGas dg n ≤ budget →
      Hoare fork (WotsPre message (retPc 0) (endWord data Q dg p 0)
          (p :: 0x27a :: dg :: 0x2281 :: ok :: ret :: rest) (chainA Q 0) Q P8 W
          (ends data Q dg p 0) budget state substate returnData)
        (WotsPre message (retPc n) (endWord data Q dg p n)
          (p :: 0x27a :: dg :: 0x2281 :: ok :: ret :: rest) (chainA Q n) Q P8 W
          (ends data Q dg p n) (budget - roundsGas dg n) state substate returnData)
  | 0, _, budget, _ => Triple.of_imp fun _ h => h
  | n + 1, hn, budget, hb => by
    have ih := wots_rounds (dg := dg) (p := p) (ok := ok) (ret := ret) hfork hdata hQ hP8 hW
      hrest n (by omega) budget
      (by simp only [roundsGas] at hb; omega)
    have hr := wots_round (i := n + 1) (budget := budget - roundsGas dg n) (dg := dg) (ok := ok)
      (ret := ret)
      (rest := rest) (p := p) (state := state) (substate := substate) (returnData := returnData)
      hfork (by omega) (by omega) hdata hQ hP8 hW hrest (by simp only [roundsGas] at hb; omega)
    simp only [Nat.add_sub_cancel] at hr
    refine Triple.seq ih ?_
    have hg : budget - roundsGas dg n - (roundGas (n + 1) + chainGas (digit (dShift dg (n + 1)))) =
        budget - roundsGas dg (n + 1) := by
      simp only [roundsGas]
      omega
    rw [hg] at hr
    exact hr

/-- The bytes of the public key hash, read along the facts: `P`, the address, the 36 ends. -/
theorem readFacts_pk {A Q P8 W E : ByteArray} (hA : A.size = 39) (hQ : Q.size = 35)
    (hP8 : P8.size = 8) (hW : W.size = 32) (hE : E.size = 648) :
    readFacts [(0, A), (0, Q), (0x60, P8), (0x68, W), (0x88, E)] 0x60 0x2b0 =
      some (P8 ++ (W ++ E)) := by
  repeat (rw [readFacts]; simp only [List.find?_cons, decide_true, decide_false,
    Bool.and_true, Bool.and_false, hA, hQ, hP8, hW, hE,
    memoryReadBytes_of_size hP8, memoryReadBytes_of_size hW, memoryReadBytes_of_size hE,
    Nat.zero_add, Nat.min_def, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, Nat.reduceLeDiff,
    Nat.reduceEqDiff, ↓reduceIte, Option.map_some, Nat.sub_self])

/-- The end: the subroutine stores the last chain end, hashes the public key and returns. -/
theorem wots_final {h ok ret : U256} {rest : List U256}
    {A Q P8 W E : ByteArray} {budget : Nat} (hA : A.size = 39) (hQ : Q.size = 35)
    (hP8 : P8.size = 8) (hW : W.size = 32) (hE : E.size = 630) (hrest : rest.length ≤ 1000)
    (hret : isValidJumpDest (validJumpDestinations CODE) ret.toNat = true)
    (hb : 186 ≤ budget) :
    Hoare fork (Grown CODE message 0x2281 (h :: ok :: ret :: rest) 0xa0 WOTS_TOP
        [(0, A), (0, Q), (0x60, P8), (0x68, W), (0x88, E)] budget state substate returnData)
      (Grown CODE message ret.toNat
        (ok :: keccak (P8 ++ (W ++ (E ++ memoryReadBytes (wordBytes h) 0 18))) :: rest) 0xa0
        WOTS_TOP [(0, A), (0, Q), (0x60, P8), (0x68, W),
          (0x88, E ++ memoryReadBytes (wordBytes h) 0 18)] (budget - 186) state substate
        returnData) := by
  have hE' : (E ++ memoryReadBytes (wordBytes h) 0 18).size = 648 := by
    rw [ByteArray.size_append, hE, size_memoryReadBytes (by rw [size_wordBytes]; omega)]
  refine Triple.seq (Grown.lift (cost := 4) (fun size gas hs hg => by
    sp_stepK
    sp_stepK
    exact Triple.of_imp fun _ h => h) (by omega)) ?_
  refine Triple.seq (storeEnd (pc := 0x2285) (by sp_code) (by sp_code) (by omega) (by omega) hP8
    hW (by rw [hE]) (by unfold WOTS_TOP; omega) (by omega)) ?_
  refine Triple.seq (Grown.lift (cost := 179) (fun size gas hs hg => by
    sp_stepK
    sp_stepK
    refine Triple.seq (keccak256_known_read (start := 0x60) (length := 0x2b0) (by sp_code)
      (by sp_code) (readFacts_pk hA hQ hP8 hW hE') (by evm_mem; omega)) ?_
    evm_tidyK
    sp_stepK
    sp_stepK
    exact Triple.of_imp fun _ h => h) (by omega)) ?_
  exact Triple.of_imp fun _ h => Grown.weaken h (fun f hf => hf) (Nat.le_refl _) (by omega)

end LeanSphincsFv
