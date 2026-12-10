module

public import LeanSphincsFv.Wots.Entry

/-!
# One round of the one-time key: store the end of a chain, then run the next chain

Between two calls of the chain subroutine, the code stores the end of the last chain after the
ends before it, writes the index of the next chain at 0x23, and calls the subroutine.

A frame between two rounds knows the 39 bytes before the step index, the 35 bytes before the chain
index, the first 8 bytes of `P` and the address at 0x60, and the ends so far from 0x88.
-/

@[expose] public section

namespace LeanSphincsFv

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {message : Message fork} {state : TransactionState} {substate : Substate}
  {returnData : ByteArray}

/-- The bound of every write of the subroutine: the end of the last chain end, rounded up. -/
def WOTS_TOP : Nat := 0x320

/-- The frame at a return point of the chain subroutine, with the end `h` of the last chain on
the stack, above `S`. -/
def WotsPre (message : Message fork) (pc : Nat) (h : U256) (S : List U256) (A Q P8 W E : ByteArray)
    (budget : Nat) (state : TransactionState) (substate : Substate) (returnData : ByteArray) :
    Evm fork Nat → Prop :=
  Grown CODE message pc (h :: S) 0xa0 WOTS_TOP
    [(0, A), (0, Q), (0x60, P8), (0x68, W), (0x88, E)] budget state substate returnData

/-- Storing the end of a chain right after the ends before it adds its 18 bytes to them. -/
theorem storeEnd {pc : Nat} (hlt : pc < CODE.size) (hbyte : CODE[pc] = 0x52) {s : Nat}
    {h : U256} {S : List U256} {A Q P8 W E : ByteArray} {budget : Nat}
    (hA : A.size ≤ 0x88) (hQ : Q.size ≤ 0x88) (hP8 : P8.size = 8) (hW : W.size = 32)
    (hE : 0x88 + E.size = s) (htop : s + 32 ≤ WOTS_TOP) (hb : 3 ≤ budget) :
    Hoare fork (Grown CODE message pc (BitVec.ofNat 256 s :: h :: S) 0xa0 WOTS_TOP
        [(0, A), (0, Q), (0x60, P8), (0x68, W), (0x88, E)] budget state substate returnData)
      (Grown CODE message (pc + 1) S 0xa0 WOTS_TOP
        [(0, A), (0, Q), (0x60, P8), (0x68, W),
          (0x88, E ++ memoryReadBytes (wordBytes h) 0 18)] (budget - 3) state substate
        returnData) := by
  have hs : (BitVec.ofNat 256 s).toNat = s := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by unfold WOTS_TOP at htop; omega)
  refine (Grown.mstore hlt hbyte (by rw [hs]; exact htop) (by decide) hb).consequence
    (fun _ h => h) ?_
  rintro evm ⟨size, gas, hlo, hg, hk⟩
  rw [hs] at hk
  -- Every fact lies before the write, so the write keeps them all.
  have hkeep : keep s 32 [(0, A), (0, Q), (0x60, P8), (0x68, W), (0x88, E)] =
      [(0, A), (0, Q), (0x60, P8), (0x68, W), (0x88, E)] := by
    simp only [keep, outside, Apart, List.flatMap_cons, List.flatMap_nil, hP8, hW]
    simp [show A.size ≤ s by omega, show Q.size ≤ s by omega,
      show 0x88 + E.size ≤ s by omega, show 0x60 + 8 ≤ s by omega, show 0x68 + 32 ≤ s by omega]
  rw [hkeep] at hk
  have h1 := hk.read (start := s) (offset := 0) (length := 18) List.mem_cons_self
    (by rw [size_wordBytes]; omega)
  have h2 := h1.join (start := 0x88) (first := E)
    (second := memoryReadBytes (wordBytes h) 0 18) (by simp) (by rw [hE]; simp)
  exact ⟨size, gas, hlo, hg, h2.mono (by simp)⟩

/-- The 39 bytes before the step index, read along the facts after the chain index is written. -/
theorem readFacts_chainA {Q : ByteArray} {w : U256} {F : List (Nat × ByteArray)}
    (hQ : Q.size = 35) :
    readFacts ((0x23, wordBytes w) :: (0, Q) :: F) 0 39 =
      some (Q ++ memoryReadBytes (wordBytes w) 0 4) := by
  repeat (rw [readFacts]; simp only [List.find?_cons, decide_true, decide_false, Bool.and_true,
    hQ, size_wordBytes, memoryReadBytes_of_size hQ, Nat.zero_add,
    Nat.min_def, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceEqDiff,
    ↓reduceIte, Option.map_some, Nat.sub_zero, Nat.sub_self])

/-- The digit word of chain `k`: the word of the digits shifted left by `4 k` bits. -/
def dShift (dg : U256) (k : Nat) : U256 :=
  if k = 0 then dg else bitwiseShl (BitVec.ofNat 256 (4 * k)) dg

/-- The end of chain `k`, as the code computes it. -/
def endWord (data : ByteArray) (Q : ByteArray) (dg p : U256) (k : Nat) : U256 :=
  chainWord (chainA Q k) (dShift dg k) (cdWord data p (4 + 18 * k))

/-- The 18-byte ends of the first `k` chains, one after the other. -/
def ends (data Q : ByteArray) (dg p : U256) : Nat → ByteArray
  | 0 => .empty
  | k + 1 => ends data Q dg p k ++ memoryReadBytes (wordBytes (endWord data Q dg p k)) 0 18

/-- The ends of `k` chains take `18 k` bytes. -/
theorem size_ends (data Q : ByteArray) (dg p : U256) (k : Nat) :
    (ends data Q dg p k).size = 18 * k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [ends, ByteArray.size_append, ih, size_memoryReadBytes (by rw [size_wordBytes]; omega)]
    omega

end LeanSphincsFv
