module

public import LeanSphincsFv.Wots.Entry

/-!
# One round of the one-time key

- A round stores the end of the last chain after the others, from 0x8a.
- It writes the index of the next chain at 0x25, and runs that chain.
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
def WOTS_TOP : Nat := 0x3c0

/-- The frame at a return point of the chain subroutine, with the end `h` of the last chain. -/
def WotsPre (message : Message fork) (pc : Nat) (h : U256) (S : List U256) (A Q P10 W E : ByteArray)
    (budget : Nat) (state : TransactionState) (substate : Substate) (returnData : ByteArray) :
    Evm fork Nat → Prop :=
  Grown CODE message pc (h :: S) 0xa0 WOTS_TOP
    [(0, A), (0, Q), (0x60, P10), (0x6a, W), (0x8a, E)] budget state substate returnData

/-- Storing the end of a chain right after the ends before it adds its 20 bytes to them. -/
theorem storeEnd {pc : Nat} (hlt : pc < CODE.size) (hbyte : CODE[pc] = 0x52) {s : Nat}
    {h : U256} {S : List U256} {A Q P10 W E : ByteArray} {budget : Nat}
    (hA : A.size ≤ 0x8a) (hQ : Q.size ≤ 0x8a) (hP10 : P10.size = 10) (hW : W.size = 32)
    (hE : 0x8a + E.size = s) (htop : s + 32 ≤ WOTS_TOP) (hb : 3 ≤ budget) :
    Hoare fork (Grown CODE message pc (BitVec.ofNat 256 s :: h :: S) 0xa0 WOTS_TOP
        [(0, A), (0, Q), (0x60, P10), (0x6a, W), (0x8a, E)] budget state substate returnData)
      (Grown CODE message (pc + 1) S 0xa0 WOTS_TOP
        [(0, A), (0, Q), (0x60, P10), (0x6a, W),
          (0x8a, E ++ memoryReadBytes (wordBytes h) 0 20)] (budget - 3) state substate
        returnData) := by
  have hs : (BitVec.ofNat 256 s).toNat = s := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by unfold WOTS_TOP at htop; omega)
  refine (Grown.mstore hlt hbyte (by rw [hs]; exact htop) (by decide) hb).consequence
    (fun _ h => h) ?_
  rintro evm ⟨size, gas, hlo, hg, hk⟩
  rw [hs] at hk
  -- Every fact lies before the write, so the write keeps them all.
  have hkeep : keep s 32 [(0, A), (0, Q), (0x60, P10), (0x6a, W), (0x8a, E)] =
      [(0, A), (0, Q), (0x60, P10), (0x6a, W), (0x8a, E)] := by
    simp only [keep, outside, Apart, List.flatMap_cons, List.flatMap_nil, hP10, hW]
    simp [show A.size ≤ s by omega, show Q.size ≤ s by omega,
      show 0x8a + E.size ≤ s by omega, show 0x60 + 10 ≤ s by omega, show 0x6a + 32 ≤ s by omega]
  rw [hkeep] at hk
  have h1 := hk.read (start := s) (offset := 0) (length := 20) List.mem_cons_self
    (by rw [size_wordBytes]; omega)
  have h2 := h1.join (start := 0x8a) (first := E)
    (second := memoryReadBytes (wordBytes h) 0 20) (by simp) (by rw [hE]; simp)
  exact ⟨size, gas, hlo, hg, h2.mono (by simp)⟩

/-- The 41 bytes before the step index, read along the facts after the chain index is written. -/
theorem readFacts_chainA {Q : ByteArray} {w : U256} {F : List (Nat × ByteArray)}
    (hQ : Q.size = 37) :
    readFacts ((0x25, wordBytes w) :: (0, Q) :: F) 0 41 =
      some (Q ++ memoryReadBytes (wordBytes w) 0 4) := by
  sp_read [hQ]

/-- The digit word of chain `k`: the word of the digits shifted left by `4 k` bits. -/
def dShift (dg : U256) (k : Nat) : U256 :=
  if k = 0 then dg else bitwiseShl (BitVec.ofNat 256 (4 * k)) dg

/-- The end of chain `k`, as the code computes it. -/
def endWord (data : ByteArray) (Q : ByteArray) (dg p : U256) (k : Nat) : U256 :=
  chainWord (chainA Q k) (dShift dg k) (cdWord data p (4 + 20 * k))

/-- The 20-byte ends of the first `k` chains, one after the other. -/
def ends (data Q : ByteArray) (dg p : U256) : Nat → ByteArray
  | 0 => .empty
  | k + 1 => ends data Q dg p k ++ memoryReadBytes (wordBytes (endWord data Q dg p k)) 0 20

/-- The ends of `k` chains take `20 k` bytes. -/
theorem size_ends (data Q : ByteArray) (dg p : U256) (k : Nat) :
    (ends data Q dg p k).size = 20 * k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [ends, ByteArray.size_append, ih, size_memoryReadBytes (by rw [size_wordBytes]; omega)]
    omega

end LeanSphincsFv
