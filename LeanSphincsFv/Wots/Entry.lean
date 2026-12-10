module

public import LeanSphincsFv.Wots.Chain
public import LeanSphincsFv.Grown
public import EthLib.Execution.Proofs.Blocks.SystemCall.Contract

/-!
# The one-time key subroutine up to its first chain

- The subroutine hashes the encoding of the message into the word of the digits.
- It writes the two addresses, returns the word 0 unless the digits sum to 340, then runs chain 0.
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

/-- The bytes of `P` that a frame of the subroutine knows at 0 and at 0x60: `P[0..8]`. -/
abbrev P8 (Pw : U256) : ByteArray := memoryReadBytes (wordBytes Pw) 0 8

/-- The 8 bytes of `P` have size 8. -/
theorem size_P8 (Pw : U256) : (P8 Pw).size = 8 :=
  size_memoryReadBytes (by rw [size_wordBytes]; omega)

/-- The word of the digits: Keccak-256 of `P`, the address, the message and the counter. -/
def digitsWord (Pw base M : U256) (counter : ByteArray) : U256 :=
  keccak (P8 Pw ++ (wordBytes (bitwiseOr base 0x7000000000000000000000000#256) ++
    (memoryReadBytes (wordBytes M) 0 18 ++ counter)))

/-- From its entry, the subroutine hashes the encoding of the message to the word of digits. -/
theorem wots_hash (hfork : .shapella ≤ fork) {M p base ret : U256} {rest : List U256}
    {size : Nat} {Pw : U256} {gas : Nat} (hsize : 0xa0 ≤ size) (hrest : rest.length ≤ 1000)
    (hgas : 87 ≤ gas) :
    Hoare fork (Known CODE message 0x19f1 (M :: p :: base :: ret :: rest) size
        [(0, P8 Pw), (0x60, P8 Pw)] gas state substate returnData)
      (Known CODE message 0x1a13
        (digitsWord Pw base M ⟨(bufferRead message.data p.toNat 4).toArray⟩ ::
          base :: p :: ret :: rest) size
        [(0, P8 Pw), (0x60, P8 Pw)] (gas - 87) state substate returnData) := by
  iterate 16 sp_stepK
  exact Triple.of_imp fun _ h => h.mono (by simp)

/-- A frame that halts with a word, in the start state and substate, answers that word. -/
theorem answer_some_of_halted {g : Nat} {w : U256} {evm : Evm fork Nat}
    (h : Halted false (wordBytes w) g state substate evm) :
    Answer state (some w) evm ∧ evm.substate = substate := by
  obtain ⟨-, herr, hout, -, hst, hss⟩ := h
  exact ⟨⟨hst ▸ EthLib.Execution.State.TransactionState.ReadsAs.refl _, by simpa using herr,
    hout⟩, hss⟩

/-- From 0x2290, the code returns the word 0. -/
theorem returnFalse {S : List U256} {size : Nat} {facts : List (Nat × ByteArray)}
    (hfork : .shapella ≤ fork) (hS : S.length ≤ 1000) (hsize : 32 ≤ size) (hgas : 14 ≤ gas) :
    Spec fork (Known CODE message 0x2290 S size facts gas state substate returnData)
      (fun evm => Answer state (some 0) evm ∧ evm.substate = substate) := by
  sp_stepK
  sp_stepK
  sp_stepK
  sp_stepK
  sp_stepK
  sp_stepK
  exact (return_known (by sp_code) (by sp_code) List.mem_cons_self (by simp [size_wordBytes])
    ).consequence (fun _ h => h) fun _ h => answer_some_of_halted h

/-- The digit sum less 340, as the code computes it: 0 when the 36 top digits sum to 340. -/
abbrev gapWord (dg : U256) : U256 :=
  sub (bitwiseAnd (bitwiseShr 128#256 (mul (add
    (bitwiseAnd (add (bitwiseAnd (bitwiseShr 112#256 dg) 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f#256)
      (bitwiseAnd (bitwiseShr 116#256 dg) 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f#256))
      0xff00ff00ff00ff00ff00ff00ff00ff00ff#256)
    (bitwiseAnd (bitwiseShr 8#256 (add
      (bitwiseAnd (bitwiseShr 112#256 dg) 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f#256)
      (bitwiseAnd (bitwiseShr 116#256 dg) 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f#256)))
      0xff00ff00ff00ff00ff00ff00ff00ff00ff#256))
    0x100010001000100010001000100010001#256)) 0xffff#256) 340#256

/-- On digits that sum to 340, the subroutine writes the two addresses and goes on to chain 0. -/
theorem wots_sum (hfork : .shapella ≤ fork) {dg p base ret : U256} {rest : List U256}
    {size : Nat} {Pw : U256} {gas : Nat} (hsize : 0xa0 ≤ size) (hrest : rest.length ≤ 1000)
    (hgap : gapWord dg = 0) (hgas : 132 ≤ gas) :
    Hoare fork (Known CODE message 0x1a13 (dg :: base :: p :: ret :: rest) size
        [(0, P8 Pw), (0x60, P8 Pw)] gas state substate returnData)
      (Known CODE message 0x1a9f (p :: 0x27a :: dg :: 0x2283 :: ret :: rest) size
        [(8, wordBytes base), (0x68, wordBytes (bitwiseOr base 0x1000000000000000000000000#256)),
          (0, P8 Pw), (0x60, P8 Pw)] (gas - 132) state substate returnData) := by
  iterate 41 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- On digits that do not sum to 340, the subroutine returns the word 0. -/
theorem wots_fail (hfork : .shapella ≤ fork) {dg p base ret : U256} {rest : List U256}
    {size : Nat} {Pw : U256} {gas : Nat} (hsize : 0xa0 ≤ size) (hrest : rest.length ≤ 990)
    (hgap : gapWord dg ≠ 0) (hgas : 137 ≤ gas) :
    Spec fork (Known CODE message 0x1a13 (dg :: base :: p :: ret :: rest) size
        [(0, P8 Pw), (0x60, P8 Pw)] gas state substate returnData)
      (fun evm => Answer state (some 0) evm ∧ evm.substate = substate) := by
  iterate 38 sp_stepK
  exact returnFalse hfork (by simp; omega) (by omega) (by omega)

/-- The word that CALLDATALOAD reads at `p + c`. -/
def cdWord (data : ByteArray) (p : U256) (c : Nat) : U256 :=
  loadWord data (add p (BitVec.ofNat 256 c)).toNat 32

/-- The 35 bytes from 0 before the chain index: `P`, then the address of the one-time key. -/
abbrev chainQ (Pw base : U256) : ByteArray := P8 Pw ++ memoryReadBytes (wordBytes base) 0 27

/-- The 39 bytes from 0 before the step index of chain `i`. -/
abbrev chainA (Q : ByteArray) (i : Nat) : ByteArray :=
  Q ++ memoryReadBytes (wordBytes (indexWord i)) 0 4

/-- The address of the public key of the one-time key, at 0x68. -/
abbrev pkWord (base : U256) : U256 := bitwiseOr base 0x1000000000000000000000000#256

/-- The first call of the chain subroutine, on chain 0. -/
theorem wots_call0 (hfork : .shapella ≤ fork) {dg p base ret : U256} {rest : List U256}
    {size : Nat} {Pw : U256} {gas : Nat} (hsize : 0xa0 ≤ size) (hrest : rest.length ≤ 1000)
    (hgas : 37 ≤ gas) :
    Hoare fork (Known CODE message 0x1a9f (p :: 0x27a :: dg :: 0x2283 :: ret :: rest) size
        [(8, wordBytes base), (0x68, wordBytes (pkWord base)), (0, P8 Pw), (0x60, P8 Pw)] gas
        state substate returnData)
      (Known CODE message 0x375
        (dg :: cdWord message.data p 4 :: 0x1ab0 :: p :: 0x27a :: dg :: 0x2283 :: ret :: rest)
          size
        [(0, chainA (chainQ Pw base) 0), (0, chainQ Pw base), (0x60, P8 Pw),
          (0x68, wordBytes (pkWord base)), (0x88, .empty)] (gas - 37) state substate
        returnData) := by
  iterate 11 sp_stepK
  refine Triple.of_imp fun _ h => ?_
  have h1 := h.join (start := 0) (first := P8 Pw) (second := memoryReadBytes (wordBytes base) 0 27)
    (by evm_fact) (by rw [size_P8]; evm_fact)
  have h2 := h1.readFacts (start := 0) (length := 39) (by evm_read)
  have h3 := known_addEmpty (s := 0x88) h2 (by omega)
  exact h3.mono (by simp [indexWord])

end LeanSphincsFv
