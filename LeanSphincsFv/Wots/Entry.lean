module

public import LeanSphincsFv.Wots.Chain
public import LeanSphincsFv.Grown

/-!
# The one-time key subroutine up to its first chain

From its entry, the subroutine hashes the encoding of the message to the word of the digits,
writes the two addresses, computes the flag of the digit sum and calls the chain subroutine on
chain 0.
-/

@[expose] public section

namespace LeanSphincsFv

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {message : Message fork} {state : TransactionState} {substate : Substate}
  {returnData : ByteArray}

/-- The bytes of `P` that a frame of the subroutine knows at 0 and at 0x60: the first 8 bytes of
the word of `P`. -/
abbrev P8 (Pw : U256) : ByteArray := memoryReadBytes (wordBytes Pw) 0 8

/-- The 8 bytes of `P` have size 8. -/
theorem size_P8 (Pw : U256) : (P8 Pw).size = 8 :=
  size_memoryReadBytes (by rw [size_wordBytes]; omega)

/-- The word of the digits: Keccak-256 of `P`, the encoding address, the message and the
counter. -/
def digitsWord (Pw base M : U256) (counter : ByteArray) : U256 :=
  keccak (P8 Pw ++ (wordBytes (bitwiseOr base 0x7000000000000000000000000#256) ++
    (memoryReadBytes (wordBytes M) 0 18 ++ counter)))

/-- From its entry, the subroutine hashes the encoding of the message to the word of digits. -/
theorem wots_hash (hfork : .shapella ≤ fork) {M p base ret : U256} {rest : List U256}
    {size : Nat} {Pw : U256} {gas : Nat} (hsize : 0xa0 ≤ size) (hrest : rest.length ≤ 1000)
    (hgas : 93 ≤ gas) :
    Hoare fork (Known CODE message 0x19f2 (M :: p :: base :: ret :: rest) size
        [(0, P8 Pw), (0x60, P8 Pw)] gas state substate returnData)
      (Known CODE message 0x1a18
        (digitsWord Pw base M ⟨(bufferRead message.data p.toNat 4).toArray⟩ ::
          base :: 0x2281 :: p :: ret :: rest) size
        [(0, P8 Pw), (0x60, P8 Pw)] (gas - 93) state substate returnData) := by
  iterate 18 sp_stepK
  exact Triple.of_imp fun _ h => h.mono (by simp)

/-- The flag of the digit sum: 1 when the 36 top digits of `dg` sum to 340, else 0, as the code
computes it with SWAR additions. -/
def okWord (dg : U256) : U256 :=
  equal (bitwiseAnd (bitwiseShr 128#256 (mul (add
    (bitwiseAnd (add (bitwiseAnd (bitwiseShr 112#256 dg) 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f#256)
      (bitwiseAnd (bitwiseShr 116#256 dg) 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f#256))
      0xff00ff00ff00ff00ff00ff00ff00ff00ff#256)
    (bitwiseAnd (bitwiseShr 8#256 (add
      (bitwiseAnd (bitwiseShr 112#256 dg) 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f#256)
      (bitwiseAnd (bitwiseShr 116#256 dg) 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f#256)))
      0xff00ff00ff00ff00ff00ff00ff00ff00ff#256))
    0x100010001000100010001000100010001#256)) 0xffff#256) 340#256

/-- The subroutine writes the two addresses and computes the flag of the digit sum. -/
theorem wots_sum (hfork : .shapella ≤ fork) {dg p base ret : U256} {rest : List U256}
    {size : Nat} {Pw : U256} {gas : Nat} (hsize : 0xa0 ≤ size) (hrest : rest.length ≤ 1000)
    (hgas : 116 ≤ gas) :
    Hoare fork (Known CODE message 0x1a18 (dg :: base :: 0x2281 :: p :: ret :: rest) size
        [(0, P8 Pw), (0x60, P8 Pw)] gas state substate returnData)
      (Known CODE message 0x1a9d (p :: 0x27a :: dg :: 0x2281 :: okWord dg :: ret :: rest) size
        [(8, wordBytes base), (0x68, wordBytes (bitwiseOr base 0x1000000000000000000000000#256)),
          (0, P8 Pw), (0x60, P8 Pw)] (gas - 116) state substate returnData) := by
  iterate 38 sp_stepK
  exact Triple.of_imp fun _ h => h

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

/-- A frame of some size knows that no bytes lie at a position within it. -/
theorem known_addEmpty {code : ByteArray} {pc : Nat} {stack : List U256} {size : Nat}
    {facts : List (Nat × ByteArray)} {gas : Nat} {evm : Evm fork Nat} {s : Nat}
    (h : Known code message pc stack size facts gas state substate returnData evm)
    (hs : s ≤ size) :
    Known code message pc stack size ((s, .empty) :: facts) gas state substate returnData evm :=
  ⟨h.1, h.2.1, h.2.2.1, fun fact hf => by
    rcases List.mem_cons.mp hf with rfl | hf
    · exact holds_empty (by rw [h.2.1]; exact hs)
    · exact h.2.2.2 fact hf⟩

/-- The first call of the chain subroutine, on chain 0. -/
theorem wots_call0 (hfork : .shapella ≤ fork) {dg p base ret ok : U256} {rest : List U256}
    {size : Nat} {Pw : U256} {gas : Nat} (hsize : 0xa0 ≤ size) (hrest : rest.length ≤ 1000)
    (hgas : 37 ≤ gas) :
    Hoare fork (Known CODE message 0x1a9d (p :: 0x27a :: dg :: 0x2281 :: ok :: ret :: rest) size
        [(8, wordBytes base), (0x68, wordBytes (pkWord base)), (0, P8 Pw), (0x60, P8 Pw)] gas
        state substate returnData)
      (Known CODE message 0x376
        (dg :: cdWord message.data p 4 :: 0x1aae :: p :: 0x27a :: dg :: 0x2281 :: ok :: ret ::
          rest) size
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
