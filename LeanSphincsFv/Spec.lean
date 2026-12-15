module

public import EthLib.Execution.Evm.Machine.Memory
public import Scheme.Spec

/-!
# What a call of the verifier must answer

- The compiler's decoder reads the calldata of `verify(bytes32,bytes32,bytes32,bytes32,bytes)`.
- A call that decodes and carries no value returns whether the verifier accepts them.
- The scheme is leanSPHINCS (lean-sphincs, `Scheme/Spec.lean`) over Keccak-f[1600].
-/

@[expose] public section

namespace LeanSphincsFv

open OracleComp OracleSpec
open leanSphincs leanSphincs.Model
open EthLib.Execution.Evm (bufferRead)

/-! ## leanSPHINCS over Keccak-f[1600] -/

/-- The oracles of the model, answered by Keccak-f[1600]. -/
def keccakF : QueryImpl RandomPermutationOracles Id
  -- lean-sphincs runs its test vectors with the same oracles (`Tests/Spec.lean`).
  --
  -- The verifier asks for no coin, so this answer is never read.
  | .inl n => (0 : Fin (n + 1))
  -- A forward query of the permutation gets Keccak-f[1600] of its state.
  | .inr (.forward x) => Keccak.keccakF1600 x
  -- The verifier makes no inverse query, so this answer is never read.
  | .inr (.inverse y) => y

/-- A computation of the scheme, run over Keccak-f[1600]. -/
def run {α : Type} (x : Spec.Perm α) : α :=
  Id.run (simulateQ keccakF x)

/-! ## The calldata -/

/-- The selector of `verify(bytes32,bytes32,bytes32,bytes32,bytes)`. -/
def SELECTOR : Nat := 0xf2fd7e98

/-- The 32 bytes of the calldata from byte `start`, as CALLDATALOAD reads them. -/
def word (data : ByteArray) (start : Nat) : List UInt8 :=
  -- Bytes past the end of the calldata read as zero.
  bufferRead data start 32

/-- The arguments of a call, as the decoder gives them to the function. -/
structure Call where
  /-- The first word of the public key: `P` in its 20 high bytes. -/
  P : List UInt8
  /-- The second word of the public key: the root in its 20 high bytes. -/
  root : List UInt8
  /-- The first 32 bytes of the message. -/
  m0 : List UInt8
  /-- The last 8 bytes of the message, in the 8 high bytes of the word. -/
  m1 : List UInt8
  /-- The bytes of the signature. -/
  sig : List UInt8

/-- The arguments of the calldata, or nothing when the code reverts on it. -/
def decode (data : ByteArray) : Option Call :=
  -- The checks are those of the compiler's decoder, in its order.
  --
  -- The check of the value is apart, in the answer of a call.
  --
  -- The code compares with signed comparisons.
  --
  -- They read as unsigned on calldata shorter than `2 ^ 255` bytes.
  --
  -- The selector is that of `verify`, then the head of five words follows it.
  --
  -- The first check mirrors the code's own, though the size of the head implies it.
  if 4 ≤ data.size ∧ Spec.toNat (bufferRead data 0 4) = SELECTOR ∧ 4 + 5 * 32 ≤ data.size then
    -- The fifth word of the head: the offset of `sig`, from the first byte after the selector.
    let offset := Spec.toNat (word data (4 + 4 * 32))
    -- The offset is below `2 ^ 64`, and the 32-byte length word lies inside the calldata.
    if offset < 2 ^ 64 ∧ 4 + offset + 31 < data.size then
      -- The length word of `sig`, at the offset.
      let length := Spec.toNat (word data (4 + offset))
      -- The length is below `2 ^ 64`, and `sig` ends at or before the end of the calldata.
      if length < 2 ^ 64 ∧ 4 + offset + 32 + length ≤ data.size then
        -- The four words, then the bytes of `sig` after its length word.
        some ⟨word data 4, word data (4 + 32), word data (4 + 2 * 32), word data (4 + 3 * 32),
          bufferRead data (4 + offset + 32) length⟩
      else none
    else none
  else none

/-! ## The answer -/

/-- Whether bytes are all zero. -/
def zeros (bytes : List UInt8) : Bool :=
  bytes.all (· == 0)

/-- Whether the verifier accepts the arguments of a call.

- The 12 low bytes of the words of `P` and of the root are zero.
- The 24 low bytes of `m1` are zero.
- leanSPHINCS accepts the signature under the 40-byte key `P[0..20] ‖ root[0..20]`.
- The signed message is the 40 bytes `m0 ‖ m1[0..8]`. -/
def accepts (call : Call) : Bool :=
  zeros (call.P.drop Spec.N) && zeros (call.root.drop Spec.N) && zeros (call.m1.drop 8) &&
    run (Spec.verify (call.P.take Spec.N ++ call.root.take Spec.N) (call.m0 ++ call.m1.take 8)
      call.sig)

end LeanSphincsFv
