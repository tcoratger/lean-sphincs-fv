module

public import EthLib.Execution.Evm.Machine.Memory
public import Scheme.Spec

/-!
# What a call of the verifier must answer

A call of `verify(bytes32 P, bytes32 root, bytes32 m0, bytes32 m1, bytes sig)` decodes its calldata
as the Solidity compiler does, and reverts when the calldata does not decode.

A call that decodes and carries no value returns the ABI word of a boolean: true exactly when the
padding of the key and of the message is zero and leanSPHINCS accepts the signature.

leanSPHINCS is the scheme of lean-sphincs (`Scheme/Spec.lean`), with the permutation of its model
answered by Keccak-f[1600] of lean-sphincs (`Scheme/Keccak.lean`).
-/

@[expose] public section

namespace LeanSphincsFv

open OracleComp OracleSpec
open leanSphincs leanSphincs.Model
open EthLib.Execution.Evm (bufferRead)

/-! ## leanSPHINCS over Keccak-f[1600] -/

/-- The oracles of the model, answered by Keccak-f[1600].

- A forward query of the permutation gets Keccak-f[1600] of its state.
- `Spec.verify` makes no inverse query and asks for no coin, so their answers are never read.

lean-sphincs runs its test vectors with the same oracles (`Tests/Spec.lean`), which no library
exports. -/
def keccakF : QueryImpl RandomPermutationOracles Id
  | .inl n => (0 : Fin (n + 1))
  | .inr (.forward x) => Keccak.keccakF1600 x
  | .inr (.inverse y) => y

/-- A computation of the scheme, run over Keccak-f[1600]. -/
def run {α : Type} (x : Spec.Perm α) : α :=
  Id.run (simulateQ keccakF x)

/-! ## The calldata -/

/-- The selector of `verify(bytes32,bytes32,bytes32,bytes32,bytes)`. -/
def SELECTOR : Nat := 0xf2fd7e98

/-- The 32 bytes of the calldata from byte `start`, as CALLDATALOAD reads them: zero past the end. -/
def word (data : ByteArray) (start : Nat) : List UInt8 :=
  bufferRead data start 32

/-- The arguments of a call, as the decoder gives them to the function. -/
structure Call where
  /-- The first word of the public key: `P` in its 18 high bytes. -/
  P : List UInt8
  /-- The second word of the public key: the root in its 18 high bytes. -/
  root : List UInt8
  /-- The first 32 bytes of the message. -/
  m0 : List UInt8
  /-- The last 4 bytes of the message, in the 4 high bytes of the word. -/
  m1 : List UInt8
  /-- The bytes of the signature. -/
  sig : List UInt8

/-- The arguments of the calldata, or nothing when the code reverts on it.

The checks are those of the decoder that the compiler writes, in its order, without its check of the
value, which `answer` makes:

- the calldata holds a selector, and the selector is that of `verify`;
- the four words and the offset of `sig` follow the selector;
- the offset of `sig` is below `2 ^ 64`, and its 32-byte length word lies inside the calldata;
- the length is below `2 ^ 64`, and the bytes of `sig` end at the end of the calldata or before.

The offset is counted from the first byte after the selector, and the bytes of `sig` follow the
length word.

The code compares with signed comparisons, which read as unsigned on calldata shorter than `2 ^ 255`
bytes.

The first check mirrors the code's own, though the size of the head implies it. -/
def decode (data : ByteArray) : Option Call :=
  -- The selector, then the head of five words.
  if 4 ≤ data.size ∧ Spec.toNat (bufferRead data 0 4) = SELECTOR ∧ 4 + 5 * 32 ≤ data.size then
    -- The fifth word of the head: the offset of `sig`.
    let offset := Spec.toNat (word data (4 + 4 * 32))
    if offset < 2 ^ 64 ∧ 4 + offset + 31 < data.size then
      -- The length word of `sig`, at the offset.
      let length := Spec.toNat (word data (4 + offset))
      if length < 2 ^ 64 ∧ 4 + offset + 32 + length ≤ data.size then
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

- The 14 low bytes of the words of `P` and of the root are zero.
- The 28 low bytes of `m1` are zero.
- leanSPHINCS accepts the signature of the 36-byte message `m0 ‖ m1[0..4]` under the 36-byte key
  `P[0..18] ‖ root[0..18]`. -/
def accepts (call : Call) : Bool :=
  zeros (call.P.drop Spec.N) && zeros (call.root.drop Spec.N) && zeros (call.m1.drop 4) &&
    run (Spec.verify (call.P.take Spec.N ++ call.root.take Spec.N) (call.m0 ++ call.m1.take 4)
      call.sig)

end LeanSphincsFv
