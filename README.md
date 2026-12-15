# lean-sphincs-fv

This repository proves in Lean 4 that the EVM verifier of leanSPHINCS answers exactly what the scheme accepts.
The verifier is `evm/src/LeanSphincs.sol` of [ethereum/lean-sphincs](https://github.com/ethereum/lean-sphincs).
The proof is about its runtime bytecode, the 11,918 bytes that `forge build` produces, so the compiler is not trusted.

## The theorem

The main theorem is `answers`, in `LeanSphincsFv/Main.lean`.
Its hypotheses are:

- the fork is Shanghai or a later one, with EthLib's one gas counter (from Glamsterdam, not the state gas meter of EIP-8037);
- the calldata is shorter than `2 ^ 64` bytes;
- the call has at least 91,194 gas.

The caller, the value, the calldata, the static flag and the state are all free.
From the first byte of the code, the call then stops, and:

- it returns the ABI word 1 when the call carries no value, the calldata decodes as `verify(bytes32,bytes32,bytes32,bytes32,bytes)`, the padding bytes of `P`, `root` and `m1` are zero, and the scheme accepts the signature;
- it returns the ABI word 0 for every other call that decodes and carries no value;
- it reverts with no output otherwise.

In every case, the state it ends with reads as the state it started from, and the substate is kept, so the call writes no log.

91,194 gas suffice for every input.
They count only the gas that the code of the verifier uses.
Upstream measures 91,330 gas for any warm call from a test contract: this bound, 100 for the warm `STATICCALL` and 36 for the test contract's opcodes around the call.

The decoding of the calldata is the one that the compiler writes: `decode` in `LeanSphincsFv/Spec.lean` states each of its checks.
The scheme is `Spec.verify` of lean-sphincs, on the key `P[0..20] ‖ root[0..20]` and the message `m0 ‖ m1[0..8]`, with the permutation of its model answered by its own Keccak-f[1600].

The gas is EthLib's one counter.
From Glamsterdam, the theorem says nothing about the state gas meter of EIP-8037.
The bound of 91,194 gas is the most expensive path through the three layers.
A layer whose digits do not sum to 375 returns 0 before its chains, so the call stops there.
Each layer that passes is charged its worst digits that sum to 375: 18,255 gas of chains.
The most expensive path is the one where all three layers pass.
The FORS and Merkle path subroutines cost the same gas on every path.

## Where each part comes from

The proof takes each of its two parts from one source.

- The EVM comes from [EthLib](https://github.com/ethereum/EthLib): the semantics of every opcode and its gas, and the program logic that steps through a bytecode.
- The cryptography comes from lean-sphincs (`formal/`): the scheme in `Scheme/Spec.lean` and its Keccak-256 in `Scheme/Keccak.lean`.

Nothing about leanSPHINCS goes into EthLib, and the repository does not restate the scheme.
It repeats two things from lean-sphincs, because no library of it exports them without its whole proof stack: three lemmas on `List.toChunks`, and the oracles with which lean-sphincs runs its test vectors.

The two sources meet once.
The `KECCAK256` opcode hashes with EthLib's Keccak-256, and the scheme with the Keccak-256 of lean-sphincs.
The theorem `keccak256_eq` proves that the two give the same 32 bytes on every input:

- the two permutations are equal on every state, round by round (`LeanSphincsFv/Keccak/Permutation.lean`);
- the two sponges pad alike, absorb the same blocks of 136 bytes, and squeeze the same four lanes (`LeanSphincsFv/Keccak/Sponge.lean`).

## How the proof is laid out

The compiler kept the internal functions of the verifier as subroutines, so each one is proved once, for every caller:

- `LeanSphincsFv/Steps.lean`, `Grown.lean`, `Bytes.lean`, `Run.lean` and `Lists.lean`: the step tactics and the lemmas on bytes, runs and lists that the three folders share;
- `LeanSphincsFv/Tree/`: the FORS subroutine at `0xa9` and the two Merkle path subroutines at `0x238a` and `0x24e8`, from one lemma for a level at any height;
- `LeanSphincsFv/Wots/`: the chain subroutine at `0x375`, at every digit, and the one-time key subroutine at `0x19f1`, which returns 0 unless its digits sum to 375;
- `LeanSphincsFv/Body/`: the dispatcher and the decoding of the calldata, the digest, the 17 FORS calls, the three layers, the answer, and `Spec.verify` rewritten in the order of the code.

Some files are written by the scripts in `tools/`, from the bytecode.
CI fails if a script writes a different file.

`Checks/Axioms.lean` fails the build if `answers` or `keccak256_eq` rests on anything but Lean's three standard axioms: `propext`, `Classical.choice` and `Quot.sound`.

## Versions

- lean-sphincs at `27c690a43`; `evm/` and `scripts/scheme.py` are copies of its files at that commit.
- EthLib at `9628260d5`.
- Lean `v4.36.0`, Mathlib `fc4f59e57`, VCVio `f1e63c78` (the version that lean-sphincs pins; the EVM proofs do not import VCVio).
- solc 0.8.39 with the settings of `evm/foundry.toml`: the runtime code has SHA-256 `5f6bd3a62b12f86d64c7fc9f57e8c015666352d575b620b610e84c185a4f7877`.

## Build

```sh
cd evm && forge build --skip test && cd ..
python3 tools/generate-code.py --check
lake exe cache get
lake build --wfail LeanSphincsFv Checks
```
