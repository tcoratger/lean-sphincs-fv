# lean-sphincs-fv

This repository will prove in Lean 4 that the EVM verifier of leanSPHINCS does what the scheme says.
The verifier is `evm/src/LeanSphincs.sol` in [ethereum/lean-sphincs](https://github.com/ethereum/lean-sphincs).
The proof is about its runtime bytecode, the 11,582 bytes that `forge build` produces, so the compiler is not trusted.

The work follows the model of the proof of the leanXMSS proof of possession, [ethereum/leanxmss-evm-verifier#19](https://github.com/ethereum/leanxmss-evm-verifier/pull/19), whose main theorem is `answers`.

## Where each part comes from

The proof takes each of its two parts from one source, and adds no third.

- The EVM comes from [EthLib](https://github.com/ethereum/EthLib): its semantics of every opcode and its gas, and the program logic that steps through a bytecode (`EthLib.Execution.Proofs.Evm.Logic`).
- The cryptography comes from lean-sphincs (`formal/`): the scheme in `Scheme/Spec.lean`, its Keccak-256 in `Scheme/Keccak.lean`, and the security theorems proved over them.

Nothing about leanSPHINCS goes into EthLib, and nothing in this repository restates the scheme.

The two sources meet at one point.
The EVM's `KECCAK256` opcode is defined with EthLib's Keccak-256, and the scheme hashes with the Keccak-256 of lean-sphincs.
So the proof needs one bridge theorem: the two functions give the same 32 bytes on every input.
It has two parts:

1. The sponges agree for any permutation: both are written as `keccak256With f`, so the padding, the reading of lanes and the output are compared once, for every length.
2. The permutations agree: EthLib's `keccakF` and lean-sphincs' `keccakF1600` are equal on every state, round by round.

## The statement

The main theorem will have the shape of `answers` in the leanXMSS proof.
From the first byte of the code, for every caller, calldata and static flag, with enough gas, the call stops and:

- returns the ABI word `true` when the call carries no value, the calldata is a well-formed call of `verify(bytes32,bytes32,bytes32,bytes32,bytes)`, the padding bytes of `P`, `root` and `m1` are zero, and the scheme's `verify` accepts;
- returns the ABI word `false` for a well-formed call that the scheme rejects;
- reverts otherwise;
- in every case leaves the state and the substate unchanged.

The scheme's `verify` is `Spec.verify (P ‖ root) (m0 ‖ m1[0..4]) sig`, with the permutation of the model answered by lean-sphincs' `keccakF1600`.
lean-sphincs runs its test vectors in the same way (`Tests/Spec.lean`, `keccakF` and `run`).

## Evidence so far

- EthLib at `9628260d5` and lean-sphincs at `164608fbb` build together: `lake build --wfail` of `LeanSphincsFv.lean`, which imports the program logic and `Scheme.Spec`.
- Lake picks the VCVio of lean-sphincs (`f1e63c78`), not the one of EthLib (`de1c84d6`). No module that the EVM proofs import depends on VCVio, so the choice changes nothing here.
- The same mathlib (`fc4f59e57`) and toolchain (`v4.36.0`) on both sides.
- `forge build` with solc 0.8.33 and the settings of `evm/foundry.toml` gives 11,582 bytes of runtime code.
- Read by hand against `Spec.verify`: the digest's split into the leaf, the tree and the 16 FORS indices, and the change of tree and leaf from one layer to the next, agree with the contract. This is a reading, not a proof.

## Risks

- The equality of the two permutations is the largest unknown. Two direct attempts on one round timed out, so it needs a proof built step by step: θ, then ρ and π, then χ and ι, each lane by lane.
- The verifier is unrolled. The FORS trees, the chains and the Merkle paths repeat with different constants, so, as in the leanXMSS proof, their lemmas are written by scripts and checked by the kernel, and CI checks that the scripts write the same files.
- `via_ir` may inline the internal functions (`fors`, `wots`, `chain`, `path5`, `path18`) or keep them as subroutines. The shape of the bytecode decides between EthLib's subroutine rules and relocated blocks.
- The ABI decoding of the `bytes` argument, which Solidity adds before the assembly block, has to be stated and proved for every offset, the non-canonical ones included.
- Gas: a sound upper bound, as in the leanXMSS proof, from the sum of the proved segments.

## Plan

1. Write the bytecode as one number, from the forge artifact, with a script and a CI check.
2. State the main theorem and the scheme's `verify` over `keccakF1600`, and have the statement audited before any proof.
3. Prove the Keccak bridge.
4. Prove the dispatcher and the ABI decoding.
5. Prove the verifier segment by segment: the digest, FORS, the three WOTS+C layers and the Merkle paths, each with its gas.
6. Connect the run to `Spec.verify`.
7. CI: rebuild the contract, check the generated files, build the proofs with warnings as errors, and print the axioms.

Every defect found in lean-sphincs' `evm/` folder along the way is fixed here and reported.
