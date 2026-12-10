module

public import LeanSphincsFv.Code
public import LeanSphincsFv.Spec
public import LeanSphincsFv.Body.Body
public import LeanSphincsFv.Body.Dispatch
public import EthLib.Execution.Proofs.Blocks.SystemCall.Contract

/-!
# `LeanSphincs` answers exactly what leanSPHINCS accepts

A call that decodes and carries no value returns the ABI word 1 when the verifier accepts its
arguments, and the word 0 otherwise.

Any other call reverts with no output.

Either way the call keeps the state and the substate, so it adds no log.
-/

@[expose] public section

namespace LeanSphincsFv

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks.SystemContract (Answer)

/-- A sound upper bound on the gas of every path of the code: 148,015.

- the dispatcher, from the first byte of the code to the body;
- the body: the length check, the digest, the 16 FORS trees and the hash of their roots, then
  the one-time key and the path of each of the three layers, and the answer.

Each part is the sum of the gas of proved segments, and each subroutine call is charged its most
expensive path. -/
def GAS_BOUND : Nat := DISPATCH_GAS + BODY_GAS

/-- What a call returns: the ABI word of `accepts` for calldata that decodes and no value.

Nothing is a revert with no output. -/
def answer {fork : Fork} (message : Message fork) : Option U256 :=
  match decode message.data with
  | none => none
  | some call => if message.value = 0 then some (if accepts call then 1 else 0) else none

/-- **The deployed code answers what the verifier accepts.**

It returns the word 1 or 0 for calldata that decodes and no value, and reverts with no output
otherwise.

The gas is EthLib's one counter, not the two-dimensional meter of EIP-8037 from Glamsterdam.

At Hegotá the statement is about EthLib's rules for a fork it does not yet specify. -/
theorem answers {fork : Fork}
    -- Every fork from Shanghai: the code uses no opcode newer than PUSH0.
    (hfork : .shapella ≤ fork)
    -- The caller, the value, the calldata and the static flag are all left free here.
    {message : Message fork} {gas : Nat}
    {state : TransactionState} {substate : Substate} {returnData : ByteArray}
    -- No chain can pay for `2 ^ 64` bytes of calldata.
    (hdata : message.data.size < 2 ^ 64)
    -- Enough gas for the longest path through the code.
    (hgas : GAS_BOUND ≤ gas) :
    -- From the first byte of the code, the frame runs to a stop, and:
    Spec fork (At CODE message 0 [] .empty gas state substate returnData) fun evm =>
      -- it returns the answer, or reverts with no output, keeping the state;
      Answer state (answer message) evm ∧
      -- it keeps the substate, so it writes no log, takes no access and claims no refund.
      evm.substate = substate := by
  have hg : DISPATCH_GAS + BODY_GAS ≤ gas := hgas
  refine Spec.seq (Triple.of_imp fun _ h => known_of_at_empty h) ?_
  refine dispatch hfork hdata (fun h => ?_) (by omega) fun hv hdec ho hl hend => ?_
  · -- A call that does not decode, or that carries value, answers nothing.
    unfold answer
    rcases h with h | h
    · rw [h]
    · split
      · rfl
      · rw [ite_eq_right h]
  · -- A call that decodes and carries no value answers the flag of `accepts`.
    have hp : (add 36#256 (OFF message)).toNat = (OFF message).toNat + 36 := by
      rw [add, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hans : answer message = some (if accepts
        ⟨(wordBytes (loadWord message.data 4 32)).data.toList,
        (wordBytes (loadWord message.data 36 32)).data.toList,
        (wordBytes (loadWord message.data 68 32)).data.toList,
        (wordBytes (loadWord message.data 100 32)).data.toList,
        bufferRead message.data (add 36#256 (OFF message)).toNat (LEN message).toNat⟩
        then 1 else 0) := by
      unfold answer
      rw [hdec]
      dsimp only
      rw [ite_eq_left hv, hp, show (OFF message).toNat + 36 = 4 + (OFF message).toNat + 32 by
        omega]
      simp only [wordBytes_loadWord_toList, word, Nat.reduceAdd, Nat.reduceMul]
      rfl
    rw [hans]
    exact body hfork (by rw [hp]; omega) (by omega)

end LeanSphincsFv
