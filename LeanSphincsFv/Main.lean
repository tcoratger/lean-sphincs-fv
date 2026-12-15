module

public import LeanSphincsFv.Code
public import LeanSphincsFv.Spec
public import LeanSphincsFv.Body.Main
public import LeanSphincsFv.Body.Dispatch
public import EthLib.Execution.Proofs.Blocks.SystemCall.Contract

/-!
# The deployed code answers exactly what leanSPHINCS accepts

- A call that decodes and carries no value returns the word 1 or 0, as the verifier accepts or not.
- Any other call reverts with no output.
- Either way, the state it ends with reads as the start state, and it keeps the substate.
-/

@[expose] public section

namespace LeanSphincsFv

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks.SystemContract (Answer)

/-- Gas that suffices for every call of the code to reach its answer: 91,194.

It counts only the gas that the code of the verifier uses, as two parts:

- the dispatcher, from the first byte of the code to the body;
- the body: the length check, the digest, the 17 FORS trees, the three layers and the answer.

Each part is the sum of the gas of proved segments.

- A layer whose digits do not sum to 375 returns 0 before its chains.
- Each layer that passes is charged its worst digits that sum to 375: 18,255 gas of chains.
- The most expensive path is the one where all three layers pass.
- The FORS and Merkle path subroutines cost the same gas on every path.

Upstream's 91,330 for a warm call is measured from a test contract, so it adds two costs:

- 100 for the warm `STATICCALL` to the verifier;
- 36 for the test contract's own opcodes around the call, which read the gas left. -/
def GAS_BOUND : Nat := DISPATCH_GAS + BODY_GAS

/-- The bound for every call, written out. -/
example : GAS_BOUND = 91194 := by decide

/-- What a call returns: whether the verifier accepts, for calldata that decodes and no value.

Nothing is a revert with no output. -/
def answer {fork : Fork} (message : Message fork) : Option U256 :=
  match decode message.data with
  | none => none
  | some call => if message.value = 0 then some (if accepts call then 1 else 0) else none

/-- **The deployed code answers what the verifier accepts.**

From Shanghai on, with calldata below `2 ^ 64` bytes and enough gas, the call returns that answer.

The state it ends with reads as the state it started from, and it keeps the substate.

It has the same accounts, storage, transient storage and codes.

The gas is EthLib's one counter, not the state gas meter of EIP-8037.

At Hegotá, EthLib does not yet specify the fork, so the statement uses its rules as written. -/
theorem answers {fork : Fork}
    -- Every fork from Shanghai: the code uses no opcode newer than PUSH0.
    --
    -- From Glamsterdam, the result is about EthLib's one gas counter.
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
      -- it returns the answer, or reverts with no output, and its state reads as the start state;
      Answer state (answer message) evm ∧
      -- it keeps the substate, so it writes no log, takes no access and claims no refund.
      evm.substate = substate := by
  have hg : DISPATCH_GAS + BODY_GAS ≤ gas := hgas
  -- The empty memory of the first frame is known memory of size 0.
  refine Spec.seq (Triple.of_imp fun _ h => known_of_at_empty h) ?_
  -- Phase: the dispatcher checks the calldata and the value, then jumps to the body.
  refine dispatch hfork hdata (fun h => ?_) (by omega) fun hv hdec ho hl hend => ?_
  · -- A call that does not decode, or that carries value, answers nothing.
    unfold answer
    rcases h with h | h
    · rw [h]
    · split
      · rfl
      · rw [ite_eq_right h]
  · -- A call that decodes and carries no value answers whether the verifier accepts.
    --
    -- The bytes of `sig` start after the selector and the length word: 36 bytes after the offset.
    have hp : (add 36#256 (OFF message)).toNat = (OFF message).toNat + 36 := by
      rw [add, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    -- The arguments of the call are the words that the dispatcher leaves on the stack.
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
    -- Phase: the body returns the word of the verifier.
    exact body hfork (by rw [hp]; omega) (by omega)

/-- Upstream's 91,330 for a warm call: this bound, 100 for the warm call and 36 for measuring. -/
example : 91194 + 100 + 36 = 91330 := by decide

end LeanSphincsFv
