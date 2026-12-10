module

public import LeanSphincsFv.Body.Frames
public import LeanSphincsFv.Body.ForsCalls
public import LeanSphincsFv.Body.Setup

/-!
# The FORS key

After the 16 roots, the code hashes `P[0..8]`, the address word of the FORS roots and the roots,
from 0x60, and calls the one-time key subroutine of the bottom layer with the hash.
-/

@[expose] public section

namespace LeanSphincsFv

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {message : Message fork} {state : TransactionState} {substate : Substate}
  {returnData : ByteArray} {gas size : Nat}

/-- The bytes of the FORS key: `P[0..8]`, the address word and the 16 roots. -/
abbrev rootsPreimage (Pw W : U256) (rs : List U256) : ByteArray :=
  P8 Pw ++ (wordBytes W ++ rootsBytes rs)

/-- The code hashes the roots and calls the one-time key subroutine of the bottom layer. -/
theorem hashRoots {Pw W B0 A0 T p d root m1 : U256}
    {rs : List U256} (hrs : rs.length = 16) (hgas : 125 ≤ gas) :
    Hoare fork (Known CODE message 0x2b91 [B0, 11169#256, A0, p, T, Pw, d, root, m1] size
        (forsFacts Pw W rs) gas state substate returnData)
      (Known CODE message 0x19f2 [keccak (rootsPreimage Pw W rs), add p 3186#256, B0, 11169#256,
        A0, p, T, Pw, d, root, m1] size (forsFacts Pw W rs) (gas - 125) state substate
        returnData) := by
  sp_stepK
  sp_stepK
  have hR : (rootsBytes rs).size = 288 := by rw [size_rootsBytes, hrs]
  refine Triple.seq (Triple.of_imp fun _ h =>
    joinAt (joinAt h (start := 0x68) (mid := 0x88) (first := wordBytes W)
      (second := rootsBytes rs) (by rw [size_wordBytes]) (by simp) (by simp))
      (start := 0x60) (mid := 0x68) (first := P8 Pw) (by rw [size_P8]) (by simp)
      List.mem_cons_self) ?_
  refine Triple.seq (keccak256_known (by sp_code) (by sp_code) List.mem_cons_self
    (by rw [ByteArray.size_append, ByteArray.size_append, size_P8, size_wordBytes, hR]; rfl)
    (by rw [show keccak256Cost 328#256 = 96 from rfl]; omega)) ?_
  refine Triple.seq (Triple.of_imp fun _ h => h.mono fun f hf => List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ hf)) ?_
  rw [show keccak256Cost 328#256 = 96 from rfl]
  show Triple _ (Known CODE message 0x2b97 _ size (forsFacts Pw W rs) _ state substate
    returnData) _
  iterate 6 sp_stepK
  exact Triple.of_imp fun _ h => h

end LeanSphincsFv
