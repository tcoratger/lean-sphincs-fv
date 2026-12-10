module

public import LeanSphincsFv.Body.Frames
public import LeanSphincsFv.Body.ForsCalls
public import LeanSphincsFv.Body.Setup

/-!
# The FORS key

- The code hashes `P[0..8]`, the address of the FORS roots and the 16 roots, from 0x60.
- It then runs the one-time key of the bottom layer on that hash.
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
    Hoare fork (Known CODE message 0x2bda [B0, 11242#256, PATH0, A0, 11264#256, 11390#256,
        11445#256, PATH2, 5322#256, 262143#256, T, d, p, 11460#256, Pw, MASK18, root, m1] size
        (forsFacts Pw W rs) gas state substate returnData)
      (Known CODE message 0x19f1 [keccak (rootsPreimage Pw W rs), add p 3186#256, B0, 11242#256,
        PATH0, A0, 11264#256, 11390#256, 11445#256, PATH2, 5322#256, 262143#256, T, d, p, 11460#256,
        Pw, MASK18, root, m1] size (forsFacts Pw W rs) (gas - 125) state substate returnData) := by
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
  show Triple _ (Known CODE message 0x2be0 _ size (forsFacts Pw W rs) _ state substate
    returnData) _
  iterate 6 sp_stepK
  exact Triple.of_imp fun _ h => h

end LeanSphincsFv
