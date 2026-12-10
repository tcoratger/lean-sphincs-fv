module

public import LeanSphincsFv.Body.Digest

@[expose] public section

namespace LeanSphincsFv

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {message : Message fork} {state : TransactionState} {substate : Substate}
  {returnData : ByteArray} {gas : Nat}

theorem setupA (hfork : .shapella ≤ fork) {d Pw p root m1 : U256} (hgas : 1000 ≤ gas) :
    Hoare fork (Known CODE message 0x2947 [d, Pw, p, root, m1] 160 [] gas state substate
        returnData)
      (Known CODE message 0x2947 [d, Pw, p, root, m1] 160 [] gas state substate
        returnData) := by
  iterate 31 sp_stepK
  sorry

theorem callP0 (hfork : .shapella ≤ fork) {B0 A0 T Pw d p root m1 : U256} (hgas : 1000 ≤ gas) {size : Nat} {facts : List (Nat × ByteArray)} :
    Hoare fork (Known CODE message 0x29b2 [B0, 2977#256, A0, p, T, Pw, d, root, m1] size facts gas state substate
        returnData)
      (Known CODE message 0x2947 [d, Pw, p, root, m1] 160 [] gas state substate
        returnData) := by
  iterate 14 sp_stepK
  sorry

theorem callP1 {F B0 A0 T Pw d p root m1 r : U256} (hgas : 1000 ≤ gas) {size : Nat} {facts : List (Nat × ByteArray)} :
    Hoare fork (Known CODE message 0x29d5 [r, F, 0x2b8c, B0, 0x2ba1, A0, p, T, Pw, d, root, m1] size facts gas state substate
        returnData)
      (Known CODE message 0x2947 [d, Pw, p, root, m1] 160 [] gas state substate
        returnData) := by
  iterate 2 sp_stepK
  sorry

theorem callP2 (hfork : .shapella ≤ fork) {F B0 A0 T Pw d p root m1 r : U256} (hgas : 1000 ≤ gas) {size : Nat} {facts : List (Nat × ByteArray)} :
    Hoare fork (Known CODE message 0x29d9 [F, 0x2b8c, B0, 0x2ba1, A0, p, T, Pw, d, root, m1] size facts gas state substate
        returnData)
      (Known CODE message 0x2947 [d, Pw, p, root, m1] 160 [] gas state substate
        returnData) := by
  iterate 13 sp_stepK
  sorry

end LeanSphincsFv
