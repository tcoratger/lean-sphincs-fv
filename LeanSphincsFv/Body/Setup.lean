module

public import LeanSphincsFv.Body.Digest

/-!
# The address words of the body

After the digest, the code writes `P` at 0 and at 0x60, the address of the FORS roots at 0x68,
and calls `fors` for the first tree.

The words of the addresses are ORs of masked parts of `P` and of the digest.
-/

@[expose] public section

namespace LeanSphincsFv

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {message : Message fork} {state : TransactionState} {substate : Substate}
  {returnData : ByteArray} {gas : Nat}

/-- The 10 bytes of `P` after the first 8, in the 10 high bytes of a word. -/
abbrev tailWord (Pw : U256) : U256 :=
  bitwiseAnd (bitwiseShl 64#256 Pw)
    115792089237316195423570889227716603735216337268951367145133607836717993164800#256

/-- The tail of `P` and the tree of the bottom layer: 23 bits of the digest at byte 16. -/
abbrev treeWord0 (Pw d : U256) : U256 :=
  bitwiseOr (tailWord Pw)
    (bitwiseAnd (bitwiseShl 32#256 d) 170141163178059628080016879768632819712#256)

/-- With the leaf of the bottom layer: 5 bits of the digest in the key pair. -/
abbrev leafWord0 (Pw d : U256) : U256 :=
  bitwiseOr (treeWord0 Pw d) (bitwiseAnd d 571849066284996100096#256)

/-- The address word of the FORS roots: type 4. -/
abbrev rootsWord (Pw d : U256) : U256 :=
  bitwiseOr (leafWord0 Pw d) 316912650057057350374175801344#256

/-- The address word of the FORS trees: type 3. -/
abbrev forsWord (Pw d : U256) : U256 :=
  bitwiseOr (leafWord0 Pw d) 237684487542793012780631851008#256

/-- The code writes `P` at 0 and 0x60, and the address of the FORS roots at 0x68. -/
theorem setupA (hfork : .shapella ≤ fork) {d Pw p root m1 : U256} (hgas : 92 ≤ gas) :
    Hoare fork (Known CODE message 0x2947 [d, Pw, p, root, m1] 160 [] gas state substate
        returnData)
      (Known CODE message 0x29b2 [leafWord0 Pw d, 11169#256, treeWord0 Pw d, p, tailWord Pw, Pw,
        d, root, m1] 160 [(0x68, wordBytes (rootsWord Pw d)), (0x60, P8 Pw), (0, wordBytes Pw)]
        (gas - 92) state substate returnData) := by
  iterate 31 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- The call of `fors` for tree 0. -/
theorem forsCall_0 (hfork : .shapella ≤ fork) {d Pw p root m1 : U256} {size : Nat}
    {facts : List (Nat × ByteArray)} (hgas : 47 ≤ gas) :
    Hoare fork (Known CODE message 0x29b2 [leafWord0 Pw d, 11169#256, treeWord0 Pw d, p,
        tailWord Pw, Pw, d, root, m1] size facts gas state substate returnData)
      (Known CODE message 0xaa [bitwiseShr 246#256 d, forsWord Pw d, add p 18#256, 10709#256,
        forsWord Pw d, 11148#256, leafWord0 Pw d, 11169#256, treeWord0 Pw d, p, tailWord Pw, Pw,
        d, root, m1] size facts (gas - 47) state substate returnData) := by
  iterate 14 sp_stepK
  exact Triple.of_imp fun _ h => h

end LeanSphincsFv
