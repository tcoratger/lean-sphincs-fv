module

public import LeanSphincsFv.Body.Digest
public import LeanSphincsFv.Wots.Entry

/-!
# The address words of the body

- The code writes `P` at 0 and at 0x60, and the address of the FORS roots at 0x6a.
- Each address word is an OR of masked parts of `P` and of the digest.
-/

@[expose] public section

namespace LeanSphincsFv

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {message : Message fork} {state : TransactionState} {substate : Substate}
  {returnData : ByteArray} {gas : Nat}

/-- The 10 bytes of `P` after the first 10, in the 10 high bytes of a word. -/
abbrev tailWord (Pw : U256) : U256 :=
  bitwiseAnd (bitwiseShl 80#256 Pw)
    115792089237316195423570889227716603735216337268951367145133607836717993164800#256

/-- The tail of `P` and the tree of the bottom layer: 25 bits of the digest at byte 15. -/
abbrev treeWord0 (Pw d : U256) : U256 :=
  bitwiseOr (tailWord Pw)
    (bitwiseAnd (bitwiseShl 56#256 d) 680564713559467323275078790916285136896#256)

/-- With the leaf of the bottom layer: 5 bits of the digest in the key pair. -/
abbrev leafWord0 (Pw d : U256) : U256 :=
  bitwiseOr (treeWord0 Pw d) (bitwiseAnd (bitwiseShl 24#256 d) 571849066284996100096#256)

/-- The address word of the FORS roots: type 4. -/
abbrev rootsWord (Pw d : U256) : U256 :=
  bitwiseOr (leafWord0 Pw d) 316912650057057350374175801344#256

/-- The address word of the FORS trees: type 3. -/
abbrev forsWord (Pw d : U256) : U256 :=
  bitwiseOr (leafWord0 Pw d) 237684487542793012780631851008#256

/-- The layer and the type of the path address of the bottom layer: layer 0, type 2. -/
abbrev PATH0 : U256 := 158456325028528675187087900672#256

/-- The layer and the type of the path address of the middle layer: layer 1, type 2. -/
abbrev PATH1 : U256 := 374144419156711147060301773500396981707105818902528#256

/-- The layer and the type of the path address of the top layer: layer 2, type 2. -/
abbrev PATH2 : U256 := 748288838313422294120445090675765434739024549904384#256

/-- The code writes `P` at 0 and 0x60, the address of the FORS roots at 0x6a, and the words that
the layers use. -/
theorem setupA (hfork : .shapella ≤ fork) {d Pw p root m1 : U256} (hgas : 125 ≤ gas) :
    Hoare fork (Known CODE message 0x2ad5 [d, p, 11843#256, Pw, MASK20, root, m1] 160 [] gas state
        substate returnData)
      (Known CODE message 0x2b7d [p, d, 11604#256, leafWord0 Pw d, 11625#256, PATH0, treeWord0 Pw d,
        11647#256, 11773#256, 11828#256, PATH2, 6372#256, 1048575#256, tailWord Pw, d, p, 11843#256,
        Pw, MASK20, root, m1] 160
        [(0x6a, wordBytes (rootsWord Pw d)), (0x60, P10 Pw), (0, wordBytes Pw)]
        (gas - 125) state substate returnData) := by
  iterate 42 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- The call of `fors` for tree 0. -/
theorem forsCall_0 (hfork : .shapella ≤ fork) {d Pw p root m1 : U256} {size : Nat}
    {facts : List (Nat × ByteArray)} (hgas : 53 ≤ gas) :
    Hoare fork (Known CODE message 0x2b7d [p, d, 11604#256, leafWord0 Pw d, 11625#256, PATH0,
        treeWord0 Pw d, 11647#256, 11773#256, 11828#256, PATH2, 6372#256, 1048575#256, tailWord Pw,
        d, p, 11843#256, Pw, MASK20, root, m1] size facts gas state substate returnData)
      (Known CODE message 0xa9 [bitwiseShr 246#256 d, forsWord Pw d, add p 20#256, 11172#256, p,
        3540#256, 1023#256, forsWord Pw d, d, 11604#256, leafWord0 Pw d, 11625#256, PATH0,
        treeWord0 Pw d, 11647#256, 11773#256, 11828#256, PATH2, 6372#256, 1048575#256, tailWord Pw,
        d, p, 11843#256, Pw, MASK20, root, m1] size facts (gas - 53) state substate
        returnData) := by
  iterate 16 sp_stepK
  exact Triple.of_imp fun _ h => h

end LeanSphincsFv
