module

public import LeanSphincsFv.Body.Setup

/-!
# The calls of the FORS subroutine in the body

- At each return point, the code stores the root, then climbs the next tree.
- `tools/generate-fors-calls.py` writes this file from the bytecode, and its `--check` checks it.
-/

@[expose] public section

namespace LeanSphincsFv

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {message : Message fork} {state : TransactionState}
  {substate : Substate} {returnData : ByteArray} {size gas : Nat}
  {facts : List (Nat × ByteArray)} {F B0 A0 T Pw d p root m1 r : U256}

/-- At the return point of tree 0, the position of its root. -/
theorem retStore_0 (hgas : 4 ≤ gas) :
    Hoare fork (Known CODE message 11172 (r :: p :: 3540#256 :: 1023#256 :: F :: d ::
        11604#256 :: B0 :: 11625#256 :: PATH0 :: A0 :: 11647#256 :: 11773#256 :: 11828#256 ::
        PATH2 :: 6372#256 :: 1048575#256 :: T :: d :: p :: 11843#256 :: Pw :: MASK20 :: root ::
        m1 :: []) size facts gas state
        substate returnData)
      (Known CODE message 11175 (138#256 :: r :: p :: 3540#256 :: 1023#256 :: F :: d ::
          11604#256 :: B0 :: 11625#256 :: PATH0 :: A0 :: 11647#256 :: 11773#256 :: 11828#256 ::
          PATH2 :: 6372#256 :: 1048575#256 :: T :: d :: p :: 11843#256 :: Pw :: MASK20 ::
          root :: m1 :: []) size facts
        (gas - 4) state substate returnData) := by
  iterate 2 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- At the return point of tree 1, the position of its root. -/
theorem retStore_1 (hgas : 4 ≤ gas) :
    Hoare fork (Known CODE message 11198 (r :: p :: 3540#256 :: 1023#256 :: F :: d ::
        11604#256 :: B0 :: 11625#256 :: PATH0 :: A0 :: 11647#256 :: 11773#256 :: 11828#256 ::
        PATH2 :: 6372#256 :: 1048575#256 :: T :: d :: p :: 11843#256 :: Pw :: MASK20 :: root ::
        m1 :: []) size facts gas state
        substate returnData)
      (Known CODE message 11201 (158#256 :: r :: p :: 3540#256 :: 1023#256 :: F :: d ::
          11604#256 :: B0 :: 11625#256 :: PATH0 :: A0 :: 11647#256 :: 11773#256 :: 11828#256 ::
          PATH2 :: 6372#256 :: 1048575#256 :: T :: d :: p :: 11843#256 :: Pw :: MASK20 ::
          root :: m1 :: []) size facts
        (gas - 4) state substate returnData) := by
  iterate 2 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- At the return point of tree 2, the position of its root. -/
theorem retStore_2 (hgas : 4 ≤ gas) :
    Hoare fork (Known CODE message 11225 (r :: p :: 3540#256 :: 1023#256 :: F :: d ::
        11604#256 :: B0 :: 11625#256 :: PATH0 :: A0 :: 11647#256 :: 11773#256 :: 11828#256 ::
        PATH2 :: 6372#256 :: 1048575#256 :: T :: d :: p :: 11843#256 :: Pw :: MASK20 :: root ::
        m1 :: []) size facts gas state
        substate returnData)
      (Known CODE message 11228 (178#256 :: r :: p :: 3540#256 :: 1023#256 :: F :: d ::
          11604#256 :: B0 :: 11625#256 :: PATH0 :: A0 :: 11647#256 :: 11773#256 :: 11828#256 ::
          PATH2 :: 6372#256 :: 1048575#256 :: T :: d :: p :: 11843#256 :: Pw :: MASK20 ::
          root :: m1 :: []) size facts
        (gas - 4) state substate returnData) := by
  iterate 2 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- At the return point of tree 3, the position of its root. -/
theorem retStore_3 (hgas : 4 ≤ gas) :
    Hoare fork (Known CODE message 11252 (r :: p :: 3540#256 :: 1023#256 :: F :: d ::
        11604#256 :: B0 :: 11625#256 :: PATH0 :: A0 :: 11647#256 :: 11773#256 :: 11828#256 ::
        PATH2 :: 6372#256 :: 1048575#256 :: T :: d :: p :: 11843#256 :: Pw :: MASK20 :: root ::
        m1 :: []) size facts gas state
        substate returnData)
      (Known CODE message 11255 (198#256 :: r :: p :: 3540#256 :: 1023#256 :: F :: d ::
          11604#256 :: B0 :: 11625#256 :: PATH0 :: A0 :: 11647#256 :: 11773#256 :: 11828#256 ::
          PATH2 :: 6372#256 :: 1048575#256 :: T :: d :: p :: 11843#256 :: Pw :: MASK20 ::
          root :: m1 :: []) size facts
        (gas - 4) state substate returnData) := by
  iterate 2 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- At the return point of tree 4, the position of its root. -/
theorem retStore_4 (hgas : 4 ≤ gas) :
    Hoare fork (Known CODE message 11279 (r :: p :: 3540#256 :: 1023#256 :: F :: d ::
        11604#256 :: B0 :: 11625#256 :: PATH0 :: A0 :: 11647#256 :: 11773#256 :: 11828#256 ::
        PATH2 :: 6372#256 :: 1048575#256 :: T :: d :: p :: 11843#256 :: Pw :: MASK20 :: root ::
        m1 :: []) size facts gas state
        substate returnData)
      (Known CODE message 11282 (218#256 :: r :: p :: 3540#256 :: 1023#256 :: F :: d ::
          11604#256 :: B0 :: 11625#256 :: PATH0 :: A0 :: 11647#256 :: 11773#256 :: 11828#256 ::
          PATH2 :: 6372#256 :: 1048575#256 :: T :: d :: p :: 11843#256 :: Pw :: MASK20 ::
          root :: m1 :: []) size facts
        (gas - 4) state substate returnData) := by
  iterate 2 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- At the return point of tree 5, the position of its root. -/
theorem retStore_5 (hgas : 4 ≤ gas) :
    Hoare fork (Known CODE message 11306 (r :: p :: 3540#256 :: 1023#256 :: F :: d ::
        11604#256 :: B0 :: 11625#256 :: PATH0 :: A0 :: 11647#256 :: 11773#256 :: 11828#256 ::
        PATH2 :: 6372#256 :: 1048575#256 :: T :: d :: p :: 11843#256 :: Pw :: MASK20 :: root ::
        m1 :: []) size facts gas state
        substate returnData)
      (Known CODE message 11309 (238#256 :: r :: p :: 3540#256 :: 1023#256 :: F :: d ::
          11604#256 :: B0 :: 11625#256 :: PATH0 :: A0 :: 11647#256 :: 11773#256 :: 11828#256 ::
          PATH2 :: 6372#256 :: 1048575#256 :: T :: d :: p :: 11843#256 :: Pw :: MASK20 ::
          root :: m1 :: []) size facts
        (gas - 4) state substate returnData) := by
  iterate 2 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- At the return point of tree 6, the position of its root. -/
theorem retStore_6 (hgas : 4 ≤ gas) :
    Hoare fork (Known CODE message 11333 (r :: p :: 3540#256 :: 1023#256 :: F :: d ::
        11604#256 :: B0 :: 11625#256 :: PATH0 :: A0 :: 11647#256 :: 11773#256 :: 11828#256 ::
        PATH2 :: 6372#256 :: 1048575#256 :: T :: d :: p :: 11843#256 :: Pw :: MASK20 :: root ::
        m1 :: []) size facts gas state
        substate returnData)
      (Known CODE message 11337 (258#256 :: r :: p :: 3540#256 :: 1023#256 :: F :: d ::
          11604#256 :: B0 :: 11625#256 :: PATH0 :: A0 :: 11647#256 :: 11773#256 :: 11828#256 ::
          PATH2 :: 6372#256 :: 1048575#256 :: T :: d :: p :: 11843#256 :: Pw :: MASK20 ::
          root :: m1 :: []) size facts
        (gas - 4) state substate returnData) := by
  iterate 2 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- At the return point of tree 7, the position of its root. -/
theorem retStore_7 (hgas : 4 ≤ gas) :
    Hoare fork (Known CODE message 11361 (r :: p :: 3540#256 :: 1023#256 :: F :: d ::
        11604#256 :: B0 :: 11625#256 :: PATH0 :: A0 :: 11647#256 :: 11773#256 :: 11828#256 ::
        PATH2 :: 6372#256 :: 1048575#256 :: T :: d :: p :: 11843#256 :: Pw :: MASK20 :: root ::
        m1 :: []) size facts gas state
        substate returnData)
      (Known CODE message 11365 (278#256 :: r :: p :: 3540#256 :: 1023#256 :: F :: d ::
          11604#256 :: B0 :: 11625#256 :: PATH0 :: A0 :: 11647#256 :: 11773#256 :: 11828#256 ::
          PATH2 :: 6372#256 :: 1048575#256 :: T :: d :: p :: 11843#256 :: Pw :: MASK20 ::
          root :: m1 :: []) size facts
        (gas - 4) state substate returnData) := by
  iterate 2 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- At the return point of tree 8, the position of its root. -/
theorem retStore_8 (hgas : 4 ≤ gas) :
    Hoare fork (Known CODE message 11389 (r :: p :: 3540#256 :: 1023#256 :: F :: d ::
        11604#256 :: B0 :: 11625#256 :: PATH0 :: A0 :: 11647#256 :: 11773#256 :: 11828#256 ::
        PATH2 :: 6372#256 :: 1048575#256 :: T :: d :: p :: 11843#256 :: Pw :: MASK20 :: root ::
        m1 :: []) size facts gas state
        substate returnData)
      (Known CODE message 11393 (298#256 :: r :: p :: 3540#256 :: 1023#256 :: F :: d ::
          11604#256 :: B0 :: 11625#256 :: PATH0 :: A0 :: 11647#256 :: 11773#256 :: 11828#256 ::
          PATH2 :: 6372#256 :: 1048575#256 :: T :: d :: p :: 11843#256 :: Pw :: MASK20 ::
          root :: m1 :: []) size facts
        (gas - 4) state substate returnData) := by
  iterate 2 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- At the return point of tree 9, the position of its root. -/
theorem retStore_9 (hgas : 4 ≤ gas) :
    Hoare fork (Known CODE message 11417 (r :: p :: 3540#256 :: 1023#256 :: F :: d ::
        11604#256 :: B0 :: 11625#256 :: PATH0 :: A0 :: 11647#256 :: 11773#256 :: 11828#256 ::
        PATH2 :: 6372#256 :: 1048575#256 :: T :: d :: p :: 11843#256 :: Pw :: MASK20 :: root ::
        m1 :: []) size facts gas state
        substate returnData)
      (Known CODE message 11421 (318#256 :: r :: p :: 3540#256 :: 1023#256 :: F :: d ::
          11604#256 :: B0 :: 11625#256 :: PATH0 :: A0 :: 11647#256 :: 11773#256 :: 11828#256 ::
          PATH2 :: 6372#256 :: 1048575#256 :: T :: d :: p :: 11843#256 :: Pw :: MASK20 ::
          root :: m1 :: []) size facts
        (gas - 4) state substate returnData) := by
  iterate 2 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- At the return point of tree 10, the position of its root. -/
theorem retStore_10 (hgas : 4 ≤ gas) :
    Hoare fork (Known CODE message 11445 (r :: p :: 3540#256 :: 1023#256 :: F :: d ::
        11604#256 :: B0 :: 11625#256 :: PATH0 :: A0 :: 11647#256 :: 11773#256 :: 11828#256 ::
        PATH2 :: 6372#256 :: 1048575#256 :: T :: d :: p :: 11843#256 :: Pw :: MASK20 :: root ::
        m1 :: []) size facts gas state
        substate returnData)
      (Known CODE message 11449 (338#256 :: r :: p :: 3540#256 :: 1023#256 :: F :: d ::
          11604#256 :: B0 :: 11625#256 :: PATH0 :: A0 :: 11647#256 :: 11773#256 :: 11828#256 ::
          PATH2 :: 6372#256 :: 1048575#256 :: T :: d :: p :: 11843#256 :: Pw :: MASK20 ::
          root :: m1 :: []) size facts
        (gas - 4) state substate returnData) := by
  iterate 2 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- At the return point of tree 11, the position of its root. -/
theorem retStore_11 (hgas : 4 ≤ gas) :
    Hoare fork (Known CODE message 11473 (r :: p :: 3540#256 :: 1023#256 :: F :: d ::
        11604#256 :: B0 :: 11625#256 :: PATH0 :: A0 :: 11647#256 :: 11773#256 :: 11828#256 ::
        PATH2 :: 6372#256 :: 1048575#256 :: T :: d :: p :: 11843#256 :: Pw :: MASK20 :: root ::
        m1 :: []) size facts gas state
        substate returnData)
      (Known CODE message 11477 (358#256 :: r :: p :: 3540#256 :: 1023#256 :: F :: d ::
          11604#256 :: B0 :: 11625#256 :: PATH0 :: A0 :: 11647#256 :: 11773#256 :: 11828#256 ::
          PATH2 :: 6372#256 :: 1048575#256 :: T :: d :: p :: 11843#256 :: Pw :: MASK20 ::
          root :: m1 :: []) size facts
        (gas - 4) state substate returnData) := by
  iterate 2 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- At the return point of tree 12, the position of its root. -/
theorem retStore_12 (hgas : 4 ≤ gas) :
    Hoare fork (Known CODE message 11501 (r :: p :: 3540#256 :: 1023#256 :: F :: d ::
        11604#256 :: B0 :: 11625#256 :: PATH0 :: A0 :: 11647#256 :: 11773#256 :: 11828#256 ::
        PATH2 :: 6372#256 :: 1048575#256 :: T :: d :: p :: 11843#256 :: Pw :: MASK20 :: root ::
        m1 :: []) size facts gas state
        substate returnData)
      (Known CODE message 11505 (378#256 :: r :: p :: 3540#256 :: 1023#256 :: F :: d ::
          11604#256 :: B0 :: 11625#256 :: PATH0 :: A0 :: 11647#256 :: 11773#256 :: 11828#256 ::
          PATH2 :: 6372#256 :: 1048575#256 :: T :: d :: p :: 11843#256 :: Pw :: MASK20 ::
          root :: m1 :: []) size facts
        (gas - 4) state substate returnData) := by
  iterate 2 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- At the return point of tree 13, the position of its root. -/
theorem retStore_13 (hgas : 4 ≤ gas) :
    Hoare fork (Known CODE message 11529 (r :: p :: 3540#256 :: 1023#256 :: F :: d ::
        11604#256 :: B0 :: 11625#256 :: PATH0 :: A0 :: 11647#256 :: 11773#256 :: 11828#256 ::
        PATH2 :: 6372#256 :: 1048575#256 :: T :: d :: p :: 11843#256 :: Pw :: MASK20 :: root ::
        m1 :: []) size facts gas state
        substate returnData)
      (Known CODE message 11533 (398#256 :: r :: p :: 3540#256 :: 1023#256 :: F :: d ::
          11604#256 :: B0 :: 11625#256 :: PATH0 :: A0 :: 11647#256 :: 11773#256 :: 11828#256 ::
          PATH2 :: 6372#256 :: 1048575#256 :: T :: d :: p :: 11843#256 :: Pw :: MASK20 ::
          root :: m1 :: []) size facts
        (gas - 4) state substate returnData) := by
  iterate 2 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- At the return point of tree 14, the position of its root. -/
theorem retStore_14 (hgas : 4 ≤ gas) :
    Hoare fork (Known CODE message 11557 (r :: p :: 3540#256 :: 1023#256 :: F :: d ::
        11604#256 :: B0 :: 11625#256 :: PATH0 :: A0 :: 11647#256 :: 11773#256 :: 11828#256 ::
        PATH2 :: 6372#256 :: 1048575#256 :: T :: d :: p :: 11843#256 :: Pw :: MASK20 :: root ::
        m1 :: []) size facts gas state
        substate returnData)
      (Known CODE message 11561 (418#256 :: r :: p :: 3540#256 :: 1023#256 :: F :: d ::
          11604#256 :: B0 :: 11625#256 :: PATH0 :: A0 :: 11647#256 :: 11773#256 :: 11828#256 ::
          PATH2 :: 6372#256 :: 1048575#256 :: T :: d :: p :: 11843#256 :: Pw :: MASK20 ::
          root :: m1 :: []) size facts
        (gas - 4) state substate returnData) := by
  iterate 2 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- At the return point of tree 15, the position of its root. -/
theorem retStore_15 (hgas : 4 ≤ gas) :
    Hoare fork (Known CODE message 11585 (r :: p :: 3540#256 :: 1023#256 :: F :: d ::
        11604#256 :: B0 :: 11625#256 :: PATH0 :: A0 :: 11647#256 :: 11773#256 :: 11828#256 ::
        PATH2 :: 6372#256 :: 1048575#256 :: T :: d :: p :: 11843#256 :: Pw :: MASK20 :: root ::
        m1 :: []) size facts gas state
        substate returnData)
      (Known CODE message 11589 (438#256 :: r :: p :: 3540#256 :: 1023#256 :: F :: d ::
          11604#256 :: B0 :: 11625#256 :: PATH0 :: A0 :: 11647#256 :: 11773#256 :: 11828#256 ::
          PATH2 :: 6372#256 :: 1048575#256 :: T :: d :: p :: 11843#256 :: Pw :: MASK20 ::
          root :: m1 :: []) size facts
        (gas - 4) state substate returnData) := by
  iterate 2 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- At the return point of tree 16, the position of its root. -/
theorem retStore_16 (hgas : 4 ≤ gas) :
    Hoare fork (Known CODE message 11604 (r :: B0 :: 11625#256 :: PATH0 :: A0 :: 11647#256 ::
        11773#256 :: 11828#256 :: PATH2 :: 6372#256 :: 1048575#256 :: T :: d :: p ::
        11843#256 :: Pw :: MASK20 :: root :: m1 :: []) size facts gas state
        substate returnData)
      (Known CODE message 11608 (458#256 :: r :: B0 :: 11625#256 :: PATH0 :: A0 :: 11647#256 ::
          11773#256 :: 11828#256 :: PATH2 :: 6372#256 :: 1048575#256 :: T :: d :: p ::
          11843#256 :: Pw :: MASK20 :: root :: m1 :: []) size facts
        (gas - 4) state substate returnData) := by
  iterate 2 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- The call of `fors` for tree 1. -/
theorem forsCall_1 (hfork : .shapella ≤ fork) (hgas : 47 ≤ gas) :
    Hoare fork (Known CODE message 11176 (p :: 3540#256 :: 1023#256 :: F :: d :: 11604#256 ::
        B0 :: 11625#256 :: PATH0 :: A0 :: 11647#256 :: 11773#256 :: 11828#256 :: PATH2 ::
        6372#256 :: 1048575#256 :: T :: d :: p :: 11843#256 :: Pw :: MASK20 :: root :: m1 ::
        []) size facts gas state
        substate returnData)
      (Known CODE message 0xa9 ((bitwiseOr 1024#256 (bitwiseAnd (bitwiseShr 236#256 d) 1023#256))
          :: F :: add p 240#256 :: 11198#256 :: p :: 3540#256 :: 1023#256 :: F :: d ::
          11604#256 :: B0 :: 11625#256 :: PATH0 :: A0 :: 11647#256 :: 11773#256 :: 11828#256 ::
          PATH2 :: 6372#256 :: 1048575#256 :: T :: d :: p :: 11843#256 :: Pw :: MASK20 ::
          root :: m1 :: []) size facts (gas - 47) state
        substate returnData) := by
  iterate 14 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- The call of `fors` for tree 2. -/
theorem forsCall_2 (hfork : .shapella ≤ fork) (hgas : 47 ≤ gas) :
    Hoare fork (Known CODE message 11202 (p :: 3540#256 :: 1023#256 :: F :: d :: 11604#256 ::
        B0 :: 11625#256 :: PATH0 :: A0 :: 11647#256 :: 11773#256 :: 11828#256 :: PATH2 ::
        6372#256 :: 1048575#256 :: T :: d :: p :: 11843#256 :: Pw :: MASK20 :: root :: m1 ::
        []) size facts gas state
        substate returnData)
      (Known CODE message 0xa9 ((bitwiseOr 2048#256 (bitwiseAnd (bitwiseShr 226#256 d) 1023#256))
          :: F :: add p 460#256 :: 11225#256 :: p :: 3540#256 :: 1023#256 :: F :: d ::
          11604#256 :: B0 :: 11625#256 :: PATH0 :: A0 :: 11647#256 :: 11773#256 :: 11828#256 ::
          PATH2 :: 6372#256 :: 1048575#256 :: T :: d :: p :: 11843#256 :: Pw :: MASK20 ::
          root :: m1 :: []) size facts (gas - 47) state
        substate returnData) := by
  iterate 14 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- The call of `fors` for tree 3. -/
theorem forsCall_3 (hfork : .shapella ≤ fork) (hgas : 47 ≤ gas) :
    Hoare fork (Known CODE message 11229 (p :: 3540#256 :: 1023#256 :: F :: d :: 11604#256 ::
        B0 :: 11625#256 :: PATH0 :: A0 :: 11647#256 :: 11773#256 :: 11828#256 :: PATH2 ::
        6372#256 :: 1048575#256 :: T :: d :: p :: 11843#256 :: Pw :: MASK20 :: root :: m1 ::
        []) size facts gas state
        substate returnData)
      (Known CODE message 0xa9 ((bitwiseOr 3072#256 (bitwiseAnd (bitwiseShr 216#256 d) 1023#256))
          :: F :: add p 680#256 :: 11252#256 :: p :: 3540#256 :: 1023#256 :: F :: d ::
          11604#256 :: B0 :: 11625#256 :: PATH0 :: A0 :: 11647#256 :: 11773#256 :: 11828#256 ::
          PATH2 :: 6372#256 :: 1048575#256 :: T :: d :: p :: 11843#256 :: Pw :: MASK20 ::
          root :: m1 :: []) size facts (gas - 47) state
        substate returnData) := by
  iterate 14 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- The call of `fors` for tree 4. -/
theorem forsCall_4 (hfork : .shapella ≤ fork) (hgas : 47 ≤ gas) :
    Hoare fork (Known CODE message 11256 (p :: 3540#256 :: 1023#256 :: F :: d :: 11604#256 ::
        B0 :: 11625#256 :: PATH0 :: A0 :: 11647#256 :: 11773#256 :: 11828#256 :: PATH2 ::
        6372#256 :: 1048575#256 :: T :: d :: p :: 11843#256 :: Pw :: MASK20 :: root :: m1 ::
        []) size facts gas state
        substate returnData)
      (Known CODE message 0xa9 ((bitwiseOr 4096#256 (bitwiseAnd (bitwiseShr 206#256 d) 1023#256))
          :: F :: add p 900#256 :: 11279#256 :: p :: 3540#256 :: 1023#256 :: F :: d ::
          11604#256 :: B0 :: 11625#256 :: PATH0 :: A0 :: 11647#256 :: 11773#256 :: 11828#256 ::
          PATH2 :: 6372#256 :: 1048575#256 :: T :: d :: p :: 11843#256 :: Pw :: MASK20 ::
          root :: m1 :: []) size facts (gas - 47) state
        substate returnData) := by
  iterate 14 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- The call of `fors` for tree 5. -/
theorem forsCall_5 (hfork : .shapella ≤ fork) (hgas : 47 ≤ gas) :
    Hoare fork (Known CODE message 11283 (p :: 3540#256 :: 1023#256 :: F :: d :: 11604#256 ::
        B0 :: 11625#256 :: PATH0 :: A0 :: 11647#256 :: 11773#256 :: 11828#256 :: PATH2 ::
        6372#256 :: 1048575#256 :: T :: d :: p :: 11843#256 :: Pw :: MASK20 :: root :: m1 ::
        []) size facts gas state
        substate returnData)
      (Known CODE message 0xa9 ((bitwiseOr 5120#256 (bitwiseAnd (bitwiseShr 196#256 d) 1023#256))
          :: F :: add p 1120#256 :: 11306#256 :: p :: 3540#256 :: 1023#256 :: F :: d ::
          11604#256 :: B0 :: 11625#256 :: PATH0 :: A0 :: 11647#256 :: 11773#256 :: 11828#256 ::
          PATH2 :: 6372#256 :: 1048575#256 :: T :: d :: p :: 11843#256 :: Pw :: MASK20 ::
          root :: m1 :: []) size facts (gas - 47) state
        substate returnData) := by
  iterate 14 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- The call of `fors` for tree 6. -/
theorem forsCall_6 (hfork : .shapella ≤ fork) (hgas : 47 ≤ gas) :
    Hoare fork (Known CODE message 11310 (p :: 3540#256 :: 1023#256 :: F :: d :: 11604#256 ::
        B0 :: 11625#256 :: PATH0 :: A0 :: 11647#256 :: 11773#256 :: 11828#256 :: PATH2 ::
        6372#256 :: 1048575#256 :: T :: d :: p :: 11843#256 :: Pw :: MASK20 :: root :: m1 ::
        []) size facts gas state
        substate returnData)
      (Known CODE message 0xa9 ((bitwiseOr 6144#256 (bitwiseAnd (bitwiseShr 186#256 d) 1023#256))
          :: F :: add p 1340#256 :: 11333#256 :: p :: 3540#256 :: 1023#256 :: F :: d ::
          11604#256 :: B0 :: 11625#256 :: PATH0 :: A0 :: 11647#256 :: 11773#256 :: 11828#256 ::
          PATH2 :: 6372#256 :: 1048575#256 :: T :: d :: p :: 11843#256 :: Pw :: MASK20 ::
          root :: m1 :: []) size facts (gas - 47) state
        substate returnData) := by
  iterate 14 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- The call of `fors` for tree 7. -/
theorem forsCall_7 (hfork : .shapella ≤ fork) (hgas : 47 ≤ gas) :
    Hoare fork (Known CODE message 11338 (p :: 3540#256 :: 1023#256 :: F :: d :: 11604#256 ::
        B0 :: 11625#256 :: PATH0 :: A0 :: 11647#256 :: 11773#256 :: 11828#256 :: PATH2 ::
        6372#256 :: 1048575#256 :: T :: d :: p :: 11843#256 :: Pw :: MASK20 :: root :: m1 ::
        []) size facts gas state
        substate returnData)
      (Known CODE message 0xa9 ((bitwiseOr 7168#256 (bitwiseAnd (bitwiseShr 176#256 d) 1023#256))
          :: F :: add p 1560#256 :: 11361#256 :: p :: 3540#256 :: 1023#256 :: F :: d ::
          11604#256 :: B0 :: 11625#256 :: PATH0 :: A0 :: 11647#256 :: 11773#256 :: 11828#256 ::
          PATH2 :: 6372#256 :: 1048575#256 :: T :: d :: p :: 11843#256 :: Pw :: MASK20 ::
          root :: m1 :: []) size facts (gas - 47) state
        substate returnData) := by
  iterate 14 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- The call of `fors` for tree 8. -/
theorem forsCall_8 (hfork : .shapella ≤ fork) (hgas : 47 ≤ gas) :
    Hoare fork (Known CODE message 11366 (p :: 3540#256 :: 1023#256 :: F :: d :: 11604#256 ::
        B0 :: 11625#256 :: PATH0 :: A0 :: 11647#256 :: 11773#256 :: 11828#256 :: PATH2 ::
        6372#256 :: 1048575#256 :: T :: d :: p :: 11843#256 :: Pw :: MASK20 :: root :: m1 ::
        []) size facts gas state
        substate returnData)
      (Known CODE message 0xa9 ((bitwiseOr 8192#256 (bitwiseAnd (bitwiseShr 166#256 d) 1023#256))
          :: F :: add p 1780#256 :: 11389#256 :: p :: 3540#256 :: 1023#256 :: F :: d ::
          11604#256 :: B0 :: 11625#256 :: PATH0 :: A0 :: 11647#256 :: 11773#256 :: 11828#256 ::
          PATH2 :: 6372#256 :: 1048575#256 :: T :: d :: p :: 11843#256 :: Pw :: MASK20 ::
          root :: m1 :: []) size facts (gas - 47) state
        substate returnData) := by
  iterate 14 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- The call of `fors` for tree 9. -/
theorem forsCall_9 (hfork : .shapella ≤ fork) (hgas : 47 ≤ gas) :
    Hoare fork (Known CODE message 11394 (p :: 3540#256 :: 1023#256 :: F :: d :: 11604#256 ::
        B0 :: 11625#256 :: PATH0 :: A0 :: 11647#256 :: 11773#256 :: 11828#256 :: PATH2 ::
        6372#256 :: 1048575#256 :: T :: d :: p :: 11843#256 :: Pw :: MASK20 :: root :: m1 ::
        []) size facts gas state
        substate returnData)
      (Known CODE message 0xa9 ((bitwiseOr 9216#256 (bitwiseAnd (bitwiseShr 156#256 d) 1023#256))
          :: F :: add p 2000#256 :: 11417#256 :: p :: 3540#256 :: 1023#256 :: F :: d ::
          11604#256 :: B0 :: 11625#256 :: PATH0 :: A0 :: 11647#256 :: 11773#256 :: 11828#256 ::
          PATH2 :: 6372#256 :: 1048575#256 :: T :: d :: p :: 11843#256 :: Pw :: MASK20 ::
          root :: m1 :: []) size facts (gas - 47) state
        substate returnData) := by
  iterate 14 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- The call of `fors` for tree 10. -/
theorem forsCall_10 (hfork : .shapella ≤ fork) (hgas : 47 ≤ gas) :
    Hoare fork (Known CODE message 11422 (p :: 3540#256 :: 1023#256 :: F :: d :: 11604#256 ::
        B0 :: 11625#256 :: PATH0 :: A0 :: 11647#256 :: 11773#256 :: 11828#256 :: PATH2 ::
        6372#256 :: 1048575#256 :: T :: d :: p :: 11843#256 :: Pw :: MASK20 :: root :: m1 ::
        []) size facts gas state
        substate returnData)
      (Known CODE message 0xa9 ((bitwiseOr 10240#256 (bitwiseAnd (bitwiseShr 146#256 d) 1023#256))
          :: F :: add p 2220#256 :: 11445#256 :: p :: 3540#256 :: 1023#256 :: F :: d ::
          11604#256 :: B0 :: 11625#256 :: PATH0 :: A0 :: 11647#256 :: 11773#256 :: 11828#256 ::
          PATH2 :: 6372#256 :: 1048575#256 :: T :: d :: p :: 11843#256 :: Pw :: MASK20 ::
          root :: m1 :: []) size facts (gas - 47) state
        substate returnData) := by
  iterate 14 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- The call of `fors` for tree 11. -/
theorem forsCall_11 (hfork : .shapella ≤ fork) (hgas : 47 ≤ gas) :
    Hoare fork (Known CODE message 11450 (p :: 3540#256 :: 1023#256 :: F :: d :: 11604#256 ::
        B0 :: 11625#256 :: PATH0 :: A0 :: 11647#256 :: 11773#256 :: 11828#256 :: PATH2 ::
        6372#256 :: 1048575#256 :: T :: d :: p :: 11843#256 :: Pw :: MASK20 :: root :: m1 ::
        []) size facts gas state
        substate returnData)
      (Known CODE message 0xa9 ((bitwiseOr 11264#256 (bitwiseAnd (bitwiseShr 136#256 d) 1023#256))
          :: F :: add p 2440#256 :: 11473#256 :: p :: 3540#256 :: 1023#256 :: F :: d ::
          11604#256 :: B0 :: 11625#256 :: PATH0 :: A0 :: 11647#256 :: 11773#256 :: 11828#256 ::
          PATH2 :: 6372#256 :: 1048575#256 :: T :: d :: p :: 11843#256 :: Pw :: MASK20 ::
          root :: m1 :: []) size facts (gas - 47) state
        substate returnData) := by
  iterate 14 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- The call of `fors` for tree 12. -/
theorem forsCall_12 (hfork : .shapella ≤ fork) (hgas : 47 ≤ gas) :
    Hoare fork (Known CODE message 11478 (p :: 3540#256 :: 1023#256 :: F :: d :: 11604#256 ::
        B0 :: 11625#256 :: PATH0 :: A0 :: 11647#256 :: 11773#256 :: 11828#256 :: PATH2 ::
        6372#256 :: 1048575#256 :: T :: d :: p :: 11843#256 :: Pw :: MASK20 :: root :: m1 ::
        []) size facts gas state
        substate returnData)
      (Known CODE message 0xa9 ((bitwiseOr 12288#256 (bitwiseAnd (bitwiseShr 126#256 d) 1023#256))
          :: F :: add p 2660#256 :: 11501#256 :: p :: 3540#256 :: 1023#256 :: F :: d ::
          11604#256 :: B0 :: 11625#256 :: PATH0 :: A0 :: 11647#256 :: 11773#256 :: 11828#256 ::
          PATH2 :: 6372#256 :: 1048575#256 :: T :: d :: p :: 11843#256 :: Pw :: MASK20 ::
          root :: m1 :: []) size facts (gas - 47) state
        substate returnData) := by
  iterate 14 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- The call of `fors` for tree 13. -/
theorem forsCall_13 (hfork : .shapella ≤ fork) (hgas : 47 ≤ gas) :
    Hoare fork (Known CODE message 11506 (p :: 3540#256 :: 1023#256 :: F :: d :: 11604#256 ::
        B0 :: 11625#256 :: PATH0 :: A0 :: 11647#256 :: 11773#256 :: 11828#256 :: PATH2 ::
        6372#256 :: 1048575#256 :: T :: d :: p :: 11843#256 :: Pw :: MASK20 :: root :: m1 ::
        []) size facts gas state
        substate returnData)
      (Known CODE message 0xa9 ((bitwiseOr 13312#256 (bitwiseAnd (bitwiseShr 116#256 d) 1023#256))
          :: F :: add p 2880#256 :: 11529#256 :: p :: 3540#256 :: 1023#256 :: F :: d ::
          11604#256 :: B0 :: 11625#256 :: PATH0 :: A0 :: 11647#256 :: 11773#256 :: 11828#256 ::
          PATH2 :: 6372#256 :: 1048575#256 :: T :: d :: p :: 11843#256 :: Pw :: MASK20 ::
          root :: m1 :: []) size facts (gas - 47) state
        substate returnData) := by
  iterate 14 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- The call of `fors` for tree 14. -/
theorem forsCall_14 (hfork : .shapella ≤ fork) (hgas : 47 ≤ gas) :
    Hoare fork (Known CODE message 11534 (p :: 3540#256 :: 1023#256 :: F :: d :: 11604#256 ::
        B0 :: 11625#256 :: PATH0 :: A0 :: 11647#256 :: 11773#256 :: 11828#256 :: PATH2 ::
        6372#256 :: 1048575#256 :: T :: d :: p :: 11843#256 :: Pw :: MASK20 :: root :: m1 ::
        []) size facts gas state
        substate returnData)
      (Known CODE message 0xa9 ((bitwiseOr 14336#256 (bitwiseAnd (bitwiseShr 106#256 d) 1023#256))
          :: F :: add p 3100#256 :: 11557#256 :: p :: 3540#256 :: 1023#256 :: F :: d ::
          11604#256 :: B0 :: 11625#256 :: PATH0 :: A0 :: 11647#256 :: 11773#256 :: 11828#256 ::
          PATH2 :: 6372#256 :: 1048575#256 :: T :: d :: p :: 11843#256 :: Pw :: MASK20 ::
          root :: m1 :: []) size facts (gas - 47) state
        substate returnData) := by
  iterate 14 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- The call of `fors` for tree 15. -/
theorem forsCall_15 (hfork : .shapella ≤ fork) (hgas : 47 ≤ gas) :
    Hoare fork (Known CODE message 11562 (p :: 3540#256 :: 1023#256 :: F :: d :: 11604#256 ::
        B0 :: 11625#256 :: PATH0 :: A0 :: 11647#256 :: 11773#256 :: 11828#256 :: PATH2 ::
        6372#256 :: 1048575#256 :: T :: d :: p :: 11843#256 :: Pw :: MASK20 :: root :: m1 ::
        []) size facts gas state
        substate returnData)
      (Known CODE message 0xa9 ((bitwiseOr 15360#256 (bitwiseAnd (bitwiseShr 96#256 d) 1023#256))
          :: F :: add p 3320#256 :: 11585#256 :: p :: 3540#256 :: 1023#256 :: F :: d ::
          11604#256 :: B0 :: 11625#256 :: PATH0 :: A0 :: 11647#256 :: 11773#256 :: 11828#256 ::
          PATH2 :: 6372#256 :: 1048575#256 :: T :: d :: p :: 11843#256 :: Pw :: MASK20 ::
          root :: m1 :: []) size facts (gas - 47) state
        substate returnData) := by
  iterate 14 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- The call of `fors` for tree 16. -/
theorem forsCall_16 (hfork : .shapella ≤ fork) (hgas : 32 ≤ gas) :
    Hoare fork (Known CODE message 11590 (p :: 3540#256 :: 1023#256 :: F :: d :: 11604#256 ::
        B0 :: 11625#256 :: PATH0 :: A0 :: 11647#256 :: 11773#256 :: 11828#256 :: PATH2 ::
        6372#256 :: 1048575#256 :: T :: d :: p :: 11843#256 :: Pw :: MASK20 :: root :: m1 ::
        []) size facts gas state
        substate returnData)
      (Known CODE message 0xa9 ((bitwiseOr 16384#256 (bitwiseAnd (bitwiseShr 86#256 d) 1023#256))
          :: F :: add p 3540#256 :: 11604#256 :: B0 :: 11625#256 :: PATH0 :: A0 :: 11647#256 ::
          11773#256 :: 11828#256 :: PATH2 :: 6372#256 :: 1048575#256 :: T :: d :: p ::
          11843#256 :: Pw :: MASK20 :: root :: m1 :: []) size facts (gas - 32) state
        substate returnData) := by
  iterate 9 sp_stepK
  exact Triple.of_imp fun _ h => h

end LeanSphincsFv
