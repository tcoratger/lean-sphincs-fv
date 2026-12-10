module

public import LeanSphincsFv.Steps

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
    Hoare fork (Known CODE message 10708 (r :: F :: 11147#256 :: B0 :: 11168#256 :: A0 :: p ::
        T :: Pw :: d :: root :: m1 :: []) size facts gas state
        substate returnData)
      (Known CODE message 10711 (136#256 :: r :: F :: 11147#256 :: B0 :: 11168#256 :: A0 :: p ::
          T :: Pw :: d :: root :: m1 :: []) size facts
        (gas - 4) state substate returnData) := by
  iterate 2 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- At the return point of tree 1, the position of its root. -/
theorem retStore_1 (hgas : 4 ≤ gas) :
    Hoare fork (Known CODE message 10736 (r :: F :: 11147#256 :: B0 :: 11168#256 :: A0 :: p ::
        T :: Pw :: d :: root :: m1 :: []) size facts gas state
        substate returnData)
      (Known CODE message 10739 (154#256 :: r :: F :: 11147#256 :: B0 :: 11168#256 :: A0 :: p ::
          T :: Pw :: d :: root :: m1 :: []) size facts
        (gas - 4) state substate returnData) := by
  iterate 2 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- At the return point of tree 2, the position of its root. -/
theorem retStore_2 (hgas : 4 ≤ gas) :
    Hoare fork (Known CODE message 10765 (r :: F :: 11147#256 :: B0 :: 11168#256 :: A0 :: p ::
        T :: Pw :: d :: root :: m1 :: []) size facts gas state
        substate returnData)
      (Known CODE message 10768 (172#256 :: r :: F :: 11147#256 :: B0 :: 11168#256 :: A0 :: p ::
          T :: Pw :: d :: root :: m1 :: []) size facts
        (gas - 4) state substate returnData) := by
  iterate 2 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- At the return point of tree 3, the position of its root. -/
theorem retStore_3 (hgas : 4 ≤ gas) :
    Hoare fork (Known CODE message 10794 (r :: F :: 11147#256 :: B0 :: 11168#256 :: A0 :: p ::
        T :: Pw :: d :: root :: m1 :: []) size facts gas state
        substate returnData)
      (Known CODE message 10797 (190#256 :: r :: F :: 11147#256 :: B0 :: 11168#256 :: A0 :: p ::
          T :: Pw :: d :: root :: m1 :: []) size facts
        (gas - 4) state substate returnData) := by
  iterate 2 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- At the return point of tree 4, the position of its root. -/
theorem retStore_4 (hgas : 4 ≤ gas) :
    Hoare fork (Known CODE message 10823 (r :: F :: 11147#256 :: B0 :: 11168#256 :: A0 :: p ::
        T :: Pw :: d :: root :: m1 :: []) size facts gas state
        substate returnData)
      (Known CODE message 10826 (208#256 :: r :: F :: 11147#256 :: B0 :: 11168#256 :: A0 :: p ::
          T :: Pw :: d :: root :: m1 :: []) size facts
        (gas - 4) state substate returnData) := by
  iterate 2 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- At the return point of tree 5, the position of its root. -/
theorem retStore_5 (hgas : 4 ≤ gas) :
    Hoare fork (Known CODE message 10852 (r :: F :: 11147#256 :: B0 :: 11168#256 :: A0 :: p ::
        T :: Pw :: d :: root :: m1 :: []) size facts gas state
        substate returnData)
      (Known CODE message 10855 (226#256 :: r :: F :: 11147#256 :: B0 :: 11168#256 :: A0 :: p ::
          T :: Pw :: d :: root :: m1 :: []) size facts
        (gas - 4) state substate returnData) := by
  iterate 2 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- At the return point of tree 6, the position of its root. -/
theorem retStore_6 (hgas : 4 ≤ gas) :
    Hoare fork (Known CODE message 10881 (r :: F :: 11147#256 :: B0 :: 11168#256 :: A0 :: p ::
        T :: Pw :: d :: root :: m1 :: []) size facts gas state
        substate returnData)
      (Known CODE message 10884 (244#256 :: r :: F :: 11147#256 :: B0 :: 11168#256 :: A0 :: p ::
          T :: Pw :: d :: root :: m1 :: []) size facts
        (gas - 4) state substate returnData) := by
  iterate 2 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- At the return point of tree 7, the position of its root. -/
theorem retStore_7 (hgas : 4 ≤ gas) :
    Hoare fork (Known CODE message 10910 (r :: F :: 11147#256 :: B0 :: 11168#256 :: A0 :: p ::
        T :: Pw :: d :: root :: m1 :: []) size facts gas state
        substate returnData)
      (Known CODE message 10914 (262#256 :: r :: F :: 11147#256 :: B0 :: 11168#256 :: A0 :: p ::
          T :: Pw :: d :: root :: m1 :: []) size facts
        (gas - 4) state substate returnData) := by
  iterate 2 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- At the return point of tree 8, the position of its root. -/
theorem retStore_8 (hgas : 4 ≤ gas) :
    Hoare fork (Known CODE message 10940 (r :: F :: 11147#256 :: B0 :: 11168#256 :: A0 :: p ::
        T :: Pw :: d :: root :: m1 :: []) size facts gas state
        substate returnData)
      (Known CODE message 10944 (280#256 :: r :: F :: 11147#256 :: B0 :: 11168#256 :: A0 :: p ::
          T :: Pw :: d :: root :: m1 :: []) size facts
        (gas - 4) state substate returnData) := by
  iterate 2 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- At the return point of tree 9, the position of its root. -/
theorem retStore_9 (hgas : 4 ≤ gas) :
    Hoare fork (Known CODE message 10970 (r :: F :: 11147#256 :: B0 :: 11168#256 :: A0 :: p ::
        T :: Pw :: d :: root :: m1 :: []) size facts gas state
        substate returnData)
      (Known CODE message 10974 (298#256 :: r :: F :: 11147#256 :: B0 :: 11168#256 :: A0 :: p ::
          T :: Pw :: d :: root :: m1 :: []) size facts
        (gas - 4) state substate returnData) := by
  iterate 2 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- At the return point of tree 10, the position of its root. -/
theorem retStore_10 (hgas : 4 ≤ gas) :
    Hoare fork (Known CODE message 11000 (r :: F :: 11147#256 :: B0 :: 11168#256 :: A0 :: p ::
        T :: Pw :: d :: root :: m1 :: []) size facts gas state
        substate returnData)
      (Known CODE message 11004 (316#256 :: r :: F :: 11147#256 :: B0 :: 11168#256 :: A0 :: p ::
          T :: Pw :: d :: root :: m1 :: []) size facts
        (gas - 4) state substate returnData) := by
  iterate 2 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- At the return point of tree 11, the position of its root. -/
theorem retStore_11 (hgas : 4 ≤ gas) :
    Hoare fork (Known CODE message 11030 (r :: F :: 11147#256 :: B0 :: 11168#256 :: A0 :: p ::
        T :: Pw :: d :: root :: m1 :: []) size facts gas state
        substate returnData)
      (Known CODE message 11034 (334#256 :: r :: F :: 11147#256 :: B0 :: 11168#256 :: A0 :: p ::
          T :: Pw :: d :: root :: m1 :: []) size facts
        (gas - 4) state substate returnData) := by
  iterate 2 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- At the return point of tree 12, the position of its root. -/
theorem retStore_12 (hgas : 4 ≤ gas) :
    Hoare fork (Known CODE message 11060 (r :: F :: 11147#256 :: B0 :: 11168#256 :: A0 :: p ::
        T :: Pw :: d :: root :: m1 :: []) size facts gas state
        substate returnData)
      (Known CODE message 11064 (352#256 :: r :: F :: 11147#256 :: B0 :: 11168#256 :: A0 :: p ::
          T :: Pw :: d :: root :: m1 :: []) size facts
        (gas - 4) state substate returnData) := by
  iterate 2 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- At the return point of tree 13, the position of its root. -/
theorem retStore_13 (hgas : 4 ≤ gas) :
    Hoare fork (Known CODE message 11090 (r :: F :: 11147#256 :: B0 :: 11168#256 :: A0 :: p ::
        T :: Pw :: d :: root :: m1 :: []) size facts gas state
        substate returnData)
      (Known CODE message 11094 (370#256 :: r :: F :: 11147#256 :: B0 :: 11168#256 :: A0 :: p ::
          T :: Pw :: d :: root :: m1 :: []) size facts
        (gas - 4) state substate returnData) := by
  iterate 2 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- At the return point of tree 14, the position of its root. -/
theorem retStore_14 (hgas : 4 ≤ gas) :
    Hoare fork (Known CODE message 11120 (r :: F :: 11147#256 :: B0 :: 11168#256 :: A0 :: p ::
        T :: Pw :: d :: root :: m1 :: []) size facts gas state
        substate returnData)
      (Known CODE message 11124 (388#256 :: r :: F :: 11147#256 :: B0 :: 11168#256 :: A0 :: p ::
          T :: Pw :: d :: root :: m1 :: []) size facts
        (gas - 4) state substate returnData) := by
  iterate 2 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- At the return point of tree 15, the position of its root. -/
theorem retStore_15 (hgas : 4 ≤ gas) :
    Hoare fork (Known CODE message 11147 (r :: B0 :: 11168#256 :: A0 :: p :: T :: Pw :: d ::
        root :: m1 :: []) size facts gas state
        substate returnData)
      (Known CODE message 11151 (406#256 :: r :: B0 :: 11168#256 :: A0 :: p :: T :: Pw :: d ::
          root :: m1 :: []) size facts
        (gas - 4) state substate returnData) := by
  iterate 2 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- The call of `fors` for tree 1. -/
theorem forsCall_1 (hfork : .shapella ≤ fork) (hgas : 47 ≤ gas) :
    Hoare fork (Known CODE message 10712 (F :: 11147#256 :: B0 :: 11168#256 :: A0 :: p :: T ::
        Pw :: d :: root :: m1 :: []) size facts gas state
        substate returnData)
      (Known CODE message 0xa9 ((bitwiseOr 1024#256 (bitwiseAnd (bitwiseShr 236#256 d) 1023#256))
          :: F :: add p 216#256 :: 10736#256 :: F :: 11147#256 :: B0 :: 11168#256 :: A0 :: p ::
          T :: Pw :: d :: root :: m1 :: []) size facts (gas - 47) state
        substate returnData) := by
  iterate 14 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- The call of `fors` for tree 2. -/
theorem forsCall_2 (hfork : .shapella ≤ fork) (hgas : 47 ≤ gas) :
    Hoare fork (Known CODE message 10740 (F :: 11147#256 :: B0 :: 11168#256 :: A0 :: p :: T ::
        Pw :: d :: root :: m1 :: []) size facts gas state
        substate returnData)
      (Known CODE message 0xa9 ((bitwiseOr 2048#256 (bitwiseAnd (bitwiseShr 226#256 d) 1023#256))
          :: F :: add p 414#256 :: 10765#256 :: F :: 11147#256 :: B0 :: 11168#256 :: A0 :: p ::
          T :: Pw :: d :: root :: m1 :: []) size facts (gas - 47) state
        substate returnData) := by
  iterate 14 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- The call of `fors` for tree 3. -/
theorem forsCall_3 (hfork : .shapella ≤ fork) (hgas : 47 ≤ gas) :
    Hoare fork (Known CODE message 10769 (F :: 11147#256 :: B0 :: 11168#256 :: A0 :: p :: T ::
        Pw :: d :: root :: m1 :: []) size facts gas state
        substate returnData)
      (Known CODE message 0xa9 ((bitwiseOr 3072#256 (bitwiseAnd (bitwiseShr 216#256 d) 1023#256))
          :: F :: add p 612#256 :: 10794#256 :: F :: 11147#256 :: B0 :: 11168#256 :: A0 :: p ::
          T :: Pw :: d :: root :: m1 :: []) size facts (gas - 47) state
        substate returnData) := by
  iterate 14 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- The call of `fors` for tree 4. -/
theorem forsCall_4 (hfork : .shapella ≤ fork) (hgas : 47 ≤ gas) :
    Hoare fork (Known CODE message 10798 (F :: 11147#256 :: B0 :: 11168#256 :: A0 :: p :: T ::
        Pw :: d :: root :: m1 :: []) size facts gas state
        substate returnData)
      (Known CODE message 0xa9 ((bitwiseOr 4096#256 (bitwiseAnd (bitwiseShr 206#256 d) 1023#256))
          :: F :: add p 810#256 :: 10823#256 :: F :: 11147#256 :: B0 :: 11168#256 :: A0 :: p ::
          T :: Pw :: d :: root :: m1 :: []) size facts (gas - 47) state
        substate returnData) := by
  iterate 14 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- The call of `fors` for tree 5. -/
theorem forsCall_5 (hfork : .shapella ≤ fork) (hgas : 47 ≤ gas) :
    Hoare fork (Known CODE message 10827 (F :: 11147#256 :: B0 :: 11168#256 :: A0 :: p :: T ::
        Pw :: d :: root :: m1 :: []) size facts gas state
        substate returnData)
      (Known CODE message 0xa9 ((bitwiseOr 5120#256 (bitwiseAnd (bitwiseShr 196#256 d) 1023#256))
          :: F :: add p 1008#256 :: 10852#256 :: F :: 11147#256 :: B0 :: 11168#256 :: A0 :: p ::
          T :: Pw :: d :: root :: m1 :: []) size facts (gas - 47) state
        substate returnData) := by
  iterate 14 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- The call of `fors` for tree 6. -/
theorem forsCall_6 (hfork : .shapella ≤ fork) (hgas : 47 ≤ gas) :
    Hoare fork (Known CODE message 10856 (F :: 11147#256 :: B0 :: 11168#256 :: A0 :: p :: T ::
        Pw :: d :: root :: m1 :: []) size facts gas state
        substate returnData)
      (Known CODE message 0xa9 ((bitwiseOr 6144#256 (bitwiseAnd (bitwiseShr 186#256 d) 1023#256))
          :: F :: add p 1206#256 :: 10881#256 :: F :: 11147#256 :: B0 :: 11168#256 :: A0 :: p ::
          T :: Pw :: d :: root :: m1 :: []) size facts (gas - 47) state
        substate returnData) := by
  iterate 14 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- The call of `fors` for tree 7. -/
theorem forsCall_7 (hfork : .shapella ≤ fork) (hgas : 47 ≤ gas) :
    Hoare fork (Known CODE message 10885 (F :: 11147#256 :: B0 :: 11168#256 :: A0 :: p :: T ::
        Pw :: d :: root :: m1 :: []) size facts gas state
        substate returnData)
      (Known CODE message 0xa9 ((bitwiseOr 7168#256 (bitwiseAnd (bitwiseShr 176#256 d) 1023#256))
          :: F :: add p 1404#256 :: 10910#256 :: F :: 11147#256 :: B0 :: 11168#256 :: A0 :: p ::
          T :: Pw :: d :: root :: m1 :: []) size facts (gas - 47) state
        substate returnData) := by
  iterate 14 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- The call of `fors` for tree 8. -/
theorem forsCall_8 (hfork : .shapella ≤ fork) (hgas : 47 ≤ gas) :
    Hoare fork (Known CODE message 10915 (F :: 11147#256 :: B0 :: 11168#256 :: A0 :: p :: T ::
        Pw :: d :: root :: m1 :: []) size facts gas state
        substate returnData)
      (Known CODE message 0xa9 ((bitwiseOr 8192#256 (bitwiseAnd (bitwiseShr 166#256 d) 1023#256))
          :: F :: add p 1602#256 :: 10940#256 :: F :: 11147#256 :: B0 :: 11168#256 :: A0 :: p ::
          T :: Pw :: d :: root :: m1 :: []) size facts (gas - 47) state
        substate returnData) := by
  iterate 14 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- The call of `fors` for tree 9. -/
theorem forsCall_9 (hfork : .shapella ≤ fork) (hgas : 47 ≤ gas) :
    Hoare fork (Known CODE message 10945 (F :: 11147#256 :: B0 :: 11168#256 :: A0 :: p :: T ::
        Pw :: d :: root :: m1 :: []) size facts gas state
        substate returnData)
      (Known CODE message 0xa9 ((bitwiseOr 9216#256 (bitwiseAnd (bitwiseShr 156#256 d) 1023#256))
          :: F :: add p 1800#256 :: 10970#256 :: F :: 11147#256 :: B0 :: 11168#256 :: A0 :: p ::
          T :: Pw :: d :: root :: m1 :: []) size facts (gas - 47) state
        substate returnData) := by
  iterate 14 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- The call of `fors` for tree 10. -/
theorem forsCall_10 (hfork : .shapella ≤ fork) (hgas : 47 ≤ gas) :
    Hoare fork (Known CODE message 10975 (F :: 11147#256 :: B0 :: 11168#256 :: A0 :: p :: T ::
        Pw :: d :: root :: m1 :: []) size facts gas state
        substate returnData)
      (Known CODE message 0xa9 ((bitwiseOr 10240#256 (bitwiseAnd (bitwiseShr 146#256 d) 1023#256))
          :: F :: add p 1998#256 :: 11000#256 :: F :: 11147#256 :: B0 :: 11168#256 :: A0 :: p ::
          T :: Pw :: d :: root :: m1 :: []) size facts (gas - 47) state
        substate returnData) := by
  iterate 14 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- The call of `fors` for tree 11. -/
theorem forsCall_11 (hfork : .shapella ≤ fork) (hgas : 47 ≤ gas) :
    Hoare fork (Known CODE message 11005 (F :: 11147#256 :: B0 :: 11168#256 :: A0 :: p :: T ::
        Pw :: d :: root :: m1 :: []) size facts gas state
        substate returnData)
      (Known CODE message 0xa9 ((bitwiseOr 11264#256 (bitwiseAnd (bitwiseShr 136#256 d) 1023#256))
          :: F :: add p 2196#256 :: 11030#256 :: F :: 11147#256 :: B0 :: 11168#256 :: A0 :: p ::
          T :: Pw :: d :: root :: m1 :: []) size facts (gas - 47) state
        substate returnData) := by
  iterate 14 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- The call of `fors` for tree 12. -/
theorem forsCall_12 (hfork : .shapella ≤ fork) (hgas : 47 ≤ gas) :
    Hoare fork (Known CODE message 11035 (F :: 11147#256 :: B0 :: 11168#256 :: A0 :: p :: T ::
        Pw :: d :: root :: m1 :: []) size facts gas state
        substate returnData)
      (Known CODE message 0xa9 ((bitwiseOr 12288#256 (bitwiseAnd (bitwiseShr 126#256 d) 1023#256))
          :: F :: add p 2394#256 :: 11060#256 :: F :: 11147#256 :: B0 :: 11168#256 :: A0 :: p ::
          T :: Pw :: d :: root :: m1 :: []) size facts (gas - 47) state
        substate returnData) := by
  iterate 14 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- The call of `fors` for tree 13. -/
theorem forsCall_13 (hfork : .shapella ≤ fork) (hgas : 47 ≤ gas) :
    Hoare fork (Known CODE message 11065 (F :: 11147#256 :: B0 :: 11168#256 :: A0 :: p :: T ::
        Pw :: d :: root :: m1 :: []) size facts gas state
        substate returnData)
      (Known CODE message 0xa9 ((bitwiseOr 13312#256 (bitwiseAnd (bitwiseShr 116#256 d) 1023#256))
          :: F :: add p 2592#256 :: 11090#256 :: F :: 11147#256 :: B0 :: 11168#256 :: A0 :: p ::
          T :: Pw :: d :: root :: m1 :: []) size facts (gas - 47) state
        substate returnData) := by
  iterate 14 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- The call of `fors` for tree 14. -/
theorem forsCall_14 (hfork : .shapella ≤ fork) (hgas : 47 ≤ gas) :
    Hoare fork (Known CODE message 11095 (F :: 11147#256 :: B0 :: 11168#256 :: A0 :: p :: T ::
        Pw :: d :: root :: m1 :: []) size facts gas state
        substate returnData)
      (Known CODE message 0xa9 ((bitwiseOr 14336#256 (bitwiseAnd (bitwiseShr 106#256 d) 1023#256))
          :: F :: add p 2790#256 :: 11120#256 :: F :: 11147#256 :: B0 :: 11168#256 :: A0 :: p ::
          T :: Pw :: d :: root :: m1 :: []) size facts (gas - 47) state
        substate returnData) := by
  iterate 14 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- The call of `fors` for tree 15. -/
theorem forsCall_15 (hfork : .shapella ≤ fork) (hgas : 44 ≤ gas) :
    Hoare fork (Known CODE message 11125 (F :: 11147#256 :: B0 :: 11168#256 :: A0 :: p :: T ::
        Pw :: d :: root :: m1 :: []) size facts gas state
        substate returnData)
      (Known CODE message 0xa9 ((bitwiseOr 15360#256 (bitwiseAnd (bitwiseShr 96#256 d) 1023#256))
          :: F :: add p 2988#256 :: 11147#256 :: B0 :: 11168#256 :: A0 :: p :: T :: Pw :: d ::
          root :: m1 :: []) size facts (gas - 44) state
        substate returnData) := by
  iterate 13 sp_stepK
  exact Triple.of_imp fun _ h => h

end LeanSphincsFv
