module

public import LeanSphincsFv.Body.Fors
public import LeanSphincsFv.Body.ForsCalls

/-!
# The 17 FORS rounds of the body

- `tools/generate-fors-calls.py` writes this file from the bytecode, and its `--check` checks it.
-/

@[expose] public section

namespace LeanSphincsFv

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {message : Message fork} {state : TransactionState}
  {substate : Substate} {returnData : ByteArray} {Pw d p root m1 : U256} {budget : Nat}

/-- FORS round 0. -/
theorem forsRound_0 (hfork : .shapella ≤ fork) (hp : p.toNat + 6772 < 2 ^ 64)
    (hgas : FORS_GAS + 4 + 3 + 47 ≤ budget) :
    Hoare fork (ForsAt message 0xa9 ((bitwiseShr 246#256 d) :: forsWord Pw d :: add p 20#256 ::
        11172#256 :: p :: 3540#256 :: 1023#256 :: forsWord Pw d :: d :: 11604#256 ::
        leafWord0 Pw d :: 11625#256 :: PATH0 :: treeWord0 Pw d :: 11647#256 :: 11773#256 ::
        11828#256 :: PATH2 :: 6372#256 :: 1048575#256 :: tailWord Pw :: d :: p :: 11843#256 ::
        Pw :: MASK20 :: root :: m1 :: []) Pw d p 0 budget state substate
        returnData)
      (ForsAt message 0xa9 ((bitwiseOr 1024#256 (bitwiseAnd (bitwiseShr 236#256 d) 1023#256)) ::
          forsWord Pw d :: add p 240#256 :: 11198#256 :: p :: 3540#256 :: 1023#256 ::
          forsWord Pw d :: d :: 11604#256 :: leafWord0 Pw d :: 11625#256 :: PATH0 ::
          treeWord0 Pw d :: 11647#256 :: 11773#256 :: 11828#256 :: PATH2 :: 6372#256 ::
          1048575#256 :: tailWord Pw :: d :: p :: 11843#256 :: Pw :: MASK20 :: root :: m1 ::
          []) Pw d p 1
        (budget - (FORS_GAS + 4 + 3 + 47)) state substate returnData) :=
  forsStep hfork (c := 0) (s := 138) (pcRet := 11172) (pcStore := 11175)
    (by decide) rfl (toNat_tword0 d)
    (by rw [toNat_addp (by omega)]) hp (by simp) (by decide)
    (valid_dest (by decide)) (fun _ _ _ _ hg => retStore_0 hg)
    (by rw [CodeAt.size_code]; decide) (by sp_code)
    (fun _ _ _ hg => forsCall_1 hfork hg) hgas

/-- FORS round 1. -/
theorem forsRound_1 (hfork : .shapella ≤ fork) (hp : p.toNat + 6772 < 2 ^ 64)
    (hgas : FORS_GAS + 4 + 3 + 47 ≤ budget) :
    Hoare fork (ForsAt message 0xa9 ((bitwiseOr 1024#256 (bitwiseAnd (bitwiseShr 236#256 d)
        1023#256)) :: forsWord Pw d :: add p 240#256 :: 11198#256 :: p :: 3540#256 ::
        1023#256 :: forsWord Pw d :: d :: 11604#256 :: leafWord0 Pw d :: 11625#256 :: PATH0 ::
        treeWord0 Pw d :: 11647#256 :: 11773#256 :: 11828#256 :: PATH2 :: 6372#256 ::
        1048575#256 :: tailWord Pw :: d :: p :: 11843#256 :: Pw :: MASK20 :: root :: m1 ::
        []) Pw d p 1 budget state substate
        returnData)
      (ForsAt message 0xa9 ((bitwiseOr 2048#256 (bitwiseAnd (bitwiseShr 226#256 d) 1023#256)) ::
          forsWord Pw d :: add p 460#256 :: 11225#256 :: p :: 3540#256 :: 1023#256 ::
          forsWord Pw d :: d :: 11604#256 :: leafWord0 Pw d :: 11625#256 :: PATH0 ::
          treeWord0 Pw d :: 11647#256 :: 11773#256 :: 11828#256 :: PATH2 :: 6372#256 ::
          1048575#256 :: tailWord Pw :: d :: p :: 11843#256 :: Pw :: MASK20 :: root :: m1 ::
          []) Pw d p 2
        (budget - (FORS_GAS + 4 + 3 + 47)) state substate returnData) :=
  forsStep hfork (c := 1) (s := 158) (pcRet := 11198) (pcStore := 11201)
    (by decide) rfl (toNat_tword d (c := 1) (by decide) (by decide))
    (by rw [toNat_addp (by omega)]) hp (by simp) (by decide)
    (valid_dest (by decide)) (fun _ _ _ _ hg => retStore_1 hg)
    (by rw [CodeAt.size_code]; decide) (by sp_code)
    (fun _ _ _ hg => forsCall_2 hfork hg) hgas

/-- FORS round 2. -/
theorem forsRound_2 (hfork : .shapella ≤ fork) (hp : p.toNat + 6772 < 2 ^ 64)
    (hgas : FORS_GAS + 4 + 3 + 47 ≤ budget) :
    Hoare fork (ForsAt message 0xa9 ((bitwiseOr 2048#256 (bitwiseAnd (bitwiseShr 226#256 d)
        1023#256)) :: forsWord Pw d :: add p 460#256 :: 11225#256 :: p :: 3540#256 ::
        1023#256 :: forsWord Pw d :: d :: 11604#256 :: leafWord0 Pw d :: 11625#256 :: PATH0 ::
        treeWord0 Pw d :: 11647#256 :: 11773#256 :: 11828#256 :: PATH2 :: 6372#256 ::
        1048575#256 :: tailWord Pw :: d :: p :: 11843#256 :: Pw :: MASK20 :: root :: m1 ::
        []) Pw d p 2 budget state substate
        returnData)
      (ForsAt message 0xa9 ((bitwiseOr 3072#256 (bitwiseAnd (bitwiseShr 216#256 d) 1023#256)) ::
          forsWord Pw d :: add p 680#256 :: 11252#256 :: p :: 3540#256 :: 1023#256 ::
          forsWord Pw d :: d :: 11604#256 :: leafWord0 Pw d :: 11625#256 :: PATH0 ::
          treeWord0 Pw d :: 11647#256 :: 11773#256 :: 11828#256 :: PATH2 :: 6372#256 ::
          1048575#256 :: tailWord Pw :: d :: p :: 11843#256 :: Pw :: MASK20 :: root :: m1 ::
          []) Pw d p 3
        (budget - (FORS_GAS + 4 + 3 + 47)) state substate returnData) :=
  forsStep hfork (c := 2) (s := 178) (pcRet := 11225) (pcStore := 11228)
    (by decide) rfl (toNat_tword d (c := 2) (by decide) (by decide))
    (by rw [toNat_addp (by omega)]) hp (by simp) (by decide)
    (valid_dest (by decide)) (fun _ _ _ _ hg => retStore_2 hg)
    (by rw [CodeAt.size_code]; decide) (by sp_code)
    (fun _ _ _ hg => forsCall_3 hfork hg) hgas

/-- FORS round 3. -/
theorem forsRound_3 (hfork : .shapella ≤ fork) (hp : p.toNat + 6772 < 2 ^ 64)
    (hgas : FORS_GAS + 4 + 3 + 47 ≤ budget) :
    Hoare fork (ForsAt message 0xa9 ((bitwiseOr 3072#256 (bitwiseAnd (bitwiseShr 216#256 d)
        1023#256)) :: forsWord Pw d :: add p 680#256 :: 11252#256 :: p :: 3540#256 ::
        1023#256 :: forsWord Pw d :: d :: 11604#256 :: leafWord0 Pw d :: 11625#256 :: PATH0 ::
        treeWord0 Pw d :: 11647#256 :: 11773#256 :: 11828#256 :: PATH2 :: 6372#256 ::
        1048575#256 :: tailWord Pw :: d :: p :: 11843#256 :: Pw :: MASK20 :: root :: m1 ::
        []) Pw d p 3 budget state substate
        returnData)
      (ForsAt message 0xa9 ((bitwiseOr 4096#256 (bitwiseAnd (bitwiseShr 206#256 d) 1023#256)) ::
          forsWord Pw d :: add p 900#256 :: 11279#256 :: p :: 3540#256 :: 1023#256 ::
          forsWord Pw d :: d :: 11604#256 :: leafWord0 Pw d :: 11625#256 :: PATH0 ::
          treeWord0 Pw d :: 11647#256 :: 11773#256 :: 11828#256 :: PATH2 :: 6372#256 ::
          1048575#256 :: tailWord Pw :: d :: p :: 11843#256 :: Pw :: MASK20 :: root :: m1 ::
          []) Pw d p 4
        (budget - (FORS_GAS + 4 + 3 + 47)) state substate returnData) :=
  forsStep hfork (c := 3) (s := 198) (pcRet := 11252) (pcStore := 11255)
    (by decide) rfl (toNat_tword d (c := 3) (by decide) (by decide))
    (by rw [toNat_addp (by omega)]) hp (by simp) (by decide)
    (valid_dest (by decide)) (fun _ _ _ _ hg => retStore_3 hg)
    (by rw [CodeAt.size_code]; decide) (by sp_code)
    (fun _ _ _ hg => forsCall_4 hfork hg) hgas

/-- FORS round 4. -/
theorem forsRound_4 (hfork : .shapella ≤ fork) (hp : p.toNat + 6772 < 2 ^ 64)
    (hgas : FORS_GAS + 4 + 3 + 47 ≤ budget) :
    Hoare fork (ForsAt message 0xa9 ((bitwiseOr 4096#256 (bitwiseAnd (bitwiseShr 206#256 d)
        1023#256)) :: forsWord Pw d :: add p 900#256 :: 11279#256 :: p :: 3540#256 ::
        1023#256 :: forsWord Pw d :: d :: 11604#256 :: leafWord0 Pw d :: 11625#256 :: PATH0 ::
        treeWord0 Pw d :: 11647#256 :: 11773#256 :: 11828#256 :: PATH2 :: 6372#256 ::
        1048575#256 :: tailWord Pw :: d :: p :: 11843#256 :: Pw :: MASK20 :: root :: m1 ::
        []) Pw d p 4 budget state substate
        returnData)
      (ForsAt message 0xa9 ((bitwiseOr 5120#256 (bitwiseAnd (bitwiseShr 196#256 d) 1023#256)) ::
          forsWord Pw d :: add p 1120#256 :: 11306#256 :: p :: 3540#256 :: 1023#256 ::
          forsWord Pw d :: d :: 11604#256 :: leafWord0 Pw d :: 11625#256 :: PATH0 ::
          treeWord0 Pw d :: 11647#256 :: 11773#256 :: 11828#256 :: PATH2 :: 6372#256 ::
          1048575#256 :: tailWord Pw :: d :: p :: 11843#256 :: Pw :: MASK20 :: root :: m1 ::
          []) Pw d p 5
        (budget - (FORS_GAS + 4 + 3 + 47)) state substate returnData) :=
  forsStep hfork (c := 4) (s := 218) (pcRet := 11279) (pcStore := 11282)
    (by decide) rfl (toNat_tword d (c := 4) (by decide) (by decide))
    (by rw [toNat_addp (by omega)]) hp (by simp) (by decide)
    (valid_dest (by decide)) (fun _ _ _ _ hg => retStore_4 hg)
    (by rw [CodeAt.size_code]; decide) (by sp_code)
    (fun _ _ _ hg => forsCall_5 hfork hg) hgas

/-- FORS round 5. -/
theorem forsRound_5 (hfork : .shapella ≤ fork) (hp : p.toNat + 6772 < 2 ^ 64)
    (hgas : FORS_GAS + 4 + 3 + 47 ≤ budget) :
    Hoare fork (ForsAt message 0xa9 ((bitwiseOr 5120#256 (bitwiseAnd (bitwiseShr 196#256 d)
        1023#256)) :: forsWord Pw d :: add p 1120#256 :: 11306#256 :: p :: 3540#256 ::
        1023#256 :: forsWord Pw d :: d :: 11604#256 :: leafWord0 Pw d :: 11625#256 :: PATH0 ::
        treeWord0 Pw d :: 11647#256 :: 11773#256 :: 11828#256 :: PATH2 :: 6372#256 ::
        1048575#256 :: tailWord Pw :: d :: p :: 11843#256 :: Pw :: MASK20 :: root :: m1 ::
        []) Pw d p 5 budget state substate
        returnData)
      (ForsAt message 0xa9 ((bitwiseOr 6144#256 (bitwiseAnd (bitwiseShr 186#256 d) 1023#256)) ::
          forsWord Pw d :: add p 1340#256 :: 11333#256 :: p :: 3540#256 :: 1023#256 ::
          forsWord Pw d :: d :: 11604#256 :: leafWord0 Pw d :: 11625#256 :: PATH0 ::
          treeWord0 Pw d :: 11647#256 :: 11773#256 :: 11828#256 :: PATH2 :: 6372#256 ::
          1048575#256 :: tailWord Pw :: d :: p :: 11843#256 :: Pw :: MASK20 :: root :: m1 ::
          []) Pw d p 6
        (budget - (FORS_GAS + 4 + 3 + 47)) state substate returnData) :=
  forsStep hfork (c := 5) (s := 238) (pcRet := 11306) (pcStore := 11309)
    (by decide) rfl (toNat_tword d (c := 5) (by decide) (by decide))
    (by rw [toNat_addp (by omega)]) hp (by simp) (by decide)
    (valid_dest (by decide)) (fun _ _ _ _ hg => retStore_5 hg)
    (by rw [CodeAt.size_code]; decide) (by sp_code)
    (fun _ _ _ hg => forsCall_6 hfork hg) hgas

/-- FORS round 6. -/
theorem forsRound_6 (hfork : .shapella ≤ fork) (hp : p.toNat + 6772 < 2 ^ 64)
    (hgas : FORS_GAS + 4 + 3 + 47 ≤ budget) :
    Hoare fork (ForsAt message 0xa9 ((bitwiseOr 6144#256 (bitwiseAnd (bitwiseShr 186#256 d)
        1023#256)) :: forsWord Pw d :: add p 1340#256 :: 11333#256 :: p :: 3540#256 ::
        1023#256 :: forsWord Pw d :: d :: 11604#256 :: leafWord0 Pw d :: 11625#256 :: PATH0 ::
        treeWord0 Pw d :: 11647#256 :: 11773#256 :: 11828#256 :: PATH2 :: 6372#256 ::
        1048575#256 :: tailWord Pw :: d :: p :: 11843#256 :: Pw :: MASK20 :: root :: m1 ::
        []) Pw d p 6 budget state substate
        returnData)
      (ForsAt message 0xa9 ((bitwiseOr 7168#256 (bitwiseAnd (bitwiseShr 176#256 d) 1023#256)) ::
          forsWord Pw d :: add p 1560#256 :: 11361#256 :: p :: 3540#256 :: 1023#256 ::
          forsWord Pw d :: d :: 11604#256 :: leafWord0 Pw d :: 11625#256 :: PATH0 ::
          treeWord0 Pw d :: 11647#256 :: 11773#256 :: 11828#256 :: PATH2 :: 6372#256 ::
          1048575#256 :: tailWord Pw :: d :: p :: 11843#256 :: Pw :: MASK20 :: root :: m1 ::
          []) Pw d p 7
        (budget - (FORS_GAS + 4 + 3 + 47)) state substate returnData) :=
  forsStep hfork (c := 6) (s := 258) (pcRet := 11333) (pcStore := 11337)
    (by decide) rfl (toNat_tword d (c := 6) (by decide) (by decide))
    (by rw [toNat_addp (by omega)]) hp (by simp) (by decide)
    (valid_dest (by decide)) (fun _ _ _ _ hg => retStore_6 hg)
    (by rw [CodeAt.size_code]; decide) (by sp_code)
    (fun _ _ _ hg => forsCall_7 hfork hg) hgas

/-- FORS round 7. -/
theorem forsRound_7 (hfork : .shapella ≤ fork) (hp : p.toNat + 6772 < 2 ^ 64)
    (hgas : FORS_GAS + 4 + 3 + 47 ≤ budget) :
    Hoare fork (ForsAt message 0xa9 ((bitwiseOr 7168#256 (bitwiseAnd (bitwiseShr 176#256 d)
        1023#256)) :: forsWord Pw d :: add p 1560#256 :: 11361#256 :: p :: 3540#256 ::
        1023#256 :: forsWord Pw d :: d :: 11604#256 :: leafWord0 Pw d :: 11625#256 :: PATH0 ::
        treeWord0 Pw d :: 11647#256 :: 11773#256 :: 11828#256 :: PATH2 :: 6372#256 ::
        1048575#256 :: tailWord Pw :: d :: p :: 11843#256 :: Pw :: MASK20 :: root :: m1 ::
        []) Pw d p 7 budget state substate
        returnData)
      (ForsAt message 0xa9 ((bitwiseOr 8192#256 (bitwiseAnd (bitwiseShr 166#256 d) 1023#256)) ::
          forsWord Pw d :: add p 1780#256 :: 11389#256 :: p :: 3540#256 :: 1023#256 ::
          forsWord Pw d :: d :: 11604#256 :: leafWord0 Pw d :: 11625#256 :: PATH0 ::
          treeWord0 Pw d :: 11647#256 :: 11773#256 :: 11828#256 :: PATH2 :: 6372#256 ::
          1048575#256 :: tailWord Pw :: d :: p :: 11843#256 :: Pw :: MASK20 :: root :: m1 ::
          []) Pw d p 8
        (budget - (FORS_GAS + 4 + 3 + 47)) state substate returnData) :=
  forsStep hfork (c := 7) (s := 278) (pcRet := 11361) (pcStore := 11365)
    (by decide) rfl (toNat_tword d (c := 7) (by decide) (by decide))
    (by rw [toNat_addp (by omega)]) hp (by simp) (by decide)
    (valid_dest (by decide)) (fun _ _ _ _ hg => retStore_7 hg)
    (by rw [CodeAt.size_code]; decide) (by sp_code)
    (fun _ _ _ hg => forsCall_8 hfork hg) hgas

/-- FORS round 8. -/
theorem forsRound_8 (hfork : .shapella ≤ fork) (hp : p.toNat + 6772 < 2 ^ 64)
    (hgas : FORS_GAS + 4 + 3 + 47 ≤ budget) :
    Hoare fork (ForsAt message 0xa9 ((bitwiseOr 8192#256 (bitwiseAnd (bitwiseShr 166#256 d)
        1023#256)) :: forsWord Pw d :: add p 1780#256 :: 11389#256 :: p :: 3540#256 ::
        1023#256 :: forsWord Pw d :: d :: 11604#256 :: leafWord0 Pw d :: 11625#256 :: PATH0 ::
        treeWord0 Pw d :: 11647#256 :: 11773#256 :: 11828#256 :: PATH2 :: 6372#256 ::
        1048575#256 :: tailWord Pw :: d :: p :: 11843#256 :: Pw :: MASK20 :: root :: m1 ::
        []) Pw d p 8 budget state substate
        returnData)
      (ForsAt message 0xa9 ((bitwiseOr 9216#256 (bitwiseAnd (bitwiseShr 156#256 d) 1023#256)) ::
          forsWord Pw d :: add p 2000#256 :: 11417#256 :: p :: 3540#256 :: 1023#256 ::
          forsWord Pw d :: d :: 11604#256 :: leafWord0 Pw d :: 11625#256 :: PATH0 ::
          treeWord0 Pw d :: 11647#256 :: 11773#256 :: 11828#256 :: PATH2 :: 6372#256 ::
          1048575#256 :: tailWord Pw :: d :: p :: 11843#256 :: Pw :: MASK20 :: root :: m1 ::
          []) Pw d p 9
        (budget - (FORS_GAS + 4 + 3 + 47)) state substate returnData) :=
  forsStep hfork (c := 8) (s := 298) (pcRet := 11389) (pcStore := 11393)
    (by decide) rfl (toNat_tword d (c := 8) (by decide) (by decide))
    (by rw [toNat_addp (by omega)]) hp (by simp) (by decide)
    (valid_dest (by decide)) (fun _ _ _ _ hg => retStore_8 hg)
    (by rw [CodeAt.size_code]; decide) (by sp_code)
    (fun _ _ _ hg => forsCall_9 hfork hg) hgas

/-- FORS round 9. -/
theorem forsRound_9 (hfork : .shapella ≤ fork) (hp : p.toNat + 6772 < 2 ^ 64)
    (hgas : FORS_GAS + 4 + 3 + 47 ≤ budget) :
    Hoare fork (ForsAt message 0xa9 ((bitwiseOr 9216#256 (bitwiseAnd (bitwiseShr 156#256 d)
        1023#256)) :: forsWord Pw d :: add p 2000#256 :: 11417#256 :: p :: 3540#256 ::
        1023#256 :: forsWord Pw d :: d :: 11604#256 :: leafWord0 Pw d :: 11625#256 :: PATH0 ::
        treeWord0 Pw d :: 11647#256 :: 11773#256 :: 11828#256 :: PATH2 :: 6372#256 ::
        1048575#256 :: tailWord Pw :: d :: p :: 11843#256 :: Pw :: MASK20 :: root :: m1 ::
        []) Pw d p 9 budget state substate
        returnData)
      (ForsAt message 0xa9 ((bitwiseOr 10240#256 (bitwiseAnd (bitwiseShr 146#256 d) 1023#256)) ::
          forsWord Pw d :: add p 2220#256 :: 11445#256 :: p :: 3540#256 :: 1023#256 ::
          forsWord Pw d :: d :: 11604#256 :: leafWord0 Pw d :: 11625#256 :: PATH0 ::
          treeWord0 Pw d :: 11647#256 :: 11773#256 :: 11828#256 :: PATH2 :: 6372#256 ::
          1048575#256 :: tailWord Pw :: d :: p :: 11843#256 :: Pw :: MASK20 :: root :: m1 ::
          []) Pw d p 10
        (budget - (FORS_GAS + 4 + 3 + 47)) state substate returnData) :=
  forsStep hfork (c := 9) (s := 318) (pcRet := 11417) (pcStore := 11421)
    (by decide) rfl (toNat_tword d (c := 9) (by decide) (by decide))
    (by rw [toNat_addp (by omega)]) hp (by simp) (by decide)
    (valid_dest (by decide)) (fun _ _ _ _ hg => retStore_9 hg)
    (by rw [CodeAt.size_code]; decide) (by sp_code)
    (fun _ _ _ hg => forsCall_10 hfork hg) hgas

/-- FORS round 10. -/
theorem forsRound_10 (hfork : .shapella ≤ fork) (hp : p.toNat + 6772 < 2 ^ 64)
    (hgas : FORS_GAS + 4 + 3 + 47 ≤ budget) :
    Hoare fork (ForsAt message 0xa9 ((bitwiseOr 10240#256 (bitwiseAnd (bitwiseShr 146#256 d)
        1023#256)) :: forsWord Pw d :: add p 2220#256 :: 11445#256 :: p :: 3540#256 ::
        1023#256 :: forsWord Pw d :: d :: 11604#256 :: leafWord0 Pw d :: 11625#256 :: PATH0 ::
        treeWord0 Pw d :: 11647#256 :: 11773#256 :: 11828#256 :: PATH2 :: 6372#256 ::
        1048575#256 :: tailWord Pw :: d :: p :: 11843#256 :: Pw :: MASK20 :: root :: m1 ::
        []) Pw d p 10 budget state substate
        returnData)
      (ForsAt message 0xa9 ((bitwiseOr 11264#256 (bitwiseAnd (bitwiseShr 136#256 d) 1023#256)) ::
          forsWord Pw d :: add p 2440#256 :: 11473#256 :: p :: 3540#256 :: 1023#256 ::
          forsWord Pw d :: d :: 11604#256 :: leafWord0 Pw d :: 11625#256 :: PATH0 ::
          treeWord0 Pw d :: 11647#256 :: 11773#256 :: 11828#256 :: PATH2 :: 6372#256 ::
          1048575#256 :: tailWord Pw :: d :: p :: 11843#256 :: Pw :: MASK20 :: root :: m1 ::
          []) Pw d p 11
        (budget - (FORS_GAS + 4 + 3 + 47)) state substate returnData) :=
  forsStep hfork (c := 10) (s := 338) (pcRet := 11445) (pcStore := 11449)
    (by decide) rfl (toNat_tword d (c := 10) (by decide) (by decide))
    (by rw [toNat_addp (by omega)]) hp (by simp) (by decide)
    (valid_dest (by decide)) (fun _ _ _ _ hg => retStore_10 hg)
    (by rw [CodeAt.size_code]; decide) (by sp_code)
    (fun _ _ _ hg => forsCall_11 hfork hg) hgas

/-- FORS round 11. -/
theorem forsRound_11 (hfork : .shapella ≤ fork) (hp : p.toNat + 6772 < 2 ^ 64)
    (hgas : FORS_GAS + 4 + 3 + 47 ≤ budget) :
    Hoare fork (ForsAt message 0xa9 ((bitwiseOr 11264#256 (bitwiseAnd (bitwiseShr 136#256 d)
        1023#256)) :: forsWord Pw d :: add p 2440#256 :: 11473#256 :: p :: 3540#256 ::
        1023#256 :: forsWord Pw d :: d :: 11604#256 :: leafWord0 Pw d :: 11625#256 :: PATH0 ::
        treeWord0 Pw d :: 11647#256 :: 11773#256 :: 11828#256 :: PATH2 :: 6372#256 ::
        1048575#256 :: tailWord Pw :: d :: p :: 11843#256 :: Pw :: MASK20 :: root :: m1 ::
        []) Pw d p 11 budget state substate
        returnData)
      (ForsAt message 0xa9 ((bitwiseOr 12288#256 (bitwiseAnd (bitwiseShr 126#256 d) 1023#256)) ::
          forsWord Pw d :: add p 2660#256 :: 11501#256 :: p :: 3540#256 :: 1023#256 ::
          forsWord Pw d :: d :: 11604#256 :: leafWord0 Pw d :: 11625#256 :: PATH0 ::
          treeWord0 Pw d :: 11647#256 :: 11773#256 :: 11828#256 :: PATH2 :: 6372#256 ::
          1048575#256 :: tailWord Pw :: d :: p :: 11843#256 :: Pw :: MASK20 :: root :: m1 ::
          []) Pw d p 12
        (budget - (FORS_GAS + 4 + 3 + 47)) state substate returnData) :=
  forsStep hfork (c := 11) (s := 358) (pcRet := 11473) (pcStore := 11477)
    (by decide) rfl (toNat_tword d (c := 11) (by decide) (by decide))
    (by rw [toNat_addp (by omega)]) hp (by simp) (by decide)
    (valid_dest (by decide)) (fun _ _ _ _ hg => retStore_11 hg)
    (by rw [CodeAt.size_code]; decide) (by sp_code)
    (fun _ _ _ hg => forsCall_12 hfork hg) hgas

/-- FORS round 12. -/
theorem forsRound_12 (hfork : .shapella ≤ fork) (hp : p.toNat + 6772 < 2 ^ 64)
    (hgas : FORS_GAS + 4 + 3 + 47 ≤ budget) :
    Hoare fork (ForsAt message 0xa9 ((bitwiseOr 12288#256 (bitwiseAnd (bitwiseShr 126#256 d)
        1023#256)) :: forsWord Pw d :: add p 2660#256 :: 11501#256 :: p :: 3540#256 ::
        1023#256 :: forsWord Pw d :: d :: 11604#256 :: leafWord0 Pw d :: 11625#256 :: PATH0 ::
        treeWord0 Pw d :: 11647#256 :: 11773#256 :: 11828#256 :: PATH2 :: 6372#256 ::
        1048575#256 :: tailWord Pw :: d :: p :: 11843#256 :: Pw :: MASK20 :: root :: m1 ::
        []) Pw d p 12 budget state substate
        returnData)
      (ForsAt message 0xa9 ((bitwiseOr 13312#256 (bitwiseAnd (bitwiseShr 116#256 d) 1023#256)) ::
          forsWord Pw d :: add p 2880#256 :: 11529#256 :: p :: 3540#256 :: 1023#256 ::
          forsWord Pw d :: d :: 11604#256 :: leafWord0 Pw d :: 11625#256 :: PATH0 ::
          treeWord0 Pw d :: 11647#256 :: 11773#256 :: 11828#256 :: PATH2 :: 6372#256 ::
          1048575#256 :: tailWord Pw :: d :: p :: 11843#256 :: Pw :: MASK20 :: root :: m1 ::
          []) Pw d p 13
        (budget - (FORS_GAS + 4 + 3 + 47)) state substate returnData) :=
  forsStep hfork (c := 12) (s := 378) (pcRet := 11501) (pcStore := 11505)
    (by decide) rfl (toNat_tword d (c := 12) (by decide) (by decide))
    (by rw [toNat_addp (by omega)]) hp (by simp) (by decide)
    (valid_dest (by decide)) (fun _ _ _ _ hg => retStore_12 hg)
    (by rw [CodeAt.size_code]; decide) (by sp_code)
    (fun _ _ _ hg => forsCall_13 hfork hg) hgas

/-- FORS round 13. -/
theorem forsRound_13 (hfork : .shapella ≤ fork) (hp : p.toNat + 6772 < 2 ^ 64)
    (hgas : FORS_GAS + 4 + 3 + 47 ≤ budget) :
    Hoare fork (ForsAt message 0xa9 ((bitwiseOr 13312#256 (bitwiseAnd (bitwiseShr 116#256 d)
        1023#256)) :: forsWord Pw d :: add p 2880#256 :: 11529#256 :: p :: 3540#256 ::
        1023#256 :: forsWord Pw d :: d :: 11604#256 :: leafWord0 Pw d :: 11625#256 :: PATH0 ::
        treeWord0 Pw d :: 11647#256 :: 11773#256 :: 11828#256 :: PATH2 :: 6372#256 ::
        1048575#256 :: tailWord Pw :: d :: p :: 11843#256 :: Pw :: MASK20 :: root :: m1 ::
        []) Pw d p 13 budget state substate
        returnData)
      (ForsAt message 0xa9 ((bitwiseOr 14336#256 (bitwiseAnd (bitwiseShr 106#256 d) 1023#256)) ::
          forsWord Pw d :: add p 3100#256 :: 11557#256 :: p :: 3540#256 :: 1023#256 ::
          forsWord Pw d :: d :: 11604#256 :: leafWord0 Pw d :: 11625#256 :: PATH0 ::
          treeWord0 Pw d :: 11647#256 :: 11773#256 :: 11828#256 :: PATH2 :: 6372#256 ::
          1048575#256 :: tailWord Pw :: d :: p :: 11843#256 :: Pw :: MASK20 :: root :: m1 ::
          []) Pw d p 14
        (budget - (FORS_GAS + 4 + 3 + 47)) state substate returnData) :=
  forsStep hfork (c := 13) (s := 398) (pcRet := 11529) (pcStore := 11533)
    (by decide) rfl (toNat_tword d (c := 13) (by decide) (by decide))
    (by rw [toNat_addp (by omega)]) hp (by simp) (by decide)
    (valid_dest (by decide)) (fun _ _ _ _ hg => retStore_13 hg)
    (by rw [CodeAt.size_code]; decide) (by sp_code)
    (fun _ _ _ hg => forsCall_14 hfork hg) hgas

/-- FORS round 14. -/
theorem forsRound_14 (hfork : .shapella ≤ fork) (hp : p.toNat + 6772 < 2 ^ 64)
    (hgas : FORS_GAS + 4 + 3 + 47 ≤ budget) :
    Hoare fork (ForsAt message 0xa9 ((bitwiseOr 14336#256 (bitwiseAnd (bitwiseShr 106#256 d)
        1023#256)) :: forsWord Pw d :: add p 3100#256 :: 11557#256 :: p :: 3540#256 ::
        1023#256 :: forsWord Pw d :: d :: 11604#256 :: leafWord0 Pw d :: 11625#256 :: PATH0 ::
        treeWord0 Pw d :: 11647#256 :: 11773#256 :: 11828#256 :: PATH2 :: 6372#256 ::
        1048575#256 :: tailWord Pw :: d :: p :: 11843#256 :: Pw :: MASK20 :: root :: m1 ::
        []) Pw d p 14 budget state substate
        returnData)
      (ForsAt message 0xa9 ((bitwiseOr 15360#256 (bitwiseAnd (bitwiseShr 96#256 d) 1023#256)) ::
          forsWord Pw d :: add p 3320#256 :: 11585#256 :: p :: 3540#256 :: 1023#256 ::
          forsWord Pw d :: d :: 11604#256 :: leafWord0 Pw d :: 11625#256 :: PATH0 ::
          treeWord0 Pw d :: 11647#256 :: 11773#256 :: 11828#256 :: PATH2 :: 6372#256 ::
          1048575#256 :: tailWord Pw :: d :: p :: 11843#256 :: Pw :: MASK20 :: root :: m1 ::
          []) Pw d p 15
        (budget - (FORS_GAS + 4 + 3 + 47)) state substate returnData) :=
  forsStep hfork (c := 14) (s := 418) (pcRet := 11557) (pcStore := 11561)
    (by decide) rfl (toNat_tword d (c := 14) (by decide) (by decide))
    (by rw [toNat_addp (by omega)]) hp (by simp) (by decide)
    (valid_dest (by decide)) (fun _ _ _ _ hg => retStore_14 hg)
    (by rw [CodeAt.size_code]; decide) (by sp_code)
    (fun _ _ _ hg => forsCall_15 hfork hg) hgas

/-- FORS round 15. -/
theorem forsRound_15 (hfork : .shapella ≤ fork) (hp : p.toNat + 6772 < 2 ^ 64)
    (hgas : FORS_GAS + 4 + 3 + 32 ≤ budget) :
    Hoare fork (ForsAt message 0xa9 ((bitwiseOr 15360#256 (bitwiseAnd (bitwiseShr 96#256 d)
        1023#256)) :: forsWord Pw d :: add p 3320#256 :: 11585#256 :: p :: 3540#256 ::
        1023#256 :: forsWord Pw d :: d :: 11604#256 :: leafWord0 Pw d :: 11625#256 :: PATH0 ::
        treeWord0 Pw d :: 11647#256 :: 11773#256 :: 11828#256 :: PATH2 :: 6372#256 ::
        1048575#256 :: tailWord Pw :: d :: p :: 11843#256 :: Pw :: MASK20 :: root :: m1 ::
        []) Pw d p 15 budget state substate
        returnData)
      (ForsAt message 0xa9 ((bitwiseOr 16384#256 (bitwiseAnd (bitwiseShr 86#256 d) 1023#256)) ::
          forsWord Pw d :: add p 3540#256 :: 11604#256 :: leafWord0 Pw d :: 11625#256 ::
          PATH0 :: treeWord0 Pw d :: 11647#256 :: 11773#256 :: 11828#256 :: PATH2 :: 6372#256 ::
          1048575#256 :: tailWord Pw :: d :: p :: 11843#256 :: Pw :: MASK20 :: root :: m1 ::
          []) Pw d p 16
        (budget - (FORS_GAS + 4 + 3 + 32)) state substate returnData) :=
  forsStep hfork (c := 15) (s := 438) (pcRet := 11585) (pcStore := 11589)
    (by decide) rfl (toNat_tword d (c := 15) (by decide) (by decide))
    (by rw [toNat_addp (by omega)]) hp (by simp) (by decide)
    (valid_dest (by decide)) (fun _ _ _ _ hg => retStore_15 hg)
    (by rw [CodeAt.size_code]; decide) (by sp_code)
    (fun _ _ _ hg => forsCall_16 hfork hg) hgas

/-- FORS round 16. -/
theorem forsRound_16 (hfork : .shapella ≤ fork) (hp : p.toNat + 6772 < 2 ^ 64)
    (hgas : FORS_GAS + 4 + 3 + 0 ≤ budget) :
    Hoare fork (ForsAt message 0xa9 ((bitwiseOr 16384#256 (bitwiseAnd (bitwiseShr 86#256 d)
        1023#256)) :: forsWord Pw d :: add p 3540#256 :: 11604#256 :: leafWord0 Pw d ::
        11625#256 :: PATH0 :: treeWord0 Pw d :: 11647#256 :: 11773#256 :: 11828#256 :: PATH2 ::
        6372#256 :: 1048575#256 :: tailWord Pw :: d :: p :: 11843#256 :: Pw :: MASK20 :: root ::
        m1 :: []) Pw d p 16 budget state substate
        returnData)
      (ForsAt message 0x2d59 (leafWord0 Pw d :: 11625#256 :: PATH0 :: treeWord0 Pw d ::
          11647#256 :: 11773#256 :: 11828#256 :: PATH2 :: 6372#256 :: 1048575#256 ::
          tailWord Pw :: d :: p :: 11843#256 :: Pw :: MASK20 :: root :: m1 :: []) Pw d p 17
        (budget - (FORS_GAS + 4 + 3 + 0)) state substate returnData) :=
  forsStep hfork (c := 16) (s := 458) (pcRet := 11604) (pcStore := 11608)
    (by decide) rfl (toNat_tword d (c := 16) (by decide) (by decide))
    (by rw [toNat_addp (by omega)]) hp (by simp) (by decide)
    (valid_dest (by decide)) (fun _ _ _ _ hg => retStore_16 hg)
    (by rw [CodeAt.size_code]; decide) (by sp_code)
    (fun _ _ _ _ => Triple.of_imp fun _ h => by rw [Nat.sub_zero]; exact h) hgas

/-- The gas of the 17 FORS rounds: each `fors`, the store of its root and the next call. -/
def FORS_PHASE_GAS : Nat := 17 * (FORS_GAS + 4 + 3) + 15 * 47 + 32

/-- The 17 FORS rounds, from the call of tree 0 to the store of the root of tree 16. -/
theorem forsPhase (hfork : .shapella ≤ fork) (hp : p.toNat + 6772 < 2 ^ 64)
    (hgas : FORS_PHASE_GAS ≤ budget) :
    Hoare fork (ForsAt message 0xa9 ((bitwiseShr 246#256 d) :: forsWord Pw d :: add p 20#256 ::
        11172#256 :: p :: 3540#256 :: 1023#256 :: forsWord Pw d :: d :: 11604#256 ::
        leafWord0 Pw d :: 11625#256 :: PATH0 :: treeWord0 Pw d :: 11647#256 :: 11773#256 ::
        11828#256 :: PATH2 :: 6372#256 :: 1048575#256 :: tailWord Pw :: d :: p :: 11843#256 ::
        Pw :: MASK20 :: root :: m1 :: []) Pw d p 0 budget state substate
        returnData)
      (ForsAt message 0x2d59 (leafWord0 Pw d :: 11625#256 :: PATH0 :: treeWord0 Pw d ::
          11647#256 :: 11773#256 :: 11828#256 :: PATH2 :: 6372#256 :: 1048575#256 ::
          tailWord Pw :: d :: p :: 11843#256 :: Pw :: MASK20 :: root :: m1 :: []) Pw d p 17
        (budget - FORS_PHASE_GAS) state substate returnData) := by
  unfold FORS_PHASE_GAS at hgas ⊢
  refine Triple.seq (forsRound_0 hfork hp ?_) ?_
  · generalize FORS_GAS = F at *; omega
  refine Triple.seq (forsRound_1 hfork hp ?_) ?_
  · generalize FORS_GAS = F at *; omega
  refine Triple.seq (forsRound_2 hfork hp ?_) ?_
  · generalize FORS_GAS = F at *; omega
  refine Triple.seq (forsRound_3 hfork hp ?_) ?_
  · generalize FORS_GAS = F at *; omega
  refine Triple.seq (forsRound_4 hfork hp ?_) ?_
  · generalize FORS_GAS = F at *; omega
  refine Triple.seq (forsRound_5 hfork hp ?_) ?_
  · generalize FORS_GAS = F at *; omega
  refine Triple.seq (forsRound_6 hfork hp ?_) ?_
  · generalize FORS_GAS = F at *; omega
  refine Triple.seq (forsRound_7 hfork hp ?_) ?_
  · generalize FORS_GAS = F at *; omega
  refine Triple.seq (forsRound_8 hfork hp ?_) ?_
  · generalize FORS_GAS = F at *; omega
  refine Triple.seq (forsRound_9 hfork hp ?_) ?_
  · generalize FORS_GAS = F at *; omega
  refine Triple.seq (forsRound_10 hfork hp ?_) ?_
  · generalize FORS_GAS = F at *; omega
  refine Triple.seq (forsRound_11 hfork hp ?_) ?_
  · generalize FORS_GAS = F at *; omega
  refine Triple.seq (forsRound_12 hfork hp ?_) ?_
  · generalize FORS_GAS = F at *; omega
  refine Triple.seq (forsRound_13 hfork hp ?_) ?_
  · generalize FORS_GAS = F at *; omega
  refine Triple.seq (forsRound_14 hfork hp ?_) ?_
  · generalize FORS_GAS = F at *; omega
  refine Triple.seq (forsRound_15 hfork hp ?_) ?_
  · generalize FORS_GAS = F at *; omega
  refine Triple.seq (forsRound_16 hfork hp ?_) ?_
  · generalize FORS_GAS = F at *; omega
  exact Triple.of_imp fun _ h => h.weaken (by generalize FORS_GAS = F at *; omega)

end LeanSphincsFv
