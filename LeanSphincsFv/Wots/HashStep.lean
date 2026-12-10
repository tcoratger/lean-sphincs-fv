module

public import LeanSphincsFv.Steps

/-!
# One hash of a chain

A step of a chain writes its index at 0x27 and its value at 0x28, then hashes the 58 bytes
from 0.

The 43 bytes of a step are the same at every place of the code but the index.
-/

@[expose] public section

namespace LeanSphincsFv

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open NatCode (natByte)

/-- The code holds the end of a step at `pc`: PUSH1 0x27, MSTORE, PUSH1 0x28, MSTORE, PUSH1 0x3a,
PUSH0, KECCAK256. -/
def TailAt (pc : Nat) : Prop :=
  pc + 10 ≤ CODE_SIZE ∧
  natByte CODE_NUMBER CODE_SIZE pc = 0x60 ∧
  CODE_NUMBER >>> (8 * (CODE_SIZE - 1 - (pc + 1))) % 256 ^ 1 = 0x27 ∧
  natByte CODE_NUMBER CODE_SIZE (pc + 2) = 0x52 ∧
  natByte CODE_NUMBER CODE_SIZE (pc + 3) = 0x60 ∧
  CODE_NUMBER >>> (8 * (CODE_SIZE - 1 - (pc + 4))) % 256 ^ 1 = 0x28 ∧
  natByte CODE_NUMBER CODE_SIZE (pc + 5) = 0x52 ∧
  natByte CODE_NUMBER CODE_SIZE (pc + 6) = 0x60 ∧
  CODE_NUMBER >>> (8 * (CODE_SIZE - 1 - (pc + 7))) % 256 ^ 1 = 0x3a ∧
  natByte CODE_NUMBER CODE_SIZE (pc + 8) = 0x5f ∧
  natByte CODE_NUMBER CODE_SIZE (pc + 9) = 0x20

/-- The code holds the step of index `j` at `pc`: PUSH32 of `j` in its high byte, then the end of
a step. -/
def StepAt (pc j : Nat) : Prop :=
  pc + 33 ≤ CODE_SIZE ∧
  natByte CODE_NUMBER CODE_SIZE pc = 0x7f ∧
  CODE_NUMBER >>> (8 * (CODE_SIZE - 1 - (pc + 32))) % 256 ^ 32 = j * 2 ^ 248 ∧
  TailAt (pc + 33)

/-- The code holds the step of index 0 at `pc`: PUSH0, then the end of a step. -/
def StepAt0 (pc : Nat) : Prop :=
  pc < CODE_SIZE ∧ natByte CODE_NUMBER CODE_SIZE pc = 0x5f ∧ TailAt (pc + 1)

/-- The word that a step of index `j` writes at 0x27: `j` in its high byte. -/
def indexWord (j : Nat) : U256 := BitVec.ofNat 256 (j * 2 ^ 248)

/-- The word that the step of index `j` hashes to, from the 39 bytes `A` and the value `v`.

It hashes `A`, the byte `j`, then the 18 high bytes of `v`. -/
def stepWord (A : ByteArray) (j : Nat) (v : U256) : U256 :=
  keccak (A ++ (memoryReadBytes (wordBytes (indexWord j)) 0 1 ++
    memoryReadBytes (wordBytes v) 0 18))

/-- The facts apart from a range are what a write to it keeps. -/
theorem flatMap_outside {F : List (Nat × ByteArray)} {s l : Nat}
    (h : ∀ f ∈ F, Apart s l f = true) : F.flatMap (outside s l) = F := by
  induction F with
  | nil => rfl
  | cons f F ih =>
    rw [List.flatMap_cons, ih fun g hg => h g (List.mem_cons_of_mem _ hg)]
    simp [outside, h f List.mem_cons_self]

/-- A fact apart from a range is apart from a smaller range in it. -/
theorem Apart.mono {s l s' l' : Nat} {f : Nat × ByteArray} (h : Apart s l f = true)
    (h1 : s ≤ s') (h2 : s' + l' ≤ s + l) : Apart s' l' f = true := by
  simp only [Apart, Bool.or_eq_true, decide_eq_true_eq] at h ⊢
  omega

/-- The 58 bytes that a step hashes, read along its facts. -/
theorem readFacts_step {A B v : ByteArray} {F : List (Nat × ByteArray)} (hA : A.size = 0x27)
    (hB : B.size = 1) (hv : v.size = 32) :
    readFacts ((0x28, v) :: (0x27, B) :: (0, A) :: F) 0 58 =
      some (A ++ (B ++ memoryReadBytes v 0 18)) := by
  repeat (rw [readFacts]; simp only [List.find?_cons, decide_true, decide_false, Bool.and_true,
    Bool.and_false, Bool.true_and, hA, hB, hv, memoryReadBytes_of_size hA, memoryReadBytes_of_size hB, Nat.zero_add,
    Nat.min_def, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceEqDiff,
    ↓reduceIte, Option.map_some, Nat.sub_zero, Nat.sub_self])
  done

variable {fork : Fork} {message : Message fork} {state : TransactionState} {substate : Substate}
  {returnData : ByteArray}

/-- The end of a step hashes the value under the index word, and keeps the facts.

The 39 bytes before the index are `A`, and the other facts lie apart from 0x27 to 0x48. -/
theorem tailStep {pc j : Nat} (hs : TailAt pc) (hfork : .shapella ≤ fork) {v : U256}
    {rest : List U256} {size : Nat} {A : ByteArray} {F : List (Nat × ByteArray)} {gas : Nat}
    (hA : A.size = 0x27) (hF : ∀ f ∈ F, Apart 0x27 0x21 f = true) (hsize : 0x48 ≤ size)
    (hrest : rest.length ≤ 1020) (hgas : 59 ≤ gas) :
    Hoare fork (Known CODE message pc (indexWord j :: v :: rest) size ((0, A) :: F) gas state
        substate returnData)
      (Known CODE message (pc + 10) (stepWord A j v :: rest) size ((0, A) :: F) (gas - 59)
        state substate returnData) := by
  obtain ⟨hfit, b0, d0, b2, b3, d3, b5, b6, d6, b8, b9⟩ := hs
  have hsz : CODE.size = CODE_SIZE := NatCode.size_ofNat _ _
  have l0 : pc < CODE.size := by omega
  have l2 : pc + 2 < CODE.size := by omega
  have l3 : pc + 3 < CODE.size := by omega
  have l5 : pc + 5 < CODE.size := by omega
  have l6 : pc + 6 < CODE.size := by omega
  have l8 : pc + 8 < CODE.size := by omega
  have l9 : pc + 9 < CODE.size := by omega
  have c0 : CODE[pc] = 0x60 := by simp only [CODE, NatCode.getElem_ofNat]; exact b0
  have c2 : CODE[pc + 2] = 0x52 := by simp only [CODE, NatCode.getElem_ofNat]; exact b2
  have c3 : CODE[pc + 3] = 0x60 := by simp only [CODE, NatCode.getElem_ofNat]; exact b3
  have c5 : CODE[pc + 5] = 0x52 := by simp only [CODE, NatCode.getElem_ofNat]; exact b5
  have c6 : CODE[pc + 6] = 0x60 := by simp only [CODE, NatCode.getElem_ofNat]; exact b6
  have c8 : CODE[pc + 8] = 0x5f := by simp only [CODE, NatCode.getElem_ofNat]; exact b8
  have c9 : CODE[pc + 9] = 0x20 := by simp only [CODE, NatCode.getElem_ofNat]; exact b9
  have p0 : pushData CODE pc 1 = 0x27 := by
    rw [CODE, NatCode.pushData_ofNat _ _ _ _ (by omega), d0]; rfl
  have p3 : pushData CODE (pc + 3) 1 = 0x28 := by
    rw [CODE, NatCode.pushData_ofNat _ _ _ _ (by omega), d3]; rfl
  have p6 : pushData CODE (pc + 6) 1 = 0x3a := by
    rw [CODE, NatCode.pushData_ofNat _ _ _ _ (by omega), d6]; rfl
  have hF1 : F.flatMap (outside 39 32) = F := flatMap_outside fun f hf => Apart.mono (hF f hf)
    (by omega) (by omega)
  have hF2 : F.flatMap (outside 40 32) = F := flatMap_outside fun f hf => Apart.mono (hF f hf)
    (by omega) (by omega)
  evm_stepK [l0, c0, p0]
  refine Triple.seq (mstore_known_fit l2 c2 (by simp; omega) (by omega)) ?_
  evm_stepK [l3, c3, p3]
  refine Triple.seq (mstore_known_fit l5 c5 (by simp; omega) (by omega)) ?_
  evm_stepK [l6, c6, p6]
  have hf := hfork
  evm_stepK [l8, c8]
  simp only [decide_true, ↓reduceIte, List.singleton_append, List.flatMap_cons, outside, Apart,
    hF1, hF2, hA, Nat.zero_add, Nat.reduceLeDiff, Bool.true_or, List.nil_append]
  refine Triple.seq (keccak256_known_read (start := 0) (length := 58) l9 c9
    (readFacts_step hA (size_memoryReadBytes (by rw [size_wordBytes]; omega)) (size_wordBytes v))
    (by evm_mem; omega)) ?_
  refine Triple.of_imp fun _ h => ?_
  have hg : gas - 17 - keccak256Cost 58 = gas - 59 := by evm_mem; omega
  rw [show pc + 9 + 1 = pc + 10 by omega, hg] at h
  exact h.mono fun f hf => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hf)

/-- One step of a chain hashes the value on the stack with the index `j`, and keeps the facts. -/
theorem hashStep {pc j : Nat} (hs : StepAt pc j) (hfork : .shapella ≤ fork) {v : U256}
    {rest : List U256} {size : Nat} {A : ByteArray} {F : List (Nat × ByteArray)} {gas : Nat}
    (hA : A.size = 0x27) (hF : ∀ f ∈ F, Apart 0x27 0x21 f = true) (hsize : 0x48 ≤ size)
    (hrest : rest.length ≤ 1020) (hgas : 62 ≤ gas) :
    Hoare fork (Known CODE message pc (v :: rest) size ((0, A) :: F) gas state substate
        returnData)
      (Known CODE message (pc + 43) (stepWord A j v :: rest) size ((0, A) :: F) (gas - 62)
        state substate returnData) := by
  obtain ⟨hfit, b0, d0, ht⟩ := hs
  have hsz : CODE.size = CODE_SIZE := NatCode.size_ofNat _ _
  have l0 : pc < CODE.size := by omega
  have c0 : CODE[pc] = 0x7f := by simp only [CODE, NatCode.getElem_ofNat]; exact b0
  have p0 : pushData CODE pc 32 = indexWord j := by
    rw [CODE, NatCode.pushData_ofNat _ _ _ _ (by omega), d0]; rfl
  evm_stepK [l0, c0, p0]
  refine (tailStep ht hfork hA hF hsize hrest (by omega)).consequence (fun _ h => h) ?_
  intro _ h
  rwa [show pc + 33 + 10 = pc + 43 by omega, show gas - 3 - 59 = gas - 62 by omega] at h

/-- The step of index 0 pushes its index word by PUSH0, then hashes as any step. -/
theorem hashStep0 {pc : Nat} (hs : StepAt0 pc) (hfork : .shapella ≤ fork) {v : U256}
    {rest : List U256} {size : Nat} {A : ByteArray} {F : List (Nat × ByteArray)} {gas : Nat}
    (hA : A.size = 0x27) (hF : ∀ f ∈ F, Apart 0x27 0x21 f = true) (hsize : 0x48 ≤ size)
    (hrest : rest.length ≤ 1020) (hgas : 61 ≤ gas) :
    Hoare fork (Known CODE message pc (v :: rest) size ((0, A) :: F) gas state substate
        returnData)
      (Known CODE message (pc + 11) (stepWord A 0 v :: rest) size ((0, A) :: F) (gas - 61)
        state substate returnData) := by
  obtain ⟨hfit, b0, ht⟩ := hs
  have hsz : CODE.size = CODE_SIZE := NatCode.size_ofNat _ _
  have l0 : pc < CODE.size := by omega
  have c0 : CODE[pc] = 0x5f := by simp only [CODE, NatCode.getElem_ofNat]; exact b0
  have hf := hfork
  evm_stepK [l0, c0]
  have h0 : (0 : U256) = indexWord 0 := rfl
  rw [h0]
  refine (tailStep ht hfork hA hF hsize hrest (by omega)).consequence (fun _ h => h) ?_
  intro _ h
  rwa [show pc + 1 + 10 = pc + 11 by omega, show gas - 2 - 59 = gas - 61 by omega] at h

/-- The word after `n` steps of a chain from index `x`, from the value `v`. -/
def ladder (A : ByteArray) : (x n : Nat) → U256 → U256
  | _, 0, v => v
  | x, n + 1, v => ladder A (x + 1) n (stepWord A x v)

/-- `n` steps of a chain, from index `x`, one after the other in the code from `pc`. -/
theorem ladderSteps (hfork : .shapella ≤ fork) {rest : List U256} {size : Nat} {A : ByteArray}
    {F : List (Nat × ByteArray)} (hA : A.size = 0x27) (hF : ∀ f ∈ F, Apart 0x27 0x21 f = true)
    (hsize : 0x48 ≤ size) (hrest : rest.length ≤ 1020) :
    ∀ (n x pc : Nat) (v : U256) (gas : Nat), (∀ t < n, StepAt (pc + 43 * t) (x + t)) →
      62 * n ≤ gas →
      Hoare fork (Known CODE message pc (v :: rest) size ((0, A) :: F) gas state substate
          returnData)
        (Known CODE message (pc + 43 * n) (ladder A x n v :: rest) size ((0, A) :: F)
          (gas - 62 * n) state substate returnData)
  | 0, x, pc, v, gas, _, _ => Triple.of_imp fun _ h => by simpa [ladder] using h
  | n + 1, x, pc, v, gas, hs, hg => by
    have h0 := hs 0 (by omega)
    simp only [Nat.mul_zero, Nat.add_zero] at h0
    refine Triple.seq (hashStep h0 hfork hA hF hsize hrest (by omega)) ?_
    have := ladderSteps hfork hA hF hsize hrest n (x + 1) (pc + 43) (stepWord A x v) (gas - 62)
      (fun t ht => by
        have := hs (t + 1) (by omega)
        rwa [show pc + 43 * (t + 1) = pc + 43 + 43 * t by omega,
          show x + (t + 1) = x + 1 + t by omega] at this)
      (by omega)
    rw [show pc + 43 + 43 * n = pc + 43 * (n + 1) by omega,
      show gas - 62 - 62 * n = gas - 62 * (n + 1) by omega] at this
    simpa [ladder] using this

/-! ## The digit of a word -/

/-- The digit of a word: its 4 high bits. -/
def digit (d : U256) : Nat := d.toNat / 2 ^ 252

/-- LT of a word and a multiple of `2 ^ 252` compares the digit of the word. -/
theorem lessThan_digit {d c : U256} (hc : c.toNat % 2 ^ 252 = 0) :
    lessThan d c = if digit d < c.toNat / 2 ^ 252 then 1 else 0 := by
  unfold lessThan digit
  congr 1
  apply propext
  constructor
  · intro h
    exact (Nat.div_lt_div_of_lt_of_dvd (Nat.dvd_of_mod_eq_zero hc) h)
  · intro h
    have := (Nat.div_lt_iff_lt_mul (by decide)).mp h
    have h2 := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hc)
    have h3 := Nat.div_mul_le_self d.toNat (2 ^ 252)
    omega

/-- GT of a multiple of `2 ^ 252` and a word compares the digit of the word. -/
theorem greaterThan_digit {d c : U256} (hc : c.toNat % 2 ^ 252 = 0) :
    greaterThan c d = if digit d < c.toNat / 2 ^ 252 then 1 else 0 := by
  rw [← lessThan_digit hc]
  rfl

end LeanSphincsFv
