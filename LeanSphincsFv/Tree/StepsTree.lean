module

public import LeanSphincsFv.Steps
public import EthLib.Base.Proofs.ByteList

/-!
# Blocks of the code at any position

A block of the trees comes back at several places of the code, with a few bytes that change.

A lemma about such a block takes its position, and a fact that the code holds its bytes there.

The fact is checked once per position, by the kernel.
-/

@[expose] public section

namespace LeanSphincsFv

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open NatCode (natByte)

/-- The code holds `bytes` from `pc`. -/
def CodeAt (pc : Nat) (bytes : List UInt8) : Prop :=
  pc + bytes.length ≤ CODE_SIZE ∧
    ∀ i < bytes.length, natByte CODE_NUMBER CODE_SIZE (pc + i) = bytes.getD i 0

instance (pc : Nat) (bytes : List UInt8) : Decidable (CodeAt pc bytes) := by
  unfold CodeAt; infer_instance

namespace CodeAt

variable {pc k n : Nat} {bytes : List UInt8}

/-- The size of the code. -/
theorem size_code : CODE.size = CODE_SIZE := NatCode.size_ofNat _ _

/-- A position of the block lies inside the code. -/
theorem lt (h : CodeAt pc bytes) (hk : k < bytes.length) : pc + k < CODE.size := by
  rw [size_code]; have := h.1; omega

/-- The code holds the byte of the block at each of its positions. -/
theorem get (h : CodeAt pc bytes) (hk : k < bytes.length) (hl : pc + k < CODE.size) :
    CODE[pc + k] = bytes.getD k 0 := by
  exact (NatCode.getElem_ofNat _ _ _ _).trans (h.2 k hk)

/-- The data of a PUSH of the block is the number of its bytes in the block. -/
theorem push (h : CodeAt pc bytes) (hk : k + n < bytes.length) :
    pushData CODE (pc + k) n =
      BitVec.ofNat 256 (EthLib.Base.ByteOrder.ofBE
        ((List.range n).map fun j => bytes.getD (k + 1 + j) 0)) := by
  unfold pushData
  rw [bufferRead_eq]
  refine congrArg (fun l => BitVec.ofNat 256 (EthLib.Base.ByteOrder.ofBE l)) ?_
  refine List.map_congr_left fun j hj => ?_
  rw [List.mem_range] at hj
  refine (NatCode.byteAtOrZero_ofNat _ _ _).trans ?_
  rw [show pc + k + 1 + j = pc + (k + 1 + j) by omega]
  exact h.2 _ (by omega)

/-- A block of two parts holds its first part. -/
theorem left {more : List UInt8} (h : CodeAt pc (bytes ++ more)) : CodeAt pc bytes := by
  refine ⟨by have := h.1; simp at this; omega, fun i hi => ?_⟩
  have := h.2 i (by simp; omega)
  rwa [List.getD_eq_getElem?_getD, List.getElem?_append_left hi,
    ← List.getD_eq_getElem?_getD] at this

/-- A block of two parts holds its second part after the first. -/
theorem right {more : List UInt8} (h : CodeAt pc (bytes ++ more)) :
    CodeAt (pc + bytes.length) more := by
  refine ⟨by have := h.1; simp at this; omega, fun i hi => ?_⟩
  have := h.2 (bytes.length + i) (by simp; omega)
  rwa [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    ← List.getD_eq_getElem?_getD, ← Nat.add_assoc] at this

/-- A block at a position equal to another is at that position. -/
theorem of_pc {pc' : Nat} (h : CodeAt pc bytes) (e : pc = pc') : CodeAt pc' bytes := e ▸ h

end CodeAt

/-! ## Facts of memory -/

/-- The facts apart from a range are what a write to it keeps. -/
theorem flatMap_outside_of_apart {F : List (Nat × ByteArray)} {s l : Nat}
    (h : ∀ f ∈ F, Apart s l f = true) : F.flatMap (outside s l) = F := by
  induction F with
  | nil => rfl
  | cons f F ih =>
    rw [List.flatMap_cons, ih fun g hg => h g (List.mem_cons_of_mem _ hg)]
    simp [outside, h f List.mem_cons_self]

/-- A fact apart from a range is apart from a smaller range in it. -/
theorem apart_of_apart {s l s' l' : Nat} {f : Nat × ByteArray} (h : Apart s l f = true)
    (h1 : s ≤ s') (h2 : s' + l' ≤ s + l) : Apart s' l' f = true := by
  simp only [Apart, Bool.or_eq_true, decide_eq_true_eq] at h ⊢
  omega

/-- The facts apart from the 82 bytes from 8, that the trees write, are kept by each of their
writes. -/
theorem keep_tree {F : List (Nat × ByteArray)} (hF : ∀ f ∈ F, Apart 8 0x52 f = true) {s l : Nat}
    (h1 : 8 ≤ s := by omega) (h2 : s + l ≤ 0x5a := by omega) : F.flatMap (outside s l) = F :=
  flatMap_outside_of_apart fun f hf => apart_of_apart (hF f hf) h1 h2

/-- The first `n` bytes of some bytes, as a list. -/
theorem toList_memoryReadBytes_zero (b : ByteArray) {n : Nat} (h0 : n ≠ 0) :
    (memoryReadBytes b 0 n).toList = b.toList.take n := by
  simp only [memoryReadBytes, h0, ↓reduceIte, Nat.zero_add, EthLib.Base.toList_eq_data_toList,
    ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop, List.drop_zero,
    Nat.sub_zero]

/-! ## Steps over blocks at any position -/

open Lean.Parser.Tactic

/-- One step of a block at any position, over frames that know ranges of memory.

The rewrite rules `ls` give the bytes of the block, at the positions of the frame.

A write that fits in memory keeps its size, which the hypotheses bound by linear arithmetic. -/
syntax "tr_stepK" " [" simpLemma,* "]" : tactic

macro_rules
  | `(tactic| tr_stepK [$ls,*]) => `(tactic| ((first
      | (refine' Triple.seq (mstore_known_fit ?lt ?op ?fit ?gas) ?next
         case lt => evm_code [$ls,*]
         case op => evm_code [$ls,*]
         case fit => (simp only [BitVec.reduceToNat]; evm_omega)
         case gas => evm_gas)
      | (refine' Triple.seq (calldatacopy_known_fit ?lt ?op ?nz ?fit ?gas) ?next
         case lt => evm_code [$ls,*]
         case op => evm_code [$ls,*]
         case nz => evm_decide
         case fit => (simp only [BitVec.reduceToNat]; evm_omega)
         case gas => (evm_mem <;> evm_gas))
      | evm_stepK [$ls,*]) <;> evm_tidyK <;> (try simp only [$ls,*])))

end LeanSphincsFv
