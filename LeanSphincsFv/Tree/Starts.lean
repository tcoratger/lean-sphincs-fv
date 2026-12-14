module

public import LeanSphincsFv.Tree.Level

/-!
# The first level of a tree

- A path starts from a value on the stack.
- A FORS tree starts from its secret in the calldata, which it hashes into its leaf.
- Both write the value and the first sibling in the order of the low bit of the leaf index.
-/

@[expose] public section

-- The simp sets of the steps are shared, and each step uses only a part of them.
set_option linter.unusedSimpArgs false

namespace LeanSphincsFv

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {message : Message fork} {state : TransactionState} {substate : Substate}
  {returnData : ByteArray} {pc size gas : Nat} {facts : List (Nat × ByteArray)} {rest : List U256}

/-! ## The start of a path -/

/-- The bytes of the start of a path whose root has height `Z`. -/
def pathStartBytes (Z : Nat) : List UInt8 :=
  [0x5b, 0x82, 0x60, 0x14, 0x64, UInt8.ofNat Z, 0, 0, 0, 0, 0x95, 0x94, 0x81, 0x93, 0x7f, 0x2a,
    0x3e, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0x60, 0x01, 0x87, 0x16, 0x1a, 0x90, 0x81, 0x52, 0x60, 0x68, 0x03, 0x37]

/-- The gas of the start of a path. -/
def PATH_START_GAS : Nat := 58

/-- The start of a path of height `Z`, from the value `h0` and the leaf index `e`.

It writes the 20 high bytes of `h0` and the first sibling at `p` at 0x2a and 0x3e.

Their order is the low bit of `e`. -/
theorem pathStart {Z : Nat} (h : CodeAt pc (pathStartBytes Z))
    (hZ : Z < 256) {h0 e p base ret : U256} {P10 : ByteArray} {F : List (Nat × ByteArray)}
    (hP : P10.size = 10) (hF : ∀ f ∈ F, Apart 0x0a 0x54 f = true) (hsize : 0x60 ≤ size)
    (hrest : rest.length ≤ 1000) (hgas : PATH_START_GAS ≤ gas) :
    Hoare fork (Known CODE message pc (h0 :: e :: p :: base :: ret :: rest) size ((0, P10) :: F)
        gas state substate returnData)
      (Known CODE message (pc + 59)
        (p :: 0x14 :: e :: base :: BitVec.ofNat 256 (Z * 2 ^ 32) :: ret :: rest) size
        ((0x2a, levelLeft (bit e) (memoryReadBytes (wordBytes h0) 0 20)
            ⟨(bufferRead message.data p.toNat 20).toArray⟩) ::
          (0x3e, levelRight (bit e) (memoryReadBytes (wordBytes h0) 0 20)
            ⟨(bufferRead message.data p.toNat 20).toArray⟩) :: (0, P10) :: F)
        (gas - PATH_START_GAS) state substate returnData) := by
  unfold PATH_START_GAS at *
  have hl := fun k hk => h.lt (k := k) hk
  have hg := fun k hk => h.get (k := k) hk
  have hp := fun k n hk => h.push (k := k) (n := n) hk
  simp only [pathStartBytes, List.length_cons, List.length_nil, Nat.reduceAdd] at hl hg hp
  have p2 : pushData CODE (pc + 2) 1 = 0x14 := by
    rw [hp 2 1 (by decide)]; simp [EthLib.Base.ByteOrder.ofBE_cons]
  have p4 : pushData CODE (pc + 4) 5 = BitVec.ofNat 256 (Z * 2 ^ 32) := by
    rw [hp 4 5 (by decide)]
    simp [List.range_succ, EthLib.Base.ByteOrder.ofBE_cons, Nat.mod_eq_of_lt hZ]
  have p14 : pushData CODE (pc + 14) 32 = K_WORD := by
    rw [hp 14 32 (by decide)]
    simp only [List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
      List.nil_append, List.cons_append, List.getD_cons_succ, List.getD_cons_zero, Nat.reduceAdd]
    decide
  have p47 : pushData CODE (pc + 47) 1 = 1 := by
    rw [hp 47 1 (by decide)]; simp [EthLib.Base.ByteOrder.ofBE_cons]
  have p55 : pushData CODE (pc + 55) 1 = 0x68 := by
    rw [hp 55 1 (by decide)]; simp [EthLib.Base.ByteOrder.ofBE_cons]
  have hF1 := keep_tree hF (s := 0x2a) (l := 32)
  have hF2 := keep_tree hF (s := 0x3e) (l := 32)
  have hF3 := keep_tree hF (s := 0x2a) (l := 20)
  have hF4 := keep_tree hF (s := 0x3e) (l := 20)
  rw [show pc = pc + 0 from rfl]
  sp_stepK at [hl, hg, List.getD_cons_succ, List.getD_cons_zero]
  sp_stepK at [hl, hg, List.getD_cons_succ, List.getD_cons_zero]
  sp_stepK at [hl, hg, p2, List.getD_cons_succ, List.getD_cons_zero]
  sp_stepK at [hl, hg, p4, List.getD_cons_succ, List.getD_cons_zero]
  sp_stepK at [hl, hg, List.getD_cons_succ, List.getD_cons_zero]
  sp_stepK at [hl, hg, List.getD_cons_succ, List.getD_cons_zero]
  sp_stepK at [hl, hg, List.getD_cons_succ, List.getD_cons_zero]
  sp_stepK at [hl, hg, List.getD_cons_succ, List.getD_cons_zero]
  sp_stepK at [hl, hg, p14, List.getD_cons_succ, List.getD_cons_zero]
  sp_stepK at [hl, hg, p47, List.getD_cons_succ, List.getD_cons_zero]
  sp_stepK at [hl, hg, List.getD_cons_succ, List.getD_cons_zero]
  sp_stepK at [hl, hg, List.getD_cons_succ, List.getD_cons_zero]
  sp_stepK at [hl, hg, List.getD_cons_succ, List.getD_cons_zero]
  rw [getByte_bit]
  cases b : bit e <;> simp only [place, Bool.false_eq_true, ↓reduceIte, levelLeft, levelRight]
  · sp_stepK at [hl, hg, List.getD_cons_succ, List.getD_cons_zero]
    sp_stepK at [hl, hg, List.getD_cons_succ, List.getD_cons_zero]
    sp_stepK at [hl, hg, List.getD_cons_succ, List.getD_cons_zero]
    sp_stepK at [hl, hg, p55, List.getD_cons_succ, List.getD_cons_zero]
    sp_stepK at [hl, hg, List.getD_cons_succ, List.getD_cons_zero]
    sp_stepK at [hl, hg, List.getD_cons_succ, List.getD_cons_zero]
    refine Triple.of_imp fun _ hk => hk.mono fun f hf => ?_
    simp only [keep, List.flatMap_cons, outside, Apart, hF1, hF4, size_wordBytes, hP,
      size_memoryReadBytes, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLeDiff, Nat.reduceLT,
      decide_true, decide_false, Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or,
      Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append, List.append_nil,
      List.mem_cons, List.mem_append] at hf ⊢
    rcases hf with rfl | rfl | rfl | hf
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · simp
    · simp [hf]
  · sp_stepK at [hl, hg, List.getD_cons_succ, List.getD_cons_zero]
    sp_stepK at [hl, hg, List.getD_cons_succ, List.getD_cons_zero]
    sp_stepK at [hl, hg, List.getD_cons_succ, List.getD_cons_zero]
    sp_stepK at [hl, hg, p55, List.getD_cons_succ, List.getD_cons_zero]
    sp_stepK at [hl, hg, List.getD_cons_succ, List.getD_cons_zero]
    sp_stepK at [hl, hg, List.getD_cons_succ, List.getD_cons_zero]
    refine Triple.of_imp fun _ hk => ?_
    simp only [keep, List.flatMap_cons, outside, Apart, hF2, hF3, size_wordBytes, hP,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceLeDiff, Nat.reduceLT, decide_true, decide_false,
      Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
      List.cons_append, List.nil_append, List.append_nil] at hk
    have hk' := hk.read (start := 0x3e) (bytes := wordBytes h0) (offset := 0)
      (length := 20) (by simp) (by rw [size_wordBytes]; omega)
    refine hk'.mono fun f hf => ?_
    simp only [List.mem_cons] at hf ⊢
    rcases hf with rfl | rfl | rfl | hf
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · simp
    · simp [hf]

/-! ## The start of a FORS tree -/

/-- The bytes of the start of a FORS tree, before the hash of its leaf. -/
def forsPreBytes : List UInt8 :=
  [0x5b, 0x60, 0x14, 0x64, 0x0a, 0, 0, 0, 0, 0x93, 0x80, 0x35, 0x60, 0x2a, 0x52, 0x82, 0x84, 0x17,
    0x60, 0x0a, 0x52]

/-- AND, BYTE: the bit, then the hash of the 62 bytes from 0. -/
def forsLeafBytes : List UInt8 := [0x16, 0x1a, 0x60, 0x3e, 0x5f, 0x20]

/-- The bytes of the start of a FORS tree. -/
def forsStartBytes : List UInt8 :=
  forsPreBytes ++ headBytes ++ forsLeafBytes ++ storeBytes ++ offBytes 0x14 ++ copyBytes

/-- The leaf of a FORS tree: the hash of `P10`, the address word and the 20 bytes of the secret. -/
def forsLeaf (P10 : ByteArray) (w v : U256) : U256 :=
  keccak (P10 ++ (wordBytes w ++ memoryReadBytes (wordBytes v) 0 20))

/-- The secret written at 0x2a, and the address word at 0x0a. -/
theorem forsPre {t base p ret : U256} (h : CodeAt pc forsPreBytes) {P10 : ByteArray}
    {F : List (Nat × ByteArray)} (hP : P10.size = 10) (hF : ∀ f ∈ F, Apart 0x0a 0x54 f = true)
    (hsize : 0x60 ≤ size) (hrest : rest.length ≤ 1000) (hgas : 37 ≤ gas) :
    Hoare fork (Known CODE message pc (t :: base :: p :: ret :: rest) size ((0, P10) :: F) gas
        state substate returnData)
      (Known CODE message (pc + 21)
        (p :: 0x14 :: t :: base :: BitVec.ofNat 256 (10 * 2 ^ 32) :: ret :: rest) size
        ((0x0a, wordBytes (bitwiseOr base t)) ::
          (0x2a, wordBytes (loadWord message.data p.toNat 32)) :: (0, P10) :: F)
        (gas - 37) state substate returnData) := by
  have hl := fun k hk => h.lt (k := k) hk
  have hg := fun k hk => h.get (k := k) hk
  have hp := fun k n hk => h.push (k := k) (n := n) hk
  simp only [forsPreBytes, List.length_cons, List.length_nil, Nat.reduceAdd] at hl hg hp
  have p1 : pushData CODE (pc + 1) 1 = 0x14 := by
    rw [hp 1 1 (by decide)]; simp [EthLib.Base.ByteOrder.ofBE_cons]
  have p3 : pushData CODE (pc + 3) 5 = BitVec.ofNat 256 (10 * 2 ^ 32) := by
    rw [hp 3 5 (by decide)]; decide
  have p12 : pushData CODE (pc + 12) 1 = 0x2a := by
    rw [hp 12 1 (by decide)]; simp [EthLib.Base.ByteOrder.ofBE_cons]
  have p18 : pushData CODE (pc + 18) 1 = 0x0a := by
    rw [hp 18 1 (by decide)]; simp [EthLib.Base.ByteOrder.ofBE_cons]
  have hF1 := keep_tree hF (s := 0x2a) (l := 32)
  have hF2 := keep_tree hF (s := 0x0a) (l := 32)
  rw [show pc = pc + 0 from rfl]
  sp_stepK at [hl, hg, List.getD_cons_succ, List.getD_cons_zero]
  sp_stepK at [hl, hg, p1, List.getD_cons_succ, List.getD_cons_zero]
  sp_stepK at [hl, hg, p3, List.getD_cons_succ, List.getD_cons_zero]
  sp_stepK at [hl, hg, List.getD_cons_succ, List.getD_cons_zero]
  sp_stepK at [hl, hg, List.getD_cons_succ, List.getD_cons_zero]
  sp_stepK at [hl, hg, List.getD_cons_succ, List.getD_cons_zero]
  sp_stepK at [hl, hg, p12, List.getD_cons_succ, List.getD_cons_zero]
  sp_stepK at [hl, hg, hP, hF1, List.getD_cons_succ, List.getD_cons_zero]
  sp_stepK at [hl, hg, List.getD_cons_succ, List.getD_cons_zero]
  sp_stepK at [hl, hg, List.getD_cons_succ, List.getD_cons_zero]
  sp_stepK at [hl, hg, List.getD_cons_succ, List.getD_cons_zero]
  sp_stepK at [hl, hg, p18, List.getD_cons_succ, List.getD_cons_zero]
  sp_stepK at [hl, hg, hP, hF2, List.getD_cons_succ, List.getD_cons_zero]
  simp only [Nat.zero_add, Nat.le_refl, decide_true, ↓reduceIte, List.cons_append,
    List.nil_append]
  exact Triple.of_imp fun _ h => h

/-- The 62 bytes that the leaf of a FORS tree hashes, read along its facts. -/
theorem readFacts_leaf {P10 W V : ByteArray} {F : List (Nat × ByteArray)} (hP : P10.size = 10)
    (hW : W.size = 32) (hV : V.size = 32) :
    readFacts ((0x0a, W) :: (0x2a, V) :: (0, P10) :: F) 0 0x3e =
      some (P10 ++ (W ++ memoryReadBytes V 0 20)) := by
  sp_read [hP, hW, hV]
  done

/-- The bit of the index, and the hash of the leaf. -/
theorem forsLeafSeg (hfork : .shapella ≤ fork) (h : CodeAt pc forsLeafBytes) {t q p base A : U256}
    {P10 : ByteArray} {w v : U256} {F : List (Nat × ByteArray)} (hP : P10.size = 10)
    (hrest : rest.length ≤ 1000) (hgas : 53 ≤ gas) :
    Hoare fork (Known CODE message pc (t :: 1 :: K_WORD :: q :: p :: q :: t :: base :: A :: rest)
        size ((0x0a, wordBytes w) :: (0x2a, wordBytes v) :: (0, P10) :: F) gas state substate
        returnData)
      (Known CODE message (pc + 6) (forsLeaf P10 w v :: getByte (bitwiseAnd t 1) K_WORD :: q :: p ::
          q :: t :: base :: A :: rest) size
        ((0x0a, wordBytes w) :: (0x2a, wordBytes v) :: (0, P10) :: F) (gas - 53) state substate
        returnData) := by
  have hl := fun k hk => h.lt (k := k) hk
  have hg := fun k hk => h.get (k := k) hk
  have hp := fun k n hk => h.push (k := k) (n := n) hk
  simp only [forsLeafBytes, List.length_cons, List.length_nil, Nat.reduceAdd] at hl hg hp
  have p2 : pushData CODE (pc + 2) 1 = 0x3e := by
    rw [hp 2 1 (by decide)]; simp [EthLib.Base.ByteOrder.ofBE_cons]
  rw [show pc = pc + 0 from rfl]
  sp_stepK at [hl, hg, List.getD_cons_succ, List.getD_cons_zero]
  sp_stepK at [hl, hg, List.getD_cons_succ, List.getD_cons_zero]
  sp_stepK at [hl, hg, p2, List.getD_cons_succ, List.getD_cons_zero]
  sp_stepK at [hl, hg, List.getD_cons_succ, List.getD_cons_zero]
  refine Triple.seq (keccak256_known_read (start := 0) (length := 0x3e) (hl 5 (by decide))
    (by simpa using hg 5 (by decide) (hl 5 (by decide)))
    (readFacts_leaf hP (size_wordBytes _) (size_wordBytes _)) (by evm_mem <;> omega)) ?_
  refine Triple.of_imp fun _ hk => ?_
  rw [show gas - 11 - keccak256Cost 0x3e = gas - 53 by evm_mem <;> omega] at hk
  exact hk

/-- The gas of the start of a FORS tree. -/
def FORS_START_GAS : Nat := 132

/-- The start of a FORS tree: the leaf of the secret at `p`, under the address `base ||| t`.

It writes the leaf and the first sibling at 0x2a and 0x3e, in the order of the low bit of `t`. -/
theorem forsStart (hfork : .shapella ≤ fork) (h : CodeAt pc forsStartBytes) {t base p ret : U256}
    {P10 : ByteArray} {F : List (Nat × ByteArray)} (hP : P10.size = 10)
    (hF : ∀ f ∈ F, Apart 0x0a 0x54 f = true) (hsize : 0x60 ≤ size) (hrest : rest.length ≤ 900)
    (hgas : FORS_START_GAS ≤ gas) :
    Hoare fork (Known CODE message pc (t :: base :: p :: ret :: rest) size ((0, P10) :: F) gas
        state substate returnData)
      (Known CODE message (pc + 74)
        (p :: 0x14 :: t :: base :: BitVec.ofNat 256 (10 * 2 ^ 32) :: ret :: rest) size
        ((0x2a, levelLeft (bit t) (memoryReadBytes (wordBytes (forsLeaf P10 (bitwiseOr base t)
              (loadWord message.data p.toNat 32))) 0 20) (sibling message.data p 0x14)) ::
          (0x3e, levelRight (bit t) (memoryReadBytes (wordBytes (forsLeaf P10 (bitwiseOr base t)
              (loadWord message.data p.toNat 32))) 0 20) (sibling message.data p 0x14)) ::
          (0, P10) :: F)
        (gas - FORS_START_GAS) state substate returnData) := by
  unfold FORS_START_GAS at *
  have hA : CodeAt pc forsPreBytes := h.left.left.left.left.left
  have hH : CodeAt (pc + 21) headBytes := h.left.left.left.left.right
  have hL : CodeAt (pc + 58) forsLeafBytes := h.left.left.left.right
  have hT : CodeAt (pc + 64) storeBytes := h.left.left.right
  have hO : CodeAt (pc + 66) (offBytes 0x14) := h.left.right
  have hC : CodeAt (pc + 67) copyBytes := h.right
  refine Triple.seq (forsPre hA hP hF hsize (by omega) (by omega)) ?_
  refine Triple.seq (headSeg hH (by simp; omega) (by omega)) ?_
  refine Triple.seq (forsLeafSeg hfork hL hP (by simp; omega) (by omega)) ?_
  rw [getByte_bit]
  refine Triple.seq (storeSeg hT (bit t) hsize (by simp; omega) (by omega)) ?_
  refine Triple.seq (offSeg hO (by decide) (fun _ => rfl) (by simp; omega) (by omega)) ?_
  refine Triple.seq (copySeg hC (bit t) hsize (by simp; omega) (by omega)) ?_
  refine Triple.of_imp fun _ hk => ?_
  have hF1 := keep_tree hF (s := 0x2a) (l := 32)
  have hF2 := keep_tree hF (s := 0x3e) (l := 32)
  have hF3 := keep_tree hF (s := 0x2a) (l := 20)
  have hF4 := keep_tree hF (s := 0x3e) (l := 20)
  rw [show gas - 37 - 12 - 53 - 6 - 3 - 21 = gas - 132 by omega] at hk
  cases hb : bit t
  · simp only [hb, place, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hk
    simp only [levelLeft, levelRight, Bool.false_eq_true, ↓reduceIte]
    refine hk.mono fun f hf => ?_
    simp only [keep, List.flatMap_cons, outside, Apart, hF1, hF4, size_wordBytes, hP,
      size_memoryReadBytes, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLeDiff, Nat.reduceLT,
      decide_true, decide_false, Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or,
      Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append, List.append_nil,
      List.mem_cons, List.mem_append] at hf ⊢
    rcases hf with rfl | rfl | rfl | hf
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · simp
    · simp [hf]
  · simp only [hb, place, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hk
    simp only [levelLeft, levelRight, ↓reduceIte]
    simp only [keep, List.flatMap_cons, outside, Apart, hF2, hF3, size_wordBytes, hP,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceLeDiff, Nat.reduceLT, decide_true, decide_false,
      Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
      List.cons_append, List.nil_append, List.append_nil] at hk
    have hk' := hk.read (start := 0x3e)
      (bytes := wordBytes (forsLeaf P10 (bitwiseOr base t) (loadWord message.data p.toNat 32)))
      (offset := 0) (length := 20) (by simp) (by rw [size_wordBytes]; omega)
    refine hk'.mono fun f hf => ?_
    simp only [List.mem_cons] at hf ⊢
    rcases hf with rfl | rfl | rfl | hf
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · simp
    · simp [hf]

end LeanSphincsFv
