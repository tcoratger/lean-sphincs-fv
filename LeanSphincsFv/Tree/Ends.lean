module

public import LeanSphincsFv.Tree.Level

/-!
# The last level and the root of a tree

- The last level pushes the offset of its sibling first, and hashes before it writes.
- The root hashes the last two values under the address of the top height, and jumps back.
-/

@[expose] public section

-- The simp sets of the steps are shared, and each step uses only a part of them.
set_option linter.unusedSimpArgs false

namespace LeanSphincsFv

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)

/-! ## The bytes -/

/-- PUSH32 of `K_WORD`, PUSH1 1, DUP6. -/
def lastHeadBytes : List UInt8 :=
  [0x7f, 0x2a, 0x3e, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0x60, 0x01, 0x85]

/-- PUSH5 of `z` in word 2, the address word written at 0x0a, and the bit. -/
def lastMidBytes (z : Nat) : List UInt8 :=
  [0x64, UInt8.ofNat z, 0, 0, 0, 0, 0x81, 0x89, 0x17, 0x17, 0x60, 0x0a, 0x52, 0x16, 0x1a]

/-- SWAP2, the hash, the hash written at its place, and the sibling copied at the other. -/
def lastTailBytes : List UInt8 :=
  [0x91, 0x60, 0x52, 0x5f, 0x20, 0x83, 0x52, 0x01, 0x90, 0x60, 0x68, 0x03, 0x37]

/-- The bytes of the last level, of height `z`, whose sibling lies `o` bytes after the path. -/
def lastBytes (z o : Nat) : List UInt8 :=
  offBytes o ++ lastHeadBytes ++ shiftBytes z ++ lastMidBytes z ++ lastTailBytes

/-- PUSH1 `Z`, SHR, OR, OR, the address word written at 0x0a, the hash, SWAP1, JUMP. -/
def rootBytes (Z : Nat) : List UInt8 :=
  [0x60, UInt8.ofNat Z, 0x1c, 0x17, 0x17, 0x60, 0x0a, 0x52, 0x60, 0x52, 0x5f, 0x20, 0x90, 0x56]

variable {fork : Fork} {message : Message fork} {state : TransactionState} {substate : Substate}
  {returnData : ByteArray} {pc size gas : Nat} {facts : List (Nat × ByteArray)} {rest : List U256}

/-! ## The segments of the last level -/

/-- PUSH32 of `K_WORD`, PUSH1 1, DUP6. -/
theorem lastHeadSeg (h : CodeAt pc lastHeadBytes) {o p q t base A : U256}
    (hrest : rest.length ≤ 1000) (hgas : 9 ≤ gas) :
    Hoare fork (Known CODE message pc (o :: p :: q :: t :: base :: A :: rest) size facts gas state
        substate returnData)
      (Known CODE message (pc + 36)
        (t :: 1 :: K_WORD :: o :: p :: q :: t :: base :: A :: rest) size facts (gas - 9) state
        substate returnData) := by
  have hl := fun k hk => h.lt (k := k) hk
  have hg := fun k hk => h.get (k := k) hk
  have hp := fun k n hk => h.push (k := k) (n := n) hk
  simp only [lastHeadBytes, List.length_cons, List.length_nil, Nat.reduceAdd] at hl hg hp
  have p0 : pushData CODE (pc + 0) 32 = K_WORD := by rw [hp 0 32 (by decide)]; decide
  have p33 : pushData CODE (pc + 33) 1 = 1 := by rw [hp 33 1 (by decide)]; decide
  rw [show pc = pc + 0 from rfl]
  sp_stepK at [hl, hg, p0, List.getD_cons_succ, List.getD_cons_zero]
  sp_stepK at [hl, hg, p33, List.getD_cons_succ, List.getD_cons_zero]
  sp_stepK at [hl, hg, List.getD_cons_succ, List.getD_cons_zero]
  exact Triple.of_imp fun _ h => h

/-- The address word written at 0x0a, and the bit of the index. -/
theorem lastMidSeg {z : Nat} (h : CodeAt pc (lastMidBytes z)) (hz : z < 256)
    {s o p q t base A : U256} {P10 X Y : ByteArray} {F : List (Nat × ByteArray)}
    (hP : P10.size = 10) (hF : ∀ f ∈ F, Apart 0x0a 0x54 f = true) (hsize : 0x60 ≤ size)
    (hrest : rest.length ≤ 1000) (hgas : 27 ≤ gas) :
    Hoare fork (Known CODE message pc (s :: 1 :: K_WORD :: o :: p :: q :: t :: base :: A :: rest)
        size ((0x2a, X) :: (0x3e, Y) :: (0, P10) :: F) gas state substate returnData)
      (Known CODE message (pc + 15) (getByte (bitwiseAnd s 1) K_WORD :: o :: p :: q :: t :: base ::
          A :: rest) size
        ((0x0a, wordBytes (levelWord base s z)) :: (0x2a, X) :: (0x3e, Y) :: (0, P10) :: F)
        (gas - 27) state substate returnData) := by
  have hl := fun k hk => h.lt (k := k) hk
  have hg := fun k hk => h.get (k := k) hk
  have hp := fun k n hk => h.push (k := k) (n := n) hk
  simp only [lastMidBytes, List.length_cons, List.length_nil, Nat.reduceAdd] at hl hg hp
  have p0 : pushData CODE (pc + 0) 5 = BitVec.ofNat 256 (z * 2 ^ 32) := by
    rw [hp 0 5 (by decide)]
    simp [List.range_succ, EthLib.Base.ByteOrder.ofBE_cons, Nat.mod_eq_of_lt hz]
  have p10 : pushData CODE (pc + 10) 1 = 0x0a := by
    rw [hp 10 1 (by decide)]; simp [EthLib.Base.ByteOrder.ofBE_cons]
  have hF8 := keep_tree hF (s := 0x0a) (l := 32)
  rw [show pc = pc + 0 from rfl]
  sp_stepK at [hl, hg, p0, List.getD_cons_succ, List.getD_cons_zero]
  sp_stepK at [hl, hg, List.getD_cons_succ, List.getD_cons_zero]
  sp_stepK at [hl, hg, List.getD_cons_succ, List.getD_cons_zero]
  sp_stepK at [hl, hg, List.getD_cons_succ, List.getD_cons_zero]
  sp_stepK at [hl, hg, List.getD_cons_succ, List.getD_cons_zero]
  sp_stepK at [hl, hg, p10, List.getD_cons_succ, List.getD_cons_zero]
  sp_stepK at [hl, hg, hP, hF8, List.getD_cons_succ, List.getD_cons_zero]
  simp only [Nat.zero_add, Nat.le_refl, decide_true, ↓reduceIte, List.cons_append,
    List.nil_append]
  sp_stepK at [hl, hg, List.getD_cons_succ, List.getD_cons_zero]
  sp_stepK at [hl, hg, List.getD_cons_succ, List.getD_cons_zero]
  exact Triple.of_imp fun _ h => h

/-- The hash of the last level, written at its place, and the sibling copied at the other. -/
theorem lastTailSeg (hfork : .shapella ≤ fork) (h : CodeAt pc lastTailBytes) (b : Bool)
    {o p t base A w : U256}
    {P10 X Y : ByteArray} {F : List (Nat × ByteArray)} (hP : P10.size = 10) (hX : X.size = 20)
    (hY : Y.size = 20) (hF : ∀ f ∈ F, Apart 0x0a 0x54 f = true) (hsize : 0x60 ≤ size)
    (hrest : rest.length ≤ 1000) (hgas : 80 ≤ gas) :
    Hoare fork (Known CODE message pc (BitVec.ofNat 256 (place b) :: o :: p :: 0x14 :: t :: base ::
          A :: rest) size
        ((0x0a, wordBytes w) :: (0x2a, X) :: (0x3e, Y) :: (0, P10) :: F) gas state substate returnData)
      (Known CODE message (pc + 13) (t :: base :: A :: rest) size
        ((0x2a, levelLeft b (memoryReadBytes (wordBytes (levelHash P10 w X Y)) 0 20)
            ⟨(bufferRead message.data (add p o).toNat 20).toArray⟩) ::
          (0x3e, levelRight b (memoryReadBytes (wordBytes (levelHash P10 w X Y)) 0 20)
            ⟨(bufferRead message.data (add p o).toNat 20).toArray⟩) :: (0, P10) :: F)
        (gas - 80) state substate returnData) := by
  have hl := fun k hk => h.lt (k := k) hk
  have hg := fun k hk => h.get (k := k) hk
  have hp := fun k n hk => h.push (k := k) (n := n) hk
  simp only [lastTailBytes, List.length_cons, List.length_nil, Nat.reduceAdd] at hl hg hp
  have p1 : pushData CODE (pc + 1) 1 = 0x52 := by
    rw [hp 1 1 (by decide)]; simp [EthLib.Base.ByteOrder.ofBE_cons]
  have p9 : pushData CODE (pc + 9) 1 = 0x68 := by
    rw [hp 9 1 (by decide)]; simp [EthLib.Base.ByteOrder.ofBE_cons]
  have hF1 := keep_tree hF (s := 0x2a) (l := 32)
  have hF2 := keep_tree hF (s := 0x3e) (l := 32)
  have hF3 := keep_tree hF (s := 0x2a) (l := 20)
  have hF4 := keep_tree hF (s := 0x3e) (l := 20)
  rw [show pc = pc + 0 from rfl]
  sp_stepK at [hl, hg, List.getD_cons_succ, List.getD_cons_zero]
  sp_stepK at [hl, hg, p1, List.getD_cons_succ, List.getD_cons_zero]
  sp_stepK at [hl, hg, List.getD_cons_succ, List.getD_cons_zero]
  refine Triple.seq (keccak256_known_read (start := 0) (length := 0x52) (hl 4 (by decide))
    (by simpa using hg 4 (by decide) (hl 4 (by decide)))
    (readFacts_level hP (size_wordBytes _) hX hY) (by evm_mem <;> omega)) ?_
  rw [show gas - 8 - keccak256Cost 0x52 = gas - 56 by evm_mem <;> omega,
    show pc + 4 + 1 = pc + 5 from rfl]
  cases b <;> simp only [place, Bool.false_eq_true, ↓reduceIte, levelLeft, levelRight]
  · sp_stepK at [hl, hg, List.getD_cons_succ, List.getD_cons_zero]
    sp_stepK at [hl, hg, List.getD_cons_succ, List.getD_cons_zero]
    sp_stepK at [hl, hg, List.getD_cons_succ, List.getD_cons_zero]
    sp_stepK at [hl, hg, List.getD_cons_succ, List.getD_cons_zero]
    sp_stepK at [hl, hg, p9, List.getD_cons_succ, List.getD_cons_zero]
    sp_stepK at [hl, hg, List.getD_cons_succ, List.getD_cons_zero]
    sp_stepK at [hl, hg, List.getD_cons_succ, List.getD_cons_zero]
    refine Triple.of_imp fun _ hk => hk.mono fun f hf => ?_
    simp only [keep, List.flatMap_cons, outside, Apart, hF1, hF4, size_wordBytes, hX, hY, hP,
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
    sp_stepK at [hl, hg, List.getD_cons_succ, List.getD_cons_zero]
    sp_stepK at [hl, hg, p9, List.getD_cons_succ, List.getD_cons_zero]
    sp_stepK at [hl, hg, List.getD_cons_succ, List.getD_cons_zero]
    sp_stepK at [hl, hg, List.getD_cons_succ, List.getD_cons_zero]
    refine Triple.of_imp fun _ hk => ?_
    simp only [keep, List.flatMap_cons, outside, Apart, hF2, hF3, size_wordBytes, hX, hY, hP,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceLeDiff, Nat.reduceLT, decide_true, decide_false,
      Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
      List.cons_append, List.nil_append, List.append_nil] at hk
    have hk' := hk.read (start := 0x3e)
      (bytes := wordBytes (keccak (P10 ++ (wordBytes w ++ (X ++ Y))))) (offset := 0)
      (length := 20) (by simp) (by rw [size_wordBytes]; omega)
    refine hk'.mono fun f hf => ?_
    simp only [List.mem_cons] at hf ⊢
    rcases hf with rfl | rfl | rfl | hf
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · simp
    · simp [hf]

/-! ## The last level -/

/-- The gas of the last level. -/
def LAST_GAS : Nat := 125

/-- The last level, of height `z`, from the two values at 0x2a and 0x3e to the next two. -/
theorem lastStep (hfork : .shapella ≤ fork) {z o : Nat} (h : CodeAt pc (lastBytes z o))
    (hz : z < 256) (ho : o < 65536) (ho14 : o ≠ 0x14) {p t base A : U256} {P10 X Y : ByteArray}
    {F : List (Nat × ByteArray)} (hP : P10.size = 10) (hX : X.size = 20) (hY : Y.size = 20)
    (hF : ∀ f ∈ F, Apart 0x0a 0x54 f = true) (hsize : 0x60 ≤ size) (hrest : rest.length ≤ 900)
    (hgas : LAST_GAS ≤ gas) :
    Hoare fork (Known CODE message pc (p :: 0x14 :: t :: base :: A :: rest) size
        ((0x2a, X) :: (0x3e, Y) :: (0, P10) :: F) gas state substate returnData)
      (Known CODE message (pc + (lastBytes z o).length) (t :: base :: A :: rest) size
        ((0x2a, levelLeft (bit (t >>> z)) (levelNode P10 base t z X Y) (sibling message.data p o)) ::
          (0x3e, levelRight (bit (t >>> z)) (levelNode P10 base t z X Y)
            (sibling message.data p o)) :: (0, P10) :: F)
        (gas - LAST_GAS) state substate returnData) := by
  unfold LAST_GAS at *
  have hO : CodeAt pc (offBytes o) := h.left.left.left.left
  have hH : CodeAt (pc + (offBytes o).length) lastHeadBytes := h.left.left.left.right
  have hS : CodeAt (pc + (offBytes o).length + 36) (shiftBytes z) := by
    refine h.left.left.right.of_pc ?_
    simp only [List.length_append, lastHeadBytes, List.length_cons, List.length_nil]
    omega
  have hM : CodeAt (pc + (offBytes o).length + 36 + (shiftBytes z).length) (lastMidBytes z) := by
    refine h.left.right.of_pc ?_
    simp only [List.length_append, lastHeadBytes, List.length_cons, List.length_nil]
    omega
  have hT : CodeAt (pc + (offBytes o).length + 36 + (shiftBytes z).length + 15) lastTailBytes := by
    refine h.right.of_pc ?_
    simp only [List.length_append, lastHeadBytes, lastMidBytes, List.length_cons,
      List.length_nil]
    omega
  have hlen :
      (lastBytes z o).length = (offBytes o).length + 36 + (shiftBytes z).length + 15 + 13 := by
    simp only [lastBytes, List.length_append]
    rfl
  rw [hlen, ← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc]
  refine Triple.seq (offSeg hO ho (y := 0x14) (fun h => absurd h ho14) (by simp; omega)
    (by omega)) ?_
  refine Triple.seq (lastHeadSeg hH (by omega) (by omega)) ?_
  refine Triple.seq (shiftSeg hfork hS hz (by simp; omega) (by omega)) ?_
  refine Triple.seq (lastMidSeg hM hz hP hF hsize (by omega) (by omega)) ?_
  rw [getByte_bit]
  refine Triple.seq (lastTailSeg hfork hT (bit (t >>> z)) hP hX hY hF hsize (by omega)
    (by omega)) ?_
  refine Triple.of_imp fun _ hk => ?_
  rw [show gas - 3 - 9 - 6 - 27 - 80 = gas - 125 by omega] at hk
  exact hk

/-! ## The root -/

/-- The gas of the root, to the jump back. -/
def ROOT_GAS : Nat := 82

/-- The root of height `Z` hashes the two values under its address word, and jumps back. -/
theorem rootStep (hfork : .shapella ≤ fork) {Z : Nat} (h : CodeAt pc (rootBytes Z))
    (hZ : Z < 256) {t base ret : U256} {P10 X Y : ByteArray} {F : List (Nat × ByteArray)}
    (hP : P10.size = 10) (hX : X.size = 20) (hY : Y.size = 20) (hF : ∀ f ∈ F, Apart 0x0a 0x54 f = true)
    (hsize : 0x60 ≤ size) (hrest : rest.length ≤ 1000)
    (hret : isValidJumpDest (validJumpDestinations CODE) ret.toNat = true)
    (hgas : ROOT_GAS ≤ gas) :
    Hoare fork (Known CODE message pc (t :: base :: BitVec.ofNat 256 (Z * 2 ^ 32) :: ret :: rest)
        size ((0x2a, X) :: (0x3e, Y) :: (0, P10) :: F) gas state substate returnData)
      (Known CODE message ret.toNat (levelHash P10 (levelWord base (t >>> Z) Z) X Y :: rest) size
        ((0x0a, wordBytes (levelWord base (t >>> Z) Z)) :: (0x2a, X) :: (0x3e, Y) :: (0, P10) :: F)
        (gas - ROOT_GAS) state substate returnData) := by
  unfold ROOT_GAS at *
  have hl := fun k hk => h.lt (k := k) hk
  have hg := fun k hk => h.get (k := k) hk
  have hp := fun k n hk => h.push (k := k) (n := n) hk
  simp only [rootBytes, List.length_cons, List.length_nil, Nat.reduceAdd] at hl hg hp
  have p0 : pushData CODE (pc + 0) 1 = BitVec.ofNat 256 Z := by
    rw [hp 0 1 (by decide)]
    simp [EthLib.Base.ByteOrder.ofBE_cons, Nat.mod_eq_of_lt hZ]
  have p5 : pushData CODE (pc + 5) 1 = 0x0a := by
    rw [hp 5 1 (by decide)]; simp [EthLib.Base.ByteOrder.ofBE_cons]
  have p8 : pushData CODE (pc + 8) 1 = 0x52 := by
    rw [hp 8 1 (by decide)]; simp [EthLib.Base.ByteOrder.ofBE_cons]
  have hF8 := keep_tree hF (s := 0x0a) (l := 32)
  rw [show pc = pc + 0 from rfl]
  sp_stepK at [hl, hg, p0, List.getD_cons_succ, List.getD_cons_zero]
  sp_stepK at [hl, hg, List.getD_cons_succ, List.getD_cons_zero]
  sp_stepK at [hl, hg, List.getD_cons_succ, List.getD_cons_zero]
  rw [bitwiseShr_eq, show (BitVec.ofNat 256 Z).toNat = Z from Nat.mod_eq_of_lt (by omega),
    show bitwiseOr (t >>> Z) base = bitwiseOr base (t >>> Z) from BitVec.or_comm _ _]
  sp_stepK at [hl, hg, List.getD_cons_succ, List.getD_cons_zero]
  sp_stepK at [hl, hg, p5, List.getD_cons_succ, List.getD_cons_zero]
  sp_stepK at [hl, hg, hP, hF8, List.getD_cons_succ, List.getD_cons_zero]
  try simp only [Nat.zero_add, Nat.le_refl, decide_true, ↓reduceIte, List.cons_append,
    List.nil_append]
  sp_stepK at [hl, hg, p8, List.getD_cons_succ, List.getD_cons_zero]
  sp_stepK at [hl, hg, List.getD_cons_succ, List.getD_cons_zero]
  refine Triple.seq (keccak256_known_read (start := 0) (length := 0x52) (hl 11 (by decide))
    (by simpa using hg 11 (by decide) (hl 11 (by decide)))
    (readFacts_level hP (size_wordBytes _) hX hY) (by evm_mem <;> omega)) ?_
  rw [show pc + 11 + 1 = pc + 12 from rfl,
    show gas - 23 - keccak256Cost 0x52 = gas - 71 by evm_mem <;> omega]
  sp_stepK at [hl, hg, List.getD_cons_succ, List.getD_cons_zero]
  refine Triple.seq (Known.of_at fun _ => jump (hl 13 (by decide))
    (by simpa using hg 13 (by decide) (hl 13 (by decide))) (by omega) hret) ?_
  refine Triple.of_imp fun _ hk => ?_
  rw [show gas - 74 - 8 = gas - 82 by omega] at hk
  exact hk

end LeanSphincsFv
