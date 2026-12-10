module

public import LeanSphincsFv.Tree.StepsTree

/-!
# One level of a tree

A level of a tree writes its address word at 8, hashes the 76 bytes from 0, and writes the hash
and the next sibling at 0x28 and 0x3a, in the order of the bit of the index at the level.

The bytes of a level are the same at every place of the code but for its height, the offset of
its sibling, and the forms of two pushes.
-/

@[expose] public section

-- The simp sets of the steps are shared, and each step uses only a part of them.
set_option linter.unusedSimpArgs false

namespace LeanSphincsFv

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)

/-! ## The bytes of a level -/

/-- The word whose byte 0 is 0x28 and byte 1 is 0x3a: the place of the hash for each bit. -/
def K_WORD : U256 := 0x283a000000000000000000000000000000000000000000000000000000000000#256

/-- DUP2, PUSH32 of `K_WORD`, PUSH1 1, DUP6. -/
def headBytes : List UInt8 :=
  [0x81, 0x7f, 0x28, 0x3a, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0x60, 0x01, 0x85]

/-- The shift by the height `z`: DUP2 of the 1 below it at height 1, PUSH1 `z` above it. -/
def shiftBytes (z : Nat) : List UInt8 :=
  if z = 1 then [0x81, 0x1c] else [0x60, UInt8.ofNat z, 0x1c]

/-- PUSH5 of `z` in word 2 of the address, the address word written at 8, the bit, the hash. -/
def midBytes (z : Nat) : List UInt8 :=
  [0x64, UInt8.ofNat z, 0, 0, 0, 0, 0x81, 0x89, 0x17, 0x17, 0x60, 0x08, 0x52, 0x16, 0x1a, 0x60,
    0x4c, 0x5f, 0x20]

/-- DUP2, MSTORE: the hash written at its place. -/
def storeBytes : List UInt8 := [0x81, 0x52]

/-- The offset `o` of the sibling: DUP2 of the 0x12 below it, PUSH1 or PUSH2. -/
def offBytes (o : Nat) : List UInt8 :=
  if o = 0x12 then [0x81]
  else if o < 256 then [0x60, UInt8.ofNat o]
  else [0x61, UInt8.ofNat (o / 256), UInt8.ofNat o]

/-- DUP4, ADD, SWAP1, PUSH1 0x62, SUB, CALLDATACOPY: the sibling copied at the other place. -/
def copyBytes : List UInt8 := [0x83, 0x01, 0x90, 0x60, 0x62, 0x03, 0x37]

/-- The bytes of the level of height `z` whose sibling lies `o` bytes after the path. -/
def levelBytes (z o : Nat) : List UInt8 :=
  headBytes ++ shiftBytes z ++ midBytes z ++ storeBytes ++ offBytes o ++ copyBytes

/-! ## Words of a level -/

/-- The address word of the level of height `z`: `base`, the shifted index `s`, and `z` in
word 2. -/
def levelWord (base s : U256) (z : Nat) : U256 :=
  bitwiseOr (bitwiseOr base s) (BitVec.ofNat 256 (z * 2 ^ 32))

/-- The hash of a level, over the 8 bytes `P8`, the address word and the two values. -/
def levelHash (P8 : ByteArray) (w : U256) (X Y : ByteArray) : U256 :=
  keccak (P8 ++ (wordBytes w ++ (X ++ Y)))

/-- The place of the hash for a bit: 0x3a when it is set, else 0x28. -/
def place (b : Bool) : Nat := if b then 0x3a else 0x28

/-- The low bit of a word. -/
def bit (x : U256) : Bool := x.toNat % 2 = 1

/-- The byte of `K_WORD` at the low bit of `x` is the place of the hash. -/
theorem getByte_bit (x : U256) :
    getByte (bitwiseAnd x 1) K_WORD = BitVec.ofNat 256 (place (bit x)) := by
  have h : bitwiseAnd x 1 = if x.toNat % 2 = 1 then 1#256 else 0#256 := by
    apply BitVec.eq_of_toNat_eq
    simp only [bitwiseAnd, BitVec.toNat_and]
    split <;> simp_all [Nat.and_one_is_mod]
  rw [h]
  unfold bit place
  split <;> simp_all <;> decide

/-- A shift by a number below 256 is the shift of the word. -/
theorem bitwiseShr_ofNat {z : Nat} (hz : z < 256) (t : U256) :
    bitwiseShr (BitVec.ofNat 256 z) t = t >>> z := by
  simp [bitwiseShr, Nat.mod_eq_of_lt (show z < 2 ^ 256 by omega), hz]

/-- The 76 bytes that a level hashes, read along its facts. -/
theorem readFacts_level {P8 W X Y : ByteArray} {F : List (Nat × ByteArray)} (hP : P8.size = 8)
    (hW : W.size = 32) (hX : X.size = 18) (hY : Y.size = 18) :
    readFacts ((8, W) :: (0x28, X) :: (0x3a, Y) :: (0, P8) :: F) 0 0x4c =
      some (P8 ++ (W ++ (X ++ Y))) := by
  repeat (rw [readFacts]; simp only [List.find?_cons, decide_true, decide_false, Bool.and_true,
    Bool.and_false, hP, hW, hX, hY, memoryReadBytes_of_size hP,
    memoryReadBytes_of_size hW, memoryReadBytes_of_size hX, memoryReadBytes_of_size hY,
    Nat.zero_add, Nat.min_def, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, Nat.reduceLeDiff,
    Nat.reduceEqDiff, ↓reduceIte, Option.map_some, Nat.sub_zero, Nat.sub_self])
  done

/-! ## The segments of a level -/

variable {fork : Fork} {message : Message fork} {state : TransactionState} {substate : Substate}
  {returnData : ByteArray} {pc size gas : Nat} {facts : List (Nat × ByteArray)} {rest : List U256}

/-- DUP2, PUSH32 of `K_WORD`, PUSH1 1, DUP6. -/
theorem headSeg (h : CodeAt pc headBytes) {p q t base A : U256} (hrest : rest.length ≤ 1000)
    (hgas : 12 ≤ gas) :
    Hoare fork (Known CODE message pc (p :: q :: t :: base :: A :: rest) size facts gas state
        substate returnData)
      (Known CODE message (pc + 37) (t :: 1 :: K_WORD :: q :: p :: q :: t :: base :: A :: rest)
        size facts (gas - 12) state substate returnData) := by
  have hl := fun k hk => h.lt (k := k) hk
  have hg := fun k hk => h.get (k := k) hk
  have hp := fun k n hk => h.push (k := k) (n := n) hk
  simp only [headBytes, List.length_cons, List.length_nil, Nat.reduceAdd] at hl hg hp
  have p1 : pushData CODE (pc + 1) 32 = K_WORD := by rw [hp 1 32 (by decide)]; decide
  have p34 : pushData CODE (pc + 34) 1 = 1 := by rw [hp 34 1 (by decide)]; decide
  rw [show pc = pc + 0 from rfl]
  tr_stepK [hl, hg, List.getD_cons_succ, List.getD_cons_zero]
  tr_stepK [hl, hg, p1, List.getD_cons_succ, List.getD_cons_zero]
  tr_stepK [hl, hg, p34, List.getD_cons_succ, List.getD_cons_zero]
  tr_stepK [hl, hg, List.getD_cons_succ, List.getD_cons_zero]
  exact Triple.of_imp fun _ h => h

/-- The shift of the index by the height `z`. -/
theorem shiftSeg (hfork : .shapella ≤ fork) {z : Nat} (h : CodeAt pc (shiftBytes z))
    (hz : z < 256) {t : U256}
    {stack : List U256} (hstack : stack.length ≤ 1000) (hgas : 6 ≤ gas) :
    Hoare fork (Known CODE message pc (t :: 1 :: stack) size facts gas state substate returnData)
      (Known CODE message (pc + (shiftBytes z).length) (t >>> z :: 1 :: stack) size facts
        (gas - 6) state substate returnData) := by
  have hl := fun k hk => h.lt (k := k) hk
  have hg := fun k hk => h.get (k := k) hk
  have hp := fun k n hk => h.push (k := k) (n := n) hk
  by_cases h1 : z = 1
  · subst h1
    simp only [shiftBytes, ↓reduceIte, List.length_cons, List.length_nil, Nat.reduceAdd]
      at hl hg hp ⊢
    rw [show pc = pc + 0 from rfl]
    tr_stepK [hl, hg, List.getD_cons_succ, List.getD_cons_zero]
    tr_stepK [hl, hg, List.getD_cons_succ, List.getD_cons_zero]
    rw [show (1 : U256) = BitVec.ofNat 256 1 from rfl, bitwiseShr_ofNat (by decide)]
    exact Triple.of_imp fun _ h => h
  · simp only [shiftBytes, h1, ↓reduceIte, List.length_cons, List.length_nil, Nat.reduceAdd]
      at hl hg hp ⊢
    have p0 : pushData CODE (pc + 0) 1 = BitVec.ofNat 256 z := by
      rw [hp 0 1 (by decide)]
      simp [EthLib.Base.ByteOrder.ofBE_cons, Nat.mod_eq_of_lt hz]
    rw [show pc = pc + 0 from rfl]
    tr_stepK [hl, hg, p0, List.getD_cons_succ, List.getD_cons_zero]
    tr_stepK [hl, hg, List.getD_cons_succ, List.getD_cons_zero]
    rw [bitwiseShr_ofNat hz]
    exact Triple.of_imp fun _ h => h

/-- The address word written at 8, the bit of the index, and the hash of the level. -/
theorem midSeg (hfork : .shapella ≤ fork) {z : Nat} (h : CodeAt pc (midBytes z)) (hz : z < 256)
    {s q p t base A : U256} {P8 X Y : ByteArray} {F : List (Nat × ByteArray)} (hP : P8.size = 8)
    (hX : X.size = 18) (hY : Y.size = 18) (hF : ∀ f ∈ F, Apart 8 0x52 f = true)
    (hsize : 0x60 ≤ size) (hrest : rest.length ≤ 1000) (hgas : 80 ≤ gas) :
    Hoare fork (Known CODE message pc (s :: 1 :: K_WORD :: q :: p :: q :: t :: base :: A :: rest)
        size ((0x28, X) :: (0x3a, Y) :: (0, P8) :: F) gas state substate returnData)
      (Known CODE message (pc + 19) (levelHash P8 (levelWord base s z) X Y ::
          getByte (bitwiseAnd s 1) K_WORD :: q :: p :: q :: t :: base :: A :: rest) size
        ((8, wordBytes (levelWord base s z)) :: (0x28, X) :: (0x3a, Y) :: (0, P8) :: F)
        (gas - 80) state substate returnData) := by
  have hl := fun k hk => h.lt (k := k) hk
  have hg := fun k hk => h.get (k := k) hk
  have hp := fun k n hk => h.push (k := k) (n := n) hk
  simp only [midBytes, List.length_cons, List.length_nil, Nat.reduceAdd] at hl hg hp
  have p0 : pushData CODE (pc + 0) 5 = BitVec.ofNat 256 (z * 2 ^ 32) := by
    rw [hp 0 5 (by decide)]
    simp [List.range_succ, EthLib.Base.ByteOrder.ofBE_cons, Nat.mod_eq_of_lt hz]
  have p10 : pushData CODE (pc + 10) 1 = 8 := by
    rw [hp 10 1 (by decide)]; simp [EthLib.Base.ByteOrder.ofBE_cons]
  have p15 : pushData CODE (pc + 15) 1 = 0x4c := by
    rw [hp 15 1 (by decide)]; simp [EthLib.Base.ByteOrder.ofBE_cons]
  have hF8 := keep_tree hF (s := 8) (l := 32)
  rw [show pc = pc + 0 from rfl]
  tr_stepK [hl, hg, p0, List.getD_cons_succ, List.getD_cons_zero]
  tr_stepK [hl, hg, List.getD_cons_succ, List.getD_cons_zero]
  tr_stepK [hl, hg, List.getD_cons_succ, List.getD_cons_zero]
  tr_stepK [hl, hg, List.getD_cons_succ, List.getD_cons_zero]
  tr_stepK [hl, hg, List.getD_cons_succ, List.getD_cons_zero]
  tr_stepK [hl, hg, p10, List.getD_cons_succ, List.getD_cons_zero]
  tr_stepK [hl, hg, hP, hF8, List.getD_cons_succ, List.getD_cons_zero]
  simp only [Nat.zero_add, Nat.le_refl, decide_true, ↓reduceIte, List.cons_append,
    List.nil_append]
  tr_stepK [hl, hg, List.getD_cons_succ, List.getD_cons_zero]
  tr_stepK [hl, hg, List.getD_cons_succ, List.getD_cons_zero]
  tr_stepK [hl, hg, p15, List.getD_cons_succ, List.getD_cons_zero]
  tr_stepK [hl, hg, List.getD_cons_succ, List.getD_cons_zero]
  refine Triple.seq (keccak256_known_read (start := 0) (length := 0x4c) (hl 18 (by decide))
    (by simpa using hg 18 (by decide) (hl 18 (by decide)))
    (readFacts_level hP (size_wordBytes _) hX hY) (by evm_mem <;> omega)) ?_
  refine Triple.of_imp fun _ h => ?_
  have hg' : gas - 32 - keccak256Cost 0x4c = gas - 80 := by evm_mem <;> omega
  rw [hg'] at h
  exact h

/-- The hash written at its place. -/
theorem storeSeg (h : CodeAt pc storeBytes) (b : Bool) {hh : U256} {stack : List U256}
    (hsize : 0x60 ≤ size) (hstack : stack.length ≤ 1000) (hgas : 6 ≤ gas) :
    Hoare fork (Known CODE message pc (hh :: BitVec.ofNat 256 (place b) :: stack) size facts gas
        state substate returnData)
      (Known CODE message (pc + 2) (BitVec.ofNat 256 (place b) :: stack) size
        ((place b, wordBytes hh) :: keep (place b) 32 facts) (gas - 6) state substate
        returnData) := by
  have hl := fun k hk => h.lt (k := k) hk
  have hg := fun k hk => h.get (k := k) hk
  simp only [storeBytes, List.length_cons, List.length_nil, Nat.reduceAdd] at hl hg
  rw [show pc = pc + 0 from rfl]
  cases b <;> simp only [place, Bool.false_eq_true, ↓reduceIte] <;>
  · tr_stepK [hl, hg, List.getD_cons_succ, List.getD_cons_zero]
    tr_stepK [hl, hg, List.getD_cons_succ, List.getD_cons_zero]
    exact Triple.of_imp fun _ h => h

/-- The push of the offset `o` of the sibling. -/
theorem offSeg {o : Nat} (h : CodeAt pc (offBytes o)) (ho : o < 65536) {x y : U256}
    (hy : o = 0x12 → y = 0x12) {stack : List U256} (hstack : stack.length ≤ 1000)
    (hgas : 3 ≤ gas) :
    Hoare fork (Known CODE message pc (x :: y :: stack) size facts gas state substate
        returnData)
      (Known CODE message (pc + (offBytes o).length) (BitVec.ofNat 256 o :: x :: y :: stack)
        size facts (gas - 3) state substate returnData) := by
  have hl := fun k hk => h.lt (k := k) hk
  have hg := fun k hk => h.get (k := k) hk
  have hp := fun k n hk => h.push (k := k) (n := n) hk
  by_cases h1 : o = 0x12
  · subst h1
    obtain rfl := hy rfl
    simp only [offBytes, ↓reduceIte, List.length_cons, List.length_nil, Nat.reduceAdd] at hl hg ⊢
    rw [show pc = pc + 0 from rfl]
    tr_stepK [hl, hg, List.getD_cons_succ, List.getD_cons_zero]
    exact Triple.of_imp fun _ h => h
  by_cases h2 : o < 256
  · simp only [offBytes, h1, h2, ↓reduceIte, List.length_cons, List.length_nil, Nat.reduceAdd]
      at hl hg hp ⊢
    have p0 : pushData CODE (pc + 0) 1 = BitVec.ofNat 256 o := by
      rw [hp 0 1 (by decide)]
      simp [EthLib.Base.ByteOrder.ofBE_cons, Nat.mod_eq_of_lt h2]
    rw [show pc = pc + 0 from rfl]
    tr_stepK [hl, hg, p0, List.getD_cons_succ, List.getD_cons_zero]
    exact Triple.of_imp fun _ h => h
  · simp only [offBytes, h1, h2, ↓reduceIte, List.length_cons, List.length_nil, Nat.reduceAdd]
      at hl hg hp ⊢
    have p0 : pushData CODE (pc + 0) 2 = BitVec.ofNat 256 o := by
      rw [hp 0 2 (by decide)]
      simp [List.range_succ, EthLib.Base.ByteOrder.ofBE_cons,
        Nat.mod_eq_of_lt (show o / 256 < 256 by omega)]
      congr 1
      omega
    rw [show pc = pc + 0 from rfl]
    tr_stepK [hl, hg, p0, List.getD_cons_succ, List.getD_cons_zero]
    exact Triple.of_imp fun _ h => h

/-- The sibling copied from the calldata at the other place. -/
theorem copySeg (h : CodeAt pc copyBytes) (b : Bool) {o p : U256}
    {stack : List U256} (hsize : 0x60 ≤ size) (hstack : stack.length ≤ 1000) (hgas : 21 ≤ gas) :
    Hoare fork (Known CODE message pc (o :: BitVec.ofNat 256 (place b) :: 0x12 :: p :: stack) size
        facts gas state substate returnData)
      (Known CODE message (pc + 7) (p :: stack) size
        ((place !b, ⟨(bufferRead message.data (add p o).toNat 18).toArray⟩) ::
          keep (place !b) 18 facts) (gas - 21) state substate returnData) := by
  have hl := fun k hk => h.lt (k := k) hk
  have hg := fun k hk => h.get (k := k) hk
  have hp := fun k n hk => h.push (k := k) (n := n) hk
  simp only [copyBytes, List.length_cons, List.length_nil, Nat.reduceAdd] at hl hg hp
  have p3 : pushData CODE (pc + 3) 1 = 0x62 := by
    rw [hp 3 1 (by decide)]; simp [EthLib.Base.ByteOrder.ofBE_cons]
  rw [show pc = pc + 0 from rfl]
  cases b <;> simp only [place, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;>
  · tr_stepK [hl, hg, List.getD_cons_succ, List.getD_cons_zero]
    tr_stepK [hl, hg, List.getD_cons_succ, List.getD_cons_zero]
    tr_stepK [hl, hg, List.getD_cons_succ, List.getD_cons_zero]
    tr_stepK [hl, hg, p3, List.getD_cons_succ, List.getD_cons_zero]
    tr_stepK [hl, hg, List.getD_cons_succ, List.getD_cons_zero]
    tr_stepK [hl, hg, List.getD_cons_succ, List.getD_cons_zero]
    exact Triple.of_imp fun _ h => h

/-! ## A whole level -/

/-- The 18 bytes of the hash of a level. -/
def levelNode (P8 : ByteArray) (base t : U256) (z : Nat) (X Y : ByteArray) : ByteArray :=
  memoryReadBytes (wordBytes (levelHash P8 (levelWord base (t >>> z) z) X Y)) 0 18

/-- The 18 bytes of the sibling that lies `o` bytes after the path at `p` in the calldata. -/
def sibling (data : ByteArray) (p : U256) (o : Nat) : ByteArray :=
  ⟨(bufferRead data (add p (BitVec.ofNat 256 o)).toNat 18).toArray⟩

/-- The value at 0x28 after a level: the hash when the bit is clear, else the sibling. -/
def levelLeft (b : Bool) (node sib : ByteArray) : ByteArray := if b then sib else node

/-- The value at 0x3a after a level: the sibling when the bit is clear, else the hash. -/
def levelRight (b : Bool) (node sib : ByteArray) : ByteArray := if b then node else sib

/-- The gas of a level. -/
def LEVEL_GAS : Nat := 128

/-- A level of height `z`, from the two values at 0x28 and 0x3a to the next two.

It hashes `P8`, the address word at its height and the two values, then writes the hash and the
sibling `o` bytes after the path, in the order of bit `z` of the index `t`. -/
theorem levelStep (hfork : .shapella ≤ fork) {z o : Nat} (h : CodeAt pc (levelBytes z o))
    (hz : z < 256) (ho : o < 65536) {p t base A : U256} {P8 X Y : ByteArray}
    {F : List (Nat × ByteArray)} (hP : P8.size = 8) (hX : X.size = 18) (hY : Y.size = 18)
    (hF : ∀ f ∈ F, Apart 8 0x52 f = true) (hsize : 0x60 ≤ size) (hrest : rest.length ≤ 900)
    (hgas : LEVEL_GAS ≤ gas) :
    Hoare fork (Known CODE message pc (p :: 0x12 :: t :: base :: A :: rest) size
        ((0x28, X) :: (0x3a, Y) :: (0, P8) :: F) gas state substate returnData)
      (Known CODE message (pc + (levelBytes z o).length) (p :: 0x12 :: t :: base :: A :: rest) size
        ((0x28, levelLeft (bit (t >>> z)) (levelNode P8 base t z X Y) (sibling message.data p o)) ::
          (0x3a, levelRight (bit (t >>> z)) (levelNode P8 base t z X Y)
            (sibling message.data p o)) :: (0, P8) :: F)
        (gas - LEVEL_GAS) state substate returnData) := by
  unfold LEVEL_GAS at *
  have hH : CodeAt pc headBytes := h.left.left.left.left.left
  have hS : CodeAt (pc + 37) (shiftBytes z) := h.left.left.left.left.right
  have hM : CodeAt (pc + 37 + (shiftBytes z).length) (midBytes z) := by
    refine h.left.left.left.right.of_pc ?_
    simp only [List.length_append, headBytes, List.length_cons, List.length_nil]
    omega
  have hT : CodeAt (pc + 37 + (shiftBytes z).length + 19) storeBytes := by
    refine h.left.left.right.of_pc ?_
    simp only [List.length_append, headBytes, midBytes, List.length_cons, List.length_nil]
    omega
  have hO : CodeAt (pc + 37 + (shiftBytes z).length + 19 + 2) (offBytes o) := by
    refine h.left.right.of_pc ?_
    simp only [List.length_append, headBytes, midBytes, storeBytes, List.length_cons,
      List.length_nil]
    omega
  have hC : CodeAt (pc + 37 + (shiftBytes z).length + 19 + 2 + (offBytes o).length) copyBytes := by
    refine h.right.of_pc ?_
    simp only [List.length_append, headBytes, midBytes, storeBytes, List.length_cons,
      List.length_nil]
    omega
  have hlen : (levelBytes z o).length =
      37 + (shiftBytes z).length + 19 + 2 + (offBytes o).length + 7 := by
    simp only [levelBytes, List.length_append]
    rfl
  rw [hlen, ← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc]
  refine Triple.seq (headSeg hH (by omega) (by omega)) ?_
  refine Triple.seq (shiftSeg hfork hS hz (by simp; omega) (by omega)) ?_
  refine Triple.seq (midSeg hfork hM hz hP hX hY hF hsize (by omega) (by omega)) ?_
  rw [getByte_bit]
  refine Triple.seq (storeSeg hT (bit (t >>> z)) hsize (by simp; omega) (by omega)) ?_
  refine Triple.seq (offSeg hO ho (fun _ => rfl) (by simp; omega) (by omega)) ?_
  refine Triple.seq (copySeg hC (bit (t >>> z)) hsize (by simp; omega) (by omega)) ?_
  refine Triple.of_imp fun _ hk => ?_
  have hF1 := keep_tree hF (s := 0x28) (l := 32)
  have hF2 := keep_tree hF (s := 0x3a) (l := 32)
  have hF3 := keep_tree hF (s := 0x28) (l := 18)
  have hF4 := keep_tree hF (s := 0x3a) (l := 18)
  have hF5 := keep_tree hF (s := 8) (l := 32)
  rw [show gas - 12 - 6 - 80 - 6 - 3 - 21 = gas - 128 by omega] at hk
  cases hb : bit (t >>> z)
  · simp only [hb, place, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hk
    simp only [levelLeft, levelRight, Bool.false_eq_true, ↓reduceIte]
    refine hk.mono fun f hf => ?_
    simp only [keep, List.flatMap_cons, outside, Apart, hF1, hF4, hF5, size_wordBytes, hX, hY, hP,
      size_memoryReadBytes, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLeDiff, Nat.reduceLT,
      decide_true, decide_false, Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or,
      Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append, List.append_nil,
      List.mem_cons, List.mem_append] at hf ⊢
    rcases hf with rfl | rfl | rfl | hf
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr hf)))
  · simp only [hb, place, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hk
    simp only [levelLeft, levelRight, ↓reduceIte]
    simp only [keep, List.flatMap_cons, outside, Apart, hF2, hF3, size_wordBytes, hX, hY, hP,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceLeDiff, Nat.reduceLT, decide_true, decide_false,
      Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
      List.cons_append, List.nil_append, List.append_nil] at hk
    have hk' := hk.read (start := 0x3a)
      (bytes := wordBytes (levelHash P8 (levelWord base (t >>> z) z) X Y)) (offset := 0)
      (length := 18) (by simp) (by rw [size_wordBytes]; omega)
    refine hk'.mono fun f hf => ?_
    simp only [List.mem_cons] at hf ⊢
    rcases hf with rfl | rfl | rfl | hf
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · simp
    · simp [hf]

end LeanSphincsFv
