module

public import LeanSphincsFv.Tree.Bridge
public import LeanSphincsFv.Tree.Chunks
public import LeanSphincsFv.Tree.Starts
public import LeanSphincsFv.Tree.Ends

/-!
# The climb of a tree, level by level

After level `z`, memory holds at 0x28 and 0x3a the value that the climb of the scheme reaches
after `z` siblings, and sibling `z`, in the order of bit `z` of the leaf index.

Each level of the code keeps this, and the root hashes the last pair into the root of the climb.
-/

@[expose] public section

namespace LeanSphincsFv

open EthLib.Base (Fork U256)
open EthLib.Base.ByteOrder (ofBE)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open leanSphincs

/-! ## The climb of the scheme -/

/-- The value that the climb of the scheme reaches from `v0` after the siblings `0 … z - 1`. -/
def climbTo (node : Nat → Nat → Spec.Bytes → Spec.Perm Spec.Bytes) (v0 : Spec.Bytes) (idx : Nat)
    (sib : Nat → Spec.Bytes) (z : Nat) : Spec.Bytes :=
  run (Spec.climb node v0 idx ((List.range z).map sib))

/-- The two values that the climb hashes at height `z + 1`, in the order of bit `z` of `idx`. -/
def pairAt (node : Nat → Nat → Spec.Bytes → Spec.Perm Spec.Bytes) (v0 : Spec.Bytes) (idx : Nat)
    (sib : Nat → Spec.Bytes) (z : Nat) : Spec.Bytes :=
  if idx / 2 ^ z % 2 = 0 then climbTo node v0 idx sib z ++ sib z
  else sib z ++ climbTo node v0 idx sib z

variable {node : Nat → Nat → Spec.Bytes → Spec.Perm Spec.Bytes} {v0 : Spec.Bytes} {idx : Nat}
  {sib : Nat → Spec.Bytes}

/-- The climb reaches its start after no sibling. -/
theorem climbTo_zero : climbTo node v0 idx sib 0 = v0 := by
  simp [climbTo, Spec.climb, run_pure]

/-- One more sibling hashes the pair of the level. -/
theorem climbTo_succ (z : Nat) :
    climbTo node v0 idx sib (z + 1) =
      run (node (z + 1) (idx / 2 ^ (z + 1)) (pairAt node v0 idx sib z)) := by
  unfold climbTo pairAt
  rw [List.range_succ, List.map_append, Spec.climb, List.zipIdx_append, List.foldlM_append,
    run_bind]
  simp
  rfl

/-! ## The words of a level -/

/-- The address word of a level is the base address with the height in word 2 and the shifted
index in word 3. -/
theorem levelWord_toList {base t : U256} {tail : List UInt8} {L tree T kp z : Nat}
    (htail : tail.length = 10) (hbase : (wordBytes base).toList = tail ++ Spec.adrs L tree T kp 0 0)
    (hz : z < 2 ^ 32) (hi : t.toNat / 2 ^ z < 2 ^ 32) :
    (wordBytes (levelWord base (t >>> z) z)).toList =
      tail ++ Spec.adrs L tree T kp z (t.toNat / 2 ^ z) := by
  have hadrs : ∀ a b, tail ++ Spec.adrs L tree T kp a b =
      (tail ++ Spec.be 1 L ++ Spec.be 8 tree ++ Spec.be 1 T ++ Spec.be 4 kp) ++ Spec.be 4 a ++
        Spec.be 4 b := by
    intro a b
    simp [Spec.adrs, List.append_assoc]
  have hpre :
      (tail ++ Spec.be 1 L ++ Spec.be 8 tree ++ Spec.be 1 T ++ Spec.be 4 kp).length = 24 := by
    simp [Spec.be, htail]
  have hb : base.toNat =
      2 ^ 64 * ofBE (tail ++ Spec.be 1 L ++ Spec.be 8 tree ++ Spec.be 1 T ++ Spec.be 4 kp) := by
    rw [← ofBE_wordBytes, hbase, hadrs, ofBE_words _ (by norm_num) (by norm_num)]
    simp
  rw [hadrs]
  apply wordBytes_words hpre hz hi
  simp only [levelWord, bitwiseOr, BitVec.toNat_or, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    hb, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mul_comm z]
  exact or_three hz hi

/-- The 18 bytes of the hash of a level are the tweakable hash of the scheme, at the address of
the level, of the two values. -/
theorem levelNode_toList {P8 X Y : ByteArray} {base t : U256} {tail : List UInt8}
    {L tree T kp z : Nat} (htail : tail.length = 10)
    (hbase : (wordBytes base).toList = tail ++ Spec.adrs L tree T kp 0 0) (hz : z < 2 ^ 32)
    (hi : t.toNat / 2 ^ z < 2 ^ 32) :
    (levelNode P8 base t z X Y).toList =
      run (Spec.th (P8.toList ++ tail) (Spec.adrs L tree T kp z (t.toNat / 2 ^ z))
        (X.toList ++ Y.toList)) := by
  rw [levelNode, toList_memoryReadBytes_zero _ (by decide), th_eq_keccak, levelHash,
    ← byteArray_toList (P8 ++ _), toList_append, toList_append, toList_append,
    levelWord_toList htail hbase hz hi]
  simp only [List.append_assoc]

/-- The sibling `o` bytes after the path at `p` is the read of the calldata there. -/
theorem sibling_toList {data : ByteArray} {p : U256} {o : Nat} (hp : p.toNat + o < 2 ^ 256) :
    (sibling data p o).toList = bufferRead data (p.toNat + o) 18 := by
  rw [sibling, toList_mk]
  congr 1
  simp only [add, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show o < 2 ^ 256 by omega), Nat.mod_eq_of_lt hp]

/-! ## The levels keep the climb -/

/-- What a tree knows of its address: the 10 bytes `tail` of `P` above `P8`, the base address
word, the nodes of the scheme as hashes at the addresses of the code, and the bits of the index
`t` of the code as those of the leaf index `idx` of the scheme. -/
structure TreeFacts (P8 : ByteArray) (tail : List UInt8) (base t : U256) (L tree T kp : Nat)
    (node : Nat → Nat → Spec.Bytes → Spec.Perm Spec.Bytes) (idx H : Nat) : Prop where
  /-- `P` has 18 bytes. -/
  htail : tail.length = 10
  /-- The base address word: `tail`, then the address with words 2 and 3 zero. -/
  hbase : (wordBytes base).toList = tail ++ Spec.adrs L tree T kp 0 0
  /-- A node at height `z` is the tweakable hash at the address of height `z` of the code. -/
  hnode : ∀ z x, 1 ≤ z → z ≤ H →
    run (node z (idx / 2 ^ z) x) =
      run (Spec.th (P8.toList ++ tail) (Spec.adrs L tree T kp z (t.toNat / 2 ^ z)) x)
  /-- Below the root, the bits of `t` are those of `idx`. -/
  hbit : ∀ z, z < H → t.toNat / 2 ^ z % 2 = idx / 2 ^ z % 2
  /-- The index fits in word 3. -/
  ht : t.toNat < 2 ^ 32
  /-- The height fits in a byte. -/
  hH : H < 256

/-- Two values in memory hold the pair of the climb at height `z + 1`. -/
def Pair (node : Nat → Nat → Spec.Bytes → Spec.Perm Spec.Bytes) (v0 : Spec.Bytes) (idx : Nat)
    (sib : Nat → Spec.Bytes) (z : Nat) (X Y : ByteArray) : Prop :=
  X.size = 18 ∧ Y.size = 18 ∧ X.toList ++ Y.toList = pairAt node v0 idx sib z

variable {P8 : ByteArray} {tail : List UInt8} {base t : U256} {L tree T kp H : Nat}

/-- The hash of a level is the next value of the climb. -/
theorem levelNode_climb (hT : TreeFacts P8 tail base t L tree T kp node idx H) {z : Nat}
    (hz : z + 1 ≤ H) {X Y : ByteArray} (hXY : Pair node v0 idx sib z X Y) :
    (levelNode P8 base t (z + 1) X Y).toList = climbTo node v0 idx sib (z + 1) := by
  have hi : t.toNat / 2 ^ (z + 1) < 2 ^ 32 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hT.ht
  rw [levelNode_toList hT.htail hT.hbase (by have := hT.hH; omega) hi, hXY.2.2, climbTo_succ,
    hT.hnode _ _ (by omega) hz]

/-- The two values after a level hold the pair of the climb at the next height. -/
theorem pair_level (hT : TreeFacts P8 tail base t L tree T kp node idx H) {z : Nat}
    (hz : z + 1 < H) {X Y S : ByteArray} (hXY : Pair node v0 idx sib z X Y) (hS : S.size = 18)
    (hs : S.toList = sib (z + 1)) :
    Pair node v0 idx sib (z + 1)
      (levelLeft (bit (t >>> (z + 1))) (levelNode P8 base t (z + 1) X Y) S)
      (levelRight (bit (t >>> (z + 1))) (levelNode P8 base t (z + 1) X Y) S) := by
  have hn := levelNode_climb (v0 := v0) (sib := sib) hT (by omega) hXY
  have hsz : (levelNode P8 base t (z + 1) X Y).size = 18 := by
    rw [levelNode, size_memoryReadBytes (by rw [size_wordBytes]; omega)]
  have hb : bit (t >>> (z + 1)) = decide (idx / 2 ^ (z + 1) % 2 = 1) := by
    simp only [bit, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hT.hbit _ hz]
  generalize hN : levelNode P8 base t (z + 1) X Y = N at hn hsz
  refine ⟨?_, ?_, ?_⟩
  · unfold levelLeft; cases bit (t >>> (z + 1)) <;> simp [hsz, hS]
  · unfold levelRight; cases bit (t >>> (z + 1)) <;> simp [hsz, hS]
  · rw [hb, pairAt]
    unfold levelLeft levelRight
    by_cases h0 : idx / 2 ^ (z + 1) % 2 = 0
    · simp [h0, hn, hs]
    · have h1 : idx / 2 ^ (z + 1) % 2 = 1 := by omega
      simp [h1, hn, hs]

/-! ## The levels as triples over the climb -/

variable {fork : Fork} {message : Message fork} {state : TransactionState} {substate : Substate}
  {returnData : ByteArray} {pc size gas : Nat} {rest : List U256}

/-- A sibling read from the calldata has 18 bytes. -/
theorem size_sibling (data : ByteArray) (p : U256) (o : Nat) : (sibling data p o).size = 18 :=
  size_bufferRead _ _ _

/-- A level of height `z + 1` takes the pair of the climb at height `z + 1` to the pair at the
next height. -/
theorem levelSem (hfork : .shapella ≤ fork) (hT : TreeFacts P8 tail base t L tree T kp node idx H)
    {z o : Nat} (h : CodeAt pc (levelBytes (z + 1) o)) (hz : z + 1 < H) (ho : o < 65536)
    {p A : U256} {X Y : ByteArray} {F : List (Nat × ByteArray)} (hP : P8.size = 8)
    (hF : ∀ f ∈ F, Apart 8 0x52 f = true) (hsize : 0x60 ≤ size) (hrest : rest.length ≤ 900)
    (hgas : LEVEL_GAS ≤ gas) (hp : p.toNat + o < 2 ^ 256)
    (hs : bufferRead message.data (p.toNat + o) 18 = sib (z + 1))
    (hXY : Pair node v0 idx sib z X Y) :
    Hoare fork (Known CODE message pc (p :: 0x12 :: t :: base :: A :: rest) size
        ((0x28, X) :: (0x3a, Y) :: (0, P8) :: F) gas state substate returnData)
      (fun evm => ∃ X' Y', Pair node v0 idx sib (z + 1) X' Y' ∧
        Known CODE message (pc + (levelBytes (z + 1) o).length)
          (p :: 0x12 :: t :: base :: A :: rest) size ((0x28, X') :: (0x3a, Y') :: (0, P8) :: F)
          (gas - LEVEL_GAS) state substate returnData evm) :=
  Triple.seq (levelStep hfork h (by have := hT.hH; omega) ho hP hXY.1 hXY.2.1 hF hsize hrest hgas)
    (Triple.of_imp fun _ hk => ⟨_, _, pair_level hT hz hXY (size_sibling _ _ _)
      (by rw [sibling_toList hp, hs]), hk⟩)

/-- The last level, of height `z + 1`, takes the pair of the climb at height `z + 1` to the pair
at the next height. -/
theorem lastSem (hfork : .shapella ≤ fork) (hT : TreeFacts P8 tail base t L tree T kp node idx H)
    {z o : Nat} (h : CodeAt pc (lastBytes (z + 1) o)) (hz : z + 1 < H) (ho : o < 65536)
    (ho12 : o ≠ 0x12) {p A : U256} {X Y : ByteArray} {F : List (Nat × ByteArray)}
    (hP : P8.size = 8) (hF : ∀ f ∈ F, Apart 8 0x52 f = true) (hsize : 0x60 ≤ size)
    (hrest : rest.length ≤ 900) (hgas : LAST_GAS ≤ gas) (hp : p.toNat + o < 2 ^ 256)
    (hs : bufferRead message.data (p.toNat + o) 18 = sib (z + 1))
    (hXY : Pair node v0 idx sib z X Y) :
    Hoare fork (Known CODE message pc (p :: 0x12 :: t :: base :: A :: rest) size
        ((0x28, X) :: (0x3a, Y) :: (0, P8) :: F) gas state substate returnData)
      (fun evm => ∃ X' Y', Pair node v0 idx sib (z + 1) X' Y' ∧
        Known CODE message (pc + (lastBytes (z + 1) o).length) (t :: base :: A :: rest) size
          ((0x28, X') :: (0x3a, Y') :: (0, P8) :: F) (gas - LAST_GAS) state substate returnData
          evm) :=
  Triple.seq (lastStep hfork h (by have := hT.hH; omega) ho ho12 hP hXY.1 hXY.2.1 hF hsize hrest
      hgas)
    (Triple.of_imp fun _ hk => ⟨_, _, pair_level hT hz hXY (size_sibling _ _ _)
      (by rw [sibling_toList hp, hs]), hk⟩)

/-- The root, of height `z + 1`, hashes the pair of the climb at height `z + 1` into the value of
the climb over all `z + 1` siblings, and jumps back with it. -/
theorem rootSem (hfork : .shapella ≤ fork) {z : Nat}
    (hT : TreeFacts P8 tail base t L tree T kp node idx (z + 1)) (h : CodeAt pc (rootBytes (z + 1)))
    {ret : U256} {X Y : ByteArray} {F : List (Nat × ByteArray)} (hP : P8.size = 8)
    (hF : ∀ f ∈ F, Apart 8 0x52 f = true) (hsize : 0x60 ≤ size) (hrest : rest.length ≤ 1000)
    (hret : isValidJumpDest (validJumpDestinations CODE) ret.toNat = true)
    (hgas : ROOT_GAS ≤ gas) (hXY : Pair node v0 idx sib z X Y) :
    Hoare fork (Known CODE message pc
        (t :: base :: BitVec.ofNat 256 ((z + 1) * 2 ^ 32) :: ret :: rest) size
        ((0x28, X) :: (0x3a, Y) :: (0, P8) :: F) gas state substate returnData)
      (fun evm => ∃ r : U256, (wordBytes r).toList.take 18 = climbTo node v0 idx sib (z + 1) ∧
        Known CODE message ret.toNat (r :: rest) size ((0, P8) :: F) (gas - ROOT_GAS) state
          substate returnData evm) :=
  Triple.seq (rootStep hfork h hT.hH hP hXY.1 hXY.2.1 hF hsize hrest hret hgas)
    (Triple.of_imp fun _ hk => ⟨_, by
      rw [← levelNode_climb hT (le_refl _) hXY, levelNode,
        toList_memoryReadBytes_zero _ (by decide)],
      hk.mono fun f hf => List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ hf))⟩)

/-- `n` regular levels in a row, the first of height `z0 + 1`, at the positions `pcs`, with their
siblings `os j` bytes after the path. -/
theorem levelsSem (hfork : .shapella ≤ fork)
    (hT : TreeFacts P8 tail base t L tree T kp node idx H) {z0 : Nat} {pcs os : Nat → Nat}
    {p A : U256} {F : List (Nat × ByteArray)} (hP : P8.size = 8)
    (hF : ∀ f ∈ F, Apart 8 0x52 f = true) (hsize : 0x60 ≤ size) (hrest : rest.length ≤ 900) :
    ∀ (n : Nat) {X Y : ByteArray} {gas : Nat},
      (∀ j < n, CodeAt (pcs j) (levelBytes (z0 + j + 1) (os j))) →
      (∀ j < n, pcs j + (levelBytes (z0 + j + 1) (os j)).length = pcs (j + 1)) →
      (∀ j < n, os j < 65536) → z0 + n < H →
      (∀ j < n, p.toNat + os j < 2 ^ 256) →
      (∀ j < n, bufferRead message.data (p.toNat + os j) 18 = sib (z0 + j + 1)) →
      n * LEVEL_GAS ≤ gas → Pair node v0 idx sib z0 X Y →
      Hoare fork (Known CODE message (pcs 0) (p :: 0x12 :: t :: base :: A :: rest) size
          ((0x28, X) :: (0x3a, Y) :: (0, P8) :: F) gas state substate returnData)
        (fun evm => ∃ X' Y', Pair node v0 idx sib (z0 + n) X' Y' ∧
          Known CODE message (pcs n) (p :: 0x12 :: t :: base :: A :: rest) size
            ((0x28, X') :: (0x3a, Y') :: (0, P8) :: F) (gas - n * LEVEL_GAS) state substate
            returnData evm)
  | 0, X, Y, gas, _, _, _, _, _, _, _, hXY =>
    Triple.of_imp fun _ hk => ⟨X, Y, hXY, by simpa using hk⟩
  | n + 1, X, Y, gas, hc, hn, ho, hz, hp, hs, hg, hXY => by
    refine Triple.seq (levelsSem hfork hT hP hF hsize hrest n (fun j hj => hc j (by omega))
      (fun j hj => hn j (by omega)) (fun j hj => ho j (by omega)) (by omega)
      (fun j hj => hp j (by omega)) (fun j hj => hs j (by omega))
      (by rw [Nat.succ_mul] at hg; omega) hXY) ?_
    refine Triple.exists_pre fun X' => Triple.exists_pre fun Y' => Triple.pure_pre fun hXY' => ?_
    refine Triple.seq (levelSem hfork hT (z := z0 + n) (hc n (by omega)) (by omega)
      (ho n (by omega)) hP hF hsize hrest (by rw [Nat.succ_mul] at hg; omega) (hp n (by omega))
      (hs n (by omega)) hXY') ?_
    refine Triple.of_imp fun _ ⟨X'', Y'', hXY'', hk⟩ => ⟨X'', Y'', by
      rw [show z0 + (n + 1) = z0 + n + 1 by omega]; exact hXY'', ?_⟩
    rw [hn n (by omega), show gas - n * LEVEL_GAS - LEVEL_GAS = gas - (n + 1) * LEVEL_GAS by
      rw [Nat.succ_mul]; omega] at hk
    exact hk

end LeanSphincsFv
