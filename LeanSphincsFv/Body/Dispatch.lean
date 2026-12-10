module

public import LeanSphincsFv.Body.Decode
public import LeanSphincsFv.Steps
public import EthLib.Execution.Proofs.Blocks.SystemCall.Contract

/-!
# The dispatcher

- The code checks the selector, the value and the calldata, then jumps to the body.
- Every failed check reverts with no output.
-/

@[expose] public section

namespace LeanSphincsFv

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks.SystemContract (Answer)

variable {fork : Fork} {message : Message fork} {state : TransactionState} {substate : Substate}
  {returnData : ByteArray} {gas : Nat}

/-- The word of the offset of `sig`. -/
abbrev OFF (message : Message fork) : U256 := loadWord message.data 132 32

/-- The word of the length of `sig`. -/
abbrev LEN (message : Message fork) : U256 :=
  loadWord message.data (BitVec.toNat (add (4#256) (OFF message))) 32

/-- The memory facts of the dispatcher: the free memory pointer. -/
abbrev FREE : List (Nat × ByteArray) := [(64, wordBytes 128#256)]


/-- A frame that reverted with no output and kept the state and the substate answers nothing. -/
theorem answer_none_of_halted {g : Nat} {evm : Evm fork Nat}
    (h : Halted true .empty g state substate evm) :
    Answer state none evm ∧ evm.substate = substate := by
  obtain ⟨-, herr, hout, -, hst, hss⟩ := h
  exact ⟨⟨hst ▸ EthLib.Execution.State.TransactionState.ReadsAs.refl _, by simpa using herr,
    hout⟩, hss⟩

/-- PUSH0, DUP1 and REVERT revert with no output. -/
theorem reverts (hfork : .shapella ≤ fork) {pc size : Nat} {stack : List U256}
    {facts : List (Nat × ByteArray)} (hpc : pc = 0x0e ∨ pc = 0x21 ∨ pc = 0xa7)
    (hs : stack.length ≤ 16) (hgas : 5 ≤ gas) :
    Spec fork (Known CODE message pc stack size facts gas state substate returnData)
      (fun evm => Answer state none evm ∧ evm.substate = substate) := by
  rcases hpc with rfl | rfl | rfl <;>
  · sp_stepK
    sp_stepK
    intro evm hk
    exact (revert_none (Nat.le_trans (by decide) hfork) (by sp_code) (by sp_code)).consequence
      (fun _ h => h) (fun _ h => answer_none_of_halted h) evm hk.1

/-- From the first byte to the selector check: the free pointer, then the size check. -/
theorem seg1 (hgas : 32 ≤ gas) :
    Hoare fork (Known CODE message 0 [] 0 [] gas state substate returnData)
      (Known CODE message 13 [17#256, isZero (lessThan (BitVec.ofNat 256 message.data.size) 4#256)]
        96 FREE (gas - 32) state substate returnData) := by
  iterate 8 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- A check that fails jumps to 0xa6, which reverts with no output. -/
theorem fails {pc size : Nat} {c : U256} {S : List U256} {facts : List (Nat × ByteArray)}
    (hfork : .shapella ≤ fork)
    (hpc : pc = 0x29 ∨ pc = 0x53 ∨ pc = 0x71 ∨ pc = 0x7c ∨ pc = 0x91 ∨ pc = 0x9d)
    (hc : c ≠ 0) (hs : S.length ≤ 12) (hgas : 16 ≤ gas) :
    Spec fork (Known CODE message pc (166#256 :: c :: S) size facts gas state substate returnData)
      (fun evm => Answer state none evm ∧ evm.substate = substate) := by
  rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl <;>
  · sp_stepK
    sp_stepK
    exact reverts hfork (Or.inr (Or.inr rfl)) (by omega) (by omega)

/-- A check that passes falls through its jump. -/
theorem passes {pc size : Nat} {c : U256} {S : List U256} {facts : List (Nat × ByteArray)}
    (hpc : pc = 0x29 ∨ pc = 0x53 ∨ pc = 0x71 ∨ pc = 0x7c ∨ pc = 0x91 ∨ pc = 0x9d)
    (hc : c = 0) (hgas : 10 ≤ gas) :
    Hoare fork (Known CODE message pc (166#256 :: c :: S) size facts gas state substate returnData)
      (Known CODE message (pc + 1) S size facts (gas - 10) state substate returnData) := by
  subst hc
  rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl <;>
  · sp_stepK
    exact Triple.of_imp fun _ h => h

/-- The size check that passes jumps to 0x11. -/
theorem jump1 {c : U256} (hc : c ≠ 0) (hgas : 11 ≤ gas) :
    Hoare fork (Known CODE message 13 [17#256, c] 96 FREE gas state substate returnData)
      (Known CODE message 0x12 [] 96 FREE (gas - 11) state substate returnData) := by
  sp_stepK
  sp_stepK
  exact Triple.of_imp fun _ h => h

/-- The size check that fails reverts. -/
theorem fall1 (hfork : .shapella ≤ fork) {c : U256} (hc : c = 0) (hgas : 15 ≤ gas) :
    Spec fork (Known CODE message 13 [17#256, c] 96 FREE gas state substate returnData)
      (fun evm => Answer state none evm ∧ evm.substate = substate) := by
  subst hc
  sp_stepK
  exact reverts hfork (Or.inl rfl) (by simp) (by omega)

/-- From 0x12, the selector check. -/
theorem seg2 (hfork : .shapella ≤ fork) (hgas : 20 ≤ gas) :
    Hoare fork (Known CODE message 0x12 [] 96 FREE gas state substate returnData)
      (Known CODE message 0x20 [36#256, equal 4076699288#256 (bitwiseShr 224#256
        (loadWord message.data 0 32))] 96 FREE (gas - 20) state substate returnData) := by
  iterate 7 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- The selector check that passes jumps to 0x24. -/
theorem jump2 {c : U256} (hc : c ≠ 0) (hgas : 11 ≤ gas) :
    Hoare fork (Known CODE message 0x20 [36#256, c] 96 FREE gas state substate returnData)
      (Known CODE message 0x25 [] 96 FREE (gas - 11) state substate returnData) := by
  sp_stepK
  sp_stepK
  exact Triple.of_imp fun _ h => h

/-- The selector check that fails reverts. -/
theorem fall2 (hfork : .shapella ≤ fork) {c : U256} (hc : c = 0) (hgas : 15 ≤ gas) :
    Spec fork (Known CODE message 0x20 [36#256, c] 96 FREE gas state substate returnData)
      (fun evm => Answer state none evm ∧ evm.substate = substate) := by
  subst hc
  sp_stepK
  exact reverts hfork (Or.inr (Or.inl rfl)) (by simp) (by omega)

/-- From 0x25, the value check. -/
theorem seg3 (hgas : 5 ≤ gas) :
    Hoare fork (Known CODE message 0x25 [] 96 FREE gas state substate returnData)
      (Known CODE message 0x29 [166#256, message.value] 96 FREE (gas - 5) state substate
        returnData) := by
  iterate 2 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- From 0x2a, the check of the size of the head. -/
theorem seg4 (hgas : 17 ≤ gas) :
    Hoare fork (Known CODE message 0x2a [] 96 FREE gas state substate returnData)
      (Known CODE message 0x53 [166#256, signedLessThan (add (BitVec.ofNat 256 message.data.size)
        115792089237316195423570985008687907853269984665640564039457584007913129639932#256)
        160#256] 96 FREE (gas - 17) state substate returnData) := by
  iterate 6 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- From 0x54, the head words and the check of the offset. -/
theorem seg5 (hgas : 42 ≤ gas) :
    Hoare fork (Known CODE message 0x54 [] 96 FREE gas state substate returnData)
      (Known CODE message 0x71 (166#256 :: greaterThan (OFF message) 18446744073709551615#256 ::
        (
            loadWord message.data 36 32 :: loadWord message.data 68 32 ::
            loadWord message.data 100 32 ::
        loadWord message.data 4 32 :: [OFF message])) 96 FREE (gas - 42) state substate
        returnData) := by
  iterate 14 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- From 0x72, the check that the length word lies inside the calldata. -/
theorem seg6 (hgas : 20 ≤ gas) :
    Hoare fork (Known CODE message 0x72 (
        loadWord message.data 36 32 :: loadWord message.data 68 32 ::
        loadWord message.data 100 32 ::
        loadWord message.data 4 32 :: [OFF message]) 96 FREE gas state substate
        returnData)
      (Known CODE message 0x7c (166#256 :: isZero (signedLessThan (add (OFF message) 35#256)
        (BitVec.ofNat 256 message.data.size)) :: (
            loadWord message.data 36 32 :: loadWord message.data 68 32 ::
            loadWord message.data 100 32 ::
        loadWord message.data 4 32 :: [OFF message])) 96 FREE
        (gas - 20) state substate returnData) := by
  iterate 7 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- From 0x7d, the length word and its check. -/
theorem seg7 (hgas : 27 ≤ gas) :
    Hoare fork (Known CODE message 0x7d (
        loadWord message.data 36 32 :: loadWord message.data 68 32 ::
        loadWord message.data 100 32 ::
        loadWord message.data 4 32 :: [OFF message]) 96 FREE gas state substate
        returnData)
      (Known CODE message 0x91 (166#256 :: greaterThan (LEN message) 18446744073709551615#256 ::
        OFF message :: (
            loadWord message.data 36 32 :: loadWord message.data 68 32 ::
            loadWord message.data 100 32 ::
        loadWord message.data 4 32 :: [LEN message])) 96 FREE (gas - 27) state substate
        returnData) := by
  iterate 9 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- From 0x92, the check of the end of `sig`. -/
theorem seg8 (hgas : 23 ≤ gas) :
    Hoare fork (Known CODE message 0x92 (OFF message :: (
        loadWord message.data 36 32 :: loadWord message.data 68 32 ::
        loadWord message.data 100 32 ::
        loadWord message.data 4 32 :: [LEN message])) 96 FREE
        gas state substate returnData)
      (Known CODE message 0x9d (166#256 :: greaterThan (add (add (OFF message) (LEN message))
        36#256) (BitVec.ofNat 256 message.data.size) :: OFF message ::
        (
            loadWord message.data 36 32 :: loadWord message.data 68 32 ::
            loadWord message.data 100 32 ::
        loadWord message.data 4 32 :: [LEN message])) 96 FREE (gas - 23) state substate
        returnData) := by
  iterate 8 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- From 0x9e, the jump to the body. -/
theorem seg9 (hgas : 20 ≤ gas) :
    Hoare fork (Known CODE message 0x9e (OFF message :: (
        loadWord message.data 36 32 :: loadWord message.data 68 32 ::
        loadWord message.data 100 32 ::
        loadWord message.data 4 32 :: [LEN message])) 96 FREE
        gas state substate returnData)
      (Known CODE message 0x28db [loadWord message.data 4 32, loadWord message.data 36 32,
        loadWord message.data 68 32, loadWord message.data 100 32, add 36#256 (OFF message),
        LEN message] 96 FREE (gas - 20) state substate returnData) := by
  iterate 5 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- The gas of the dispatcher, from the first byte to the jump to the body. -/
def DISPATCH_GAS : Nat :=
  -- Each summand is the gas of one proved segment, in the order the code runs them.
  32 + 11 + 20 + 11 + 5 + 10 + 17 + 10 + 42 + 10 + 20 + 10 + 27 + 10 + 23 + 10 + 20

/-- The offset of `sig` in the calldata, as `decode` reads it. -/
theorem toNat_OFF : (OFF message).toNat = leanSphincs.Spec.toNat (word message.data (4 + 4 * 32)) :=
  toNat_loadWord _ _

/-- The length of `sig`, as `decode` reads it. -/
theorem toNat_LEN (ho : (OFF message).toNat < 2 ^ 64) :
    (LEN message).toNat = leanSphincs.Spec.toNat (word message.data (4 + (OFF message).toNat)) := by
  rw [LEN, toNat_loadWord, toNat_add4 ho]

/-- **The dispatcher.** A call that decodes and carries no value reaches the body.

The stack then holds the four words, the position and the length of `sig`.

Any other call reverts with no output, which is its answer `ans`.

The state it ends with reads as the start state, and it keeps the substate. -/
theorem dispatch (hfork : .shapella ≤ fork) (hn : message.data.size < 2 ^ 64)
    {ans : Option U256} (hnone : decode message.data = none ∨ message.value ≠ 0 → ans = none)
    (hgas : DISPATCH_GAS ≤ gas)
    (hbody : message.value = 0 →
      decode message.data = some ⟨word message.data 4, word message.data (4 + 32),
        word message.data (4 + 2 * 32), word message.data (4 + 3 * 32),
        bufferRead message.data (4 + (OFF message).toNat + 32) (LEN message).toNat⟩ →
      (OFF message).toNat < 2 ^ 64 → (LEN message).toNat < 2 ^ 64 →
      (OFF message).toNat + (LEN message).toNat + 36 ≤ message.data.size →
      Spec fork (Known CODE message 0x28db [loadWord message.data 4 32,
          loadWord message.data 36 32, loadWord message.data 68 32, loadWord message.data 100 32,
          add 36#256 (OFF message), LEN message] 96 FREE (gas - DISPATCH_GAS) state substate
          returnData)
        (fun evm => Answer state ans evm ∧ evm.substate = substate)) :
    Spec fork (Known CODE message 0 [] 0 [] gas state substate returnData)
      (fun evm => Answer state ans evm ∧ evm.substate = substate) := by
  unfold DISPATCH_GAS at hgas hbody
  -- Phase: the free memory pointer, then the checks of the decoder in the order of the code.
  --
  -- A failed check reverts with no output.
  refine Spec.seq (seg1 (by omega)) ?_
  -- Check 1: the calldata holds a selector.
  by_cases h1 : 4 ≤ message.data.size
  swap
  · rw [hnone (Or.inl (by rw [decode, ite_eq_right (fun h => h1 h.1)]))]
    exact fall1 hfork (by by_contra h; exact h1 ((check1 hn).mp h)) (by omega)
  refine Spec.seq (jump1 ((check1 hn).mpr h1) (by omega)) ?_
  refine Spec.seq (seg2 hfork (by omega)) ?_
  -- Check 2: the selector is that of the verifier.
  by_cases h2 : leanSphincs.Spec.toNat (bufferRead message.data 0 4) = SELECTOR
  swap
  · rw [hnone (Or.inl (by rw [decode, ite_eq_right (fun h => h2 h.2.1)]))]
    exact fall2 hfork (by by_contra h; exact h2 (check2.mp h)) (by omega)
  refine Spec.seq (jump2 (check2.mpr h2) (by omega)) ?_
  refine Spec.seq (seg3 (by omega)) ?_
  -- Check 3: the call carries no value.
  by_cases h3 : message.value = 0
  swap
  · rw [hnone (Or.inr h3)]
    exact fails hfork (Or.inl rfl) h3 (by simp) (by omega)
  refine Spec.seq (passes (Or.inl rfl) h3 (by omega)) ?_
  refine Spec.seq (seg4 (by omega)) ?_
  -- Check 4: the head of five words follows the selector.
  by_cases h4 : 4 + 5 * 32 ≤ message.data.size
  swap
  · rw [hnone (Or.inl (by rw [decode, ite_eq_right (fun h => h4 h.2.2)]))]
    exact fails hfork (Or.inr (Or.inl rfl)) (fun h => h4 ((check4 hn h1).mp h)) (by simp)
      (by omega)
  have hhead : 4 ≤ message.data.size ∧
      leanSphincs.Spec.toNat (bufferRead message.data 0 4) = SELECTOR ∧
      4 + 5 * 32 ≤ message.data.size := ⟨h1, h2, h4⟩
  refine Spec.seq (passes (Or.inr (Or.inl rfl)) ((check4 hn h1).mpr h4) (by omega)) ?_
  refine Spec.seq (seg5 (by omega)) ?_
  -- Check 5: the offset of the signature is below `2 ^ 64`.
  by_cases h5 : (OFF message).toNat < 2 ^ 64
  swap
  · rw [hnone (Or.inl (by
      rw [decode, ite_eq_left hhead]
      dsimp only
      rw [ite_eq_right (fun h => h5 (by rw [toNat_OFF]; exact h.1))]))]
    exact fails hfork (Or.inr (Or.inr (Or.inl rfl))) (fun h => h5 ((check_le _).mp h)) (by simp)
      (by omega)
  refine Spec.seq (passes (Or.inr (Or.inr (Or.inl rfl))) ((check_le _).mpr h5) (by omega)) ?_
  refine Spec.seq (seg6 (by omega)) ?_
  -- Check 6: the length word of the signature lies inside the calldata.
  by_cases h6 : (OFF message).toNat + 35 < message.data.size
  swap
  · rw [hnone (Or.inl (by
      rw [decode, ite_eq_left hhead]
      dsimp only
      rw [ite_eq_right (fun h => h6 (by rw [toNat_OFF]; omega))]))]
    exact fails hfork (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      (fun h => h6 ((check6 hn h5).mp h)) (by simp) (by omega)
  have hoff : leanSphincs.Spec.toNat (word message.data (4 + 4 * 32)) < 2 ^ 64 ∧
      4 + leanSphincs.Spec.toNat (word message.data (4 + 4 * 32)) + 31 < message.data.size := by
    rw [← toNat_OFF]; omega
  refine Spec.seq (passes (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) ((check6 hn h5).mpr h6)
    (by omega)) ?_
  refine Spec.seq (seg7 (by omega)) ?_
  -- Check 7: the length is below `2 ^ 64`.
  by_cases h7 : (LEN message).toNat < 2 ^ 64
  swap
  · rw [hnone (Or.inl (by
      rw [decode, ite_eq_left hhead]
      dsimp only
      rw [ite_eq_left hoff,
        ite_eq_right (fun h => h7 (by rw [toNat_LEN h5, toNat_OFF]; exact h.1))]))]
    exact fails hfork (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      (fun h => h7 ((check_le _).mp h)) (by simp) (by omega)
  refine Spec.seq (passes (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    ((check_le _).mpr h7) (by omega)) ?_
  refine Spec.seq (seg8 (by omega)) ?_
  -- Check 8: the signature ends at or before the end of the calldata.
  by_cases h8 : (OFF message).toNat + (LEN message).toNat + 36 ≤ message.data.size
  swap
  · rw [hnone (Or.inl (by
      rw [decode, ite_eq_left hhead]
      dsimp only
      rw [ite_eq_left hoff, ite_eq_right (fun h => h8 (by rw [toNat_LEN h5, toNat_OFF]; omega))]))]
    exact fails hfork (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
      (fun h => h8 ((check8 hn h5 h7).mp h)) (by simp) (by omega)
  refine Spec.seq (passes (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
    ((check8 hn h5 h7).mpr h8) (by omega)) ?_
  refine Spec.seq (seg9 (by omega)) ?_
  rw [show (gas - 32 - 11 - 20 - 11 - 5 - 10 - 17 - 10 - 42 - 10 - 20 - 10 - 27 - 10 - 23 - 10 - 20)
    = gas - (32 + 11 + 20 + 11 + 5 + 10 + 17 + 10 + 42 + 10 + 20 + 10 + 27 + 10 + 23 + 10 + 20)
    by omega]
  refine hbody h3 ?_ h5 h7 h8
  rw [decode, ite_eq_left hhead]
  dsimp only
  rw [ite_eq_left hoff, ite_eq_left (by rw [← toNat_OFF, ← toNat_LEN h5]; omega), ← toNat_OFF,
    ← toNat_LEN h5]

end LeanSphincsFv
