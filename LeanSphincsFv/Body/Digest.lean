module

public import LeanSphincsFv.Body.Dispatch

/-!
# The start of the body

The code checks the length of `sig`, and returns the word 0 for another length.

It then hashes `R`, `P`, the root, the frame of the context and the message from 0 into the
digest.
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

/-- A signature of 5,646 bytes passes the length check. -/
theorem lenOk {Pw root m0 m1 p len : U256} (hlen : sub 5646#256 len = 0) (hgas : 35 ≤ gas) :
    Hoare fork (Known CODE message 0x28db [Pw, root, m0, m1, p, len] 96 FREE gas state substate
        returnData)
      (Known CODE message 0x28e9 [m0, Pw, p, root, m1] 96 FREE (gas - 35) state substate
        returnData) := by
  iterate 10 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- Two facts of adjacent ranges give the fact of their bytes in order. -/
theorem joinAt {pc : Nat} {stack : List U256} {size : Nat} {facts : List (Nat × ByteArray)}
    {evm : Evm fork Nat} {start mid : Nat} {first second : ByteArray}
    (h : Known CODE message pc stack size facts gas state substate returnData evm)
    (hmid : start + first.size = mid) (h₁ : (start, first) ∈ facts) (h₂ : (mid, second) ∈ facts) :
    Known CODE message pc stack size ((start, first ++ second) :: facts) gas state substate
      returnData evm :=
  h.join h₁ (hmid ▸ h₂)

/-- The 31-byte word that the code stores at 0x36: a zero byte, then the frame of the context. -/
abbrev C31 : U256 := 71422004411879683261642873659165659602803268311349049198266700507407003952#256

/-- The word that the code stores at 0x40: the rest of the frame. -/
abbrev C32 : U256 :=
  35399355363063220224258851329324649089439523045592851825953031274988909573168#256

/-- The 132 bytes of the digest: `R`, `P`, `root`, the frame of the context and the message. -/
def preimage (R Pw root m0 m1 : U256) : ByteArray :=
  memoryReadBytes (wordBytes R) 0 18 ++ (memoryReadBytes (wordBytes Pw) 0 18 ++
    (memoryReadBytes (wordBytes root) 0 18 ++ (memoryReadBytes (wordBytes C31) 0 10 ++
      (wordBytes C32 ++ (wordBytes m0 ++ memoryReadBytes (wordBytes m1) 0 4)))))

/-- The facts of the digest give the fact of its 132 bytes from 0. -/
theorem digest_facts {pc : Nat} {stack : List U256} {R Pw root m0 m1 : U256} {evm : Evm fork Nat}
    (h : Known CODE message pc stack 160
      [(128, wordBytes m1), (96, wordBytes m0), (64, wordBytes C32),
        (54, memoryReadBytes (wordBytes C31) 0 10), (36, memoryReadBytes (wordBytes root) 0 18),
        (18, memoryReadBytes (wordBytes Pw) 0 18), (0, memoryReadBytes (wordBytes R) 0 18)]
      gas state substate returnData evm) :
    Known CODE message pc stack 160 [(0, preimage R Pw root m0 m1)] gas state substate
      returnData evm := by
  have s18 : ∀ w : U256, (memoryReadBytes (wordBytes w) 0 18).size = 18 := fun w =>
    size_memoryReadBytes (by rw [size_wordBytes]; omega)
  have s10 : (memoryReadBytes (wordBytes C31) 0 10).size = 10 :=
    size_memoryReadBytes (by rw [size_wordBytes]; omega)
  have h1 := h.read (start := 128) (offset := 0) (length := 4) (bytes := wordBytes m1)
    (by simp) (by rw [size_wordBytes]; omega)
  have h2 := joinAt h1 (start := 96) (mid := 128 + 0) (first := wordBytes m0)
    (by rw [size_wordBytes]) (by simp) List.mem_cons_self
  have h3 := joinAt h2 (start := 64) (mid := 96) (first := wordBytes C32)
    (by rw [size_wordBytes]) (by simp) List.mem_cons_self
  have h4 := joinAt h3 (start := 54) (mid := 64) (first := memoryReadBytes (wordBytes C31) 0 10)
    (by rw [s10]) (by simp) List.mem_cons_self
  have h5 := joinAt h4 (start := 36) (mid := 54) (first := memoryReadBytes (wordBytes root) 0 18)
    (by rw [s18]) (by simp) List.mem_cons_self
  have h6 := joinAt h5 (start := 18) (mid := 36) (first := memoryReadBytes (wordBytes Pw) 0 18)
    (by rw [s18]) (by simp) List.mem_cons_self
  have h7 := joinAt h6 (start := 0) (mid := 18) (first := memoryReadBytes (wordBytes R) 0 18)
    (by rw [s18]) (by simp) List.mem_cons_self
  refine h7.mono fun f hf => ?_
  rw [List.mem_singleton] at hf
  subst hf
  exact List.mem_cons_self

/-- The digest hashes the 132 bytes from 0. -/
theorem digest (hfork : .shapella ≤ fork) {Pw root m0 m1 p : U256} (hgas : 133 ≤ gas) :
    Hoare fork (Known CODE message 0x28e9 [m0, Pw, p, root, m1] 96 FREE gas state substate
        returnData)
      (Known CODE message 0x2947 [keccak (preimage (loadWord message.data p.toNat 32) Pw root m0
        m1), Pw, p, root, m1] 160 [] (gas - 133) state substate returnData) := by
  iterate 23 sp_stepK
  refine Triple.seq (Triple.of_imp fun _ h => digest_facts h) ?_
  refine Triple.seq (keccak256_known (by sp_code) (by sp_code) List.mem_cons_self ?_ ?_) ?_
  · have s18 : ∀ w : U256, (memoryReadBytes (wordBytes w) 0 18).size = 18 := fun w =>
      size_memoryReadBytes (by rw [size_wordBytes]; omega)
    simp only [preimage, ByteArray.size_append, s18, size_wordBytes,
      size_memoryReadBytes (show 0 + 10 ≤ (wordBytes C31).size by rw [size_wordBytes]; omega),
      size_memoryReadBytes (show 0 + 4 ≤ (wordBytes m1).size by rw [size_wordBytes]; omega)]
    rfl
  · rw [show keccak256Cost 132#256 = 60 from rfl]; omega
  · rw [show keccak256Cost 132#256 = 60 from rfl,
      show gas - 73 - 60 = gas - 133 by omega]
    exact Triple.of_imp fun _ h => h.mono (by simp)

/-- The frame halted with the bytes of a word and kept the state and the substate answers it. -/
theorem answer_some_of_halted {g : Nat} {w : U256} {evm : Evm fork Nat}
    (h : Halted false (wordBytes w) g state substate evm) :
    Answer state (some w) evm ∧ evm.substate = substate := by
  obtain ⟨-, herr, hout, -, hst, hss⟩ := h
  exact ⟨⟨hst ▸ EthLib.Execution.State.TransactionState.ReadsAs.refl _, by simpa using herr,
    hout⟩, hss⟩

/-- From 0x2cfa, the code returns the word on the stack. -/
theorem returnWord {w : U256} {S : List U256} {size : Nat} {facts : List (Nat × ByteArray)}
    (hfork : .shapella ≤ fork) (hS : S.length ≤ 1000) (hsize : 32 ≤ size) (hgas : 10 ≤ gas) :
    Spec fork (Known CODE message 0x2cfa (w :: S) size facts gas state substate returnData)
      (fun evm => Answer state (some w) evm ∧ evm.substate = substate) := by
  sp_stepK
  sp_stepK
  sp_stepK
  sp_stepK
  exact (return_known (by sp_code) (by sp_code) List.mem_cons_self (by simp [size_wordBytes])
    ).consequence (fun _ h => h) fun _ h => answer_some_of_halted h

/-- From 0x2d00, the code returns the word 0. -/
theorem returnFalse {S : List U256} {size : Nat} {facts : List (Nat × ByteArray)}
    (hfork : .shapella ≤ fork) (hS : S.length ≤ 1000) (hsize : 32 ≤ size) (hgas : 14 ≤ gas) :
    Spec fork (Known CODE message 0x2d00 S size facts gas state substate returnData)
      (fun evm => Answer state (some 0) evm ∧ evm.substate = substate) := by
  sp_stepK
  sp_stepK
  sp_stepK
  sp_stepK
  sp_stepK
  sp_stepK
  exact (return_known (by sp_code) (by sp_code) List.mem_cons_self (by simp [size_wordBytes])
    ).consequence (fun _ h => h) fun _ h => answer_some_of_halted h

/-- A signature of another length returns the word 0. -/
theorem lenBad (hfork : .shapella ≤ fork) {Pw root m0 m1 p len : U256}
    (hlen : sub 5646#256 len ≠ 0) (hgas : 49 ≤ gas) :
    Spec fork (Known CODE message 0x28db [Pw, root, m0, m1, p, len] 96 FREE gas state substate
        returnData)
      (fun evm => Answer state (some 0) evm ∧ evm.substate = substate) := by
  iterate 10 sp_stepK
  exact returnFalse hfork (by simp) (by omega) (by omega)

end LeanSphincsFv
