module

public import LeanSphincsFv.Body.Dispatch
public import LeanSphincsFv.Wots.Entry

/-!
# The start of the body

- The code checks the length of the signature, and returns 0 for another length.
- It then hashes `R`, `P`, the root, the frame of the context and the message into the digest.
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

/-- A signature of 6,772 bytes passes the length check. -/
theorem lenOk {Pw root m0 m1 p len : U256} (hlen : sub 6772#256 len = 0) (hgas : 35 ≤ gas) :
    Hoare fork (Known CODE message 0x2a67 [Pw, root, m0, m1, p, len] 96 FREE gas state substate
        returnData)
      (Known CODE message 0x2a75 [m0, Pw, p, root, m1] 96 FREE (gas - 35) state substate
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

/-- The word stored at 0x3c: its first 20 bytes are the frame, 0x00 and 18 then the context. -/
abbrev C31 : U256 := 32551368986755228010810328642816140095867579606813225045500189901309607936#256

/-- The 120 bytes of the digest: `R`, `P`, `root`, the frame of the context and the message. -/
def preimage (R Pw root m0 m1 : U256) : ByteArray :=
  memoryReadBytes (wordBytes R) 0 20 ++ (memoryReadBytes (wordBytes Pw) 0 20 ++
    (memoryReadBytes (wordBytes root) 0 20 ++ (memoryReadBytes (wordBytes C31) 0 20 ++
      (wordBytes m0 ++ memoryReadBytes (wordBytes m1) 0 8))))

/-- The facts of the digest give the fact of its 120 bytes from 0. -/
theorem digest_facts {pc : Nat} {stack : List U256} {R Pw root m0 m1 : U256} {evm : Evm fork Nat}
    (h : Known CODE message pc stack 160
      [(112, wordBytes m1), (80, wordBytes m0), (60, memoryReadBytes (wordBytes C31) 0 20),
        (40, memoryReadBytes (wordBytes root) 0 20), (20, memoryReadBytes (wordBytes Pw) 0 20),
        (0, memoryReadBytes (wordBytes R) 0 20)]
      gas state substate returnData evm) :
    Known CODE message pc stack 160 [(0, preimage R Pw root m0 m1)] gas state substate
      returnData evm := by
  have s20 : ∀ w : U256, (memoryReadBytes (wordBytes w) 0 20).size = 20 := fun w =>
    size_memoryReadBytes (by rw [size_wordBytes]; omega)
  have h1 := h.read (start := 112) (offset := 0) (length := 8) (bytes := wordBytes m1)
    (by simp) (by rw [size_wordBytes]; omega)
  have h2 := joinAt h1 (start := 80) (mid := 112 + 0) (first := wordBytes m0)
    (by rw [size_wordBytes]) (by simp) List.mem_cons_self
  have h3 := joinAt h2 (start := 60) (mid := 80) (first := memoryReadBytes (wordBytes C31) 0 20)
    (by rw [s20]) (by simp) List.mem_cons_self
  have h4 := joinAt h3 (start := 40) (mid := 60) (first := memoryReadBytes (wordBytes root) 0 20)
    (by rw [s20]) (by simp) List.mem_cons_self
  have h5 := joinAt h4 (start := 20) (mid := 40) (first := memoryReadBytes (wordBytes Pw) 0 20)
    (by rw [s20]) (by simp) List.mem_cons_self
  have h6 := joinAt h5 (start := 0) (mid := 20) (first := memoryReadBytes (wordBytes R) 0 20)
    (by rw [s20]) (by simp) List.mem_cons_self
  refine h6.mono fun f hf => ?_
  rw [List.mem_singleton] at hf
  subst hf
  exact List.mem_cons_self

/-- The mask of the 20 high bytes of a word. -/
abbrev MASK20 : U256 :=
  115792089237316195423570985008687907853269984665561335876943319670319585689600#256

/-- The digest hashes the 120 bytes from 0, under the return point and the mask of the answer. -/
theorem digest (hfork : .shapella ≤ fork) {Pw root m0 m1 p : U256} (hgas : 130 ≤ gas) :
    Hoare fork (Known CODE message 0x2a75 [m0, Pw, p, root, m1] 96 FREE gas state substate
        returnData)
      (Known CODE message 0x2ad5 [keccak (preimage (loadWord message.data p.toNat 32) Pw root m0
        m1), p, 11843#256, Pw, MASK20, root, m1] 160 [] (gas - 130) state substate
        returnData) := by
  iterate 24 sp_stepK
  refine Triple.seq (Triple.of_imp fun _ h => digest_facts h) ?_
  refine Triple.seq (keccak256_known (by sp_code) (by sp_code) List.mem_cons_self ?_ ?_) ?_
  · have s20 : ∀ w : U256, (memoryReadBytes (wordBytes w) 0 20).size = 20 := fun w =>
      size_memoryReadBytes (by rw [size_wordBytes]; omega)
    simp only [preimage, ByteArray.size_append, s20, size_wordBytes,
      size_memoryReadBytes (show 0 + 8 ≤ (wordBytes m1).size by rw [size_wordBytes]; omega)]
    rfl
  · rw [show keccak256Cost 120#256 = 54 from rfl]; omega
  · rw [show keccak256Cost 120#256 = 54 from rfl,
      show gas - 76 - 54 = gas - 130 by omega]
    exact Triple.of_imp fun _ h => h.mono (by simp)

/-- From 0x2e52, the code returns the word on the stack. -/
theorem returnWord {w : U256} {S : List U256} {size : Nat} {facts : List (Nat × ByteArray)}
    (hfork : .shapella ≤ fork) (hS : S.length ≤ 1000) (hsize : 32 ≤ size) (hgas : 10 ≤ gas) :
    Spec fork (Known CODE message 0x2e52 (w :: S) size facts gas state substate returnData)
      (fun evm => Answer state (some w) evm ∧ evm.substate = substate) := by
  sp_stepK
  sp_stepK
  sp_stepK
  sp_stepK
  exact (return_known (by sp_code) (by sp_code) List.mem_cons_self (by simp [size_wordBytes])
    ).consequence (fun _ h => h) fun _ h => answer_some_of_halted h

/-- A signature of another length returns the word 0. -/
theorem lenBad (hfork : .shapella ≤ fork) {Pw root m0 m1 p len : U256}
    (hlen : sub 6772#256 len ≠ 0) (hgas : 49 ≤ gas) :
    Spec fork (Known CODE message 0x2a67 [Pw, root, m0, m1, p, len] 96 FREE gas state substate
        returnData)
      (fun evm => Answer state (some 0) evm ∧ evm.substate = substate) := by
  iterate 10 sp_stepK
  exact returnFalse hfork (by simp) (by omega) (by omega)

end LeanSphincsFv
