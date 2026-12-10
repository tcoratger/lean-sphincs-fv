module

public import LeanSphincsFv.Code
public import EthLib.Execution.Proofs.Evm.Logic.Known
public import EthLib.Execution.Proofs.Evm.Logic.Steps

/-!
# Steps over the code

The tactics `sp_step` and `sp_stepK` run one opcode of `CODE`, over exact frames and over frames
that know ranges of memory.

A jump reads its destination from one list of the valid destinations, checked once by the kernel.

A write that fits in memory takes a rule that keeps the size of memory, so the size may be a
variable.
-/

@[expose] public section

namespace LeanSphincsFv

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open GasCosts

/-! ## Jump destinations -/

/-- The valid jump destinations of the code, in order. -/
def CODE_DESTS : List Nat :=
  [0x11, 0x24, 0xa6, 0xaa, 0x376, 0x3ed, 0x41b, 0x49c, 0x546, 0x5f5, 0x743, 0x848, 0x99e, 0xaf9,
    0xcce, 0xea5, 0x1081, 0x12d5, 0x1507, 0x178a, 0x19f2, 0x1aae, 0x1ae6, 0x1b1e, 0x1b56, 0x1b8e,
    0x1bc6, 0x1bfe, 0x1c36, 0x1c6f, 0x1ca8, 0x1ce1, 0x1d1a, 0x1d53, 0x1d8c, 0x1dc6, 0x1e00, 0x1e3a,
    0x1e74, 0x1eae, 0x1ee8, 0x1f22, 0x1f5c, 0x1f96, 0x1fd0, 0x200a, 0x2044, 0x207e, 0x20b8, 0x20f2,
    0x212c, 0x2166, 0x21a0, 0x21da, 0x2214, 0x224e, 0x2281, 0x228e, 0x23ec, 0x28db, 0x29d5, 0x29f1,
    0x2a0e, 0x2a2b, 0x2a48, 0x2a65, 0x2a82, 0x2a9f, 0x2abd, 0x2adb, 0x2af9, 0x2b17, 0x2b35, 0x2b53,
    0x2b71, 0x2b8c, 0x2ba1, 0x2bcd, 0x2c1e, 0x2c5a, 0x2c91, 0x2ceb, 0x2d00]

/-- The walk along the opcodes lists exactly these destinations. -/
theorem jumpDests_code : NatCode.jumpDests CODE_NUMBER CODE_SIZE = CODE_DESTS := by
  decide +kernel

/-- A listed position is a valid jump destination of the code. -/
theorem valid_dest {d : Nat} (h : d ∈ CODE_DESTS) :
    isValidJumpDest (validJumpDestinations CODE) d = true := by
  rw [CODE, NatCode.isValidJumpDest_ofNat_iff, jumpDests_code]
  exact h

/-! ## Writes that fit in memory -/

variable {fork : Fork} {code : ByteArray} {message : Message fork} {pc : Nat}
  {size : Nat} {facts : List (Nat × ByteArray)} {gas : Nat}
  {state : EthLib.Execution.State.TransactionState}
  {substate : Substate} {returnData : ByteArray}

/-- MSTORE inside memory keeps its size and pays 3. -/
theorem mstore_known_fit {start value : U256} {rest : List U256} (hlt : pc < code.size)
    (hbyte : code[pc] = 0x52) (hfit : start.toNat + 32 ≤ size) (hgas : 3 ≤ gas) :
    Hoare fork (Known code message pc (start :: value :: rest) size facts gas state substate
        returnData)
      (Known code message (pc + 1) rest size
        ((start.toNat, wordBytes value) :: keep start.toNat 32 facts)
        (gas - 3) state substate returnData) := by
  have hz : extendMemory size [(start, 32)] = ⟨0, 0⟩ := extendMemory_of_le (by simpa using hfit)
  have h := mstore_known (fork := fork) (code := code) (message := message) (size := size)
    (facts := facts) (gas := gas) (state := state) (substate := substate)
    (returnData := returnData) (start := start) (value := value) (rest := rest) hlt hbyte
    (by rw [hz]; exact hgas)
  rw [hz] at h
  simpa using h

/-- CALLDATACOPY of some bytes inside memory keeps its size, and pays 3 and 3 a word. -/
theorem calldatacopy_known_fit {start offset length : U256} {rest : List U256}
    (hlt : pc < code.size) (hbyte : code[pc] = 0x37) (hz : length ≠ 0)
    (hfit : start.toNat + length.toNat ≤ size)
    (hgas : 3 + 3 * wordCount length.toNat ≤ gas) :
    Hoare fork (Known code message pc (start :: offset :: length :: rest) size facts gas state
        substate returnData)
      (Known code message (pc + 1) rest size
        ((start.toNat, ⟨(bufferRead message.data offset.toNat length.toNat).toArray⟩) ::
          keep start.toNat length.toNat facts)
        (gas - (3 + 3 * wordCount length.toNat)) state substate returnData) := by
  have h0 : extendMemory size [(start, length)] = ⟨0, 0⟩ := extendMemory_of_le hfit
  have h := calldatacopy_known (fork := fork) (code := code) (message := message) (size := size)
    (facts := facts) (gas := gas) (state := state) (substate := substate)
    (returnData := returnData) (start := start) (offset := offset) (length := length)
    (rest := rest) hlt hbyte hz (by rw [h0]; simpa using hgas)
  rw [h0] at h
  simpa using h

/-! ## The stepping tactics -/

open Lean.Parser.Tactic

/-- Proves that a jump destination of the code is valid, from a hypothesis or from the list of its
destinations. -/
syntax "sp_dest" : tactic

macro_rules
  | `(tactic| sp_dest) => `(tactic| first
      | (simp only [BitVec.reduceToNat]; exact valid_dest (by decide))
      | with_reducible assumption)

/-- A fact about the code at a known position. -/
syntax "sp_code" : tactic

macro_rules
  | `(tactic| sp_code) => `(tactic| evm_code [CODE, CODE_NUMBER, CODE_SIZE])

/-- Proves that the condition of a JUMPI is zero or not, by evaluation, from a hypothesis, or by the
rewrite rules `ls`. -/
syntax "sp_cond" " [" simpLemma,* "]" : tactic

macro_rules
  | `(tactic| sp_cond [$ls,*]) =>
    `(tactic| first | evm_decide | with_reducible assumption | (simp only [$ls,*]; done))

/-- A jump of the code, over exact frames, then the rewrite rules `ls`. -/
syntax "sp_jump" (" [" simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| sp_jump) => `(tactic| sp_jump [])
  | `(tactic| sp_jump [$ls,*]) => `(tactic| ((try unfold Spec) <;> (first
      | (refine' Triple.seq (jump ?lt ?op ?gas ?dest) ?next
         case lt => sp_code
         case op => sp_code
         case gas => evm_gas
         case dest => sp_dest)
      | (refine' Triple.seq (jumpi_taken ?lt ?op ?gas ?nz ?dest) ?next
         case lt => sp_code
         case op => sp_code
         case gas => evm_gas
         case nz => sp_cond [$ls,*]
         case dest => sp_dest)
      | (refine' Triple.seq (jumpi_of_eq_zero ?lt ?op ?gas ?zero) ?next
         case lt => sp_code
         case op => sp_code
         case gas => evm_gas
         case zero => sp_cond [$ls,*])) <;> evm_tidy))

/-- One step of the code over exact frames, then the rewrite rules `ls` on the frame after it. -/
syntax "sp_step" (" [" simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| sp_step) => `(tactic| sp_step [])
  | `(tactic| sp_step [$ls,*]) => `(tactic| ((first
      | sp_jump [$ls,*]
      | evm_step [CODE, CODE_NUMBER, CODE_SIZE]) <;> (try simp only [$ls,*])))

/-- One step of the code over frames that know ranges of memory, then the rewrite rules `ls`.

A write that fits in memory keeps its size, which the hypotheses bound by linear arithmetic. -/
syntax "sp_stepK" (" [" simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| sp_stepK) => `(tactic| sp_stepK [])
  | `(tactic| sp_stepK [$ls,*]) => `(tactic| ((first
      | (refine' Triple.seq (Known.of_at fun _ => ?step) ?next
         case step => (sp_jump [$ls,*]) <;> exact Triple.of_imp fun _ h => h)
      | (refine' Triple.seq (mstore_known_fit ?lt ?op ?fit ?gas) ?next
         case lt => sp_code
         case op => sp_code
         case fit => (simp only [BitVec.reduceToNat]; evm_omega)
         case gas => evm_gas)
      | (refine' Triple.seq (calldatacopy_known_fit ?lt ?op ?nz ?fit ?gas) ?next
         case lt => sp_code
         case op => sp_code
         case nz => evm_decide
         case fit => (simp only [BitVec.reduceToNat]; evm_omega)
         case gas => (evm_mem <;> evm_gas))
      | evm_stepK [CODE, CODE_NUMBER, CODE_SIZE]) <;> evm_tidyK <;> (try simp only [$ls,*])))

end LeanSphincsFv
