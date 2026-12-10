module

public import LeanSphincsFv.Steps
import EthLib.Execution.Proofs.Evm.Words
import EthLib.Execution.Proofs.Evm.Gas.Memory

/-!
# Frames whose memory may still grow

A subroutine called at several sizes of memory writes the same ranges, so it grows memory at
some calls and not at others.

A frame here names a lower bound `lo` of the size of memory and a bound `top` of every write.

Its budget is the gas left once memory has grown to `top`: the gas of the frame, less the price
of the growth still to come.

A step that keeps memory pays from the budget, and so does a write that grows memory.
-/

@[expose] public section

namespace LeanSphincsFv

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {code : ByteArray} {message : Message fork} {pc pc' : Nat}
  {stack stack' : List U256} {lo top budget : Nat} {facts facts' : List (Nat × ByteArray)}
  {state : TransactionState} {substate : Substate} {returnData : ByteArray}

/-- A frame of memory of size at least `lo`, with the gas of the budget once memory has grown to
`top`. -/
def Grown (code : ByteArray) (message : Message fork) (pc : Nat) (stack : List U256)
    (lo top : Nat) (facts : List (Nat × ByteArray)) (budget : Nat) (state : TransactionState)
    (substate : Substate) (returnData : ByteArray) (evm : Evm fork Nat) : Prop :=
  ∃ size gas, lo ≤ size ∧
    -- The gas pays the budget and the growth from the size to `top`.
    budget + memoryGasCost (max size top) ≤ gas + memoryGasCost size ∧
    Known code message pc stack size facts gas state substate returnData evm

/-- A known frame is a grown frame, when its gas pays the budget and the growth to `top`. -/
theorem Grown.of_known {evm : Evm fork Nat} {size gas : Nat}
    (h : Known code message pc stack size facts gas state substate returnData evm)
    (hlo : lo ≤ size) (hgas : budget + memoryGasCost top ≤ gas) :
    Grown code message pc stack lo top facts budget state substate returnData evm := by
  refine ⟨size, gas, hlo, ?_, h⟩
  rcases Nat.le_total size top with hs | hs
  · rw [Nat.max_eq_right hs]
    omega
  · rw [Nat.max_eq_left hs]
    have := memoryGasCost_mono (Nat.zero_le top)
    omega

/-- A grown frame is a known frame of size at least `lo` with at least the budget of gas. -/
theorem Grown.known {evm : Evm fork Nat}
    (h : Grown code message pc stack lo top facts budget state substate returnData evm) :
    ∃ size gas, lo ≤ size ∧ budget ≤ gas ∧
      Known code message pc stack size facts gas state substate returnData evm := by
  obtain ⟨size, gas, hlo, hb, hk⟩ := h
  have := memoryGasCost_mono (Nat.le_max_left size top)
  exact ⟨size, gas, hlo, by omega, hk⟩

/-- A grown frame may forget facts, lower its bound of size, and lower its budget. -/
theorem Grown.weaken {evm : Evm fork Nat} {lo' budget' : Nat}
    (h : Grown code message pc stack lo top facts budget state substate returnData evm)
    (sub : ∀ fact ∈ facts', fact ∈ facts) (hlo : lo' ≤ lo) (hb : budget' ≤ budget) :
    Grown code message pc stack lo' top facts' budget' state substate returnData evm := by
  obtain ⟨size, gas, hl, hg, hk⟩ := h
  exact ⟨size, gas, by omega, by omega, hk.mono sub⟩

/-- A rule over known frames of every size from `lo`, that keeps the size and pays `cost`, pays
`cost` from the budget. -/
theorem Grown.lift {cost : Nat}
    (h : ∀ size gas, lo ≤ size → cost ≤ gas →
      Hoare fork (Known code message pc stack size facts gas state substate returnData)
        (Known code message pc' stack' size facts' (gas - cost) state substate returnData))
    (hc : cost ≤ budget) :
    Hoare fork (Grown code message pc stack lo top facts budget state substate returnData)
      (Grown code message pc' stack' lo top facts' (budget - cost) state substate
        returnData) := by
  rintro evm ⟨size, gas, hlo, hb, hk⟩
  have := memoryGasCost_mono (Nat.le_max_left size top)
  obtain ⟨after, hr, ha⟩ := h size gas hlo (by omega) evm hk
  exact ⟨after, hr, size, gas - cost, hlo, by omega, ha⟩

/-- MSTORE below `top` pays 3 from the budget, whether memory grows or not. -/
theorem Grown.mstore {start value : U256} {rest : List U256} (hlt : pc < code.size)
    (hbyte : code[pc] = 0x52) (htop : start.toNat + 32 ≤ top) (hmod : top % 32 = 0)
    (hb : 3 ≤ budget) :
    Hoare fork (Grown code message pc (start :: value :: rest) lo top facts budget state
        substate returnData)
      (Grown code message (pc + 1) rest lo top
        ((start.toNat, wordBytes value) :: keep start.toNat 32 facts) (budget - 3) state substate
        returnData) := by
  rintro evm ⟨size, gas, hlo, hg, hk⟩
  have hmodsize : size % 32 = 0 := hk.2.2.1
  have hmax := memoryGasCost_mono (Nat.le_max_left size top)
  by_cases hfit : start.toNat + 32 ≤ size
  · -- Memory does not grow.
    have hz : extendMemory size [(start, 32)] = ⟨0, 0⟩ := extendMemory_of_le (by simpa using hfit)
    obtain ⟨after, hr, ha⟩ := mstore_known (fork := fork) (code := code) (message := message)
      (size := size) (facts := facts) (gas := gas) (state := state) (substate := substate)
      (returnData := returnData) (start := start) (value := value) (rest := rest) hlt hbyte
      (by rw [hz]; dsimp only; omega) evm hk
    rw [hz] at ha
    dsimp only at ha
    rw [Nat.add_zero, Nat.add_zero] at ha
    exact ⟨after, hr, size, gas - 3, hlo, by omega, ha⟩
  · -- Memory grows to the rounded end of the write, at most `top`.
    have hz : extendMemory size [(start, 32)] =
        ⟨memoryGasCost (ceil32 (start.toNat + 32)) - memoryGasCost size,
          ceil32 (start.toNat + 32) - size⟩ := by
      have := extendMemory_of_lt (start := start) (length := 32) hmodsize (by decide)
        (by have : (32 : U256).toNat = 32 := rfl; omega)
      simpa using this
    have hup := le_ceil32 (start.toNat + 32)
    have hct : ceil32 (start.toNat + 32) ≤ top := ceil32_le hmod htop
    have hmono := memoryGasCost_mono (Nat.le_of_lt (Nat.lt_of_lt_of_le
      (Nat.lt_of_not_le hfit) hup))
    have hmc := memoryGasCost_mono (Nat.le_trans hct (Nat.le_max_right size top))
    obtain ⟨after, hr, ha⟩ := mstore_known (fork := fork) (code := code) (message := message)
      (size := size) (facts := facts) (gas := gas) (state := state) (substate := substate)
      (returnData := returnData) (start := start) (value := value) (rest := rest) hlt hbyte
      (by rw [hz]; dsimp only; omega) evm hk
    rw [hz] at ha
    dsimp only at ha
    have hsize : size + (ceil32 (start.toNat + 32) - size) = ceil32 (start.toNat + 32) := by
      omega
    rw [hsize] at ha
    refine ⟨after, hr, ceil32 (start.toNat + 32), _, by omega, ?_, ha⟩
    have hmax' : max (ceil32 (start.toNat + 32)) top = max size top := by
      rw [Nat.max_eq_right hct]
      omega
    rw [hmax']
    omega

end LeanSphincsFv
