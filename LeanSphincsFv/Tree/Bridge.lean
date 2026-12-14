module

public import LeanSphincsFv.Tree.Level
public import LeanSphincsFv.Run

/-!
# The address words of the trees

The address word that a level writes at 0x0a ends with the 22 bytes of the address of the scheme.

Word 2 of that address holds the height, and word 3 the shifted index.
-/

@[expose] public section

namespace LeanSphincsFv

open EthLib.Base (U256)
open EthLib.Base.ByteOrder (ofBE)
open EthLib.Execution.Evm
open leanSphincs

/-- The number of the bytes `pre` followed by two numbers of 4 bytes. -/
theorem ofBE_words (pre : List UInt8) {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    ofBE (pre ++ Spec.be 4 a ++ Spec.be 4 b) = 2 ^ 64 * ofBE pre + 2 ^ 32 * a + b := by
  rw [EthLib.Base.ByteOrder.ofBE_append, EthLib.Base.ByteOrder.ofBE_append, ofBE_be, ofBE_be]
  simp only [Spec.be, List.length_map, List.length_reverse, List.length_range]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

/-- A word numbered `2 ^ 64 * ofBE pre + 2 ^ 32 * a + b` has the bytes `pre`, `a` and `b`. -/
theorem wordBytes_words {w : U256} {pre : List UInt8} (hpre : pre.length = 24) {a b : Nat}
    (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (hw : w.toNat = 2 ^ 64 * ofBE pre + 2 ^ 32 * a + b) :
    (wordBytes w).data.toList = pre ++ Spec.be 4 a ++ Spec.be 4 b := by
  apply EthLib.Base.ByteOrder.ofBE_inj
  · rw [Array.length_toList, ByteArray.size_data, size_wordBytes]; simp [hpre, length_be]
  · rw [ofBE_wordBytes, ofBE_words pre ha hb, hw]

/-- The disjoint bits of a high part, a middle part and a low part add up. -/
theorem or_three {H z s : Nat} (hz : z < 2 ^ 32) (hs : s < 2 ^ 32) :
    2 ^ 64 * H ||| s ||| 2 ^ 32 * z = 2 ^ 64 * H + 2 ^ 32 * z + s := by
  have h1 : 2 ^ 64 * H = 2 ^ 32 * (2 ^ 32 * H) := by rw [← Nat.mul_assoc, ← Nat.pow_add]
  rw [h1, ← Nat.two_pow_add_eq_or_of_lt hs, Nat.or_comm,
    show 2 ^ 32 * z ||| 2 ^ 32 * (2 ^ 32 * H) + s = 2 ^ 32 * z ||| (2 ^ 32 * (2 ^ 32 * H) ||| s)
      by rw [Nat.two_pow_add_eq_or_of_lt hs], ← Nat.or_assoc,
    show 2 ^ 32 * z ||| 2 ^ 32 * (2 ^ 32 * H) = 2 ^ 32 * (2 ^ 32 * H + z) by
      rw [Nat.two_pow_add_eq_or_of_lt hz, Nat.or_comm]
      simp only [← Nat.shiftLeft_eq, Nat.mul_comm (2 ^ 32), Nat.shiftLeft_or_distrib],
    ← Nat.two_pow_add_eq_or_of_lt hs]
  ring_nf

end LeanSphincsFv
