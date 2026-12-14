module

public import LeanSphincsFv.Body.Pure
public import LeanSphincsFv.Body.Layers

/-!
# The address words of the body, as addresses of the scheme

- The number of an address word is the sum of its masked parts.
- Its bytes are the tail of `P`, then the address of the scheme.
-/

@[expose] public section

namespace LeanSphincsFv

open leanSphincs
open EthLib.Base (U256)
open EthLib.Execution.Evm

/-! ## Numbers -/

/-- AND with a mask of `len` bits from bit `lo` keeps those bits. -/
theorem and_mask (x len lo : Nat) :
    x &&& ((2 ^ len - 1) * 2 ^ lo) = x / 2 ^ lo % 2 ^ len * 2 ^ lo := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_two_pow_sub_one,
    Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases h : lo ≤ i
  · simp [h, Bool.and_comm]
  · simp [h]

/-- OR of a multiple of `2 ^ k` and a number below `2 ^ k` is their sum. -/
theorem or_disj {a b k : Nat} (hb : b < 2 ^ k) : a * 2 ^ k ||| b = a * 2 ^ k + b := by
  rw [Nat.mul_comm, Nat.two_pow_add_eq_or_of_lt hb]

/-- Bytes of numbers equal modulo `256 ^ n` are equal. -/
theorem be_eq_of_mod {n x y : Nat} (h : x % 256 ^ n = y % 256 ^ n) : Spec.be n x = Spec.be n y := by
  rw [← toList_toBE_eq_be, ← toList_toBE_eq_be, ← EthLib.Base.ByteOrder.toBE_mod, h,
    EthLib.Base.ByteOrder.toBE_mod]

/-- The 32 bytes of an address word: the 10 bytes of the tail of `P`, then the address. -/
theorem be_adrs {T layer tree typ kp w2 w3 : Nat} (hl : layer < 2 ^ 8)
    (htr : tree < 2 ^ 64) (hty : typ < 2 ^ 8) (hkp : kp < 2 ^ 32) (h2 : w2 < 2 ^ 32)
    (h3 : w3 < 2 ^ 32) :
    Spec.be 32 (T * 2 ^ 176 + layer * 2 ^ 168 + tree * 2 ^ 104 + typ * 2 ^ 96 + kp * 2 ^ 64 +
      w2 * 2 ^ 32 + w3) = Spec.be 10 T ++ Spec.adrs layer tree typ kp w2 w3 := by
  rw [Spec.adrs, show 32 = 10 + (1 + (8 + (1 + (4 + (4 + 4))))) from rfl, be_add, be_add, be_add,
    be_add, be_add, be_add]
  simp only [List.append_assoc]
  congr 1
  · exact be_eq_of_mod (by simp only [Nat.reducePow]; omega)
  congr 1
  · exact be_eq_of_mod (by simp only [Nat.reducePow]; omega)
  congr 1
  · exact be_eq_of_mod (by simp only [Nat.reducePow]; omega)
  congr 1
  · exact be_eq_of_mod (by simp only [Nat.reducePow]; omega)
  congr 1
  · exact be_eq_of_mod (by simp only [Nat.reducePow]; omega)
  congr 1
  · exact be_eq_of_mod (by simp only [Nat.reducePow]; omega)
  · exact be_eq_of_mod (by simp only [Nat.reducePow]; omega)

/-- OR of a multiple of `2 ^ k` and a number below `2 ^ k` is their sum. -/
theorem or_add {a b k : Nat} (ha : a % 2 ^ k = 0) (hb : b < 2 ^ k) : a ||| b = a + b := by
  obtain ⟨q, rfl⟩ : ∃ q, a = q * 2 ^ k :=
    ⟨a / 2 ^ k, (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero ha)).symm⟩
  exact or_disj hb

/-- OR of a field between the two parts of a sum adds it. -/
theorem or_mid {A M L j k : Nat} (hA : A % 2 ^ k = 0) (hM : M % 2 ^ j = 0) (hMk : M < 2 ^ k)
    (hL : L < 2 ^ j) (hjk : j ≤ k) : (A + L) ||| M = A + M + L := by
  have hLk : L < 2 ^ k := Nat.lt_of_lt_of_le hL (Nat.pow_le_pow_right (by decide) hjk)
  rw [← or_add hA hLk, Nat.or_assoc, Nat.or_comm L M, or_add hM hL,
    or_add hA (by
      have : M + L < 2 ^ k := by
        obtain ⟨q, rfl⟩ : ∃ q, M = q * 2 ^ j :=
          ⟨M / 2 ^ j, (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hM)).symm⟩
        have h1 : q * 2 ^ j + 2 ^ j ≤ 2 ^ k := by
          have hjk' : 2 ^ k = 2 ^ (k - j) * 2 ^ j := by
            rw [← Nat.pow_add, Nat.sub_add_cancel hjk]
          rw [hjk'] at hMk ⊢
          have := Nat.lt_of_mul_lt_mul_right hMk
          nlinarith
        omega
      exact this)]
  omega

/-! ## The words of the body -/

section Words

variable (Pw d : U256)

/-- The tail of `P`: its bytes 10 to 20, as a number. -/
abbrev tailN : Nat := Pw.toNat / 2 ^ 96 % 2 ^ 80

/-- The tree of the bottom layer. -/
abbrev tree0 : Nat := d.toNat / 2 ^ 48 % 2 ^ 25

/-- The leaf of the bottom layer, and the tree of the middle layer. -/
abbrev leaf0 : Nat := d.toNat / 2 ^ 40 % 2 ^ 5

/-- The tree of the middle layer, and the leaf of the top layer. -/
abbrev tree1 : Nat := d.toNat / 2 ^ 53 % 2 ^ 20

/-- The leaf of the middle layer. -/
abbrev leaf1 : Nat := d.toNat / 2 ^ 48 % 2 ^ 5

/-- The tail of `P` in the 10 high bytes of a word. -/
theorem toNat_tailWord : (tailWord Pw).toNat = tailN Pw * 2 ^ 176 := by
  rw [tailWord, bitwiseAnd, BitVec.toNat_and, toNat_bitwiseShl,
    show (80#256 : U256).toNat = 80 from rfl,
    show (115792089237316195423570889227716603735216337268951367145133607836717993164800#256 :
      U256).toNat = (2 ^ 80 - 1) * 2 ^ 176 from rfl, and_mask]
  have := Pw.isLt
  simp only [tailN, Nat.reducePow] at this ⊢
  omega

/-- The tree of the bottom layer, at byte 15 of a word. -/
theorem toNat_treeBits0 : (bitwiseAnd (bitwiseShl 56#256 d)
    680564713559467323275078790916285136896#256).toNat = tree0 d * 2 ^ 104 := by
  rw [bitwiseAnd, BitVec.toNat_and, toNat_bitwiseShl, show (56#256 : U256).toNat = 56 from rfl,
    show (680564713559467323275078790916285136896#256 : U256).toNat = (2 ^ 25 - 1) * 2 ^ 104
      from rfl, and_mask]
  have := d.isLt
  simp only [tree0, Nat.reducePow] at this ⊢
  omega

/-- The leaf of the bottom layer, in the key pair of a word. -/
theorem toNat_leafBits0 : (bitwiseAnd (bitwiseShl 24#256 d) 571849066284996100096#256).toNat =
    leaf0 d * 2 ^ 64 := by
  rw [bitwiseAnd, BitVec.toNat_and, toNat_bitwiseShl, show (24#256 : U256).toNat = 24 from rfl,
    show (571849066284996100096#256 : U256).toNat = (2 ^ 5 - 1) * 2 ^ 64 from rfl, and_mask]
  have := d.isLt
  simp only [leaf0, Nat.reducePow] at this ⊢
  omega

/-- The tree of the middle layer, at byte 16 of a word. -/
theorem toNat_treeBits1 : (bitwiseAnd (bitwiseShl 51#256 d)
    21267627650149050314790489017234227200#256).toNat = tree1 d * 2 ^ 104 := by
  rw [bitwiseAnd, BitVec.toNat_and, toNat_bitwiseShl, show (51#256 : U256).toNat = 51 from rfl,
    show (21267627650149050314790489017234227200#256 : U256).toNat = (2 ^ 20 - 1) * 2 ^ 104
      from rfl, and_mask]
  have := d.isLt
  simp only [tree1, Nat.reducePow] at this ⊢
  omega

/-- The leaf of the middle layer, in the key pair of a word. -/
theorem toNat_leafBits1 : (bitwiseAnd (bitwiseShl 16#256 d) 571849066284996100096#256).toNat =
    leaf1 d * 2 ^ 64 := by
  rw [bitwiseAnd, BitVec.toNat_and, toNat_bitwiseShl, show (16#256 : U256).toNat = 16 from rfl,
    show (571849066284996100096#256 : U256).toNat = (2 ^ 5 - 1) * 2 ^ 64 from rfl, and_mask]
  have := d.isLt
  simp only [leaf1, Nat.reducePow] at this ⊢
  omega

/-- The leaf of the top layer, in the key pair of a word. -/
theorem toNat_leafBits2 : (bitwiseAnd (bitwiseShl 11#256 d) 19342794667089993085747200#256).toNat =
    tree1 d * 2 ^ 64 := by
  rw [bitwiseAnd, BitVec.toNat_and, toNat_bitwiseShl, show (11#256 : U256).toNat = 11 from rfl,
    show (19342794667089993085747200#256 : U256).toNat = (2 ^ 20 - 1) * 2 ^ 64 from rfl, and_mask]
  have := d.isLt
  simp only [tree1, Nat.reducePow] at this ⊢
  omega

/-- The tail of `P` and the tree of the bottom layer. -/
theorem toNat_treeWord0 : (treeWord0 Pw d).toNat = tailN Pw * 2 ^ 176 + tree0 d * 2 ^ 104 := by
  rw [treeWord0, bitwiseOr, BitVec.toNat_or, toNat_tailWord, toNat_treeBits0,
    or_add (k := 176) (by omega) (by simp only [tree0]; omega)]

/-- The address of the leaf of the bottom layer, with type 0. -/
theorem toNat_leafWord0 :
    (leafWord0 Pw d).toNat = tailN Pw * 2 ^ 176 + tree0 d * 2 ^ 104 + leaf0 d * 2 ^ 64 := by
  rw [leafWord0, bitwiseOr, BitVec.toNat_or, toNat_treeWord0, toNat_leafBits0,
    or_add (k := 104) (by omega) (by simp only [leaf0]; omega)]

/-- The address of the FORS roots: type 4. -/
theorem toNat_rootsWord : (rootsWord Pw d).toNat =
    tailN Pw * 2 ^ 176 + tree0 d * 2 ^ 104 + 4 * 2 ^ 96 + leaf0 d * 2 ^ 64 := by
  rw [rootsWord, bitwiseOr, BitVec.toNat_or, toNat_leafWord0,
    show (316912650057057350374175801344#256 : U256).toNat = 4 * 2 ^ 96 from rfl,
    or_mid (j := 96) (k := 104) (by omega) (by omega) (by omega) (by simp only [leaf0]; omega)
      (by omega)]

/-- The address of the FORS trees: type 3. -/
theorem toNat_forsWord : (forsWord Pw d).toNat =
    tailN Pw * 2 ^ 176 + tree0 d * 2 ^ 104 + 3 * 2 ^ 96 + leaf0 d * 2 ^ 64 := by
  rw [forsWord, bitwiseOr, BitVec.toNat_or, toNat_leafWord0,
    show (237684487542793012780631851008#256 : U256).toNat = 3 * 2 ^ 96 from rfl,
    or_mid (j := 96) (k := 104) (by omega) (by omega) (by omega) (by simp only [leaf0]; omega)
      (by omega)]

/-- The address of the tree of the bottom layer: type 2. -/
theorem toNat_pathWord0 : (pathWord0 (treeWord0 Pw d)).toNat =
    tailN Pw * 2 ^ 176 + tree0 d * 2 ^ 104 + 2 * 2 ^ 96 := by
  rw [pathWord0, bitwiseOr, BitVec.toNat_or, toNat_treeWord0,
    show (158456325028528675187087900672#256 : U256).toNat = 2 * 2 ^ 96 from rfl,
    or_add (k := 104) (by omega) (by omega)]

/-- The tail of `P` and the tree of the middle layer. -/
theorem toNat_treeWord1 : (treeWord1 (tailWord Pw) d).toNat =
    tailN Pw * 2 ^ 176 + tree1 d * 2 ^ 104 := by
  rw [treeWord1, bitwiseOr, BitVec.toNat_or, toNat_tailWord, toNat_treeBits1,
    or_add (k := 176) (by omega) (by simp only [tree1]; omega)]

/-- The address of the leaf of the middle layer: layer 1, type 0. -/
theorem toNat_leafWord1 : (leafWord1 (tailWord Pw) d).toNat =
    tailN Pw * 2 ^ 176 + 1 * 2 ^ 168 + (tree1 d * 2 ^ 104 + leaf1 d * 2 ^ 64) := by
  rw [leafWord1, toNat_bitwiseOr, toNat_bitwiseOr,
    toNat_treeWord1, toNat_leafBits1,
    or_add (a := tailN Pw * 2 ^ 176 + tree1 d * 2 ^ 104) (b := leaf1 d * 2 ^ 64) (k := 104)
      (by omega) (by simp only [leaf1]; omega), Nat.add_assoc,
    show (374144419156711147060143317175368453031918731001856#256 : U256).toNat = 1 * 2 ^ 168
      from rfl,
    or_mid (j := 168) (k := 176) (by omega) (by omega) (by omega)
      (by simp only [tree1, leaf1]; omega) (by omega)]

/-- The address of the tree of the middle layer: layer 1, type 2. -/
theorem toNat_pathWord1 : (pathWord1 (treeWord1 (tailWord Pw) d)).toNat =
    tailN Pw * 2 ^ 176 + 1 * 2 ^ 168 + tree1 d * 2 ^ 104 + 2 * 2 ^ 96 := by
  rw [pathWord1, bitwiseOr, BitVec.toNat_or, toNat_treeWord1,
    show (374144419156711147060301773500396981707105818902528#256 : U256).toNat =
      1 * 2 ^ 168 ||| 2 * 2 ^ 96 from rfl, ← Nat.or_assoc,
    or_mid (j := 168) (k := 176) (by omega) (by omega) (by omega)
      (by simp only [tree1]; omega) (by omega),
    or_add (k := 104) (by omega) (by omega)]

/-- The address of the leaf of the top layer: layer 2, tree 0, type 0. -/
theorem toNat_leafWord2 : (leafWord2 (tailWord Pw) d).toNat =
    tailN Pw * 2 ^ 176 + 2 * 2 ^ 168 + tree1 d * 2 ^ 64 := by
  rw [leafWord2, toNat_bitwiseOr, toNat_bitwiseOr,
    toNat_tailWord, toNat_leafBits2,
    or_add (a := tailN Pw * 2 ^ 176) (b := tree1 d * 2 ^ 64) (k := 176) (by omega)
      (by simp only [tree1]; omega),
    show (748288838313422294120286634350736906063837462003712#256 : U256).toNat = 2 * 2 ^ 168
      from rfl,
    or_mid (j := 168) (k := 176) (by omega) (by omega) (by omega) (by simp only [tree1]; omega)
      (by omega)]

/-- The address of the tree of the top layer: layer 2, tree 0, type 2. -/
theorem toNat_pathWord2 : (pathWord2 (tailWord Pw)).toNat =
    tailN Pw * 2 ^ 176 + 2 * 2 ^ 168 + 2 * 2 ^ 96 := by
  rw [pathWord2, bitwiseOr, BitVec.toNat_or, toNat_tailWord,
    show (748288838313422294120445090675765434739024549904384#256 : U256).toNat =
      2 * 2 ^ 168 + 2 * 2 ^ 96 from rfl,
    or_add (k := 176) (by omega) (by omega)]
  omega

/-- The bytes of `P` after the first 10 are those of its tail. -/
theorem drop_PL : (PL Pw).drop 10 = Spec.be 10 (tailN Pw) := by
  rw [PL, wordBytes_toList, show 32 = 20 + 12 from rfl, be_add,
    List.take_left' (length_be _ _), show 20 = 10 + 10 from rfl, be_add,
    List.drop_left' (length_be _ _)]
  exact be_eq_of_mod (by simp only [tailN, Nat.reducePow]; omega)

/-- An address word numbered as the tail of `P` and an address has their bytes, in order. -/
theorem wordBytes_adrs {w : U256} {layer tree typ kp : Nat} (hl : layer < 2 ^ 8)
    (htr : tree < 2 ^ 64) (hty : typ < 2 ^ 8) (hkp : kp < 2 ^ 32)
    (h : w.toNat = tailN Pw * 2 ^ 176 + layer * 2 ^ 168 + tree * 2 ^ 104 + typ * 2 ^ 96 +
      kp * 2 ^ 64) :
    (wordBytes w).data.toList = (PL Pw).drop 10 ++ Spec.adrs layer tree typ kp 0 0 := by
  rw [wordBytes_toList, h, drop_PL, ← be_adrs hl htr hty hkp (by decide) (by decide)]
  simp

end Words

end LeanSphincsFv
