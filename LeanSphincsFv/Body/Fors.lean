module

public import LeanSphincsFv.Body.Words

/-!
# The FORS phase of the body

- The body climbs the 17 FORS trees in order, and stores their roots from 0x8a.
- Before each call, the stored roots are those of the scheme's FORS trees.
-/

@[expose] public section

namespace LeanSphincsFv

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open leanSphincs

variable {fork : Fork} {message : Message fork} {state : TransactionState} {substate : Substate}
  {returnData : ByteArray}

/-- The FORS index of tree `c`: 10 bits of the digest. -/
abbrev forsIdx (d : U256) (c : Nat) : Nat := d.toNat / 2 ^ (246 - 10 * c) % 2 ^ 10

/-- The roots stored so far are the roots of the first FORS trees of the scheme. -/
def RootsOk (message : Message fork) (Pw d p : U256) (rs : List U256) : Prop :=
  ∀ i (h : i < rs.length), (wordBytes rs[i]).data.toList.take 20 =
    forsRoot Pw (tree0 d) (leaf0 d) i (forsIdx d i)
      (bufferRead message.data (p.toNat + 20 + 220 * i) 220)

/-- A frame of the FORS phase: `c` roots stored, which are those of the scheme. -/
def ForsAt (message : Message fork) (pc : Nat) (stack : List U256) (Pw d p : U256) (c : Nat)
    (budget : Nat) (state : TransactionState) (substate : Substate) (returnData : ByteArray)
    (evm : Evm fork Nat) : Prop :=
  ∃ rs, rs.length = c ∧ RootsOk message Pw d p rs ∧
    Grown CODE message pc stack 0xa0 WOTS_TOP (forsFacts Pw (rootsWord Pw d) rs) budget state
      substate returnData evm

/-- The bytes of the address word of the FORS trees. -/
theorem forsWord_toList (Pw d : U256) :
    (wordBytes (forsWord Pw d)).data.toList =
      (PL Pw).drop 10 ++ Spec.adrs 0 (tree0 d) Spec.FORS_TREE (leaf0 d) 0 0 := by
  exact wordBytes_adrs Pw (by decide) (by simp only [tree0]; omega) (by decide)
    (by simp only [leaf0]; omega) (by rw [toNat_forsWord, show Spec.FORS_TREE = 3 from rfl]; omega)

/-- The word of the leaf index of tree 0. -/
theorem toNat_tword0 (d : U256) : (bitwiseShr 246#256 d).toNat = 0 * 2 ^ 10 + forsIdx d 0 := by
  rw [toNat_bitwiseShr, show (246#256 : U256).toNat = 246 from rfl]
  have := d.isLt
  simp only [forsIdx, Nat.reducePow, Nat.mul_zero, Nat.sub_zero] at this ⊢
  omega

/-- The word of the leaf index of tree `c`, from 1 to 16. -/
theorem toNat_tword (d : U256) {c : Nat} (h1 : 1 ≤ c) (hc : c < 17) :
    (bitwiseOr (BitVec.ofNat 256 (c * 1024)) (bitwiseAnd (bitwiseShr
      (BitVec.ofNat 256 (246 - 10 * c)) d) 1023#256)).toNat = c * 2 ^ 10 + forsIdx d c := by
  rw [toNat_bitwiseOr, bitwiseAnd, BitVec.toNat_and, toNat_bitwiseShr,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega),
    show (1023#256 : U256).toNat = 2 ^ 10 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    show c * 1024 = c * 2 ^ 10 from rfl, or_disj (Nat.mod_lt _ (by positivity))]

/-- The position of an opening in the calldata. -/
theorem toNat_addp {p : U256} {o : Nat} (h : p.toNat + o < 2 ^ 256) :
    (add p (BitVec.ofNat 256 o)).toNat = p.toNat + o := by
  rw [add, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_eq_of_lt h]

/-- A frame of the FORS phase may lower its budget. -/
theorem ForsAt.weaken {pc : Nat} {stack : List U256} {Pw d p : U256} {c budget budget' : Nat}
    {evm : Evm fork Nat} (h : ForsAt message pc stack Pw d p c budget state substate returnData evm)
    (hb : budget' ≤ budget) :
    ForsAt message pc stack Pw d p c budget' state substate returnData evm := by
  obtain ⟨rs, hlen, hok, hG⟩ := h
  exact ⟨rs, hlen, hok, Grown.weaken hG (fun f hf => hf) (Nat.le_refl _) hb⟩

/-- One FORS round, from the call of tree `c` to the next point `pcN`. -/
theorem forsStep (hfork : .shapella ≤ fork) {Pw d p t pp : U256} {S SN : List U256}
    {c s pcRet pcStore pcN G budget : Nat} (hc : c < 17) (hsv : s = 0x8a + 20 * c)
    (ht : t.toNat = c * 2 ^ 10 + forsIdx d c) (hpp : pp.toNat = p.toNat + 20 + 220 * c)
    (hp : p.toNat + 6772 < 2 ^ 64) (hS : S.length ≤ 790) (hpcRet : pcRet < 2 ^ 16)
    (hretd : isValidJumpDest (validJumpDestinations CODE) pcRet = true)
    (hret : ∀ size gas facts r, 4 ≤ gas →
      Hoare fork (Known CODE message pcRet (r :: S) size facts gas state substate returnData)
        (Known CODE message pcStore (BitVec.ofNat 256 s :: r :: S) size
          facts (gas - 4) state substate returnData))
    (hlt : pcStore < CODE.size) (hbyte : CODE[pcStore] = 0x52)
    (hnext : ∀ size gas facts, G ≤ gas →
      Hoare fork (Known CODE message (pcStore + 1) S size facts gas state substate returnData)
        (Known CODE message pcN SN size facts (gas - G) state substate returnData))
    (hgas : FORS_GAS + 4 + 3 + G ≤ budget) :
    Hoare fork (ForsAt message 0xa9 (t :: forsWord Pw d :: pp :: BitVec.ofNat 256 pcRet :: S)
        Pw d p c budget state substate returnData)
      (ForsAt message pcN SN Pw d p (c + 1) (budget - (FORS_GAS + 4 + 3 + G)) state substate
        returnData) := by
  refine Triple.exists_pre fun rs => ?_
  refine Triple.pure_pre fun hlen => Triple.pure_pre fun hok => ?_
  have hs : forsIdx d c < 2 ^ 10 := Nat.mod_lt _ (by positivity)
  refine (forsRound hfork (W := rootsWord Pw d) (rs := rs) hc hs ht (forsWord_toList Pw d)
    (by omega) hS hpcRet hretd
    (fun size gas facts r hg => by rw [hlen, ← hsv]; exact hret size gas facts r hg)
    hlt hbyte hnext (by omega) hgas).consequence (fun _ h => h) ?_
  rintro evm ⟨r, hr, hG⟩
  refine ⟨rs ++ [r], by simp [hlen], fun i hi => ?_, hG⟩
  rw [List.length_append, List.length_singleton] at hi
  rcases Nat.lt_succ_iff_lt_or_eq.mp (hlen ▸ hi) with hi' | rfl
  · rw [List.getElem_append_left (by omega)]
    exact hok i (by omega)
  · rw [List.getElem_append_right (by omega)]
    simp only [hlen, Nat.sub_self, List.getElem_singleton]
    rw [hr, hpp]

end LeanSphincsFv
