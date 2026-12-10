module

public import LeanSphincsFv.Wots.Subroutine
public import LeanSphincsFv.Wots.Flag
public import LeanSphincsFv.Wots.Words
public import LeanSphincsFv.Lists

/-!
# The one-time key subroutine answers the scheme's public key from a signature

- The flag is nonzero exactly when the digits of the message sum to the target of the scheme.
- The word then holds the public key that the scheme computes from the signature.
-/

@[expose] public section

namespace LeanSphincsFv

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open leanSphincs

/-! ## Bytes that the subroutine hashes -/

section Bytes

variable {data : ByteArray} {Pw base M p : U256} {P : List UInt8} {layer tree leaf : Nat}

/-- The bytes of the word of the digits are the scheme's hash of the encoding of the message. -/
theorem wordBytes_digitsWord (hP : P.length = 18)
    (hP8 : (wordBytes Pw).data.toList.take 8 = P.take 8)
    (hbase : (wordBytes base).data.toList = P.drop 8 ++ Spec.adrs layer tree 0 leaf) :
    (wordBytes (digitsWord Pw base M ⟨(bufferRead data p.toNat 4).toArray⟩)).data.toList =
      run (Spec.keccak256 (P ++ Spec.adrs layer tree Spec.ENCODING leaf ++
        (wordBytes M).data.toList.take 18 ++ bufferRead data p.toNat 4)) := by
  have hor := wordBytes_or_type (typ := 7) (by simp [hP]) (by decide) hbase
  rw [digitsWord, wordBytes_keccak]
  congr 1
  simp only [ByteArray.data_append, Array.toList_append, toList_memoryReadBytes, List.drop_zero,
    hP8, show (0x7000000000000000000000000#256 : U256) = BitVec.ofNat 256 (7 * 2 ^ 96) from rfl,
    hor, Spec.ENCODING]
  conv_rhs => rw [← List.take_append_drop 8 P]
  simp only [List.append_assoc]

/-- The digits of the scheme are the digits of the word whose bytes the hash gives. -/
theorem run_digits {dg : U256} {M counter : List UInt8}
    (h : (wordBytes dg).data.toList =
      run (Spec.keccak256 (P ++ Spec.adrs layer tree Spec.ENCODING leaf ++ M ++ counter))) :
    run (Spec.digits P layer tree leaf M counter) =
      (List.range 36).map fun i => dg.toNat / 2 ^ (256 - 4 * (i + 1)) % 16 := by
  rw [Spec.digits, run_bind, run_map, ← h, specToNat_eq_ofBE, ofBE_wordBytes, run_pure]
  rfl

/-- The first 4 bytes of the index word of chain `i`: `i`, then zeros. -/
theorem take_be_indexWord_four {i : Nat} (hi : i < 256) :
    (Spec.be 32 (indexWord i).toNat).take 4 = [i.toUInt8, 0, 0, 0] := by
  have h : (indexWord i).toNat = i * 2 ^ 248 := by
    simp only [indexWord, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  rw [h]
  simp [Spec.be, List.range_succ]
  refine ⟨?_, ?_, ?_⟩ <;>
    (rw [Nat.mul_div_assoc _ (by norm_num)]; apply UInt8.toNat_inj.mp; norm_num [Nat.mul_mod_left])

/-- The 39 bytes before the step index of chain `i`: `P`, then 21 bytes of its address. -/
theorem chainA_toList (hP : P.length = 18)
    (hP8 : (wordBytes Pw).data.toList.take 8 = P.take 8)
    (hbase : (wordBytes base).data.toList = P.drop 8 ++ Spec.adrs layer tree 0 leaf)
    {i : Nat} (hi : i < 256) :
    (chainA (chainQ Pw base) i).data.toList =
      P ++ (Spec.adrs layer tree Spec.CHAIN leaf i 0).take 21 := by
  simp only [chainA, chainQ, P8, ByteArray.data_append, Array.toList_append,
    toList_memoryReadBytes, List.drop_zero, hbase, wordBytes_toList,
    take_be_indexWord_four hi]
  have hP8' : (Spec.be 32 Pw.toNat).take 8 = P.take 8 := by rw [← wordBytes_toList]; exact hP8
  have hd : List.take 27 (List.drop 8 P) = List.drop 8 P :=
    List.take_of_length_le (by simp [hP])
  rw [hP8', List.take_append, List.length_drop, hP, hd, show 27 - (18 - 8) = 17 by rfl]
  conv_rhs => rw [← List.take_append_drop 8 P]
  simp only [List.append_assoc]
  congr 2
  simp [Spec.adrs, Spec.be, List.range_succ, Spec.CHAIN,
    Nat.div_eq_of_lt (show i < 16777216 by omega), Nat.div_eq_of_lt (show i < 65536 by omega),
    Nat.div_eq_of_lt hi]

/-- The bytes that the subroutine hashes last: `P`, the address of the public key, the ends. -/
theorem pk_toList (hP : P.length = 18)
    (hP8 : (wordBytes Pw).data.toList.take 8 = P.take 8)
    (hbase : (wordBytes base).data.toList = P.drop 8 ++ Spec.adrs layer tree 0 leaf)
    (E : ByteArray) :
    (P8 Pw ++ (wordBytes (pkWord base) ++ E)).data.toList =
      P ++ Spec.adrs layer tree Spec.WOTS_PK leaf ++ E.data.toList := by
  have hor := wordBytes_or_type (typ := 1) (by simp [hP]) (by decide) hbase
  simp only [P8, pkWord, ByteArray.data_append, Array.toList_append, toList_memoryReadBytes,
    List.drop_zero, hP8,
    show (0x1000000000000000000000000#256 : U256) = BitVec.ofNat 256 (1 * 2 ^ 96) from rfl, hor,
    Spec.WOTS_PK]
  conv_rhs => rw [← List.take_append_drop 8 P]
  simp only [List.append_assoc]

/-- The bytes of the ends of the first `k` chains. -/
theorem ends_toList (Q : ByteArray) (dg p : U256) : ∀ k,
    (ends data Q dg p k).data.toList =
      ((List.range k).map fun i => (wordBytes (endWord data Q dg p i)).data.toList.take 18).flatten
  | 0 => rfl
  | k + 1 => by
    rw [ends, ByteArray.data_append, Array.toList_append, ends_toList Q dg p k,
      toList_memoryReadBytes, List.drop_zero, List.range_succ, List.map_append, List.flatten_append]
    simp

end Bytes

/-- Running a map over a list runs each computation in turn. -/
theorem run_mapM {α β : Type} (f : α → Spec.Perm β) : ∀ L : List α,
    run (L.mapM f) = L.map fun a => run (f a)
  | [] => by simp [run_pure]
  | a :: L => by
    rw [List.mapM_cons, run_bind, run_bind, run_mapM f L, run_pure]
    rfl

/-! ## The answer of the subroutine -/

section Answer

variable {data : ByteArray} {Pw base M p : U256} {P : List UInt8} {layer tree leaf : Nat}

/-- The word of the digits of the subroutine, from the calldata. -/
abbrev wotsDigits (data : ByteArray) (Pw base M p : U256) : U256 :=
  digitsWord Pw base M ⟨(bufferRead data p.toNat 4).toArray⟩

/-- The word that the subroutine returns under its flag: the hash of the public key. -/
abbrev wotsKey (data : ByteArray) (Pw base M p : U256) : U256 :=
  keccak (P8 Pw ++ (wordBytes (pkWord base) ++
    ends data (chainQ Pw base) (wotsDigits data Pw base M p) p 36))

/-- **The flag**: nonzero exactly when the digits of the message sum to the target. -/
theorem okWord_wots (hP : P.length = 18)
    (hP8 : (wordBytes Pw).data.toList.take 8 = P.take 8)
    (hbase : (wordBytes base).data.toList = P.drop 8 ++ Spec.adrs layer tree 0 leaf) :
    okWord (wotsDigits data Pw base M p) ≠ 0 ↔
      (run (Spec.digits P layer tree leaf ((wordBytes M).data.toList.take 18)
        ((bufferRead data p.toNat 652).take 4))).sum = Spec.T := by
  rw [take_bufferRead _ _ (by decide), run_digits (wordBytes_digitsWord hP hP8 hbase),
    okWord_ne_zero]
  rfl

/-- **The public key** from the signature is the subroutine's word under its flag, else none. -/
theorem wotsPkFromSig_wots (hP : P.length = 18)
    (hP8 : (wordBytes Pw).data.toList.take 8 = P.take 8)
    (hbase : (wordBytes base).data.toList = P.drop 8 ++ Spec.adrs layer tree 0 leaf)
    (hp : p.toNat + 652 < 2 ^ 256) :
    run (Spec.wotsPkFromSig P layer tree leaf ((wordBytes M).data.toList.take 18)
        (bufferRead data p.toNat 652)) =
      if okWord (wotsDigits data Pw base M p) ≠ 0 then
        some ((wordBytes (wotsKey data Pw base M p)).data.toList.take 18)
      else none := by
  have hflag := okWord_wots (data := data) (M := M) (p := p) hP hP8 hbase
  have hdig := run_digits (layer := layer) (tree := tree) (leaf := leaf)
    (counter := (bufferRead data p.toNat 652).take 4) (M := (wordBytes M).data.toList.take 18)
    (P := P) (dg := wotsDigits data Pw base M p)
    (by rw [take_bufferRead _ _ (by decide)]; exact wordBytes_digitsWord hP hP8 hbase)
  rw [Spec.wotsPkFromSig, run_bind]
  by_cases hT : (run (Spec.digits P layer tree leaf ((wordBytes M).data.toList.take 18)
      ((bufferRead data p.toNat 652).take 4))).sum = Spec.T
  · rw [ite_eq_left (hflag.mpr hT), ite_eq_right (not_not.mpr hT), run_bind, run_map]
    -- The 36 chain values: the chunks of 18 bytes after the counter.
    have hch : Spec.chunks ((bufferRead data p.toNat 652).drop 4) Spec.N =
        (List.range 36).map fun i => bufferRead data (p.toNat + (4 + 18 * i)) 18 := by
      rw [drop_bufferRead _ _ (by decide), Spec.chunks, Spec.N,
        toChunks_mul 18 (by decide) 36 _ (by rw [bufferRead_length])]
      apply List.map_congr_left
      intro i hi
      rw [List.mem_range] at hi
      rw [drop_bufferRead _ _ (by omega), take_bufferRead _ _ (by omega)]
      congr 1
      omega
    -- Each chain end is the high 18 bytes of the word that the subroutine stores.
    have hends : ((List.range 36).map fun i => (bufferRead data (p.toNat + (4 + 18 * i)) 18, i)).map
        (fun a => run (match a with
          | (value, i) => Spec.chain P layer tree leaf i value
            (((List.range 36).map fun i =>
              (wotsDigits data Pw base M p).toNat / 2 ^ (256 - 4 * (i + 1)) % 16).getD i 0)
            (Spec.W - 1))) =
        (List.range 36).map fun i => (wordBytes (endWord data (chainQ Pw base)
          (wotsDigits data Pw base M p) p i)).data.toList.take 18 := by
      rw [List.map_map]
      apply List.map_congr_left
      intro i hi
      rw [List.mem_range] at hi
      simp only [Function.comp, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hi, Option.map_some, Option.getD_some]
      rw [← digit_dShift _ hi, ← take_wordBytes_cdWord data (by omega),
        show Spec.W - 1 = 15 from rfl, ← chainWord_bytes (chainA_toList (i := i) hP hP8 hbase
          (by omega))]
      rfl
    rw [run_mapM, hdig, hch, zipIdx_map_range, hends, ← ends_toList, run_th, wotsKey,
      wordBytes_keccak, pk_toList hP hP8 hbase]
    rfl
  · rw [ite_eq_right (fun h => hT (hflag.mp h)), ite_eq_left hT, run_pure]

end Answer

/-! ## Gas -/

/-- A bound on the gas of the subroutine once memory has grown: its fixed opcodes and 36 chains. -/
def WOTS_BODY_GAS : Nat := 2208 + 36 * CHAIN_GAS

/-- A bound on the gas of the subroutine, the growth of memory to 0x320 included. -/
def WOTS_GAS : Nat := WOTS_BODY_GAS + memoryGasCost WOTS_TOP

theorem roundsGas_le (dg : U256) : ∀ n, n ≤ 34 → roundsGas dg n ≤ 51 * n + CHAIN_GAS * n
  | 0, _ => by simp [roundsGas]
  | n + 1, h => by
    have ih := roundsGas_le dg n (by omega)
    have hr : roundGas (n + 1) = 51 := by
      have : ∀ i, 1 ≤ i → i ≤ 34 → roundGas i = 51 := by decide
      exact this _ (by omega) h
    have hc := chainGas_le (digit (dShift dg (n + 1)))
    simp only [roundsGas, hr]
    rw [Nat.mul_succ, Nat.mul_succ]
    omega

/-- The gas of the subroutine is at most the bound, at every word of digits. -/
theorem wotsGas_le (dg : U256) : wotsGas dg ≤ WOTS_BODY_GAS := by
  have h1 := roundsGas_le dg 34 (Nat.le_refl _)
  have h2 := chainGas_le (digit dg)
  have h3 := chainGas_le (digit (dShift dg 35))
  have h35 : roundGas 35 = 42 := rfl
  unfold wotsGas WOTS_BODY_GAS
  omega

/-- The first chain and the rounds 1 to `n` cost 51 gas a round and the gas of chains 0 to `n`. -/
theorem chainGas_add_roundsGas (dg : U256) : ∀ n, n ≤ 34 →
    chainGas (digit dg) + roundsGas dg n = 51 * n +
      ((List.range (n + 1)).map fun i => chainGas (dg.toNat / 2 ^ (256 - 4 * (i + 1)) % 16)).sum
  | 0, _ => by
    rw [show digit dg = digit (dShift dg 0) from rfl, digit_dShift dg (by decide)]
    simp [roundsGas]
  | n + 1, h => by
    have ih := chainGas_add_roundsGas dg n (by omega)
    have hr : roundGas (n + 1) = 51 := by
      have : ∀ i, 1 ≤ i → i ≤ 34 → roundGas i = 51 := by decide
      exact this _ (by omega) h
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [roundsGas, hr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [← digit_dShift dg (k := n + 1) (by omega)]
    omega

/-- The gas of the subroutine: 2,208 for its fixed opcodes, then that of each of its 36 chains. -/
theorem wotsGas_eq (dg : U256) : wotsGas dg = 2208 +
    ((List.range 36).map fun i => chainGas (dg.toNat / 2 ^ (256 - 4 * (i + 1)) % 16)).sum := by
  have h := chainGas_add_roundsGas dg 34 (Nat.le_refl _)
  rw [show 34 + 1 = 35 from rfl] at h
  have h35 : roundGas 35 = 42 := rfl
  rw [List.range_succ (n := 35), List.map_append, List.sum_append]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [← digit_dShift dg (k := 35) (by decide)]
  unfold wotsGas
  omega

/-- Each digit costs at most the line through digits 5 and 12, and 10 less off these two digits. -/
theorem chainGas_line : ∀ d, d < 16 →
    (7 * chainGas d + 457 * d = 7479 ∧ d % 7 = 5) ∨ 7 * chainGas d + 457 * d + 10 ≤ 7479 := by
  decide

/-- Digits below 16 cost at most the line, and 10 less when their sum is not that of 5s and 12s. -/
theorem chains_line : ∀ L : List Nat, (∀ d ∈ L, d < 16) →
    7 * (L.map chainGas).sum + 457 * L.sum ≤ 7479 * L.length ∧
      (L.sum % 7 ≠ 5 * L.length % 7 →
        7 * (L.map chainGas).sum + 457 * L.sum + 10 ≤ 7479 * L.length)
  | [], _ => by simp
  | d :: L, h => by
    have ih := chains_line L fun x hx => h x (List.mem_cons_of_mem d hx)
    have hd := chainGas_line d (h d List.mem_cons_self)
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

/-- The 36 chains of digits below 16 that sum to 340 cost at most 16,264 gas.

The bound is reached: by one digit 4, twelve digits 5 and twenty-three digits 12. -/
theorem chains_le_of_sum {L : List Nat} (hlen : L.length = 36) (hd : ∀ d ∈ L, d < 16)
    (hs : L.sum = 340) : (L.map chainGas).sum ≤ 16264 := by
  have h := (chains_line L hd).2 (by rw [hs, hlen]; decide)
  rw [hs, hlen] at h
  omega

/-- A bound on the gas of the subroutine once memory has grown, when its digits sum to 340. -/
def WOTS_PASS_BODY_GAS : Nat := 2208 + 16264

/-- The gas of the subroutine is at most the bound when its flag is nonzero. -/
theorem wotsGas_le_pass {dg : U256} (h : okWord dg ≠ 0) : wotsGas dg ≤ WOTS_PASS_BODY_GAS := by
  rw [okWord_ne_zero] at h
  rw [wotsGas_eq, WOTS_PASS_BODY_GAS]
  have := chains_le_of_sum (L := (List.range 36).map fun i =>
      dg.toNat / 2 ^ (256 - 4 * (i + 1)) % 16) (by simp)
    (fun d hd => by
      simp only [List.mem_map] at hd
      obtain ⟨i, _, rfl⟩ := hd
      exact Nat.mod_lt _ (by decide)) h
  rw [List.map_map] at this
  exact Nat.add_le_add_left this 2208

/-! ## The subroutine from a known frame -/

variable {fork : Fork} {message : Message fork} {state : TransactionState} {substate : Substate}
  {returnData : ByteArray}

/-- **The one-time key subroutine.** From 0x19f1, it returns the flag and the word of the key.

Memory may grow up to 0x320.

The frame keeps `P[0..8]` at 0 and at 0x60, and at least `k` gas once memory has grown. -/
theorem wots (hfork : .shapella ≤ fork) {M p base ret : U256} {rest : List U256}
    {Pw : U256} {size gas k : Nat} (hsize : 0xa0 ≤ size) (hrest : rest.length ≤ 990)
    (hret : isValidJumpDest (validJumpDestinations CODE) ret.toNat = true)
    (hgas : WOTS_GAS + k ≤ gas) :
    Hoare fork (Known CODE message 0x19f1 (M :: p :: base :: ret :: rest) size
        [(0, P8 Pw), (0x60, P8 Pw)] gas state substate returnData)
      (Grown CODE message ret.toNat
        (okWord (wotsDigits message.data Pw base M p) :: wotsKey message.data Pw base M p :: rest)
        0xa0 WOTS_TOP
        [(0, chainA (chainQ Pw base) 35), (0, chainQ Pw base), (0x60, P8 Pw),
          (0x68, wordBytes (pkWord base)),
          (0x88, ends message.data (chainQ Pw base) (wotsDigits message.data Pw base M p) p 36)]
        k state substate returnData) := by
  have hb := wotsGas_le (callDigits message Pw base M p)
  unfold WOTS_GAS at hgas
  refine Triple.seq (Triple.of_imp fun _ h =>
    Grown.of_known (lo := 0xa0) (top := WOTS_TOP) (budget := gas - memoryGasCost WOTS_TOP) h
      hsize (by omega)) ?_
  refine (wots_grown hfork hrest hret (by omega)).consequence (fun _ h => h) ?_
  intro _ h
  exact Grown.weaken h (fun f hf => hf) (Nat.le_refl _) (by omega)

end LeanSphincsFv
