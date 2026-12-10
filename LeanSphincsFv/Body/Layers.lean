module

public import LeanSphincsFv.Body.Roots

/-!
# The layers of the hypertree in the body

After each call of the one-time key subroutine, the code returns the word 0 when the flag is 0.

Otherwise it calls the path of the layer with the address of its tree, then the subroutine of the
next layer with the address of its leaf.

After the path of the top layer, it compares the root with the key and checks the padding.
-/

@[expose] public section

namespace LeanSphincsFv

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks.SystemContract (Answer)

variable {fork : Fork} {message : Message fork} {state : TransactionState} {substate : Substate}
  {returnData : ByteArray} {gas size : Nat} {facts : List (Nat × ByteArray)}
  {ok h n A0 A1 p T Pw d root m1 r : U256}

/-! ## The address words of the layers -/

/-- The leaf of the bottom layer: 5 bits of the digest. -/
abbrev leafIndex0 (d : U256) : U256 := bitwiseAnd (bitwiseShr 64#256 d) 31#256

/-- The leaf of the middle layer: 5 bits of the digest. -/
abbrev leafIndex1 (d : U256) : U256 := bitwiseAnd (bitwiseShr 72#256 d) 31#256

/-- The leaf of the top layer: 18 bits of the digest. -/
abbrev leafIndex2 (d : U256) : U256 := bitwiseAnd (bitwiseShr 77#256 d) 262143#256

/-- The address word of the tree of the bottom layer: type 2. -/
abbrev pathWord0 (A0 : U256) : U256 := bitwiseOr A0 158456325028528675187087900672#256

/-- The tail of `P` and the tree of the middle layer: 18 bits of the digest at byte 16. -/
abbrev treeWord1 (T d : U256) : U256 :=
  bitwiseOr T (bitwiseAnd (bitwiseShl 27#256 d) 5316891700730059839944804293870092288#256)

/-- The address word of the leaf of the middle layer: layer 1, with the leaf in the key pair. -/
abbrev leafWord1 (T d : U256) : U256 :=
  bitwiseOr (bitwiseOr (treeWord1 T d) (bitwiseAnd (bitwiseShr 8#256 d) 571849066284996100096#256))
    374144419156711147060143317175368453031918731001856#256

/-- The address word of the tree of the middle layer: layer 1, type 2. -/
abbrev pathWord1 (A1 : U256) : U256 :=
  bitwiseOr A1 374144419156711147060301773500396981707105818902528#256

/-- The address word of the leaf of the top layer: layer 2, tree 0, the leaf in the key pair. -/
abbrev leafWord2 (T d : U256) : U256 :=
  bitwiseOr (bitwiseOr T (bitwiseAnd (bitwiseShr 13#256 d) 4835684831714442989273088#256))
    748288838313422294120286634350736906063837462003712#256

/-- The address word of the tree of the top layer: layer 2, tree 0, type 2. -/
abbrev pathWord2 (T : U256) : U256 :=
  bitwiseOr T 748288838313422294120445090675765434739024549904384#256

/-- The mask of the 18 high bytes of a word. -/
abbrev MASK18 : U256 :=
  115792089237316195423570985008687907853269979473343705504629955477416800419840#256

/-- The word that the code returns: the root reached is the key, and the padding is zero. -/
abbrev answerWord (r Pw root m1 : U256) : U256 :=
  bitwiseAnd (equal (bitwiseAnd r MASK18) root)
    (isZero (bitwiseOr (bitwiseShl 144#256 Pw) (bitwiseShl 32#256 m1)))

/-! ## The segments between the calls -/

/-- After the bottom one-time key, a nonzero flag calls the path of the bottom layer. -/
theorem after0 (hfork : .shapella ≤ fork) (hok : isZero ok = 0) (hgas : 73 ≤ gas) :
    Hoare fork (Known CODE message 0x2ba1 [ok, h, A0, p, T, Pw, d, root, m1] size facts gas
        state substate returnData)
      (Known CODE message 0x228e [h, leafIndex0 d, add p 3838#256, pathWord0 A0, 11213#256, p, T,
        Pw, d, root, m1] size facts (gas - 73) state substate returnData) := by
  iterate 21 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- After the bottom path, the code calls the one-time key of the middle layer. -/
theorem afterPath0 (hfork : .shapella ≤ fork) (hgas : 81 ≤ gas) :
    Hoare fork (Known CODE message 0x2bcd [n, p, T, Pw, d, root, m1] size facts gas
        state substate returnData)
      (Known CODE message 0x19f2 [n, add p 3928#256, leafWord1 T d, 11294#256, treeWord1 T d, p,
        T, Pw, d, root, m1] size facts (gas - 81) state substate returnData) := by
  iterate 26 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- After the middle one-time key, a nonzero flag calls the path of the middle layer. -/
theorem after1 (hfork : .shapella ≤ fork) (hok : isZero ok = 0) (hgas : 88 ≤ gas) :
    Hoare fork (Known CODE message 0x2c1e [ok, h, A1, p, T, Pw, d, root, m1] size facts gas
        state substate returnData)
      (Known CODE message 0x228e [h, leafIndex1 d, add p 4580#256, pathWord1 A1, 11354#256,
        11409#256, p, T, Pw, d, root, m1] size facts (gas - 88) state substate returnData) := by
  iterate 26 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- After the middle path, the code calls the one-time key of the top layer. -/
theorem afterPath1 (hfork : .shapella ≤ fork) (hgas : 54 ≤ gas) :
    Hoare fork (Known CODE message 0x2c5a [n, 11409#256, p, T, Pw, d, root, m1] size facts gas
        state substate returnData)
      (Known CODE message 0x19f2 [n, add p 4670#256, leafWord2 T d, 11409#256, p, T, Pw, d, root,
        m1] size facts (gas - 54) state substate returnData) := by
  iterate 17 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- After the top one-time key, a nonzero flag calls the path of the top layer. -/
theorem after2 (hfork : .shapella ≤ fork) (hok : isZero ok = 0) (hgas : 82 ≤ gas) :
    Hoare fork (Known CODE message 0x2c91 [ok, h, p, T, Pw, d, root, m1] size facts gas
        state substate returnData)
      (Known CODE message 0x23ec [h, leafIndex2 d, add p 5322#256, pathWord2 T, 11499#256, Pw,
        MASK18, root, m1] size facts (gas - 82) state substate returnData) := by
  iterate 24 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- After the top path, the code computes the word it returns. -/
theorem afterPath2 (hfork : .shapella ≤ fork) (hgas : 37 ≤ gas) :
    Hoare fork (Known CODE message 0x2ceb [r, Pw, MASK18, root, m1] size facts gas
        state substate returnData)
      (Known CODE message 0x2cfa [answerWord r Pw root m1] size facts (gas - 37) state substate
        returnData) := by
  iterate 13 sp_stepK
  exact Triple.of_imp fun _ h => h

/-! ## A zero flag returns the word 0 -/

/-- After the bottom one-time key, a zero flag returns the word 0. -/
theorem fail0 (hfork : .shapella ≤ fork) (hok : isZero ok ≠ 0) (hsize : 32 ≤ size)
    (hgas : 31 ≤ gas) :
    Spec fork (Known CODE message 0x2ba1 [ok, h, A0, p, T, Pw, d, root, m1] size facts gas
        state substate returnData)
      (fun evm => Answer state (some 0) evm ∧ evm.substate = substate) := by
  iterate 4 sp_stepK
  exact returnFalse hfork (by simp) hsize (by omega)

/-- After the middle one-time key, a zero flag returns the word 0. -/
theorem fail1 (hfork : .shapella ≤ fork) (hok : isZero ok ≠ 0) (hsize : 32 ≤ size)
    (hgas : 40 ≤ gas) :
    Spec fork (Known CODE message 0x2c1e [ok, h, A1, p, T, Pw, d, root, m1] size facts gas
        state substate returnData)
      (fun evm => Answer state (some 0) evm ∧ evm.substate = substate) := by
  iterate 7 sp_stepK
  exact returnFalse hfork (by simp) hsize (by omega)

/-- After the top one-time key, a zero flag returns the word 0. -/
theorem fail2 (hfork : .shapella ≤ fork) (hok : isZero ok ≠ 0) (hsize : 32 ≤ size)
    (hgas : 40 ≤ gas) :
    Spec fork (Known CODE message 0x2c91 [ok, h, p, T, Pw, d, root, m1] size facts gas
        state substate returnData)
      (fun evm => Answer state (some 0) evm ∧ evm.substate = substate) := by
  iterate 7 sp_stepK
  exact returnFalse hfork (by simp) hsize (by omega)

end LeanSphincsFv
