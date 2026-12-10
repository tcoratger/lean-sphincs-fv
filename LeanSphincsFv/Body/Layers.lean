module

public import LeanSphincsFv.Body.Roots

/-!
# The layers of the hypertree in the body

- After each one-time key, the code climbs the tree of the layer.
- It then runs the one-time key of the next layer.
- After the top layer, it compares the root with the key and checks the padding.
-/

@[expose] public section

namespace LeanSphincsFv

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {message : Message fork} {state : TransactionState} {substate : Substate}
  {returnData : ByteArray} {gas size : Nat} {facts : List (Nat × ByteArray)}
  {h n A0 A1 p T Pw d root m1 r : U256}

/-! ## The address words of the layers -/

/-- The leaf of the bottom layer: 5 bits of the digest. -/
abbrev leafIndex0 (d : U256) : U256 := bitwiseAnd (bitwiseShr 64#256 d) 31#256

/-- The leaf of the middle layer: 5 bits of the digest. -/
abbrev leafIndex1 (d : U256) : U256 := bitwiseAnd (bitwiseShr 72#256 d) 31#256

/-- The leaf of the top layer: 18 bits of the digest. -/
abbrev leafIndex2 (d : U256) : U256 := bitwiseAnd (bitwiseShr 77#256 d) 262143#256

/-- The address word of the tree of the bottom layer: type 2. -/
abbrev pathWord0 (A0 : U256) : U256 := bitwiseOr A0 PATH0

/-- The tail of `P` and the tree of the middle layer: 18 bits of the digest at byte 16. -/
abbrev treeWord1 (T d : U256) : U256 :=
  bitwiseOr T (bitwiseAnd (bitwiseShl 27#256 d) 5316891700730059839944804293870092288#256)

/-- The address word of the leaf of the middle layer: layer 1, with the leaf in the key pair. -/
abbrev leafWord1 (T d : U256) : U256 :=
  bitwiseOr (bitwiseOr (treeWord1 T d) (bitwiseAnd (bitwiseShr 8#256 d) 571849066284996100096#256))
    374144419156711147060143317175368453031918731001856#256

/-- The address word of the tree of the middle layer: layer 1, type 2. -/
abbrev pathWord1 (A1 : U256) : U256 := bitwiseOr A1 PATH1

/-- The address word of the leaf of the top layer: layer 2, tree 0, the leaf in the key pair. -/
abbrev leafWord2 (T d : U256) : U256 :=
  bitwiseOr (bitwiseOr T (bitwiseAnd (bitwiseShr 13#256 d) 4835684831714442989273088#256))
    748288838313422294120286634350736906063837462003712#256

/-- The address word of the tree of the top layer: layer 2, tree 0, type 2. -/
abbrev pathWord2 (T : U256) : U256 := bitwiseOr T PATH2

/-- The word that the code returns: the root reached is the key, and the padding is zero. -/
abbrev answerWord (r Pw root m1 : U256) : U256 :=
  bitwiseAnd (equal (bitwiseAnd r MASK18) root)
    (isZero (bitwiseOr (bitwiseShl 144#256 Pw) (bitwiseShl 32#256 m1)))

/-! ## The segments between the calls -/

/-- After the bottom one-time key, the code calls the path of the bottom layer. -/
theorem after0 (hfork : .shapella ≤ fork) (hgas : 51 ≤ gas) :
    Hoare fork (Known CODE message 0x2bea [h, PATH0, A0, 11264#256, 11390#256, 11445#256, PATH2,
        5322#256, 262143#256, T, d, p, 11460#256, Pw, MASK18, root, m1] size facts gas state
        substate returnData)
      (Known CODE message 0x2298 [h, leafIndex0 d, add p 3838#256, pathWord0 A0, 11264#256,
        11390#256, 11445#256, PATH2, 5322#256, 262143#256, T, d, p, 11460#256, Pw, MASK18, root,
        m1] size facts (gas - 51) state substate returnData) := by
  iterate 16 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- After the bottom path, the code calls the one-time key of the middle layer. -/
theorem afterPath0 (hfork : .shapella ≤ fork) (hgas : 84 ≤ gas) :
    Hoare fork (Known CODE message 0x2c00 [n, 11390#256, 11445#256, PATH2, 5322#256, 262143#256, T,
        d, p, 11460#256, Pw, MASK18, root, m1] size facts gas state substate returnData)
      (Known CODE message 0x19f1 [n, add p 3928#256, leafWord1 T d, 11368#256, PATH1,
        treeWord1 T d, 11390#256, 11445#256, PATH2, 5322#256, 262143#256, T, d, p, 11460#256, Pw,
        MASK18, root, m1] size facts (gas - 84) state substate returnData) := by
  iterate 27 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- After the middle one-time key, the code calls the path of the middle layer. -/
theorem after1 (hfork : .shapella ≤ fork) (hgas : 51 ≤ gas) :
    Hoare fork (Known CODE message 0x2c68 [h, PATH1, A1, 11390#256, 11445#256, PATH2, 5322#256,
        262143#256, T, d, p, 11460#256, Pw, MASK18, root, m1] size facts gas state substate
        returnData)
      (Known CODE message 0x2298 [h, leafIndex1 d, add p 4580#256, pathWord1 A1, 11390#256,
        11445#256, PATH2, 5322#256, 262143#256, T, d, p, 11460#256, Pw, MASK18, root, m1] size
        facts (gas - 51) state substate returnData) := by
  iterate 16 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- After the middle path, the code calls the one-time key of the top layer. -/
theorem afterPath1 (hfork : .shapella ≤ fork) (hgas : 54 ≤ gas) :
    Hoare fork (Known CODE message 0x2c7e [n, 11445#256, PATH2, 5322#256, 262143#256, T, d, p,
        11460#256, Pw, MASK18, root, m1] size facts gas state substate returnData)
      (Known CODE message 0x19f1 [n, add p 4670#256, leafWord2 T d, 11445#256, PATH2, 5322#256,
        262143#256, T, d, p, 11460#256, Pw, MASK18, root, m1] size facts (gas - 54) state
        substate returnData) := by
  iterate 17 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- After the top one-time key, the code calls the path of the top layer. -/
theorem after2 (hfork : .shapella ≤ fork) (hgas : 39 ≤ gas) :
    Hoare fork (Known CODE message 0x2cb5 [h, PATH2, 5322#256, 262143#256, T, d, p, 11460#256, Pw,
        MASK18, root, m1] size facts gas state substate returnData)
      (Known CODE message 0x23f6 [h, leafIndex2 d, add p 5322#256, pathWord2 T, 11460#256, Pw,
        MASK18, root, m1] size facts (gas - 39) state substate returnData) := by
  iterate 12 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- After the top path, the code computes the word it returns. -/
theorem afterPath2 (hfork : .shapella ≤ fork) (hgas : 37 ≤ gas) :
    Hoare fork (Known CODE message 0x2cc4 [r, Pw, MASK18, root, m1] size facts gas
        state substate returnData)
      (Known CODE message 0x2cd3 [answerWord r Pw root m1] size facts (gas - 37) state substate
        returnData) := by
  iterate 13 sp_stepK
  exact Triple.of_imp fun _ h => h

end LeanSphincsFv
