module

public import LeanSphincsFv.Wots.ChainDigits
public import LeanSphincsFv.Wots.ChainSpec

/-!
# The chain subroutine

- From 0x375, the code runs the chain from the digit of `d` to 15, and returns its end.
- Memory from 0 holds `P`, then the first 21 bytes of the address of the chain.
- The other facts lie apart from 0x27 to 0x48, which the subroutine writes.
-/

@[expose] public section

namespace LeanSphincsFv

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open leanSphincs

/-- The word that the chain subroutine returns, from the 39 bytes `A`, the digits and the value. -/
def chainWord (A : ByteArray) (d v : U256) : U256 :=
  ladder A (digit d) (15 - digit d) v

/-- The 18 high bytes of the word of the chain subroutine are the end of the scheme's chain. -/
theorem chainWord_bytes {A : ByteArray} {P : List UInt8} {layer tree leaf i : Nat}
    (hA : A.data.toList = P ++ (Spec.adrs layer tree Spec.CHAIN leaf i 0).take 21) (d v : U256) :
    (wordBytes (chainWord A d v)).data.toList.take 18 =
      run (Spec.chain P layer tree leaf i ((wordBytes v).data.toList.take 18) (digit d) 15) :=
  ladder_chain hA (by have := d.isLt; unfold digit; omega) v

variable {fork : Fork} {message : Message fork} {state : TransactionState} {substate : Substate}
  {returnData : ByteArray}

/-- **The chain subroutine.** It returns the end of the chain from `v` at the digit of `d`.

It pays the gas of that digit, at most the gas bound of a chain. -/
theorem chain (hfork : .shapella ≤ fork) {d v ret : U256} {rest : List U256} {size : Nat}
    {A : ByteArray} {F : List (Nat × ByteArray)} {gas : Nat}
    -- Memory from 0: 39 bytes.
    (hA : A.size = 0x27)
    -- The other facts lie apart from the bytes that the subroutine writes.
    (hF : ∀ f ∈ F, Apart 0x27 0x21 f = true) (hsize : 0x48 ≤ size)
    (hrest : rest.length ≤ 1000)
    (hret : isValidJumpDest (validJumpDestinations CODE) ret.toNat = true)
    (hgas : chainGas (digit d) ≤ gas) :
    Hoare fork (Known CODE message 0x375 (d :: v :: ret :: rest) size ((0, A) :: F) gas
        state substate returnData)
      (Known CODE message ret.toNat (chainWord A d v :: rest) size ((0, A) :: F)
        (gas - chainGas (digit d)) state substate returnData) :=
  chain_digit hfork hA hF hsize hrest hret hgas

end LeanSphincsFv
