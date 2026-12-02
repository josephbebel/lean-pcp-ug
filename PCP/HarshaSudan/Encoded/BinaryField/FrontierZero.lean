import PCP.HarshaSudan.BinaryField.Polynomial
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

namespace PCP.HarshaSudan.BinaryPolynomial

/-- The zero test: `[true]` if every bit of `z` is `false`, and `[false]` otherwise
(`zeroProgram_eq`). -/
def zeroProgram (z : List Bool) : List Bool :=
  [isZero z]

theorem zeroProgram_eq (z : List Bool) : zeroProgram z = [isZero z] := rfl

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem isZero_computableInPolyTime : ComputableInPolyTime isZero encBits encBool :=
  bitsAllWithInput (test := fun (_ : List Bool) b => !b)
    (id' (encIn := encBits)) (bool_not.comp (snd encBits encBool))

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem zeroProgram_computableInPolyTime : ComputableInPolyTime zeroProgram encBits encBits := by
  have hsingleton : ComputableInPolyTime (fun b : Bool => [b]) encBool encBits :=
    (id' (encIn := encBool)).of_enc_eq (fun _ => rfl)
  exact hsingleton.comp isZero_computableInPolyTime

end PCP.HarshaSudan.BinaryPolynomial
