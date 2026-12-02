import PCP.HarshaSudan.Encoded.BooleanRule.FieldCode
import PCP.HarshaSudan.Encoded.BinaryField.FrontierArithmetic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.CharP.Two

/-! # One factor of a Lagrange denominator for the Boolean rule colors

The Lagrange delta `lagrangeDelta S s i` has the denominator `∏ u ∈ S.erase s, (s - u)`, a product
of differences of two color values in the field. `encodedColorDeltaFactor` computes one such
factor from the two 12-bit color codes, on input `wirePair lower (wirePair sCode uCode)`; in
characteristic two the difference is the coefficientwise XOR of the coefficient words. It is in
`FP`, and `encodedColorDeltaFactor_theorem` and `encodedColorDeltaFactor_proof` identify its value
for theorem and proof colors with the difference of their field embeddings. -/

namespace PCP.HarshaSudan
section

open BinaryPolynomial UniqueGames.DKKMS

/-- The coefficient word of `s - u` in `AdjoinRoot (modulus lower)`, where `s` and `u` are the
field values of the two color codes, on input `wirePair lower (wirePair sCode uCode)`. -/
def encodedColorDeltaFactor (z : List Bool) : List Bool :=
  let lower := wirePairPrefix z
  let codes := wirePairSuffix z
  let s := encodedColorFieldWord (wirePair lower (wirePairPrefix codes))
  let u := encodedColorFieldWord (wirePair lower (wirePairSuffix codes))
  Cslib.AffineDisperser.Li.polyAdd s u

/-- The output decodes to the difference of the field values of the two color codes, for every
modulus word and every wirePair of code words. -/
theorem encodedColorDeltaFactor_reflect (lower s u : List Bool) :
    AdjoinRoot.mk (modulus lower)
      (decode (encodedColorDeltaFactor (wirePair lower (wirePair s u)))) =
    AdjoinRoot.mk (modulus lower)
      (decode (encodedColorFieldWord (wirePair lower s))) -
    AdjoinRoot.mk (modulus lower)
      (decode (encodedColorFieldWord (wirePair lower u))) := by
  simp only [encodedColorDeltaFactor, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    decode_frontierPolyAdd]
  rw [← map_sub]
  rw [CharTwo.sub_eq_add]

/-- For theorem colors `s` and `u` (with `12 ≤ lower.length` and `2049 ≤ 2 ^ lower.length`), the
output is the difference of their field embeddings `booleanRuleTheoremFieldCode`, one factor of a
Lagrange denominator. -/
theorem encodedColorDeltaFactor_theorem (lower : List Bool)
    (he : 12 ≤ lower.length) (hcap : 2049 ≤ 2 ^ lower.length)
    (s u : BooleanRuleTheoremColor) :
    AdjoinRoot.mk (modulus lower)
      (decode (encodedColorDeltaFactor
        (wirePair lower (wirePair (Cslib.BitString.lowBits 12 (booleanRuleTheoremCode s))
          (Cslib.BitString.lowBits 12 (booleanRuleTheoremCode u)))))) =
    booleanRuleTheoremFieldCode (modulus lower) lower.length hcap s -
    booleanRuleTheoremFieldCode (modulus lower) lower.length hcap u := by
  have hs := encodedTheoremFieldWord lower he hcap s
  have hu := encodedTheoremFieldWord lower he hcap u
  rw [encodedColorDeltaFactor_reflect, hs, hu]
  rfl

/-- For proof colors `s` and `u`, the output is the difference of their field embeddings
`booleanRuleProofFieldCode`. -/
theorem encodedColorDeltaFactor_proof (lower : List Bool)
    (he : 12 ≤ lower.length) (hcap : 2049 ≤ 2 ^ lower.length)
    (s u : BooleanRuleProofColor) :
    AdjoinRoot.mk (modulus lower)
      (decode (encodedColorDeltaFactor
        (wirePair lower (wirePair (Cslib.BitString.lowBits 12 (booleanRuleProofCode s))
          (Cslib.BitString.lowBits 12 (booleanRuleProofCode u)))))) =
    booleanRuleProofFieldCode (modulus lower) lower.length hcap s -
    booleanRuleProofFieldCode (modulus lower) lower.length hcap u := by
  have hs := encodedProofFieldWord lower he hcap s
  have hu := encodedProofFieldWord lower he hcap u
  rw [encodedColorDeltaFactor_reflect, hs, hu]
  rfl

end
end PCP.HarshaSudan
