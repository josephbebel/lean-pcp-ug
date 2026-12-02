import PCP.HarshaSudan.Encoded.BinaryField.FrontierArithmetic
import UniqueGames.DKKMS.WirePair

/-!
# The exceptional row of the homogeneous successor

The homogeneous block successor `homogeneousBlockSucc α x b` of the Galois graph (used in the
reduction to AP′ in Harsha–Sudan, *Small PCPs with low query complexity*) has one exceptional entry,
`α² x₀ + b · α ℓ` with `ℓ` the last coordinate. `homogeneousLastWordProgram b` computes it on
coefficient words using Frontier field arithmetic, and `homogeneousLastWordProgram_reflect` identifies the result in
`GF(2)[X]/(lower)`.
-/

namespace PCP.HarshaSudan
section
namespace BinaryPolynomial

open Polynomial Cslib.AffineDisperser.Li UniqueGames.DKKMS

/-- The coefficient word of `α² x₀ + b · α ℓ` modulo `lower`, on input
`wirePair lower (wirePair alpha (wirePair x0 xlast))`. -/
def homogeneousLastWordProgram (b : Bool) (z : List Bool) : List Bool :=
  let lower := wirePairPrefix z
  let alpha := wirePairPrefix (wirePairSuffix z)
  let x0 := wirePairPrefix (wirePairSuffix (wirePairSuffix z))
  let xlast := wirePairSuffix (wirePairSuffix (wirePairSuffix z))
  let alphaSq := frontierGraphModularMul lower alpha alpha
  let first := frontierGraphModularMul lower alphaSq x0
  let second := if b then frontierGraphModularMul lower alpha xlast else []
  polyMod (polyAdd first second) (lower ++ [true])

theorem homogeneousLastWordProgram_length_le (b : Bool)
    (lower alpha x0 xlast : List Bool) :
    (homogeneousLastWordProgram b
      (wirePair lower (wirePair alpha (wirePair x0 xlast)))).length ≤ lower.length := by
  simp only [homogeneousLastWordProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair]
  exact frontierRemainder_length_le lower _

/-- In `GF(2)[X]/(lower)` the output is `α² x₀ + α ℓ` when `b` is true and `α² x₀` otherwise. -/
theorem homogeneousLastWordProgram_reflect (lower alpha x0 xlast : List Bool)
    (b : Bool) :
    AdjoinRoot.mk (modulus lower)
      (decode (homogeneousLastWordProgram b
        (wirePair lower (wirePair alpha (wirePair x0 xlast))))) =
      (AdjoinRoot.mk (modulus lower) (decode alpha)) ^ 2 *
        AdjoinRoot.mk (modulus lower) (decode x0) +
      (if b then AdjoinRoot.mk (modulus lower) (decode alpha) *
        AdjoinRoot.mk (modulus lower) (decode xlast) else 0) := by
  simp only [homogeneousLastWordProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    frontierRemainder_decode, mk_mod]
  rw [← frontierPolyOfBits_eq_decode, polyOfBits_polyAdd,
    frontierPolyOfBits_eq_decode, frontierPolyOfBits_eq_decode, map_add]
  rw [frontierGraphModularMul_reflect, frontierGraphModularMul_reflect]
  cases b
  · simp [decode]
    ring
  · simp only [ite_true, frontierGraphModularMul_reflect]
    ring


end BinaryPolynomial
end
end PCP.HarshaSudan
