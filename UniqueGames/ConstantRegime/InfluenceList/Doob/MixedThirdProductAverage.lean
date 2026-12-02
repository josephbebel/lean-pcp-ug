import UniqueGames.ConstantRegime.InfluenceList.Doob.MixedThirdPipeline
import Probability.FiniteMass.Product

/-!
# Product-space form of the local Doob mixed-third average

The tail-aware low/high decomposition is a product-space estimate: sample the
base noisy long-code pair and the active correlated coordinate pair, then apply
the finite mixed-third split to that single finite probability space.  This
file records the Fubini identity converting the nested fiber expression used by
the Doob pipeline into that product-space mixed moment.
-/

namespace UniqueGames.ConstantRegime
open Probability

open scoped BigOperators

noncomputable section

/-- Joint law of a noisy long-code base pair and the active coordinate pair. -/
def longCodeDoobFiberProductMass
    {q R : ℕ} [NeZero q] (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1) :
    FiniteProbabilityMass
      ((LongCodePoint q R × LongCodePoint q R) ×
        (LongCodeValue q × LongCodeValue q)) :=
  (longCodeNoisePairMass (q := q) (R := R) ρ hρ).prod
    (longCodeCoordPairMass (q := q) ρ hρ)

/-- Left Doob increment as a function on the product fiber law. -/
def longCodeDoobFiberProductLeftIncrement
    {q R : ℕ} [NeZero q] (k : ℕ) (hk : k < R)
    (F : LongCodeRealFunc q R) :
    ((LongCodePoint q R × LongCodePoint q R) ×
      (LongCodeValue q × LongCodeValue q)) → ℝ :=
  fun p =>
    longCodeDoobFiberIncrement
      (q := q) (R := R) k hk F p.1.1 p.2.1

/-- Right Doob increment as a function on the product fiber law. -/
def longCodeDoobFiberProductRightIncrement
    {q R : ℕ} [NeZero q] (k : ℕ) (hk : k < R)
    (G : LongCodeRealFunc q R) :
    ((LongCodePoint q R × LongCodePoint q R) ×
      (LongCodeValue q × LongCodeValue q)) → ℝ :=
  fun p =>
    longCodeDoobFiberIncrement
      (q := q) (R := R) k hk G p.1.2 p.2.2

/--
The nested average of local Doob mixed-third fiber moments is the mixed-third
moment of the two product-space increment functions.
-/
theorem longCodeDoobFiberMixedThird_avg_eq_productMixedThird
    {q R : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (k : ℕ) (hk : k < R)
    (F G : LongCodeRealFunc q R) :
    (longCodeNoisePairMass (q := q) (R := R) ρ hρ).avg
        (fun xy : LongCodePoint q R × LongCodePoint q R =>
          longCodeDoobFiberMixedThirdMoment
            (q := q) (R := R) ρ hρ k hk F G xy)
      =
    (longCodeDoobFiberProductMass (q := q) (R := R) ρ hρ).mixedThirdMoment
      (longCodeDoobFiberProductLeftIncrement
        (q := q) (R := R) k hk F)
      (longCodeDoobFiberProductRightIncrement
        (q := q) (R := R) k hk G) := by
  let outer := longCodeNoisePairMass (q := q) (R := R) ρ hρ
  let coord := longCodeCoordPairMass (q := q) ρ hρ
  change outer.avg
        (fun xy : LongCodePoint q R × LongCodePoint q R =>
          coord.mixedThirdMoment
            (fun ab : LongCodeValue q × LongCodeValue q =>
              longCodeDoobFiberIncrement
                (q := q) (R := R) k hk F xy.1 ab.1)
            (fun ab : LongCodeValue q × LongCodeValue q =>
              longCodeDoobFiberIncrement
                (q := q) (R := R) k hk G xy.2 ab.2))
      =
    (outer.prod coord).mixedThirdMoment
      (fun p : (LongCodePoint q R × LongCodePoint q R) ×
          (LongCodeValue q × LongCodeValue q) =>
        longCodeDoobFiberIncrement
          (q := q) (R := R) k hk F p.1.1 p.2.1)
      (fun p : (LongCodePoint q R × LongCodePoint q R) ×
          (LongCodeValue q × LongCodeValue q) =>
        longCodeDoobFiberIncrement
          (q := q) (R := R) k hk G p.1.2 p.2.2)
  unfold FiniteProbabilityMass.mixedThirdMoment
  exact
    (FiniteProbabilityMass.prod_avg outer coord
      (fun xy : LongCodePoint q R × LongCodePoint q R =>
        fun ab : LongCodeValue q × LongCodeValue q =>
          |longCodeDoobFiberIncrement
              (q := q) (R := R) k hk F xy.1 ab.1| ^ (2 : ℕ) *
              |longCodeDoobFiberIncrement
                (q := q) (R := R) k hk G xy.2 ab.2| +
            |longCodeDoobFiberIncrement
              (q := q) (R := R) k hk F xy.1 ab.1| *
              |longCodeDoobFiberIncrement
                (q := q) (R := R) k hk G xy.2 ab.2| ^ (2 : ℕ))).symm

end

end UniqueGames.ConstantRegime
