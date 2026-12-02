import Invariance.FKMW.CubeGaussian.Smooth

/-!
# `cubeMeanP` as an integral

`cubeMeanP n p g`, the weighted sum `∑ₓ g(x) ∏ᵢ (p or 1-p)`, is the integral of `g` against the
Bernoulli product measure `cubeBool n p` for `0 ≤ p ≤ 1`
(`Invariance.FKMW.SimilarSlices.cubeMeanP_eq_integral_cubeBool`, a restatement of
`CubeMeasure.integral_eq_cubeMeanP`).
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

namespace SimilarSlices
open Boolean

variable {n : ℕ}

noncomputable section

open CubeMeasure

/-- For `0 ≤ p ≤ 1`, `cubeMeanP n p g = ∫ g d(cubeBool n p)`, the integral against the
product Bernoulli measure. -/
lemma cubeMeanP_eq_integral_cubeBool (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (g : (Fin n → Bool) → ℝ) :
    cubeMeanP n p g = ∫ x, g x ∂(cubeBool n p) := by
  simpa using (CubeMeasure.integral_eq_cubeMeanP (n := n) (p := p) hp0 hp1 g).symm

end

end SimilarSlices

end Invariance.FKMW
