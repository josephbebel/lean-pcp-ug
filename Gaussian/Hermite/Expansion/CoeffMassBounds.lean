import Gaussian.Hermite.Expansion.TruncationBounds
import Mathlib.Topology.Algebra.InfiniteSum.Order
open Finset

/-!
# Basic bounds for low- and high-degree Hermite coefficient mass

* `lowDegreeCoeffMass` and `highDegreeCoeffMass` are nonnegative;
* each is bounded by `‖f‖₂² = ∫ f² dγⁿ`, since by Parseval the two add up to `‖f‖₂²`.

The file also combines the lower and upper Hermite bounds on the noise stability
`𝔼_ρ[f(X) f(Y)]` into one two-sided statement.
-/

namespace Gaussian
namespace Hermite

open scoped BigOperators InnerProductSpace
open BigOperators Real MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

local notation3 "μg" => (gaussianPi n)

lemma lowDegreeCoeffMass_nonneg (d : ℕ) (f : (Fin n → ℝ) → ℝ) : 0 ≤ lowDegreeCoeffMass (n := n) d f := by
  refine tsum_nonneg ?_
  intro α
  by_cases hdeg : multiDegree (n := n) α ≤ d <;> simp only [hdeg, sq_nonneg, ↓reduceIte, Std.le_refl]

lemma highDegreeCoeffMass_nonneg (d : ℕ) (f : (Fin n → ℝ) → ℝ) : 0 ≤ highDegreeCoeffMass (n := n) d f := by
  refine tsum_nonneg ?_
  intro α
  by_cases hdeg : d < multiDegree (n := n) α <;> simp only [hdeg, sq_nonneg, ↓reduceIte, Std.le_refl]

lemma lowDegreeCoeffMass_le_integral (d : ℕ) (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 μg) :
    lowDegreeCoeffMass (n := n) d f ≤ ∫ x : Fin n → ℝ, (f x) ^ 2 ∂μg := by
  have hsplit := lowDegreeCoeffMass_add_highDegreeCoeffMass_eq_integral (n := n) (d := d) f hf
  have hhigh : 0 ≤ highDegreeCoeffMass (n := n) d f := highDegreeCoeffMass_nonneg (n := n) d f
  have : lowDegreeCoeffMass (n := n) d f ≤
      lowDegreeCoeffMass (n := n) d f + highDegreeCoeffMass (n := n) d f :=
    le_add_of_nonneg_right hhigh
  simpa only [ge_iff_le, hsplit] using this

lemma highDegreeCoeffMass_le_integral (d : ℕ) (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 μg) :
    highDegreeCoeffMass (n := n) d f ≤ ∫ x : Fin n → ℝ, (f x) ^ 2 ∂μg := by
  have hsplit := lowDegreeCoeffMass_add_highDegreeCoeffMass_eq_integral (n := n) (d := d) f hf
  have hlow : 0 ≤ lowDegreeCoeffMass (n := n) d f := lowDegreeCoeffMass_nonneg (n := n) d f
  have : highDegreeCoeffMass (n := n) d f ≤
      lowDegreeCoeffMass (n := n) d f + highDegreeCoeffMass (n := n) d f := by
    exact le_add_of_nonneg_left hlow
  simpa only [ge_iff_le, hsplit] using this

/-- Two-sided bound on noise stability: for `0 < ρ < 1` and `f ∈ L²(γⁿ)`, writing `L` and `H`
for the Hermite coefficient mass of degree `≤ d` and `> d`,
`ρ^d · L ≤ 𝔼_ρ[f(X) f(Y)] ≤ L + ρ^(d+1) · H`. -/
lemma rho_pow_mul_lowDegreeCoeffMass_le_gaussianExpectation_le_low_plus_tail
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1) (d : ℕ) (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 μg) :
    (ρ ^ d * lowDegreeCoeffMass (n := n) d f ≤ gaussianExpectation (n := n) ρ (fun x y => f x * f y)) ∧
      (gaussianExpectation (n := n) ρ (fun x y => f x * f y) ≤
        lowDegreeCoeffMass (n := n) d f + ρ ^ (d + 1) * highDegreeCoeffMass (n := n) d f) := by
  constructor
  · exact rho_pow_mul_lowDegreeCoeffMass_le_gaussianExpectation (n := n) ρ hρ d f hf
  · exact gaussianExpectation_le_low_plus_tail (n := n) ρ hρ d f hf

end
end Hermite
end Gaussian
