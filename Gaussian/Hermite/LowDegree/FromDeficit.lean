import Gaussian.Hermite.Expansion.DeficitBounds
import Gaussian.Hermite.Expansion.TruncationBounds
open Finset

/-!
# Low-degree coefficient mass from a small noise-stability deficit

From `low + high = ‖f‖₂²` and the bound `high ≤ δ / (1 - ρ^(d+1))` on the Hermite mass above
degree `d` in terms of the noise-stability deficit `δ`, the mass up to degree `d` is at least
`‖f‖₂² - δ / (1 - ρ^(d+1))` (`integral_sub_deficit_div_le_lowDegreeCoeffMass`).
-/

namespace Gaussian
namespace Hermite

open scoped BigOperators InnerProductSpace
open BigOperators Real MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

local notation3 "μg" => (gaussianPi n)

lemma lowDegreeCoeffMass_eq_integral_sub_high (d : ℕ) (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 μg) :
    lowDegreeCoeffMass (n := n) d f =
      (∫ x : Fin n → ℝ, (f x) ^ 2 ∂μg) - highDegreeCoeffMass (n := n) d f := by
  have hsplit := lowDegreeCoeffMass_add_highDegreeCoeffMass_eq_integral (n := n) (d := d) f hf
  have := congrArg (fun t => t - highDegreeCoeffMass (n := n) d f) hsplit
  simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using this

lemma integral_sub_lowDegreeCoeffMass_eq_high (d : ℕ) (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 μg) :
    (∫ x : Fin n → ℝ, (f x) ^ 2 ∂μg) - lowDegreeCoeffMass (n := n) d f =
      highDegreeCoeffMass (n := n) d f := by
  have hsplit := lowDegreeCoeffMass_add_highDegreeCoeffMass_eq_integral (n := n) (d := d) f hf
  have := congrArg (fun t => t - lowDegreeCoeffMass (n := n) d f) hsplit
  simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using this.symm

lemma integral_sub_lowDegreeCoeffMass_le_deficit_div (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (d : ℕ) (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 μg) :
    (∫ x : Fin n → ℝ, (f x) ^ 2 ∂μg) - lowDegreeCoeffMass (n := n) d f ≤
      noiseStabilityDeficit (n := n) ρ f / (1 - ρ ^ (d + 1)) := by
  -- LHS = highDegreeCoeffMass, then apply `highDegreeCoeffMass_le_deficit_div`.
  rw [integral_sub_lowDegreeCoeffMass_eq_high (n := n) (d := d) f hf]
  exact highDegreeCoeffMass_le_deficit_div (n := n) (ρ := ρ) hρ (d := d) f hf

/-- For `0 < ρ < 1` and `f ∈ L²(γⁿ)`, the Hermite mass of `f` up to degree `d` is at least
`‖f‖₂² - noiseStabilityDeficit ρ f / (1 - ρ^(d+1))`. -/
lemma integral_sub_deficit_div_le_lowDegreeCoeffMass (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (d : ℕ) (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 μg) :
    (∫ x : Fin n → ℝ, (f x) ^ 2 ∂μg) - (noiseStabilityDeficit (n := n) ρ f / (1 - ρ ^ (d + 1))) ≤
      lowDegreeCoeffMass (n := n) d f := by
  have hhigh := highDegreeCoeffMass_le_deficit_div (n := n) (ρ := ρ) hρ (d := d) f hf
  have hlow := lowDegreeCoeffMass_eq_integral_sub_high (n := n) (d := d) f hf
  -- From `high ≤ deficit_div`, we get `integral - deficit_div ≤ integral - high`.
  have hsub :
      (∫ x : Fin n → ℝ, (f x) ^ 2 ∂μg) - (noiseStabilityDeficit (n := n) ρ f / (1 - ρ ^ (d + 1))) ≤
        (∫ x : Fin n → ℝ, (f x) ^ 2 ∂μg) - highDegreeCoeffMass (n := n) d f := by
    have := neg_le_neg hhigh
    have := add_le_add_left this (∫ x : Fin n → ℝ, (f x) ^ 2 ∂μg)
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using this
  simpa [hlow] using hsub

end
end Hermite
end Gaussian
