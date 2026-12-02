import Gaussian.RobustBorell.Poincare.AffineApprox
import Gaussian.RobustBorell.Halfspace.AffineOU
import Gaussian.Measure.Basic
import Gaussian.Hermite.Multi.Coeff
import Gaussian.Hermite.Multi.Index

/-!
# Affine approximations through `Φ` and smoothed halfspaces

This file contains two short lemmas for the one-function robust Borell theorem of Mossel–Neeman,
*Robust optimality of Gaussian noise stability*:

* `poincare_to_cdf_affineApprox` transfers an `L²` affine approximation of `v`, controlled by the
  correlated gradient energy, through `stdNormalCDF`;
* `stdNormalCDF_k_t_linear_eq_ornsteinUhlenbeck'_halfspace` identifies
  `x ↦ Φ(k_t(t)⟨a,x⟩+c)` as an Ornstein–Uhlenbeck-smoothed halfspace indicator `P_t 1_B` when
  `‖a‖₂ = 1`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

variable {n : ℕ}

noncomputable section

/-- If the correlated gradient energy `E_ρ[‖∇v(x) - ∇v(y)‖²]` is at most `η`, then
`‖Φ ∘ v - Φ ∘ ℓ‖₂ ≤ (2π)^(-1/2) · sqrt (1/(4(1-ρ))) · sqrt η`, where `ℓ` is the affine function
`affineOfExpectedGradient v` built from the expected gradient of `v`. -/
lemma poincare_to_cdf_affineApprox
    (v : (Fin n → ℝ) → ℝ)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (hvData : HermiteAffineData n v)
    (η : ℝ)
    (hgrad :
      gaussianExpectation (n := n) ρ (fun x y =>
          ∑ i : Fin n, (gradient' v x i - gradient' v y i) ^ 2) ≤ η) :
    gaussianL2Distance' n (fun x => stdNormalCDF (v x))
        (fun x => stdNormalCDF (affineOfExpectedGradient (n := n) v x)) ≤
      (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (1 / (4 * (1 - ρ))) * Real.sqrt η) := by
  exact
    gaussianL2Distance'_stdNormalCDF_affineOfExpectedGradient_le_of_gradEnergy (n := n)
      (v := v) (ρ := ρ) hρ hvData η hgrad

/-- For `t > 0`, a unit vector `a` and `c ∈ ℝ`, there is a halfspace
`B = {y | ⟪a, y⟫ ≥ b}` with `Φ(k_t(t)⟪a,x⟫ + c) = P_t 1_B(x)` for all `x`. -/
lemma stdNormalCDF_k_t_linear_eq_ornsteinUhlenbeck'_halfspace
    (t : ℝ) (ht : 0 < t)
    (a : Fin n → ℝ) (ha_norm : (∑ i : Fin n, (a i) ^ 2) = 1)
    (c : ℝ) :
    ∃ b : ℝ,
      let B : Set (Fin n → ℝ) := {y | ∑ i : Fin n, a i * y i ≥ b}
      (fun x : Fin n → ℝ => stdNormalCDF (k_t t * (∑ i : Fin n, a i * x i) + c)) =
        ornsteinUhlenbeck' n t (gaussianIndicator B) := by
  classical
  refine ⟨-c * Real.sqrt (1 - Real.exp (-2 * t)), ?_⟩
  intro B
  funext x
  simpa [B] using
    (ornsteinUhlenbeck'_gaussianIndicator_halfspace_eq_stdNormalCDF_affine_of_normalized
      (n := n) (t := t) ht a ha_norm c x).symm

end

end Gaussian.RobustBorell
