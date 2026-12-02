import Gaussian.RobustBorell.Poincare.HermiteData
import Gaussian.RobustBorell.CdfAffine.Lipschitz
import Gaussian.Measure.Basic
import Gaussian.Hermite.Expansion.CoefficientBound
import Gaussian.Hermite.Multi.Coeff
import Gaussian.Hermite.Multi.Index

/-!
# Affine approximation from the correlated gradient energy

The Hermite/Poincaré part of Section 6.3 of Mossel–Neeman, *Robust optimality of Gaussian noise
stability*:

1. If the correlated gradient-difference energy `E_ρ[|∇v(X) - ∇v(Y)|²]` is at most `η`, then `v`
   is within `√(1/(4(1-ρ))) √η` in Gaussian `L²` of the affine function `x ↦ ⟨a,x⟩ + c`, where
   `a = E[∇v]` and `c = E[v]` (`affineOfExpectedGradient`).
2. Since `stdNormalCDF` is `(2π)^{-1/2}`-Lipschitz, the same bound times `(2π)^{-1/2}` holds after
   composing both functions with `stdNormalCDF`.

Identifying the result with a smoothed halfspace (matching the Ornstein–Uhlenbeck halfspace
formula and its slope normalization) is a separate step.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

variable {n : ℕ}

noncomputable section

/-- For `v` with `HermitePoincareData` and `0 < ρ < 1`, if
`E_ρ[|∇v(X) - ∇v(Y)|²] ≤ η`, then `‖v - affineOfExpectedGradient v‖₂ ≤ √(1/(4(1-ρ))) √η`. -/
lemma gaussianL2Distance'_affineOfExpectedGradient_le_of_gradEnergy
    (v : (Fin n → ℝ) → ℝ)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (hvData : HermitePoincareData n v)
    (η : ℝ)
    (hgrad :
      gaussianExpectation (n := n) ρ (fun x y =>
          ∑ i : Fin n, (gradient' v x i - gradient' v y i) ^ 2) ≤ η) :
    gaussianL2Distance' n v (affineOfExpectedGradient (n := n) v) ≤
      Real.sqrt (1 / (4 * (1 - ρ))) * Real.sqrt η := by
  classical
  -- `1/2 * (x + x) = x`.
  have hhalf : ∀ x : ℝ, (2 : ℝ)⁻¹ * (x + x) = x := by
    intro x
    ring

  -- Apply `poincare_gradient_correlated` with `w = v` and simplify the resulting `let`s.
  have hP0 :=
    (poincare_gradient_correlated (n := n) (v := v) (w := v) (ρ := ρ) hρ
      hvData.memLp hvData.memLp hvData.gradMemLp hvData.gradMemLp
      hvData.deg1 hvData.deg1 hvData.gradCoeff hvData.gradCoeff)
  -- Let `E` be the squared `L²`-error to the affine approximation.
  set E : ℝ :=
      expectedValue (n := n) (fun x => (v x - affineOfExpectedGradient (n := n) v x) ^ 2)

  have hP :
      E + E ≤
        (1 / (2 * (1 - ρ))) *
          gaussianExpectation (n := n) ρ (fun x y =>
            ∑ i : Fin n, (gradient' v x i - gradient' v y i) ^ 2) := by
    -- With `w = v`, the linear approximation in `poincare_gradient_correlated` is
    -- `x ↦ v x - affineOfExpectedGradient v x`.
    simpa [E, affineOfExpectedGradient, sub_eq_add_neg, Pi.smul_apply, Pi.add_apply, hhalf,
      add_assoc, add_left_comm, add_comm] using hP0

  have hE' :
      E ≤ (1 / (4 * (1 - ρ))) *
        gaussianExpectation (n := n) ρ (fun x y =>
          ∑ i : Fin n, (gradient' v x i - gradient' v y i) ^ 2) := by
    set G : ℝ :=
      gaussianExpectation (n := n) ρ (fun x y =>
        ∑ i : Fin n, (gradient' v x i - gradient' v y i) ^ 2)
    have hP' : 2 * E ≤ (1 / (2 * (1 - ρ))) * G := by
      simpa [G, two_mul, mul_assoc, add_assoc] using hP
    have h1mρ_pos : 0 < 1 - ρ := by linarith [hρ.2]
    have hscale0 : 0 ≤ (2 * (1 - ρ) : ℝ) := by nlinarith [h1mρ_pos]
    have hmul := mul_le_mul_of_nonneg_left hP' hscale0
    have hne : (2 * (1 - ρ) : ℝ) ≠ 0 := by nlinarith [h1mρ_pos]
    have hR : (2 * (1 - ρ)) * ((1 / (2 * (1 - ρ))) * G) = G := by
      have hne1 : (1 - ρ : ℝ) ≠ 0 := by nlinarith [h1mρ_pos]
      field_simp [hne1]
    have hmul1 :
        (1 - ρ) * (2 * (2 * E)) ≤ (1 - ρ) * ((1 - ρ)⁻¹ * G) := by
      simpa [mul_assoc, mul_left_comm, mul_comm, div_eq_mul_inv] using hmul
    have hL2 : (1 - ρ) * (2 * (2 * E)) = (1 - ρ) * (4 * E) := by ring
    have hR2 : (1 - ρ) * ((1 - ρ)⁻¹ * G) = G := by
      have hne1 : (1 - ρ : ℝ) ≠ 0 := by nlinarith [h1mρ_pos]
      simp [hne1]
    have hmul2 : (1 - ρ) * (4 * E) ≤ G := by
      simpa [hL2, hR2] using hmul1
    have hmul' : (4 * (1 - ρ)) * E ≤ G := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using hmul2
    have hden_pos : 0 < (4 * (1 - ρ) : ℝ) := by nlinarith [h1mρ_pos]
    have hdiv : E ≤ G / (4 * (1 - ρ)) := by
      refine (le_div_iff₀ hden_pos).2 ?_
      simpa [mul_assoc, mul_left_comm, mul_comm] using hmul'
    simpa [G, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hdiv

  have hC_nonneg : 0 ≤ (1 / (4 * (1 - ρ)) : ℝ) := by
    have h1mρ_pos : 0 < 1 - ρ := by linarith [hρ.2]
    have : 0 < 4 * (1 - ρ) := by nlinarith
    exact (one_div_pos.2 this).le

  have hE : E ≤ (1 / (4 * (1 - ρ))) * η := by
    exact le_trans hE' (mul_le_mul_of_nonneg_left hgrad hC_nonneg)

  -- Convert the bound on `E` into a bound on the `L²` distance by unfolding.
  have hsqrt_le : Real.sqrt E ≤ Real.sqrt ((1 / (4 * (1 - ρ))) * η) :=
    Real.sqrt_le_sqrt hE

  have hsqrt_mul :
      Real.sqrt ((1 / (4 * (1 - ρ))) * η) =
        Real.sqrt (1 / (4 * (1 - ρ))) * Real.sqrt η := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using (Real.sqrt_mul hC_nonneg η)

  -- `gaussianL2Distance'` uses the same Gaussian product measure as `expectedValue`.
  have hdist_eq :
      gaussianL2Distance' n v (affineOfExpectedGradient (n := n) v) = Real.sqrt E := by
    change
      Real.sqrt (∫ x, (v x - affineOfExpectedGradient (n := n) v x) ^ 2 ∂gaussianPi n) =
        Real.sqrt E
    rw [show E = gaussianMean n (fun x => (v x - affineOfExpectedGradient (n := n) v x) ^ 2) by
      rfl]
  calc
    gaussianL2Distance' n v (affineOfExpectedGradient (n := n) v) =
        Real.sqrt E := by simpa using hdist_eq
    _ ≤ Real.sqrt ((1 / (4 * (1 - ρ))) * η) := hsqrt_le
    _ = Real.sqrt (1 / (4 * (1 - ρ))) * Real.sqrt η := hsqrt_mul

/-- The bound of `gaussianL2Distance'_affineOfExpectedGradient_le_of_gradEnergy` after composing
with `stdNormalCDF`: `‖Φ ∘ v - Φ ∘ (affineOfExpectedGradient v)‖₂ ≤
(2π)^{-1/2} √(1/(4(1-ρ))) √η`. -/
lemma gaussianL2Distance'_stdNormalCDF_affineOfExpectedGradient_le_of_gradEnergy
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
  have hdist :
      gaussianL2Distance' n v (affineOfExpectedGradient (n := n) v) ≤
        Real.sqrt (1 / (4 * (1 - ρ))) * Real.sqrt η :=
    gaussianL2Distance'_affineOfExpectedGradient_le_of_gradEnergy (n := n)
      (v := v) (ρ := ρ) hρ hvData.toHermitePoincareData η hgrad
  -- Lipschitz transfer through `stdNormalCDF`.
  have h_aff_meas : Measurable (affineOfExpectedGradient (n := n) v) := by
    have : Measurable fun x : Fin n → ℝ => ∑ i : Fin n, x i * expectedGradient (n := n) v i :=
      Finset.measurable_sum Finset.univ (fun i _ => measurable_pi_apply i |>.mul measurable_const)
    change Measurable
      (fun x : Fin n → ℝ =>
        (∑ i : Fin n, x i * expectedGradient (n := n) v i) + expectedValue (n := n) v)
    exact this.add measurable_const
  have hcdf :=
    gaussianL2Distance'_stdNormalCDF_comp_le (n := n) (u := v) (v := affineOfExpectedGradient (n := n) v)
      hvData.measurable h_aff_meas hvData.affineResidualIntegrable
  have hc0 : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
    have : 0 < Real.sqrt (2 * Real.pi) := by
      apply Real.sqrt_pos.2
      positivity
    exact (inv_pos_of_pos this).le
  have : (Real.sqrt (2 * Real.pi))⁻¹ * gaussianL2Distance' n v (affineOfExpectedGradient (n := n) v) ≤
      (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (1 / (4 * (1 - ρ))) * Real.sqrt η) := by
    exact mul_le_mul_of_nonneg_left hdist hc0
  exact le_trans hcdf this

end
end Gaussian.RobustBorell
