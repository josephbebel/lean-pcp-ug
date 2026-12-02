import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Algebra.Order.Chebyshev
import Gaussian.IBP.Basic
import Gaussian.Calculus.Gradient.Basic
import Gaussian.Integrability.QuarterExp
import Gaussian.Linear.Resample
import Gaussian.Calculus.Arithmetic
import ForMathlib.Analysis.FunctionUpdateNorm
import Gaussian.IBP.PolyGrowth.Helpers
import Gaussian.IBP.PolyGrowth.IntegrabilityHelpers
import Gaussian.IBP.PolyGrowth.BoundHelpers
import Gaussian.IBP.PolyGrowth.Arithmetic
import Gaussian.IBP.PolyGrowth.SectionBounds

/-!
# One-dimensional Gaussian integration by parts under polynomial growth

`gaussianIBP_1d_poly`: Stein's identity `E[Z g(Z)] = E[g'(Z)]` for `Z ~ N(0,1)` when
`|g| + |g'| ≤ C (1 + |z|^m) exp(z²/4)` for some `C > 0` and real `m ≥ 0`.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

variable {n r : ℕ}

open Classical

set_option maxHeartbeats 1000000
/-- 1D Gaussian integration by parts with polynomial growth:

`E[Z * g(Z)] = E[g'(Z)]` for `Z ~ N(0,1)` provided `|g| + |g'|` is dominated by
`C * (1 + |z|^m) * exp(z^2/4)` with `C > 0` and `m ≥ 0`. -/
lemma gaussianIBP_1d_poly (g : ℝ → ℝ) (hg : Differentiable ℝ g)
    (hg_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ z, |g z| + |deriv g z| ≤ C * (1 + |z| ^ m) * Real.exp (z ^ 2 / 4)) :
    ∫ z, z * g z ∂(ProbabilityTheory.gaussianReal 0 1) =
    ∫ z, deriv g z ∂(ProbabilityTheory.gaussianReal 0 1) := by
  -- Convert to density form
  let φ := ProbabilityTheory.gaussianPDFReal 0 1
  have h_lhs_density :
      ∫ z, z * g z ∂(ProbabilityTheory.gaussianReal 0 1) = ∫ z, (z * g z) * φ z := by
    rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero]
    congr 1
    funext z
    simp only [smul_eq_mul, mul_comm, mul_assoc, φ]
  have h_rhs_density :
      ∫ z, deriv g z ∂(ProbabilityTheory.gaussianReal 0 1) = ∫ z, deriv g z * φ z := by
    rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero]
    congr 1
    funext z
    simp only [smul_eq_mul, mul_comm, φ]
  rw [h_lhs_density, h_rhs_density]

  have h_phi_deriv : ∀ z, deriv φ z = -z * φ z := by
    intro z
    exact deriv_gaussianPDFReal_standard z

  have h_product_deriv :
      ∀ z, deriv (fun z => g z * φ z) z = deriv g z * φ z + g z * deriv φ z := by
    intro z
    have hg_diff : DifferentiableAt ℝ g z := hg.differentiableAt
    have hφ_diff : DifferentiableAt ℝ φ z := differentiableAt_gaussianPDFReal_standard z
    -- product rule
    change deriv (g * φ) z = deriv g z * φ z + g z * deriv φ z
    exact deriv_mul hg_diff hφ_diff

  obtain ⟨C, m, hC_pos, hm_nn, hC_bound⟩ := hg_growth
  have hC_nonneg : 0 ≤ C := le_of_lt hC_pos

  -- Integrability of `deriv g * φ`
  have h_integrable_deriv : Integrable (fun z => deriv g z * φ z) volume := by
    have h_dom : Integrable (fun z : ℝ => C * (1 + |z| ^ m) * Real.exp (-(1 / 4) * z ^ 2)) :=
      integrable_const_mul_one_add_abs_rpow_mul_exp C m hm_nn
    have h_meas : AEStronglyMeasurable (fun z => deriv g z * φ z) volume :=
      (aestronglyMeasurable_deriv g volume).mul
        (ProbabilityTheory.stronglyMeasurable_gaussianPDFReal 0 1).aestronglyMeasurable
    refine Integrable.mono' h_dom h_meas ?_
    filter_upwards with z
    have hφ_bound : |φ z| ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z ^ 2 / 2)) :=
      abs_gaussianPDFReal_le z
    have h_deriv_bound : |deriv g z| ≤ C * (1 + |z| ^ m) * Real.exp (z ^ 2 / 4) :=
      deriv_bound_of_sum_bound (hC_bound z)
    have h_inv_le_one : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := inv_sqrt_two_pi_le_one
    have h_exp_mul := exp_quarter_mul_exp_neg_half z
    calc ‖deriv g z * φ z‖ = |deriv g z * φ z| := by simp [Real.norm_eq_abs]
      _ = |deriv g z| * |φ z| := abs_mul _ _
      _ ≤ (C * (1 + |z| ^ m) * Real.exp (z ^ 2 / 4)) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z ^ 2 / 2))) := by
          gcongr
      _ ≤ (C * (1 + |z| ^ m) * Real.exp (z ^ 2 / 4)) * Real.exp (-(z ^ 2 / 2)) := by
          have hA : 0 ≤ C * (1 + |z| ^ m) * Real.exp (z ^ 2 / 4) := by
            apply mul_nonneg; apply mul_nonneg hC_nonneg
            · exact one_add_rpow_abs_nonneg z m
            · exact (Real.exp_pos _).le
          have hB : 0 ≤ Real.exp (-(z ^ 2 / 2)) := (Real.exp_pos _).le
          calc _ = (C * (1 + |z| ^ m) * Real.exp (z ^ 2 / 4)) * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z ^ 2 / 2)) := by ring
            _ ≤ (C * (1 + |z| ^ m) * Real.exp (z ^ 2 / 4)) * 1 * Real.exp (-(z ^ 2 / 2)) := by
                apply mul_le_mul_of_nonneg_right; apply mul_le_mul_of_nonneg_left h_inv_le_one hA; exact hB
            _ = _ := by ring
      _ = C * (1 + |z| ^ m) * Real.exp (-(1 / 4) * z ^ 2) := by rw [← h_exp_mul]; ring

  -- Integrability of `z * g * φ`
  have h_integrable_zg : Integrable (fun z => z * g z * φ z) volume := by
    have h_dom : Integrable (fun z : ℝ => C * (1 + |z|) * (1 + |z| ^ m) * Real.exp (-(1 / 4) * z ^ 2)) :=
      integrable_const_mul_one_add_abs_mul_one_add_abs_rpow_mul_exp C m hm_nn
    have h_meas : AEStronglyMeasurable (fun z => z * g z * φ z) volume :=
      ((aestronglyMeasurable_id).mul hg.continuous.aestronglyMeasurable).mul
        (ProbabilityTheory.stronglyMeasurable_gaussianPDFReal 0 1).aestronglyMeasurable
    refine Integrable.mono' h_dom h_meas ?_
    filter_upwards with z
    have hφ_bound : |φ z| ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z ^ 2 / 2)) :=
      abs_gaussianPDFReal_le z
    have h_g_bound : |g z| ≤ C * (1 + |z| ^ m) * Real.exp (z ^ 2 / 4) :=
      g_bound_of_sum_bound (hC_bound z)
    have h_inv_le_one : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := inv_sqrt_two_pi_le_one
    have h_exp_mul := exp_quarter_mul_exp_neg_half z
    calc ‖z * g z * φ z‖ = |z * g z * φ z| := by simp [Real.norm_eq_abs]
      _ = |z| * |g z| * |φ z| := by simp only [abs_mul]
      _ ≤ |z| * (C * (1 + |z| ^ m) * Real.exp (z ^ 2 / 4)) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z ^ 2 / 2))) := by
          gcongr
      _ ≤ |z| * (C * (1 + |z| ^ m) * Real.exp (z ^ 2 / 4)) * Real.exp (-(z ^ 2 / 2)) := by
          have hA : 0 ≤ |z| * (C * (1 + |z| ^ m) * Real.exp (z ^ 2 / 4)) := by
            apply mul_nonneg (abs_nonneg z); apply mul_nonneg; apply mul_nonneg hC_nonneg
            · exact one_add_rpow_abs_nonneg z m
            · exact (Real.exp_pos _).le
          have hB : 0 ≤ Real.exp (-(z ^ 2 / 2)) := (Real.exp_pos _).le
          calc _ = |z| * (C * (1 + |z| ^ m) * Real.exp (z ^ 2 / 4)) * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z ^ 2 / 2)) := by ring
            _ ≤ |z| * (C * (1 + |z| ^ m) * Real.exp (z ^ 2 / 4)) * 1 * Real.exp (-(z ^ 2 / 2)) := by
                apply mul_le_mul_of_nonneg_right; apply mul_le_mul_of_nonneg_left h_inv_le_one hA; exact hB
            _ = _ := by ring
      _ = |z| * C * (1 + |z| ^ m) * Real.exp (-(1 / 4) * z ^ 2) := by rw [← h_exp_mul]; ring
      _ ≤ C * (1 + |z|) * (1 + |z| ^ m) * Real.exp (-(1 / 4) * z ^ 2) := by
          have h1 : |z| ≤ 1 + |z| := abs_le_one_add_abs z
          have h2 : 0 ≤ C * (1 + |z| ^ m) * Real.exp (-(1 / 4) * z ^ 2) := by
            apply mul_nonneg (mul_nonneg hC_nonneg (one_add_rpow_abs_nonneg z m)) (Real.exp_pos _).le
          calc |z| * C * (1 + |z| ^ m) * Real.exp (-(1 / 4) * z ^ 2)
              = |z| * (C * (1 + |z| ^ m) * Real.exp (-(1 / 4) * z ^ 2)) := by ring
            _ ≤ (1 + |z|) * (C * (1 + |z| ^ m) * Real.exp (-(1 / 4) * z ^ 2)) := by
                apply mul_le_mul_of_nonneg_right h1 h2
            _ = C * (1 + |z|) * (1 + |z| ^ m) * Real.exp (-(1 / 4) * z ^ 2) := by ring

  -- `∫ (g φ)' = 0` on `ℝ`, since `g φ` and its derivative are both integrable
  have h_integral_deriv_zero : ∫ z, deriv (fun z => g z * φ z) z = 0 := by
    simp_rw [h_product_deriv]
    refine MeasureTheory.integral_eq_zero_of_hasDerivAt_of_integrable
      (f := fun z => g z * φ z)
      (f' := fun z => deriv g z * φ z + g z * deriv φ z) ?_ ?_ ?_
    · intro z
      have hg_at := (hg.differentiableAt (x := z)).hasDerivAt
      have hφ_diff : DifferentiableAt ℝ φ z := differentiableAt_gaussianPDFReal_standard z
      exact hg_at.mul hφ_diff.hasDerivAt
    · -- integrable derivative: dominate by
      -- `4C (1 + |z|²) (1 + |z|^m) exp(-z²/4)`.
      have h_dom :
          Integrable (fun z : ℝ => 4 * C * (1 + |z| ^ 2) * (1 + |z| ^ m) * Real.exp (-(1 / 4) * z ^ 2)) :=
        integrable_const_mul_one_add_sq_mul_one_add_rpow_mul_exp (4 * C) m hm_nn
      -- Now dominate each term of `f'` using the growth hypothesis and `|φ z| ≤ const * exp(-z^2/2)`
      have h_meas : AEStronglyMeasurable (fun z => deriv g z * φ z + g z * deriv φ z) volume := by
        have h1 : AEStronglyMeasurable (fun z => deriv g z * φ z) volume := by
          refine (aestronglyMeasurable_deriv g volume).mul ?_
          exact (ProbabilityTheory.stronglyMeasurable_gaussianPDFReal 0 1).aestronglyMeasurable
        have h2 : AEStronglyMeasurable (fun z => g z * deriv φ z) volume := by
          refine hg.continuous.aestronglyMeasurable.mul ?_
          -- `deriv φ` is measurable
          have : deriv φ = fun z => -z * φ z := by funext z; exact h_phi_deriv z
          rw [this]
          refine (aestronglyMeasurable_id.neg.mul ?_)
          exact (ProbabilityTheory.stronglyMeasurable_gaussianPDFReal 0 1).aestronglyMeasurable
        exact h1.add h2
      refine Integrable.mono' h_dom h_meas ?_
      filter_upwards with z
      -- Pointwise estimate
      have hφ_bound : |φ z| ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z ^ 2 / 2)) :=
        abs_gaussianPDFReal_le z
      have hφ'_bound : |deriv φ z| ≤ |z| * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z ^ 2 / 2)) := by
        rw [h_phi_deriv z]
        simp only [abs_mul, abs_neg]
        calc |z| * |φ z| ≤ |z| * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z ^ 2 / 2))) := by
              apply mul_le_mul_of_nonneg_left hφ_bound (abs_nonneg z)
          _ = |z| * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z ^ 2 / 2)) := by ring
      have h_g_bound : |g z| ≤ C * (1 + |z| ^ m) * Real.exp (z ^ 2 / 4) :=
        g_bound_of_sum_bound (hC_bound z)
      have h_g'_bound : |deriv g z| ≤ C * (1 + |z| ^ m) * Real.exp (z ^ 2 / 4) :=
        deriv_bound_of_sum_bound (hC_bound z)
      have h_inv_le_one : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := inv_sqrt_two_pi_le_one
      have h_exp_mul := exp_quarter_mul_exp_neg_half z
      -- bound `|deriv g z * φ z| + |g z * deriv φ z|`
      -- exp(z²/4) * exp(-z²/2) = exp(-z²/4)
      have hm_pos : 0 ≤ 1 + |z| ^ m := one_add_rpow_abs_nonneg z m
      have hA : 0 ≤ C * (1 + |z| ^ m) := mul_nonneg hC_nonneg hm_pos
      have hA' : 0 ≤ C * (1 + |z| ^ m) * Real.exp (z ^ 2 / 4) :=
        mul_nonneg hA (Real.exp_pos _).le
      have hexp_neg : 0 ≤ Real.exp (-(z ^ 2 / 2)) := (Real.exp_pos _).le
      -- First term: |deriv g z| * |φ z|
      have h_term1 : |deriv g z| * |φ z| ≤ C * (1 + |z| ^ m) * Real.exp (-(1 / 4) * z ^ 2) := by
        calc |deriv g z| * |φ z|
            ≤ (C * (1 + |z| ^ m) * Real.exp (z ^ 2 / 4)) *
              ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z ^ 2 / 2))) := by
              apply mul_le_mul h_g'_bound hφ_bound (abs_nonneg _) hA'
          _ ≤ (C * (1 + |z| ^ m) * Real.exp (z ^ 2 / 4)) * Real.exp (-(z ^ 2 / 2)) := by
              apply mul_le_mul_of_nonneg_left _ hA'
              calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z ^ 2 / 2))
                  ≤ 1 * Real.exp (-(z ^ 2 / 2)) := by
                    apply mul_le_mul_of_nonneg_right h_inv_le_one hexp_neg
                _ = Real.exp (-(z ^ 2 / 2)) := one_mul _
          _ = C * (1 + |z| ^ m) * (Real.exp (z ^ 2 / 4) * Real.exp (-(z ^ 2 / 2))) := by ring
          _ = C * (1 + |z| ^ m) * Real.exp (-(1 / 4) * z ^ 2) := by rw [h_exp_mul]
      -- Second term: |g z| * |deriv φ z|
      have h_term2 : |g z| * |deriv φ z| ≤ |z| * C * (1 + |z| ^ m) * Real.exp (-(1 / 4) * z ^ 2) := by
        calc |g z| * |deriv φ z|
            ≤ (C * (1 + |z| ^ m) * Real.exp (z ^ 2 / 4)) *
              (|z| * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z ^ 2 / 2))) := by
              apply mul_le_mul h_g_bound hφ'_bound (abs_nonneg _) hA'
          _ ≤ (C * (1 + |z| ^ m) * Real.exp (z ^ 2 / 4)) * (|z| * Real.exp (-(z ^ 2 / 2))) := by
              apply mul_le_mul_of_nonneg_left _ hA'
              calc |z| * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z ^ 2 / 2))
                  ≤ |z| * 1 * Real.exp (-(z ^ 2 / 2)) := by
                    gcongr
                _ = |z| * Real.exp (-(z ^ 2 / 2)) := by ring
          _ = |z| * (C * (1 + |z| ^ m) * (Real.exp (z ^ 2 / 4) * Real.exp (-(z ^ 2 / 2)))) := by ring
          _ = |z| * (C * (1 + |z| ^ m) * Real.exp (-(1 / 4) * z ^ 2)) := by rw [h_exp_mul]
          _ = |z| * C * (1 + |z| ^ m) * Real.exp (-(1 / 4) * z ^ 2) := by ring
      have h_term1' : |deriv g z * φ z| ≤ C * (1 + |z| ^ m) * Real.exp (-(1 / 4) * z ^ 2) := by
        simp only [abs_mul]; exact h_term1
      have h_term2' : |g z * deriv φ z| ≤ |z| * C * (1 + |z| ^ m) * Real.exp (-(1 / 4) * z ^ 2) := by
        simp only [abs_mul]; exact h_term2
      exact deriv_g_phi_norm_bound _ _ hC_nonneg hm_pos h_term1' h_term2'
    · -- integrable `f`
      -- `g z * φ z` dominated by `C (1 + |z|^m) exp(-z²/4)`
      have h_dom :
          Integrable (fun z : ℝ => C * (1 + |z| ^ m) * Real.exp (-(1 / 4) * z ^ 2)) :=
        integrable_const_mul_one_add_abs_rpow_mul_exp C m hm_nn
      have h_meas : AEStronglyMeasurable (fun z => g z * φ z) volume := by
        exact hg.continuous.aestronglyMeasurable.mul
          (ProbabilityTheory.stronglyMeasurable_gaussianPDFReal 0 1).aestronglyMeasurable
      refine Integrable.mono' h_dom h_meas ?_
      filter_upwards with z
      have hφ_bound : |φ z| ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z ^ 2 / 2)) :=
        abs_gaussianPDFReal_le z
      have h_g_bound : |g z| ≤ C * (1 + |z| ^ m) * Real.exp (z ^ 2 / 4) :=
        g_bound_of_sum_bound (hC_bound z)
      have h_inv_le_one : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := inv_sqrt_two_pi_le_one
      have h_exp_mul := exp_quarter_mul_exp_neg_half z
      exact g_mul_phi_norm_bound hC_nonneg hφ_bound h_g_bound h_inv_le_one h_exp_mul

  -- Rewrite using `deriv φ = -z * φ` and rearrange
  have h_phi_simp : ∀ z, deriv g z * φ z + g z * deriv φ z = deriv g z * φ z - z * g z * φ z := by
    intro z
    rw [h_phi_deriv z]
    ring
  have h_int_sum : ∫ z, (deriv g z * φ z + g z * deriv φ z) = 0 := by
    have h_eq : (fun z => deriv (fun z => g z * φ z) z) = (fun z => deriv g z * φ z + g z * deriv φ z) := by
      funext z; exact h_product_deriv z
    rw [← h_eq]; exact h_integral_deriv_zero
  -- `∫ (g' φ - z g φ) = 0`
  have h_int_diff : ∫ z, (deriv g z * φ z - z * g z * φ z) = 0 := by
    have h_eq : (fun z => deriv g z * φ z + g z * deriv φ z) = (fun z => deriv g z * φ z - z * g z * φ z) := by
      funext z; exact h_phi_simp z
    rw [← h_eq]; exact h_int_sum
  -- Split the integral of the difference, using integrability of both terms.
  have h_eq : ∫ z, z * g z * φ z = ∫ z, deriv g z * φ z := by
    have h_sub : ∫ z, (deriv g z * φ z - z * g z * φ z) =
        (∫ z, deriv g z * φ z) - ∫ z, z * g z * φ z :=
      MeasureTheory.integral_sub h_integrable_deriv h_integrable_zg
    rw [h_sub] at h_int_diff
    linarith
  exact h_eq


end Gaussian
