import Gaussian.RobustBorell.Slope.PoincareBridge

/-!
# Variance identity for the gradient

For `v` with square-integrable partial derivatives under the standard Gaussian measure `γⁿ`,

`E[‖∇v‖₂²] - ‖E[∇v]‖₂² = ∑ᵢ E[(∂ᵢ v - E[∂ᵢ v])²]`.

This is the coordinatewise variance formula. It is used in Section 6 ("Optimal dependence on
`ρ`") of Mossel–Neeman, *Robust optimality of Gaussian noise stability*, to relate bounds on
`E[‖∇v‖²]` to the concentration of `∇v` around its mean.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

/-- The expected squared gradient norm of `v` under `γⁿ`. -/
def expectedGradientSqNorm (v : (Fin n → ℝ) → ℝ) : ℝ :=
  ∫ x, ∑ i : Fin n, (gradient' v x i) ^ 2 ∂(gaussianPi n)

/-- If every partial derivative `∂ᵢ v` is in `L²(γⁿ)`, then
`E[‖∇v‖₂²] - ‖E[∇v]‖₂² = ∑ᵢ E[(∂ᵢ v - E[∂ᵢ v])²]`. -/
lemma expectedGradientSqNorm_sub_slopeNorm_sq_eq_sum_integral_sq_sub
    (v : (Fin n → ℝ) → ℝ)
    (hv_L2 : ∀ i, MeasureTheory.MemLp (fun x => gradient' v x i) 2 (gaussianPi n)) :
    expectedGradientSqNorm (n := n) v -
        slopeNorm (n := n) (expectedGradient (n := n) v) ^ 2 =
      ∑ i : Fin n, ∫ x, (gradient' v x i - expectedGradient (n := n) v i) ^ 2 ∂(gaussianPi n) := by
  classical
  let μ : MeasureTheory.Measure (Fin n → ℝ) := gaussianPi n
  have h_int_sq :
      ∀ i : Fin n, MeasureTheory.Integrable (fun x : Fin n → ℝ => (gradient' v x i) ^ 2) μ := fun i =>
        (hv_L2 i).integrable_sq
  -- Rewrite `expectedGradientSqNorm` as a finite sum of integrals.
  have hE_sq :
      expectedGradientSqNorm (n := n) v =
        ∑ i : Fin n, ∫ x, (gradient' v x i) ^ 2 ∂μ := by
    simp [expectedGradientSqNorm, μ, MeasureTheory.integral_finsetSum, h_int_sq]
  -- Rewrite `slopeNorm (expectedGradient v)^2` as `∑ (E[∂ᵢ v])^2`.
  have hE_norm :
      slopeNorm (n := n) (expectedGradient (n := n) v) ^ 2 =
        ∑ i : Fin n, (expectedGradient (n := n) v i) ^ 2 := by
    have hnonneg :
        0 ≤ ∑ i : Fin n, (expectedGradient (n := n) v i) ^ 2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    -- `slopeNorm g = sqrt (∑ gᵢ^2)` so squaring removes the `sqrt`.
    simpa [slopeNorm] using (Real.sq_sqrt hnonneg)
  -- Coordinate-wise variance identity under the integral.
  have hVar_i :
      ∀ i : Fin n,
        (∫ x, (gradient' v x i - expectedGradient (n := n) v i) ^ 2 ∂μ) =
          (∫ x, (gradient' v x i) ^ 2 ∂μ) - (expectedGradient (n := n) v i) ^ 2 := by
    intro i
    have h_int_grad : MeasureTheory.Integrable (fun x : Fin n → ℝ => gradient' v x i) μ := by
      -- `L²` implies `L¹` under a probability measure.
      haveI : MeasureTheory.IsFiniteMeasure μ := by
        haveI : MeasureTheory.IsProbabilityMeasure μ := by
          simpa [μ] using (inferInstance : MeasureTheory.IsProbabilityMeasure (gaussianPi n))
        infer_instance
      exact (MeasureTheory.MemLp.integrable (q := (2 : ENNReal)) (hq1 := by norm_num) (hv_L2 i))
    haveI : MeasureTheory.IsProbabilityMeasure μ := by
      simpa [μ] using (inferInstance : MeasureTheory.IsProbabilityMeasure (gaussianPi n))
    have hsq_ae :
        (fun x : Fin n → ℝ => (gradient' v x i - expectedGradient (n := n) v i) ^ 2) =ᵐ[μ]
          fun x => (gradient' v x i) ^ 2 - (2 * expectedGradient (n := n) v i) * (gradient' v x i) +
            (expectedGradient (n := n) v i) ^ 2 := by
      refine Filter.Eventually.of_forall ?_
      intro x
      ring
    have h_int_mul :
        MeasureTheory.Integrable (fun x : Fin n → ℝ =>
          (2 * expectedGradient (n := n) v i) * (gradient' v x i)) μ :=
      (h_int_grad.const_mul (2 * expectedGradient (n := n) v i))
    have h_int1 :
        MeasureTheory.Integrable (fun x : Fin n → ℝ =>
          (gradient' v x i) ^ 2 - (2 * expectedGradient (n := n) v i) * (gradient' v x i)) μ :=
      (h_int_sq i).sub h_int_mul
    calc
      (∫ x, (gradient' v x i - expectedGradient (n := n) v i) ^ 2 ∂μ)
          = ∫ x, (gradient' v x i) ^ 2 - (2 * expectedGradient (n := n) v i) * (gradient' v x i) +
              (expectedGradient (n := n) v i) ^ 2 ∂μ := by
                exact MeasureTheory.integral_congr_ae hsq_ae
      _ = (∫ x, (gradient' v x i) ^ 2 - (2 * expectedGradient (n := n) v i) * (gradient' v x i) ∂μ) +
            (expectedGradient (n := n) v i) ^ 2 := by
            simpa using
              (MeasureTheory.integral_add h_int1
                (MeasureTheory.integrable_const ((expectedGradient (n := n) v i) ^ 2)))
      _ = ((∫ x, (gradient' v x i) ^ 2 ∂μ) -
              ∫ x, (2 * expectedGradient (n := n) v i) * (gradient' v x i) ∂μ) +
            (expectedGradient (n := n) v i) ^ 2 := by
            simpa using (MeasureTheory.integral_sub (h_int_sq i) h_int_mul)
      _ = ((∫ x, (gradient' v x i) ^ 2 ∂μ) -
              (2 * expectedGradient (n := n) v i) * (∫ x, gradient' v x i ∂μ)) +
            (expectedGradient (n := n) v i) ^ 2 := by
            simpa [mul_assoc] using
              (MeasureTheory.integral_const_mul (μ := μ)
                (2 * expectedGradient (n := n) v i) (fun x : Fin n → ℝ => gradient' v x i))
      _ = ((∫ x, (gradient' v x i) ^ 2 ∂μ) -
              (2 * expectedGradient (n := n) v i) * (expectedGradient (n := n) v i)) +
            (expectedGradient (n := n) v i) ^ 2 := by
            have hmean :
                (∫ x, gradient' v x i ∂μ) = expectedGradient (n := n) v i := by
              simp [expectedGradient, _root_.gaussianMean, μ, _root_.gaussianPi]
            rw [hmean]
      _ = (∫ x, (gradient' v x i) ^ 2 ∂μ) - (expectedGradient (n := n) v i) ^ 2 := by
            ring
  -- Sum over `i`.
  calc
    expectedGradientSqNorm (n := n) v - slopeNorm (n := n) (expectedGradient (n := n) v) ^ 2
        = (∑ i : Fin n, ∫ x, (gradient' v x i) ^ 2 ∂μ) -
            (∑ i : Fin n, (expectedGradient (n := n) v i) ^ 2) := by
            simp [hE_sq, hE_norm]
    _ = ∑ i : Fin n, ((∫ x, (gradient' v x i) ^ 2 ∂μ) - (expectedGradient (n := n) v i) ^ 2) := by
            simp [Finset.sum_sub_distrib]
    _ = ∑ i : Fin n, ∫ x, (gradient' v x i - expectedGradient (n := n) v i) ^ 2 ∂μ := by
            refine Finset.sum_congr rfl ?_
            intro i _hi
            simp [hVar_i i]

end

end Gaussian.RobustBorell
