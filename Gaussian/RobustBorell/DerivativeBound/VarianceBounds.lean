import Boolean.Polynomial.InfluenceBounds
import Gaussian.NoiseStability.BooleanBridge
import Gaussian.Borell.HalfspaceIndicator
import Gaussian.OU.ViaNoiseOp
import Gaussian.Borell.CrossingCore
import Mathlib.Probability.Moments.Variance
import Gaussian.Measure.Variance

namespace Gaussian.RobustBorell

open BigOperators Real _root_.MeasureTheory ProbabilityTheory
open scoped BigOperators _root_.MeasureTheory ProbabilityTheory

noncomputable section

/-!
# Elementary variance bounds for `[0,1]`-valued functions

The Gaussian variance of a `[0,1]`-valued function with mean `μ` is at most `μ (1-μ)`; this is
the variance bound used in the `D0^(...)` lower bound of
`Gaussian.RobustBorell.DerivativeBound.D0Pow`. It is derived from mathlib's
`ProbabilityTheory.variance_le_sub_mul_sub` (the Bhatia–Davis inequality).
-/

section

variable {n : ℕ}

/-- The standard Gaussian measure `γₙ` on `Fin n → ℝ`, as a product of `N(0,1)` factors. -/
private def γn (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => gaussianReal 0 1)

private lemma gaussianMean_eq_expectation (f : (Fin n → ℝ) → ℝ) :
    gaussianMean n f = (γn n)[f] := by
  simp [Gaussian.gaussianMean, _root_.gaussianMean, γn]

/-- For `0 ≤ f ≤ 1`, the Gaussian variance satisfies `Var(f) ≤ E[f] * (1 - E[f])`. -/
lemma gaussianVariance'_le_mean_mul_one_sub
    (f : (Fin n → ℝ) → ℝ) (hf_meas : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    gaussianVariance' n f ≤ gaussianMean n f * (1 - gaussianMean n f) := by
  classical
  have : IsProbabilityMeasure (γn n) := by
    simpa [γn] using
      (MeasureTheory.Measure.pi.instIsProbabilityMeasure (fun _ : Fin n => gaussianReal 0 1))
  have hvar_eq : gaussianVariance' n f = ProbabilityTheory.variance f (γn n) := by
    -- Expand both sides as the same integral `∫ (f - E[f])^2`.
    have hvar :
        ProbabilityTheory.variance f (γn n) =
          ∫ x, (f x - ∫ x, f x ∂(γn n)) ^ 2 ∂(γn n) := by
      simpa [ProbabilityTheory.variance] using
        (ProbabilityTheory.variance_eq_integral (μ := γn n) (X := f) hf_meas.aemeasurable)
    -- `gaussianVariance'` unfolds to the same integral.
    have hmean : gaussianMean n f = ∫ x, f x ∂(γn n) := by
      simp [Gaussian.gaussianMean, _root_.gaussianMean, γn]
    have hvar' : gaussianVariance' n f = ∫ x, (f x - ∫ x, f x ∂(γn n)) ^ 2 ∂(γn n) := by
      simp [gaussianVariance', _root_.gaussianMean, γn]
    rw [hvar', hvar]
  have hIcc : ∀ᵐ x ∂(γn n), f x ∈ Set.Icc (0 : ℝ) 1 := by
    refine ae_of_all _ (fun x => ?_)
    exact ⟨hf0 x, hf1 x⟩
  have hvar :
      ProbabilityTheory.variance f (γn n) ≤ (1 - (γn n)[f]) * ((γn n)[f] - 0) := by
    simpa [sub_zero, mul_comm, mul_left_comm, mul_assoc] using
      (ProbabilityTheory.variance_le_sub_mul_sub (μ := γn n) (X := f) (a := (0 : ℝ)) (b := (1 : ℝ))
        hIcc hf_meas.aemeasurable)
  -- Rewrite expectations back to `gaussianMean` and simplify.
  have : gaussianVariance' n f ≤ (1 - gaussianMean n f) * (gaussianMean n f) := by
    simpa [gaussianMean_eq_expectation, hvar_eq] using hvar
  -- Final normalization: `(1-μ)*μ = μ*(1-μ)`.
  simpa [mul_comm, mul_left_comm, mul_assoc, sub_eq_add_neg, mul_sub] using this

/-- `gaussianVariance'` is always nonnegative. -/
lemma gaussianVariance'_nonneg (f : (Fin n → ℝ) → ℝ) :
    0 ≤ gaussianVariance' n f := by
  classical
  simp only [gaussianVariance', _root_.gaussianMean]
  -- `E[(f - E[f])^2] ≥ 0`.
  refine MeasureTheory.integral_nonneg ?_
  intro x
  exact sq_nonneg _

end

end

end Gaussian.RobustBorell
