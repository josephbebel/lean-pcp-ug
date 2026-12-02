import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Density bounds for the standard Gaussian on `ℝ`

Upper and lower bounds on the standard Gaussian density `gaussianPDFReal 0 1`, and the resulting
comparison `γ(s) ≤ |s| / √(2π)` of the Gaussian measure of a set with its Lebesgue measure, a
first step in anti-concentration arguments such as Carbery–Wright.
-/

namespace Gaussian

open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

section

local notation3 "γ₁" => (ProbabilityTheory.gaussianReal (0 : ℝ) (1 : NNReal))

/-- The standard Gaussian density is at most `1 / √(2π)`. -/
lemma gaussianPDFReal_std_le (x : ℝ) :
    ProbabilityTheory.gaussianPDFReal (0 : ℝ) (1 : NNReal) x ≤ 1 / Real.sqrt (2 * Real.pi) := by
  have h_exp : Real.exp (-(x ^ (2 : ℕ)) / 2) ≤ 1 := by
    have h_arg : (-(x ^ (2 : ℕ)) / 2 : ℝ) ≤ 0 := by
      have hx : (0 : ℝ) ≤ x ^ (2 : ℕ) := by
        simpa [pow_two] using sq_nonneg x
      have hneg : -(x ^ (2 : ℕ)) ≤ 0 := neg_nonpos.mpr hx
      exact div_nonpos_of_nonpos_of_nonneg hneg (by norm_num)
    simpa using (Real.exp_le_one_iff.mpr h_arg)
  have hconst : 0 ≤ (1 / Real.sqrt (2 * Real.pi) : ℝ) := by
    positivity
  have hmul :=
    mul_le_mul_of_nonneg_left h_exp hconst
  simpa [ProbabilityTheory.gaussianPDFReal, pow_two, mul_assoc, mul_left_comm, mul_comm,
    div_eq_mul_inv] using hmul

/-- On `[-R, R]` the standard Gaussian density is at least `e^(-R²/2) / √(2π)`. -/
lemma gaussianPDFReal_std_ge_of_abs_le {R x : ℝ} (hR : 0 ≤ R) (hx : |x| ≤ R) :
    (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(R ^ (2 : ℕ)) / 2) ≤
      ProbabilityTheory.gaussianPDFReal (0 : ℝ) (1 : NNReal) x := by
  have hx_sq : x ^ (2 : ℕ) ≤ R ^ (2 : ℕ) := by
    have hx' : |x| ≤ |R| := by
      simpa [abs_of_nonneg hR] using hx
    simpa [pow_two] using (sq_le_sq.2 hx')
  have h_arg : (-(R ^ (2 : ℕ)) / 2 : ℝ) ≤ (-(x ^ (2 : ℕ)) / 2 : ℝ) := by
    have hneg : (-(R ^ (2 : ℕ)) : ℝ) ≤ (-(x ^ (2 : ℕ)) : ℝ) := by
      exact neg_le_neg hx_sq
    exact (div_le_div_of_nonneg_right hneg (by norm_num))
  have h_exp : Real.exp (-(R ^ (2 : ℕ)) / 2) ≤ Real.exp (-(x ^ (2 : ℕ)) / 2) :=
    Real.exp_monotone h_arg
  have hconst : 0 ≤ (1 / Real.sqrt (2 * Real.pi) : ℝ) := by
    positivity
  have := mul_le_mul_of_nonneg_left h_exp hconst
  simpa [ProbabilityTheory.gaussianPDFReal, pow_two, mul_assoc, mul_left_comm, mul_comm,
    div_eq_mul_inv] using this

/-- If the standard Gaussian density is bounded by `M`, then `γ(s) ≤ M · |s|` for every set `s`. -/
lemma gaussianReal_le_of_pdfReal_le_const (s : Set ℝ) (M : ℝ)
    (hM : ∀ x, ProbabilityTheory.gaussianPDFReal (0 : ℝ) (1 : NNReal) x ≤ M) :
    γ₁ s ≤ ENNReal.ofReal M * volume s := by
  have hμ :
      γ₁ s = ∫⁻ x in s, ProbabilityTheory.gaussianPDF (0 : ℝ) (1 : NNReal) x := by
    simpa using
      (ProbabilityTheory.gaussianReal_apply (μ := (0 : ℝ)) (v := (1 : NNReal)) (by simp) s)
  rw [hμ]
  have hle :
      (∫⁻ x in s, ProbabilityTheory.gaussianPDF (0 : ℝ) (1 : NNReal) x) ≤
        ∫⁻ _x in s, ENNReal.ofReal M := by
    refine MeasureTheory.lintegral_mono_ae ?_
    refine (Filter.Eventually.of_forall fun x => ?_)
    simpa [ProbabilityTheory.gaussianPDF] using (ENNReal.ofReal_le_ofReal (hM x))
  simpa [MeasureTheory.lintegral_const, mul_assoc, mul_left_comm, mul_comm] using hle

/-- The standard Gaussian measure of a set `s ⊆ ℝ` is at most `|s| / √(2π)`. -/
lemma gaussianReal_le_volume_mul_pdfMax (s : Set ℝ) :
    γ₁ s ≤ ENNReal.ofReal (1 / Real.sqrt (2 * Real.pi)) * volume s := by
  refine gaussianReal_le_of_pdfReal_le_const (s := s) (M := (1 / Real.sqrt (2 * Real.pi))) ?_
  intro x
  exact gaussianPDFReal_std_le x

end

end
