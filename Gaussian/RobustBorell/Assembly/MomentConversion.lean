import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Boolean.Polynomial.InfluenceBounds
import Gaussian.NoiseStability.BooleanBridge
import Gaussian.Borell.HalfspaceIndicator
import Gaussian.OU.ViaNoiseOp
import Gaussian.Borell.CrossingCore
import Gaussian.RobustBorell.Base.EnergyBound

/-!
# Moment conversion: `r`-moment to first moment via boundedness

For `0 < r < 1`, a bound on `E[Y^r]` does not in general bound `E[Y]`. In Section 6 of
Mossel–Neeman, *Robust optimality of Gaussian noise stability*, the relevant random variable (the
correlated gradient-difference energy) also satisfies a uniform bound `0 ≤ Y ≤ M`, which suffices.

For `0 ≤ Y ≤ M` and `0 < r < 1`, we have the pointwise inequality

`Y ≤ M^(1-r) * Y^r`,

obtained by normalizing `u := Y/M ∈ [0,1]` and using `u ≤ u^r`.  Integrating yields

`E[Y] ≤ M^(1-r) * E[Y^r]`.

The last lemma applies this to the correlated gradient energy of `v_t t f`, with
`M = (2 * k_t t)^2`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

/-! ## A boundedness-based moment conversion -/

/--
If `0 ≤ Y ≤ M` and `0 < r < 1`, then `E[Y] ≤ M^(1-r) * E[Y^r]`.

This is the basic pointwise inequality `Y ≤ M^(1-r) * Y^r`, integrated.
-/
lemma integral_le_mul_rpow_integral_of_bdd
    {α : Type*} [MeasurableSpace α] (μ : MeasureTheory.Measure α)
    [MeasureTheory.IsProbabilityMeasure μ]
    (Y : α → ℝ) (hY_meas : Measurable Y) (hY_nn : ∀ x, 0 ≤ Y x)
    (M : ℝ) (hM : 0 < M) (hY_bdd : ∀ x, Y x ≤ M)
    (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    ∫ x, Y x ∂μ ≤ (M ^ (1 - r)) * ∫ x, (Y x) ^ r ∂μ := by
  have hM0 : 0 ≤ M := hM.le
  have hr_le1 : r ≤ (1 : ℝ) := le_of_lt hr1
  have h_point : ∀ x, Y x ≤ (M ^ (1 - r)) * (Y x) ^ r := by
    intro x
    have hY0 : 0 ≤ Y x := hY_nn x
    have hYM : Y x ≤ M := hY_bdd x
    by_cases hYz : Y x = 0
    · -- `Y=0` reduces to nonnegativity of the RHS.
      have hM1r0 : 0 ≤ M ^ (1 - r) := Real.rpow_nonneg hM0 _
      have h0r0 : 0 ≤ (0 : ℝ) ^ r := Real.rpow_nonneg (by simp) _
      simpa [hYz] using (mul_nonneg hM1r0 h0r0)
    · have hYpos : 0 < Y x := lt_of_le_of_ne hY0 (Ne.symm hYz)
      set u : ℝ := (Y x) / M
      have hu_pos : 0 < u := by
        have : 0 < (Y x) / M := div_pos hYpos hM
        simpa [u] using this
      have hu_le1 : u ≤ 1 := by
        have : (Y x) / M ≤ M / M := div_le_div_of_nonneg_right hYM hM0
        simpa [u, div_self hM.ne'] using this
      have hu_pow : u ≤ u ^ r := by
        have : u ^ (1 : ℝ) ≤ u ^ r :=
          Real.rpow_le_rpow_of_exponent_ge hu_pos hu_le1 hr_le1
        simpa using this
      have hYu : Y x = M * u := by
        have hMne : M ≠ 0 := hM.ne'
        -- `M * (Y/M) = (M*Y)/M = Y`.
        have h' : M * u = Y x := by
          calc
            M * u = M * (Y x / M) := by simp [u]
            _ = (M * Y x) / M := by simp [mul_div_assoc]
            _ = Y x := by
                  simpa [mul_comm] using (mul_div_cancel_left₀ (Y x) hMne)
        simpa using h'.symm
      -- Convert `u ≤ u^r` into `Y ≤ M^(1-r) * Y^r`.
      have hmul : M * u ≤ M * (u ^ r) := mul_le_mul_of_nonneg_left hu_pow hM0
      have h1 : Y x ≤ M * (u ^ r) := by simpa [hYu] using hmul
      -- Rewrite `M * u^r = M^(1-r) * Y^r`.
      -- `u^r = (Y/M)^r = Y^r / M^r`.
      have hu_r : u ^ r = (Y x) ^ r / M ^ r := by
        have : (Y x / M) ^ r = (Y x) ^ r / M ^ r := by
          simpa using (Real.div_rpow hY0 hM0 r)
        simpa [u] using this
      calc
        Y x ≤ M * (u ^ r) := h1
        _ = M * ((Y x) ^ r / M ^ r) := by simp [hu_r]
        _ = (M ^ (1 - r)) * (Y x) ^ r := by
              have hMr_ne : M ^ r ≠ 0 := (Real.rpow_pos_of_pos hM r).ne'
              have hMsub : M ^ (1 - r) = M / M ^ r := by
                -- `M^(1-r) = M^1 / M^r = M / M^r`
                simpa [Real.rpow_one] using (Real.rpow_sub hM (1 : ℝ) r)
              have hmul' :
                  M * ((Y x) ^ r / M ^ r) = (M / M ^ r) * (Y x) ^ r := by
                -- Pure field algebra (treating `M^r` as a nonzero constant).
                field_simp [hMr_ne]
              simp [hMsub, hmul']

  have h_int_le :
      (∫ x, Y x ∂μ) ≤ ∫ x, (M ^ (1 - r)) * (Y x) ^ r ∂μ := by
    refine MeasureTheory.integral_mono_of_nonneg (μ := μ) ?_ ?_ ?_
    · exact Filter.Eventually.of_forall (fun x => hY_nn x)
    · -- integrability of the RHS: it is bounded by a constant since `Y^r ≤ M^r`.
      refine MeasureTheory.Integrable.of_bound (hf := ?_) (C := (M ^ (1 - r)) * (M ^ r)) ?_
      · have hYr_meas : Measurable fun x : α => (Y x) ^ r :=
          (Real.continuous_rpow_const (le_of_lt hr0)).measurable.comp hY_meas
        exact (measurable_const.mul hYr_meas).aestronglyMeasurable
      · refine Filter.Eventually.of_forall ?_
        intro x
        have hY0 : 0 ≤ Y x := hY_nn x
        have hYMr : (Y x) ^ r ≤ M ^ r := by
          -- For `0 ≤ Y ≤ M` and `0 < r`, rpow is monotone.
          exact Real.rpow_le_rpow hY0 (hY_bdd x) (le_of_lt hr0)
        have hM1r0 : 0 ≤ M ^ (1 - r) := Real.rpow_nonneg hM0 _
        have hYrr0 : 0 ≤ (Y x) ^ r := Real.rpow_nonneg hY0 _
        have h_le : (M ^ (1 - r)) * (Y x) ^ r ≤ (M ^ (1 - r)) * (M ^ r) :=
          mul_le_mul_of_nonneg_left hYMr hM1r0
        -- Convert to a bound on the norm (both factors are nonnegative).
        simpa [Real.norm_eq_abs, abs_mul, abs_of_nonneg hM1r0, abs_of_nonneg hYrr0] using h_le
    · exact Filter.Eventually.of_forall h_point

  -- Pull out the constant.
  calc
    (∫ x, Y x ∂μ) ≤ ∫ x, (M ^ (1 - r)) * (Y x) ^ r ∂μ := h_int_le
    _ = (M ^ (1 - r)) * ∫ x, (Y x) ^ r ∂μ := by
          simpa using (MeasureTheory.integral_const_mul (μ := μ) (M ^ (1 - r)) (fun x => (Y x) ^ r))

/-- Moment conversion for bounded random variables with small `r`-moment.

If `0 ≤ Y ≤ M` everywhere and `E[Y^r] ≤ ε` for some `0 < r < 1`, then
  `E[Y] ≤ M^(1-r) * ε`.

Section 6 uses this with the uniform bound on the correlated gradient energy.
-/
lemma expectation_le_of_rpow_moment_small_and_bounded
    {α : Type*} [MeasurableSpace α] {μ : MeasureTheory.Measure α}
    [MeasureTheory.IsProbabilityMeasure μ]
    (Y : α → ℝ) (hY_meas : Measurable Y) (hY_nn : ∀ x, 0 ≤ Y x)
    (M : ℝ) (hM : 0 < M) (hY_bdd : ∀ x, Y x ≤ M)
    (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (ε : ℝ)
    (h_moment : ∫ x, (Y x) ^ r ∂μ ≤ ε) :
    ∫ x, Y x ∂μ ≤ (M ^ (1 - r)) * ε := by
  have h_base :=
    integral_le_mul_rpow_integral_of_bdd (μ := μ) Y hY_meas hY_nn M hM hY_bdd r hr0 hr1
  have hM1r0 : 0 ≤ M ^ (1 - r) := Real.rpow_nonneg hM.le _
  calc
    (∫ x, Y x ∂μ) ≤ (M ^ (1 - r)) * ∫ x, (Y x) ^ r ∂μ := h_base
    _ ≤ (M ^ (1 - r)) * ε := by gcongr

/-! ## Application to correlated gradient energy -/

/-- Converts an `r`-moment bound on the correlated gradient energy into a first-moment bound.

For `0 < r < 1` and `f` smooth with values in `(0,1)` and polynomially growing gradient, if
  `E_ρ[(‖∇v(x) - ∇v(y)‖₂²)^r] ≤ ε`
for `v = v_t t f` and `ρ`-correlated Gaussians `x, y`, then
  `E_ρ[‖∇v(x) - ∇v(y)‖₂²] ≤ ((2 * k_t t)^2)^(1-r) * ε`.

The proof uses the pointwise bound `‖∇v(x) - ∇v(y)‖₂² ≤ (2 k_t t)²`
(`gradEnergy_v_t_le_four_mul_k_t_sq`) and `expectation_le_of_rpow_moment_small_and_bounded`.
-/
lemma correlated_gradient_energy_from_rpow_moment
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_smooth : ContDiff ℝ 2 f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ j y, ‖gradient' f y j‖ ≤ C * (1 + ‖y‖ ^ m))
    (t : ℝ) (ht : 0 < t)
    (hf_interior : ∀ x, ornsteinUhlenbeck' n t f x ∈ Set.Ioo 0 1)
    (hf_strict : ∀ x, 0 < f x ∧ f x < 1)
    (ρ : ℝ) (_hρ : 0 < ρ ∧ ρ < 1)
    (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (ε : ℝ)
    (h_rpow_moment :
      gaussianExpectation (n := n) ρ (fun x y =>
        (∑ i : Fin n, (gradient' (v_t t f) x i - gradient' (v_t t f) y i)^2)^r) ≤ ε) :
    gaussianExpectation (n := n) ρ (fun x y =>
      ∑ i : Fin n, (gradient' (v_t t f) x i - gradient' (v_t t f) y i)^2) ≤
        (((2 * k_t t) ^ 2) ^ (1 - r)) * ε := by
  classical
  -- Work on the bivariate product space defining `gaussianExpectation`.
  let μ : MeasureTheory.Measure (Fin n → ℝ × ℝ) :=
    MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)
  have : MeasureTheory.IsProbabilityMeasure μ := by
    infer_instance
  -- Abbreviate the correlated gradient energy.
  let Y : (Fin n → ℝ × ℝ) → ℝ :=
    fun xy => Gaussian.RobustBorell.gradEnergy (n := n) (v_t t f) (fun j => (xy j).1) (fun j => (xy j).2)
  have hY_meas : Measurable Y := by
    have hf_strict' : ∀ x, 0 < f x ∧ f x < 1 := hf_strict
    have hf_range' : ∀ x, 0 ≤ f x ∧ f x ≤ 1 := hf_range
    have h_grad_growth' :
        ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖ ^ m) := by
      rcases hf_grad_growth with ⟨C, m, hC, hm, hbd⟩
      refine ⟨C, m, hC, hm, ?_⟩
      intro i y; simpa using hbd i y
    simpa [Y, Gaussian.RobustBorell.gradEnergy] using
      measurable_gradEnergy_v_t_bivariate (n := n) (t := t) ht (f := f)
        (hf := hf_range') (hf_interior := hf_strict') (hf_smooth := hf_smooth)
        (hf_meas := hf_meas) (hf_grad_growth := h_grad_growth')
  have hY_nn : ∀ xy, 0 ≤ Y xy := by
    intro xy
    exact gradEnergy_nonneg (n := n) (v := v_t t f) (fun j => (xy j).1) (fun j => (xy j).2)

  -- Uniform bound `Y ≤ M`, with `M = (2 * k_t t)^2`.
  have hf_bound : ∀ x, f x ∈ Set.Icc 0 1 := fun x => ⟨(hf_range x).1, (hf_range x).2⟩
  let M : ℝ := (2 * k_t t) ^ 2
  have hM_pos : 0 < M := by
    have hk : 0 < (2 * k_t t) ^ 2 := by
      have : 0 < (2 * k_t t) := by nlinarith [k_t_pos t ht]
      simpa using pow_pos this 2
    simpa [M] using hk
  have hY_bdd : ∀ xy, Y xy ≤ M := by
    intro xy
    simpa [Y, Gaussian.RobustBorell.gradEnergy, M] using
      (gradEnergy_v_t_le_four_mul_k_t_sq (n := n) (t := t) ht (f := f)
        hf_smooth (fun x => ⟨(hf_range x).1, (hf_range x).2⟩)
        hf_grad_growth hf_interior (fun j => (xy j).1) (fun j => (xy j).2))

  -- Translate the moment hypothesis into `μ` and apply the boundedness conversion.
  have h_moment' : (∫ xy, (Y xy) ^ r ∂μ) ≤ ε := by
    simpa [gaussianExpectation, Y, Gaussian.RobustBorell.gradEnergy] using h_rpow_moment
  have h_exp' :
      (∫ xy, Y xy ∂μ) ≤ (M ^ (1 - r)) * ε :=
    expectation_le_of_rpow_moment_small_and_bounded (μ := μ) Y hY_meas hY_nn M hM_pos hY_bdd r hr0 hr1 ε h_moment'
  simpa [gaussianExpectation, Y, Gaussian.RobustBorell.gradEnergy, M] using h_exp'

end

end Gaussian.RobustBorell
