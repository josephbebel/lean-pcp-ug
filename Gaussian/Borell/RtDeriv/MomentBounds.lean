import Gaussian.Borell.RtDeriv.ArithmeticBounds

/-!
# Gaussian moment bounds for the Ornstein–Uhlenbeck path

A bound on the derivative of `Φ⁻¹` on `[ε, 1 - ε]`, preservation of `(0, 1)`-valued functions
by `P_t`, and integrability and expectation bounds for `‖ρy + σz‖^m` under the standard
Gaussian in `z`.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory OUParameterHelpers

variable {n r : ℕ}

open Classical

/-- The derivative of the Gaussian quantile function `Φ⁻¹` is bounded on `[ε, 1 - ε]` for
`0 < ε < 1/2`. -/
lemma stdNormalQuantile_deriv_bounded_on_interval (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1/2) :
    ∃ M : ℝ, 0 < M ∧ ∀ y : ℝ, ε ≤ y → y ≤ 1 - ε →
      ‖deriv stdNormalQuantile y‖ ≤ M := by
  -- `(Φ⁻¹)'(y) = √(2π) exp((Φ⁻¹(y))²/2)`, and `|Φ⁻¹(y)| ≤ |Φ⁻¹(ε)|` on `[ε, 1 - ε]` by
  -- monotonicity and `Φ⁻¹(1 - ε) = -Φ⁻¹(ε)`
  use Real.sqrt (2 * Real.pi) * Real.exp ((stdNormalQuantile ε)^2 / 2) + 1
  constructor
  · positivity
  · intro y hy_lo hy_hi
    have hε_lt1 : ε < 1 := by linarith
    have h1mε_pos : 0 < 1 - ε := by linarith
    have h1mε_lt1 : 1 - ε < 1 := by linarith
    have hy_pos : 0 < y := lt_of_lt_of_le hε hy_lo
    have hy_lt1 : y < 1 := lt_of_le_of_lt hy_hi h1mε_lt1
    rw [stdNormalQuantile_deriv_eq hy_pos hy_lt1]
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    have h_main : Real.sqrt (2 * Real.pi) * Real.exp ((stdNormalQuantile y)^2 / 2) ≤
                  Real.sqrt (2 * Real.pi) * Real.exp ((stdNormalQuantile ε)^2 / 2) := by
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      apply Real.exp_le_exp.mpr
      apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 2)
      have h_mono_lo : stdNormalQuantile ε ≤ stdNormalQuantile y :=
        stdNormalQuantile_monotone_on ε y hε hε_lt1 hy_pos hy_lt1 hy_lo
      have h_mono_hi : stdNormalQuantile y ≤ stdNormalQuantile (1 - ε) :=
        stdNormalQuantile_monotone_on y (1 - ε) hy_pos hy_lt1 h1mε_pos h1mε_lt1 hy_hi
      have h_symm : stdNormalQuantile (1 - ε) = -stdNormalQuantile ε :=
        stdNormalQuantile_one_sub ε hε hε_lt1
      rw [h_symm] at h_mono_hi
      have h_abs : |stdNormalQuantile y| ≤ |stdNormalQuantile ε| := by
        rw [abs_le]
        constructor
        · calc -|stdNormalQuantile ε| ≤ stdNormalQuantile ε := neg_abs_le _
            _ ≤ stdNormalQuantile y := h_mono_lo
        · calc stdNormalQuantile y ≤ -stdNormalQuantile ε := h_mono_hi
            _ ≤ |stdNormalQuantile ε| := neg_le_abs _
      calc (stdNormalQuantile y)^2 = |stdNormalQuantile y|^2 := (sq_abs _).symm
        _ ≤ |stdNormalQuantile ε|^2 := sq_le_sq' (by linarith [abs_nonneg (stdNormalQuantile y)]) h_abs
        _ = (stdNormalQuantile ε)^2 := sq_abs _
    linarith

/-- The Ornstein–Uhlenbeck semigroup maps measurable `(0, 1)`-valued functions to `(0, 1)`-valued
functions: if `0 < f(x) < 1` for all `x`, then `0 < P_t f(x) < 1` for all `x`. -/
lemma ornsteinUhlenbeck'_interior_preserving {n : ℕ} (_t : ℝ) (_ht : 0 < _t)
    (f : (Fin n → ℝ) → ℝ) (hf : ∀ x, 0 < f x ∧ f x < 1)
    (hf_meas : Measurable f) :
    ∀ x, 0 < ornsteinUhlenbeck' n _t f x ∧ ornsteinUhlenbeck' n _t f x < 1 := by
  intro x
  constructor
  · exact ornsteinUhlenbeck'_pos (fun y => (hf y).1) (fun y => le_of_lt (hf y).2) hf_meas
  · exact ornsteinUhlenbeck'_lt_one (fun y => (hf y).2) (fun y => le_of_lt (hf y).1) hf_meas

/-- For every `y`, `m ≥ 0`, `ρ ≤ 1` and `σ`, the function `z ↦ ‖ρy + σz‖^m` is integrable
against the standard Gaussian on `ℝⁿ`. It is dominated by
`2^m (|ρ| + |σ|)^m (‖y‖^m + ‖z‖^m)` and `polynomial_times_gaussian_integrable` applies; the bound
does not use `ρ ≤ 1`. -/
lemma polynomial_times_gaussian_integrable_norm_rpow (n : ℕ) (y : Fin n → ℝ) (m : ℝ)
    (hm : 0 ≤ m) (ρ σ : ℝ) (_hρ_le : ρ ≤ 1) :
    let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    let Y := fun z j => ρ * y j + σ * z j
    MeasureTheory.Integrable (fun z => ‖Y z‖^m) γn := by
  intro γn Y
  -- `‖ρy + σz‖^m ≤ 2^m (|ρ| + |σ|)^m (‖y‖^m + ‖z‖^m)`, a constant plus a Gaussian-integrable
  -- term
  have h_dom : ∀ z, ‖Y z‖^m ≤ (2 : ℝ)^m * ((|ρ| + |σ|)^m * ‖y‖^m + (|ρ| + |σ|)^m * ‖z‖^m) := by
    intro z
    have hY_bound : ‖Y z‖ ≤ (|ρ| + |σ|) * (‖y‖ + ‖z‖) := by
      calc ‖Y z‖ = ‖fun j => ρ * y j + σ * z j‖ := rfl
        _ ≤ ‖fun j => ρ * y j‖ + ‖fun j => σ * z j‖ := norm_add_le _ _
        _ ≤ |ρ| * ‖y‖ + |σ| * ‖z‖ := by
            apply add_le_add
            · rw [pi_norm_le_iff_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))]
              intro j; calc ‖ρ * y j‖ = |ρ| * ‖y j‖ := by simp [Real.norm_eq_abs]
                _ ≤ |ρ| * ‖y‖ := by gcongr; exact norm_le_pi_norm y j
            · rw [pi_norm_le_iff_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))]
              intro j; calc ‖σ * z j‖ = |σ| * ‖z j‖ := by simp [Real.norm_eq_abs]
                _ ≤ |σ| * ‖z‖ := by gcongr; exact norm_le_pi_norm z j
        _ ≤ (|ρ| + |σ|) * ‖y‖ + (|ρ| + |σ|) * ‖z‖ := by
            apply add_le_add
            · apply mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg _)) (norm_nonneg _)
            · apply mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg _)) (norm_nonneg _)
        _ = (|ρ| + |σ|) * (‖y‖ + ‖z‖) := by ring
    have hbase_nn : 0 ≤ (|ρ| + |σ|) * (‖y‖ + ‖z‖) := by positivity
    have h1 : ‖Y z‖^m ≤ ((|ρ| + |σ|) * (‖y‖ + ‖z‖))^m := Real.rpow_le_rpow (norm_nonneg _) hY_bound hm
    have h2 : ((|ρ| + |σ|) * (‖y‖ + ‖z‖))^m = (|ρ| + |σ|)^m * (‖y‖ + ‖z‖)^m := by
      rw [Real.mul_rpow (by positivity) (by positivity)]
    have h3 : (‖y‖ + ‖z‖)^m ≤ (2 : ℝ)^m * (‖y‖^m + ‖z‖^m) := by
      -- `(a + b)^m ≤ 2^m max(a, b)^m ≤ 2^m (a^m + b^m)` for `a, b ≥ 0`
      have hy_nn : 0 ≤ ‖y‖ := norm_nonneg _
      have hz_nn : 0 ≤ ‖z‖ := norm_nonneg _
      calc (‖y‖ + ‖z‖)^m
          ≤ (2 * max ‖y‖ ‖z‖)^m := by
              apply Real.rpow_le_rpow (by positivity) _ hm
              have : ‖y‖ ≤ max ‖y‖ ‖z‖ := le_max_left _ _
              have : ‖z‖ ≤ max ‖y‖ ‖z‖ := le_max_right _ _
              linarith
        _ = (2 : ℝ)^m * (max ‖y‖ ‖z‖)^m := by rw [Real.mul_rpow (by norm_num) (le_max_of_le_left hy_nn)]
        _ ≤ (2 : ℝ)^m * (‖y‖^m + ‖z‖^m) := by
            apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by norm_num) _)
            cases max_cases ‖y‖ ‖z‖ with
            | inl h => rw [h.1]; exact le_add_of_nonneg_right (Real.rpow_nonneg hz_nn _)
            | inr h => rw [h.1]; exact le_add_of_nonneg_left (Real.rpow_nonneg hy_nn _)
    calc ‖Y z‖^m ≤ (|ρ| + |σ|)^m * (‖y‖ + ‖z‖)^m := by rw [← h2]; exact h1
      _ ≤ (|ρ| + |σ|)^m * ((2 : ℝ)^m * (‖y‖^m + ‖z‖^m)) := by
          apply mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg (by positivity) _)
      _ = (2 : ℝ)^m * ((|ρ| + |σ|)^m * ‖y‖^m + (|ρ| + |σ|)^m * ‖z‖^m) := by ring
  have h_int_dom : MeasureTheory.Integrable
      (fun z => (2 : ℝ)^m * ((|ρ| + |σ|)^m * ‖y‖^m + (|ρ| + |σ|)^m * ‖z‖^m)) γn := by
    refine MeasureTheory.Integrable.const_mul
      (f := fun z : Fin n → ℝ => (|ρ| + |σ|)^m * ‖y‖^m + (|ρ| + |σ|)^m * ‖z‖^m)
      ?_ ((2 : ℝ)^m)
    refine MeasureTheory.Integrable.add
      (g := fun z : Fin n → ℝ => (|ρ| + |σ|)^m * ‖z‖^m) ?_ ?_
    · exact MeasureTheory.integrable_const _
    · refine MeasureTheory.Integrable.const_mul (f := fun z : Fin n → ℝ => ‖z‖^m)
        ?_ ((|ρ| + |σ|)^m)
      have h := polynomial_times_gaussian_integrable (n := n) 1 m hm
      simp only [one_mul] at h
      refine MeasureTheory.Integrable.mono (f := fun z : Fin n → ℝ => ‖z‖^m) h ?_ ?_
      · apply (continuous_norm.rpow_const (fun _ => Or.inr hm)).aestronglyMeasurable
      · filter_upwards with z
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        rw [Real.norm_of_nonneg (by positivity : 0 ≤ 1 + ‖z‖^m)]
        have h1 : ‖z‖^m ≤ 1 + ‖z‖^m := le_add_of_nonneg_left (by norm_num)
        exact h1
  refine MeasureTheory.Integrable.mono h_int_dom ?_ ?_
  · apply (continuous_norm.comp (by continuity : Continuous Y)).rpow_const
      (fun _ => Or.inr hm) |>.aestronglyMeasurable
  · filter_upwards with z
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    rw [Real.norm_of_nonneg (by positivity)]
    exact h_dom z

/-- For `|ρ|, |σ| ≤ 1` there is `K > 0`, depending on `m` and `n`, with
`E[1 + ‖ρy + σZ‖^m] ≤ K (1 + ‖y‖^m)` for `Z` standard Gaussian in `ℝⁿ`; the proof takes
`K = 1 + 2^m + 2^m (E‖Z‖^m + 1)`. -/
lemma gaussian_expectation_polynomial_bound {n : ℕ} (y : Fin n → ℝ) (m : ℝ)
    (hm : 0 ≤ m) (ρ σ : ℝ) (hρ : |ρ| ≤ 1) (hσ : |σ| ≤ 1) :
    let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    let Y := fun z j => ρ * y j + σ * z j
    ∃ K : ℝ, 0 < K ∧ ∫ z, (1 + ‖Y z‖^m) ∂γn ≤ K * (1 + ‖y‖^m) := by
  intro γn Y
  -- `‖ρy + σz‖ ≤ ‖y‖ + ‖z‖`
  have hY_bound : ∀ z, ‖Y z‖ ≤ ‖y‖ + ‖z‖ := fun z => by
    calc ‖Y z‖ = ‖fun j => ρ * y j + σ * z j‖ := rfl
      _ ≤ ‖fun j => ρ * y j‖ + ‖fun j => σ * z j‖ := norm_add_le _ _
      _ ≤ |ρ| * ‖y‖ + |σ| * ‖z‖ := by
          apply add_le_add
          · rw [pi_norm_le_iff_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))]
            intro j; calc ‖ρ * y j‖ = |ρ| * ‖y j‖ := by simp [Real.norm_eq_abs]
              _ ≤ |ρ| * ‖y‖ := by gcongr; exact norm_le_pi_norm y j
          · rw [pi_norm_le_iff_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))]
            intro j; calc ‖σ * z j‖ = |σ| * ‖z j‖ := by simp [Real.norm_eq_abs]
              _ ≤ |σ| * ‖z‖ := by gcongr; exact norm_le_pi_norm z j
      _ ≤ 1 * ‖y‖ + 1 * ‖z‖ := by gcongr
      _ = ‖y‖ + ‖z‖ := by ring

  -- `(‖y‖ + ‖z‖)^m ≤ 2^m (‖y‖^m + ‖z‖^m)`
  have hpow_bound : ∀ (z : Fin n → ℝ), (‖y‖ + ‖z‖)^m ≤ (2 : ℝ)^m * (‖y‖^m + ‖z‖^m) := fun z => by
    have hy_nn : 0 ≤ ‖y‖ := norm_nonneg _
    have hz_nn : 0 ≤ ‖z‖ := norm_nonneg _
    calc (‖y‖ + ‖z‖)^m
        ≤ (2 * max ‖y‖ ‖z‖)^m := by
            apply Real.rpow_le_rpow (by positivity) _ hm
            have : ‖y‖ ≤ max ‖y‖ ‖z‖ := le_max_left _ _
            have : ‖z‖ ≤ max ‖y‖ ‖z‖ := le_max_right _ _
            linarith
      _ = (2 : ℝ)^m * (max ‖y‖ ‖z‖)^m := by rw [Real.mul_rpow (by norm_num) (le_max_of_le_left hy_nn)]
      _ ≤ (2 : ℝ)^m * (‖y‖^m + ‖z‖^m) := by
          apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by norm_num) _)
          cases max_cases ‖y‖ ‖z‖ with
          | inl h => rw [h.1]; exact le_add_of_nonneg_right (Real.rpow_nonneg hz_nn _)
          | inr h => rw [h.1]; exact le_add_of_nonneg_left (Real.rpow_nonneg hy_nn _)

  have hYpow_bound : ∀ z, ‖Y z‖^m ≤ (2 : ℝ)^m * (‖y‖^m + ‖z‖^m) := fun z => by
    calc ‖Y z‖^m ≤ (‖y‖ + ‖z‖)^m := Real.rpow_le_rpow (norm_nonneg _) (hY_bound z) hm
      _ ≤ (2 : ℝ)^m * (‖y‖^m + ‖z‖^m) := hpow_bound z

  have h_int : MeasureTheory.Integrable (fun z => 1 + ‖Y z‖^m) γn := by
    apply MeasureTheory.Integrable.add (MeasureTheory.integrable_const 1)
    exact polynomial_times_gaussian_integrable_norm_rpow n y m hm ρ σ (abs_le.mp hρ).2

  have : MeasureTheory.IsProbabilityMeasure γn :=
    MeasureTheory.Measure.pi.instIsProbabilityMeasure (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  have h_prob : γn Set.univ = 1 := MeasureTheory.IsProbabilityMeasure.measure_univ

  -- the Gaussian moment `E‖Z‖^m` is finite
  have h_moment : ∃ K_m : ℝ, 0 < K_m ∧ ∫ z, ‖z‖^m ∂γn ≤ K_m := by
    have h := polynomial_times_gaussian_integrable (n := n) 1 m hm
    simp only [one_mul] at h
    have h_int' : MeasureTheory.Integrable (fun z : Fin n → ℝ => ‖z‖^m) γn := by
      refine h.mono ?_ ?_
      · exact (continuous_norm.rpow_const (fun _ => Or.inr hm)).aestronglyMeasurable
      · filter_upwards with z
        have hz_pow_nn : 0 ≤ ‖z‖^m := Real.rpow_nonneg (norm_nonneg z) m
        simp only [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
          Real.norm_of_nonneg (by linarith : 0 ≤ 1 + ‖z‖^m)]
        linarith
    use |∫ z, ‖z‖^m ∂γn| + 1
    constructor
    · positivity
    · have := abs_nonneg (∫ z, ‖z‖^m ∂γn)
      linarith [le_abs_self (∫ z, ‖z‖^m ∂γn)]

  obtain ⟨K_m, hK_m_pos, hK_m⟩ := h_moment

  have h2m_pos : 0 < (2 : ℝ)^m := Real.rpow_pos_of_pos (by norm_num) m

  -- `K = 1 + 2^m + 2^m K_m` with `K_m = E‖Z‖^m + 1`
  use 1 + (2 : ℝ)^m + (2 : ℝ)^m * K_m
  constructor
  · have h2m : (2 : ℝ)^m ≥ 1 := by
      calc (2 : ℝ)^m ≥ (1 : ℝ)^m := Real.rpow_le_rpow (by norm_num) (by norm_num) hm
        _ = 1 := Real.one_rpow m
    have h_prod_pos : 0 < (2 : ℝ)^m * K_m := mul_pos h2m_pos hK_m_pos
    linarith

  have h_Y_int : MeasureTheory.Integrable (fun z => ‖Y z‖^m) γn :=
    polynomial_times_gaussian_integrable_norm_rpow n y m hm ρ σ (abs_le.mp hρ).2

  have h_z_pow_int : MeasureTheory.Integrable (fun z : Fin n → ℝ => ‖z‖^m) γn := by
    refine (polynomial_times_gaussian_integrable 1 m hm).mono ?_ ?_
    · exact (continuous_norm.rpow_const (fun _ => Or.inr hm)).aestronglyMeasurable
    · filter_upwards with z
      have hz_pow_nn : 0 ≤ ‖z‖^m := Real.rpow_nonneg (norm_nonneg z) m
      simp only [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        Real.norm_of_nonneg (by linarith : 0 ≤ 1 + ‖z‖^m), one_mul]
      linarith

  have h_bound_int : MeasureTheory.Integrable (fun z => (2 : ℝ)^m * (‖y‖^m + ‖z‖^m)) γn := by
    apply MeasureTheory.Integrable.const_mul
    exact MeasureTheory.Integrable.add (MeasureTheory.integrable_const _) h_z_pow_int

  have h_split : ∫ z, (1 + ‖Y z‖^m) ∂γn = ∫ z, (1 : ℝ) ∂γn + ∫ z, ‖Y z‖^m ∂γn :=
    MeasureTheory.integral_add (MeasureTheory.integrable_const 1) h_Y_int

  have h_const_int : (∫ z, (1 : ℝ) ∂γn) ≤ 1 := by
    simp only [MeasureTheory.integral_const, smul_eq_mul]
    rw [MeasureTheory.Measure.real, h_prob, ENNReal.toReal_one]
    norm_num

  have h_Y_bound : ∫ z, ‖Y z‖^m ∂γn ≤ ∫ z, (2 : ℝ)^m * (‖y‖^m + ‖z‖^m) ∂γn :=
    MeasureTheory.integral_mono h_Y_int h_bound_int (fun z => hYpow_bound z)

  have h_const_mul : ∫ z, (2 : ℝ)^m * (‖y‖^m + ‖z‖^m) ∂γn = (2 : ℝ)^m * ∫ z, (‖y‖^m + ‖z‖^m) ∂γn :=
    integral_const_mul _ _

  have h_add_split : ∫ z, (‖y‖^m + ‖z‖^m) ∂γn = ∫ z, ‖y‖^m ∂γn + ∫ z, ‖z‖^m ∂γn :=
    MeasureTheory.integral_add (MeasureTheory.integrable_const _) h_z_pow_int

  have h_y_eq : ∫ z, ‖y‖^m ∂γn = ‖y‖^m := by
    simp only [MeasureTheory.integral_const, smul_eq_mul]
    rw [MeasureTheory.Measure.real, h_prob, ENNReal.toReal_one]
    ring

  calc ∫ z, (1 + ‖Y z‖^m) ∂γn
      = ∫ z, (1 : ℝ) ∂γn + ∫ z, ‖Y z‖^m ∂γn := h_split
    _ ≤ 1 + ∫ z, (2 : ℝ)^m * (‖y‖^m + ‖z‖^m) ∂γn := by linarith [h_const_int, h_Y_bound]
    _ = 1 + (2 : ℝ)^m * (∫ z, (‖y‖^m + ‖z‖^m) ∂γn) := by rw [h_const_mul]
    _ = 1 + (2 : ℝ)^m * (∫ z, ‖y‖^m ∂γn + ∫ z, ‖z‖^m ∂γn) := by rw [h_add_split]
    _ = 1 + (2 : ℝ)^m * (‖y‖^m + ∫ z, ‖z‖^m ∂γn) := by rw [h_y_eq]
    _ ≤ 1 + (2 : ℝ)^m * (‖y‖^m + K_m) := by
        have h_sum_le : ‖y‖^m + ∫ z, ‖z‖^m ∂γn ≤ ‖y‖^m + K_m := by
          have h := add_le_add_right hK_m (‖y‖^m)
          linarith
        have h_mul_le : (2 : ℝ)^m * (‖y‖^m + ∫ z, ‖z‖^m ∂γn) ≤ (2 : ℝ)^m * (‖y‖^m + K_m) :=
          mul_le_mul_of_nonneg_left h_sum_le h2m_pos.le
        linarith
    _ = 1 + (2 : ℝ)^m * ‖y‖^m + (2 : ℝ)^m * K_m := by ring
    _ ≤ (1 + (2 : ℝ)^m + (2 : ℝ)^m * K_m) * (1 + ‖y‖^m) := by
        have hy_nn : 0 ≤ ‖y‖^m := Real.rpow_nonneg (norm_nonneg _) _
        have h2m_nn : 0 ≤ (2 : ℝ)^m := h2m_pos.le
        have hKm_nn : 0 ≤ K_m := hK_m_pos.le
        have h_prod_nn : 0 ≤ (2 : ℝ)^m * K_m * ‖y‖^m := by positivity
        nlinarith [sq_nonneg ‖y‖, sq_nonneg ((2 : ℝ)^m), sq_nonneg K_m]

end Gaussian
