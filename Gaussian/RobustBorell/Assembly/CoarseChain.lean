import Gaussian.Measure.Range01.Affine
import Gaussian.RobustBorell.Base.Constants
import Gaussian.OU.Regularization.Main
import Gaussian.RobustBorell.NearOpt.Coarse
import Gaussian.RobustBorell.Base.RegularizationFacts
import Gaussian.RobustBorell.Base.HalfspaceIndicatorFacts
import Gaussian.RobustBorell.Base.L1Triangle

/-!
# Robust Borell inequality for one function: a coarse bound

This file assembles a coarse form of Section 6 of Mossel–Neeman, *Robust optimality of Gaussian
noise stability*, from `Gaussian.RobustBorell.Coarse.regular_near_opt_to_time_reversal_input`:
for a `[0,1]`-valued `f` there are `C > 0` and a half-space `{⟪a, x⟫ ≥ b}` whose indicator is
within `C · (δ / √(1-ρ))^(1/4)` of `f` in `L¹`. The constant `C` is chosen after `f`, `ρ` and `δ`,
so these statements give no uniform rate; the paper's bound is proved elsewhere in the component
(`Gaussian.RobustBorell.robust_gaussian_stability_1_func`), and nothing there uses this file.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

variable {n : ℕ}

/-! ## Coarse bound for regular functions -/

/-- For measurable `f` with values in `[0,1]`, `0 < ρ < 1` and `δ > 0`, there are `C > 0` and
`a, b` with `‖f - 1_{⟪a,x⟫ ≥ b}‖₁ ≤ C · (δ / √(1-ρ))^(1/4)`. No near-optimality hypothesis is
assumed, and `C` depends on `f`, `ρ` and `δ`. -/
lemma robust_gaussian_stability_1_func_regular_coarse
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ (C : ℝ), 0 < C ∧
      ∃ (a : Fin n → ℝ) (b : ℝ),
        gaussianL1Distance' n f (gaussianHalfspaceIndicator' n a b) ≤
          C * (δ / (1 - ρ).sqrt) ^ (1 / 4 : ℝ) := by
  classical
  have hδ0 : 0 ≤ δ := le_of_lt hδ

  obtain ⟨t, a, b, η, ht, hη0, hη1, hη_deficit, hδ1_meas, hδ2_meas, hδ2_int⟩ :=
    Coarse.regular_near_opt_to_time_reversal_input (n := n)
      (f := f) hf_meas hf_range
      (ρ := ρ) (hρ := hρ) (δ := δ) (hδ := hδ)

  obtain ⟨C0, hC0, hclose⟩ :=
    time_reversal_finish_of_integral_perlevel_l2Dist (n := n)
      (f := f) hf_meas hf_range a b t ht η hδ1_meas hδ2_meas hδ2_int

  have hD0 : 0 ≤ (Real.exp (2 * t) - 1) ^ ((1 : ℝ) / 4) := by
    have : 0 ≤ Real.exp (2 * t) - 1 := by
      have ht' : 0 ≤ 2 * t := by nlinarith [le_of_lt ht]
      have : 1 ≤ Real.exp (2 * t) := Real.one_le_exp ht'
      linarith
    exact Real.rpow_nonneg this _

  have hmax_le :
      max η ((Real.exp (2 * t) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt η) ≤
        max (1 : ℝ) ((Real.exp (2 * t) - 1) ^ ((1 : ℝ) / 4)) * Real.sqrt η := by
    simpa [mul_assoc] using
      max_eta_Dsqrt_le_mul_sqrt (D := (Real.exp (2 * t) - 1) ^ ((1 : ℝ) / 4)) (η := η) hη0 hη1

  have h_absorb :
      ∃ C1 : ℝ, 0 < C1 ∧
        (max (1 : ℝ) ((Real.exp (2 * t) - 1) ^ ((1 : ℝ) / 4)) * Real.sqrt η) ≤
          C1 * (δ / (1 - ρ).sqrt) ^ (1 / 4 : ℝ) := by
    obtain ⟨K, hK, hη_le⟩ := hη_deficit
    let D : ℝ := (Real.exp (2 * t) - 1) ^ ((1 : ℝ) / 4)
    have hD1 : (1 : ℝ) ≤ max (1 : ℝ) D := le_max_left _ _
    have hmax0 : 0 ≤ max (1 : ℝ) D := le_trans (by norm_num) hD1

    have hsqrtη :
        Real.sqrt η ≤ Real.sqrt K * (δ / (1 - ρ).sqrt) ^ (1/4 : ℝ) :=
      sqrt_eta_le_of_deficit (ρ := ρ) (δ := δ) (η := η) (K := K)
        hρ hδ hK hη_le

    have hmain :
        max (1 : ℝ) D * Real.sqrt η ≤
          (max (1 : ℝ) D * Real.sqrt K) * (δ / (1 - ρ).sqrt) ^ (1/4 : ℝ) := by
      have :
          max (1 : ℝ) D * Real.sqrt η ≤
            max (1 : ℝ) D * (Real.sqrt K * (δ / (1 - ρ).sqrt) ^ (1/4 : ℝ)) := by
        exact mul_le_mul_of_nonneg_left hsqrtη hmax0
      simpa [mul_assoc, mul_left_comm, mul_comm] using this

    let C1 : ℝ := max (1 : ℝ) D * Real.sqrt K
    refine ⟨C1, ?_, ?_⟩
    · have hmax_pos : 0 < max (1 : ℝ) D := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
      have hsqrtK_pos : 0 < Real.sqrt K := (Real.sqrt_pos).2 hK
      exact mul_pos hmax_pos hsqrtK_pos
    · simpa [C1, D] using hmain

  obtain ⟨C1, hC1, hC1_bound⟩ := h_absorb
  refine ⟨C0 * C1, mul_pos hC0 hC1, a, b, ?_⟩
  have :
      gaussianL1Distance' n f (gaussianHalfspaceIndicator' n a b) ≤
        (C0 * max η ((Real.exp (2 * t) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt η)) := hclose
  calc
    gaussianL1Distance' n f (gaussianHalfspaceIndicator' n a b)
        ≤ C0 * max η ((Real.exp (2 * t) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt η) := this
    _ ≤ C0 * (max (1 : ℝ) ((Real.exp (2 * t) - 1) ^ ((1 : ℝ) / 4)) * Real.sqrt η) := by
      exact mul_le_mul_of_nonneg_left hmax_le (le_of_lt hC0)
    _ ≤ C0 * (C1 * (δ / (1 - ρ).sqrt) ^ (1 / 4 : ℝ)) := by
      exact mul_le_mul_of_nonneg_left hC1_bound (le_of_lt hC0)
    _ = (C0 * C1) * (δ / (1 - ρ).sqrt) ^ (1 / 4 : ℝ) := by ring

/-! ## Arithmetic lemmas for `robust_gaussian_stability_1_func_regularize_coarse` -/

/-- `coef * x + C0 * two_pow * x ≤ (coef + C0 * two_pow + 1) * x` for `x ≥ 0`. -/
lemma h_absorb_nlinarith_aux
    (x coef C0 two_pow : ℝ)
    (hx_nn : 0 ≤ x) :
    coef * x + C0 * two_pow * x ≤ (coef + C0 * two_pow + 1) * x := by
  have h3 : 0 ≤ 1 * x := by nlinarith
  calc coef * x + C0 * two_pow * x
      ≤ coef * x + C0 * two_pow * x + 1 * x := by linarith
    _ = (coef + C0 * two_pow + 1) * x := by ring

/-- For `0 < ε < 1/2` and `0 < μ < 1`, the regularized mean `ε + (1 - 2ε) μ` is positive. -/
lemma μ_reg_pos_of_bounds (ε μ : ℝ)
    (hε_pos : 0 < ε) (hε_lt : ε < 1/2)
    (hμ_pos : 0 < μ) (hμ_lt : μ < 1) :
    0 < ε + (1 - 2 * ε) * μ := by
  exact (Gaussian.affine01_pos_lt_one hε_pos (le_of_lt hε_lt)
    (le_of_lt hμ_pos) (le_of_lt hμ_lt)).1

/-- For `0 < ε < 1/2` and `0 < μ < 1`, the regularized mean `ε + (1 - 2ε) μ` is less than `1`. -/
lemma μ_reg_lt_one_of_bounds (ε μ : ℝ)
    (hε_pos : 0 < ε) (hε_lt : ε < 1/2)
    (hμ_pos : 0 < μ) (hμ_lt : μ < 1) :
    ε + (1 - 2 * ε) * μ < 1 := by
  exact (Gaussian.affine01_pos_lt_one hε_pos (le_of_lt hε_lt)
    (le_of_lt hμ_pos) (le_of_lt hμ_lt)).2

/-- Positivity of the constant `δ_pow * ρ_pow + C0 * two_pow + 1` from positive components. -/
lemma C_pos_of_components (δ_pow ρ_pow two_pow C0 : ℝ)
    (h1 : 0 < δ_pow) (h2 : 0 < ρ_pow) (h3 : 0 < two_pow) (hC0 : 0 < C0) :
    0 < δ_pow * ρ_pow + C0 * two_pow + 1 := by
  linarith [mul_pos h1 h2, mul_pos hC0 h3]

/-- `(exp (2t) - 1)^(1/4) ≥ 0` for `t > 0`. -/
lemma exp_minus_one_rpow_nonneg (t : ℝ) (ht : 0 < t) :
    0 ≤ (Real.exp (2 * t) - 1) ^ ((1 : ℝ) / 4) := by
  have : 0 ≤ Real.exp (2 * t) - 1 := by
    have ht' : 0 ≤ 2 * t := by nlinarith
    have : 1 ≤ Real.exp (2 * t) := Real.one_le_exp ht'
    linarith
  exact Real.rpow_nonneg this _

/-! ## Removing the regularity assumption -/

/-- The coarse bound of `robust_gaussian_stability_1_func_regular_coarse` for `f` with mean
`μ ∈ (0,1)` and noise stability within `δ` of Borell's optimum: there are `C > 0` and `a, b` with
`‖f - 1_{⟪a,x⟫ ≥ b}‖₁ ≤ C · (δ / √(1-ρ))^(1/4)`. The proof passes to an Ornstein–Uhlenbeck
regularization of `f` and absorbs the `L¹` error of the regularization into `C`, which depends on
`f`, `ρ` and `δ`. -/
lemma robust_gaussian_stability_1_func_regularize_coarse
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (μ : ℝ) (hμ : 0 < μ ∧ μ < 1)
    (h_mean : gaussianMean n f = μ)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (δ : ℝ) (hδ : 0 < δ)
    (h_near_opt : gaussianNoiseStabilityJ' n ρ f f ≥ borellJ μ μ ρ - δ) :
    ∃ (C : ℝ), 0 < C ∧
      ∃ (a : Fin n → ℝ) (b : ℝ),
        gaussianL1Distance' n f (gaussianHalfspaceIndicator' n a b) ≤
          C * (δ / (1 - ρ).sqrt) ^ (1 / 4 : ℝ) := by
  classical
  let η : ℝ := δ
  have hη : 0 < η := hδ
  obtain ⟨ε, t, hε, ht, f_reg_interior, hf_reg_mean, hf_reg_smooth,
      hf_reg_grad_growth, hf_reg_hess_growth, hf_reg_third_growth, hL1_close, htransfer⟩ :=
    (Gaussian.Regularization.exists_regularized_for_derivative_chain
      (n := n) f hf_meas hf_range μ h_mean ρ hρ η hη)

  set f_reg := Gaussian.Regularization.regularize (n := n) ε t f

  obtain ⟨hf_reg_meas, hf_reg_range01, _⟩ :=
    regularized_range_strict_data ε hε.1 f_reg hf_reg_smooth.continuous f_reg_interior

  let μ_reg : ℝ := ε + (1 - 2 * ε) * μ
  have hμ_reg_eq : gaussianMean n f_reg = μ_reg := hf_reg_mean
  have hμ_reg_pos : 0 < μ_reg := μ_reg_pos_of_bounds ε μ hε.1 hε.2 hμ.1 hμ.2
  have hμ_reg_lt : μ_reg < 1 := μ_reg_lt_one_of_bounds ε μ hε.1 hε.2 hμ.1 hμ.2
  have hμ_reg : 0 < μ_reg ∧ μ_reg < 1 := ⟨hμ_reg_pos, hμ_reg_lt⟩

  have h_near_opt_reg :
      gaussianNoiseStabilityJ' n ρ f_reg f_reg ≥ borellJ μ μ ρ - (δ + η) :=
    htransfer δ h_near_opt

  obtain ⟨C0, hC0, a, b, hclose_reg⟩ :=
    (robust_gaussian_stability_1_func_regular_coarse (n := n) (f := f_reg)
      (hf_meas := hf_reg_meas)
      (hf_range := hf_reg_range01)
      (ρ := ρ) (hρ := hρ)
      (δ := δ + η) (hδ := by nlinarith [hδ]))
  have hffreg_le : gaussianL1Distance' n f f_reg ≤ η := by
    exact gaussianL1Distance'_le_of_integral_norm_sub_le (n := n) f f_reg hL1_close

  have htri :=
    gaussianL1Distance'_triangle_of_range01_halfspaceIndicator
      (n := n) (f := f) (g := f_reg) hf_meas hf_reg_meas hf_range hf_reg_range01 a b

  have hclose_total :
      gaussianL1Distance' n f (gaussianHalfspaceIndicator' n a b) ≤
        η + gaussianL1Distance' n f_reg (gaussianHalfspaceIndicator' n a b) := by
    linarith [htri]

  have hδdiv_pos : 0 < δ / (1 - ρ).sqrt := by
    have h1mρ_pos : 0 < 1 - ρ := by linarith [hρ.2]
    have h1mρ_sqrt_pos : 0 < (1 - ρ).sqrt := Real.sqrt_pos.2 h1mρ_pos
    exact div_pos hδ h1mρ_sqrt_pos
  have hx_pos : 0 < (δ / (1 - ρ).sqrt) ^ (1 / 4 : ℝ) :=
    Real.rpow_pos_of_pos hδdiv_pos _

  have h_absorb :
      ∃ C : ℝ, 0 < C ∧
        η + C0 * ((δ + η) / (1 - ρ).sqrt) ^ (1 / 4 : ℝ) ≤
          C * (δ / (1 - ρ).sqrt) ^ (1 / 4 : ℝ) := by
    have h1mρ_pos : 0 < 1 - ρ := by linarith [hρ.2]
    have h1mρ_sqrt_pos : 0 < (1 - ρ).sqrt := Real.sqrt_pos.2 h1mρ_pos
    set x := (δ / (1 - ρ).sqrt) ^ (1/4 : ℝ) with hx_def
    have hη_eq : η = δ := rfl

    have h2δdiv : (δ + δ) / (1 - ρ).sqrt = 2 * (δ / (1 - ρ).sqrt) := by ring
    have h2mul_rpow : ((δ + δ) / (1 - ρ).sqrt) ^ (1/4 : ℝ) =
        (2 : ℝ) ^ (1/4 : ℝ) * x := by
      rw [h2δdiv, hx_def]
      exact Real.mul_rpow (by norm_num) (le_of_lt hδdiv_pos)

    have hδ_over_x : δ / x = δ ^ (3/4 : ℝ) * (1 - ρ) ^ (1/8 : ℝ) := by
      rw [hx_def]
      have hne : (δ / (1 - ρ).sqrt) ^ (1/4 : ℝ) ≠ 0 := ne_of_gt hx_pos
      rw [div_eq_iff hne]
      have h1 :
          (δ / (1 - ρ).sqrt) ^ (1/4 : ℝ) =
            δ ^ (1/4 : ℝ) / (1 - ρ).sqrt ^ (1/4 : ℝ) :=
        Real.div_rpow (le_of_lt hδ) (le_of_lt h1mρ_sqrt_pos) (1/4 : ℝ)
      have h2 : (1 - ρ).sqrt ^ (1/4 : ℝ) = (1 - ρ) ^ (1/8 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt h1mρ_pos)]
        norm_num
      rw [h1, h2]
      have h1mρpow_pos : 0 < (1 - ρ) ^ (1/8 : ℝ) := Real.rpow_pos_of_pos h1mρ_pos _
      have h1mρpow_ne : (1 - ρ) ^ (1/8 : ℝ) ≠ 0 := ne_of_gt h1mρpow_pos
      field_simp
      have hδpow : δ ^ (1/4 : ℝ) * δ ^ (3/4 : ℝ) = δ := by
        calc
          δ ^ (1/4 : ℝ) * δ ^ (3/4 : ℝ) = δ ^ ((1/4 : ℝ) + (3/4 : ℝ)) := by
            rw [← Real.rpow_add hδ]
          _ = δ ^ (1 : ℝ) := by
            congr
            norm_num
          _ = δ := by
            exact Real.rpow_one δ
      linarith [mul_comm (δ ^ (1/4 : ℝ)) (δ ^ (3/4 : ℝ) * (1 - ρ) ^ (1/8 : ℝ)),
                mul_assoc (δ ^ (1/4 : ℝ)) (δ ^ (3/4 : ℝ)) ((1 - ρ) ^ (1/8 : ℝ)), hδpow]

    let C := δ ^ (3/4 : ℝ) * (1 - ρ) ^ (1/8 : ℝ) + C0 * (2 : ℝ) ^ (1/4 : ℝ) + 1
    use C
    constructor
    · have h1 : 0 < δ ^ (3/4 : ℝ) := Real.rpow_pos_of_pos hδ _
      have h2 : 0 < (1 - ρ) ^ (1/8 : ℝ) := Real.rpow_pos_of_pos h1mρ_pos _
      have h3 : 0 < (2 : ℝ) ^ (1/4 : ℝ) := Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) _
      linarith [mul_pos h1 h2, mul_pos hC0 h3]
    · rw [hη_eq, h2mul_rpow]
      have hδ_eq_prod : δ = (δ ^ (3/4 : ℝ) * (1 - ρ) ^ (1/8 : ℝ)) * x := by
        rw [← hδ_over_x]
        field_simp
      rw [hδ_eq_prod]
      have hx_nn : 0 ≤ x := le_of_lt hx_pos
      have haux := h_absorb_nlinarith_aux x (δ ^ (3/4 : ℝ) * (1 - ρ) ^ (1/8 : ℝ)) C0
        ((2 : ℝ) ^ (1/4 : ℝ)) hx_nn
      calc δ ^ (3/4 : ℝ) * (1 - ρ) ^ (1/8 : ℝ) * x + C0 * ((2 : ℝ) ^ (1/4 : ℝ) * x)
          = δ ^ (3/4 : ℝ) * (1 - ρ) ^ (1/8 : ℝ) * x + C0 * (2 : ℝ) ^ (1/4 : ℝ) * x := by ring
        _ ≤ (δ ^ (3/4 : ℝ) * (1 - ρ) ^ (1/8 : ℝ) + C0 * (2 : ℝ) ^ (1/4 : ℝ) + 1) * x := haux
        _ = C * x := by ring

  rcases h_absorb with ⟨C, hCpos, hCineq⟩
  refine ⟨C, hCpos, a, b, ?_⟩
  calc
    gaussianL1Distance' n f (gaussianHalfspaceIndicator' n a b)
        ≤ η + gaussianL1Distance' n f_reg (gaussianHalfspaceIndicator' n a b) := hclose_total
    _ ≤ η + C0 * ((δ + η) / (1 - ρ).sqrt) ^ (1 / 4 : ℝ) := by
        gcongr
    _ ≤ C * (δ / (1 - ρ).sqrt) ^ (1 / 4 : ℝ) := hCineq

/-! ## The coarse bound under the name `paperSharp` -/

/-- The same statement as `robust_gaussian_stability_1_func_regular_coarse`. -/
lemma robust_gaussian_stability_1_func_regular_paperSharp_coarse
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ (C : ℝ), 0 < C ∧
      ∃ (a : Fin n → ℝ) (b : ℝ),
        gaussianL1Distance' n f (gaussianHalfspaceIndicator' n a b) ≤
          C * (δ / (1 - ρ).sqrt) ^ (1 / 4 : ℝ) :=
  robust_gaussian_stability_1_func_regular_coarse (n := n) (f := f) hf_meas hf_range (ρ := ρ) hρ (δ := δ) hδ

end Gaussian.RobustBorell
