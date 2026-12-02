import Gaussian.RobustBorell.Base.VarianceLower
import Gaussian.RobustBorell.DerivativeChain.MomentBoundPaperSimplified
import Gaussian.RobustBorell.DerivativeBound.Constants

/-!
# Scalar facts for the Section 6 constant `K(t)`

Elementary bounds used with the simplified Section 6 constant `K(t)` of Mossel–Neeman, *Robust
optimality of Gaussian noise stability*: the variance of a `[0,1]`-valued function of mean `1/2`
is at most `1/4`; if `6 (r / (1 - r)) k_{tLeft}² ≤ 1` then the same holds at every later time
`t`, and `A(t) ≤ 2/3`; and the variance exponent of `K(t)` is then at most
`section6_paperMomentExponentUpper ρ tLeft`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

lemma gaussianVariance'_le_quarter_of_mean_half_range01
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hf_mean : gaussianMean n f = (1 / 2 : ℝ)) :
    gaussianVariance' n f ≤ (1 / 4 : ℝ) := by
  have hvar :=
    gaussianVariance'_le_mean_mul_one_sub (n := n) (f := f) hf_meas
      (fun x => (hf01 x).1) (fun x => (hf01 x).2)
  calc
    gaussianVariance' n f ≤ gaussianMean n f * (1 - gaussianMean n f) := hvar
    _ = (1 / 4 : ℝ) := by rw [hf_mean]; ring

lemma section6_beta_bound_at_later_time_of_left
    {r tLeft t : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1)
    (htLeft : 0 < tLeft) (ht : tLeft < t)
    (hβLeft : 6 * (r / (1 - r)) * (k_t tLeft) ^ 2 ≤ 1) :
    6 * (r / (1 - r)) * (k_t t) ^ 2 ≤ 1 := by
  have hk : k_t t ≤ k_t tLeft := k_t_antitoneOn_Ioi htLeft (lt_trans htLeft ht) ht.le
  have hk_sq : (k_t t) ^ 2 ≤ (k_t tLeft) ^ 2 := by
    simpa [pow_two] using
      mul_le_mul hk hk (k_t_pos t (lt_trans htLeft ht)).le (k_t_pos tLeft htLeft).le
  have hcoeff : 0 ≤ 6 * (r / (1 - r)) := by
    have hratio_nonneg : 0 ≤ r / (1 - r) := by
      have hden : 0 < 1 - r := sub_pos.2 hr1
      exact div_nonneg hr0.le hden.le
    nlinarith
  exact le_trans (mul_le_mul_of_nonneg_left hk_sq hcoeff) hβLeft

lemma section6_A_paperMoment_le_two_thirds_at_later_time_of_left
    {ρ r tLeft t : ℝ}
    (hρ : 0 < ρ ∧ ρ < 1)
    (hr0 : 0 < r) (hr1 : r < 1)
    (htLeft : 0 < tLeft) (ht : tLeft < t)
    (hβLeft : 6 * (r / (1 - r)) * (k_t tLeft) ^ 2 ≤ 1) :
    section6_A_paperMoment ρ r t ≤ (2 / 3 : ℝ) := by
  have hβt : 6 * (r / (1 - r)) * (k_t t) ^ 2 ≤ 1 :=
    section6_beta_bound_at_later_time_of_left (r := r) hr0 hr1 htLeft ht hβLeft
  exact section6_A_paperMoment_le_two_thirds_of_numeric (ρ := ρ) (r := r) (t := t)
    hρ.1 hr0 hr1 hβt

lemma sqrt_paperMoment_factor_le_sqrt_six
    {ρ r t : ℝ}
    (hA : section6_A_paperMoment ρ r t ≤ (2 / 3 : ℝ)) :
    Real.sqrt (2 / (1 - section6_A_paperMoment ρ r t)) ≤ Real.sqrt 6 := by
  have hA_lt : section6_A_paperMoment ρ r t < 1 := by linarith
  have hden_pos : 0 < 1 - section6_A_paperMoment ρ r t := sub_pos.2 hA_lt
  have hfrac_le : 2 / (1 - section6_A_paperMoment ρ r t) ≤ (6 : ℝ) := by
    refine (div_le_iff₀ hden_pos).2 ?_
    nlinarith [hA]
  exact Real.sqrt_le_sqrt hfrac_le

lemma reverseHolder_variance_base_le_one_of_variance_le_quarter
    {V : ℝ}
    (hV_le : V ≤ (1 / 4 : ℝ)) :
    c * V ≤ 1 := by
  have hc_nonneg : 0 ≤ c := le_of_lt reverseHolderConst_pos
  have hle : c * V ≤ c * (1 / 4 : ℝ) := by
    exact mul_le_mul_of_nonneg_left hV_le hc_nonneg
  have hcq : c * (1 / 4 : ℝ) ≤ 1 := by
    have hcle : c ≤ (1 : ℝ) := by
      unfold c reverseHolderConst
      have hden_ge_one : (1 : ℝ) ≤ (32 : ℝ) * Real.pi := by
        nlinarith [Real.pi_gt_three]
      have hone : (1 : ℝ) / ((32 : ℝ) * Real.pi) ≤ 1 / 1 := by
        exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hden_ge_one
      simpa using hone
    have : c * (1 / 4 : ℝ) ≤ 1 * (1 / 4 : ℝ) := by
      exact mul_le_mul_of_nonneg_right hcle (by norm_num)
    linarith
  exact le_trans hle hcq

/-- The number `(1 + k_{tLeft})² · 6 / (1 + ρ)`. It bounds the exponent
`(1 + k_t)² · 2 / ((1 + ρ)(1 - A(t)))` of the variance factor in the simplified `K(t)` at every
time `t > tLeft`, provided `6 (r / (1 - r)) k_{tLeft}² ≤ 1`
(`section6_variance_exponent_le_of_A_le_two_thirds_at_later_time`). -/
noncomputable def section6_paperMomentExponentUpper (ρ tLeft : ℝ) : ℝ :=
  ((1 + k_t tLeft) ^ 2) * (6 / (1 + ρ))

lemma section6_variance_exponent_le_of_A_le_two_thirds_at_later_time
    {ρ r tLeft t : ℝ}
    (hρ : 0 < ρ ∧ ρ < 1)
    (hr0 : 0 < r) (hr1 : r < 1)
    (htLeft : 0 < tLeft) (ht : tLeft < t)
    (hβLeft : 6 * (r / (1 - r)) * (k_t tLeft) ^ 2 ≤ 1) :
    ((1 + k_t t) ^ 2) * (2 / ((1 + ρ) * (1 - section6_A_paperMoment ρ r t))) ≤
      section6_paperMomentExponentUpper ρ tLeft := by
  have hk : k_t t ≤ k_t tLeft := k_t_antitoneOn_Ioi htLeft (lt_trans htLeft ht) ht.le
  have h1k_sq :
      (1 + k_t t) ^ 2 ≤ (1 + k_t tLeft) ^ 2 := by
    have h1k : 1 + k_t t ≤ 1 + k_t tLeft := by simpa [add_comm, add_left_comm, add_assoc] using add_le_add_left hk 1
    have h1k_nonneg : 0 ≤ 1 + k_t t := by
      have hk_pos : 0 < k_t t := k_t_pos t (lt_trans htLeft ht)
      linarith
    have h1kLeft_nonneg : 0 ≤ 1 + k_t tLeft := by
      have hk_pos : 0 < k_t tLeft := k_t_pos tLeft htLeft
      linarith
    simpa [pow_two] using mul_le_mul h1k h1k h1k_nonneg h1kLeft_nonneg
  have hA :
      section6_A_paperMoment ρ r t ≤ (2 / 3 : ℝ) :=
    section6_A_paperMoment_le_two_thirds_at_later_time_of_left
      (ρ := ρ) hρ hr0 hr1 htLeft ht hβLeft
  have hρ1_pos : 0 < 1 + ρ := by linarith
  have h1A_ge : (1 / 3 : ℝ) ≤ 1 - section6_A_paperMoment ρ r t := by
    nlinarith
  have hden_ge : (1 + ρ) / 3 ≤ (1 + ρ) * (1 - section6_A_paperMoment ρ r t) := by
    have hρ1_nonneg : 0 ≤ 1 + ρ := hρ1_pos.le
    simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left h1A_ge hρ1_nonneg
  have hfrac_le : 2 / ((1 + ρ) * (1 - section6_A_paperMoment ρ r t)) ≤ 6 / (1 + ρ) := by
    refine (div_le_iff₀ (show 0 < (1 + ρ) * (1 - section6_A_paperMoment ρ r t) by
      have h1A_pos : 0 < 1 - section6_A_paperMoment ρ r t := by linarith
      exact mul_pos hρ1_pos h1A_pos)).2 ?_
    have hρ1_ne : (1 + ρ : ℝ) ≠ 0 := ne_of_gt hρ1_pos
    field_simp [hρ1_ne]
    nlinarith [hden_ge]
  have hfrac_nonneg : 0 ≤ 2 / ((1 + ρ) * (1 - section6_A_paperMoment ρ r t)) := by
    have hden_pos : 0 < (1 + ρ) * (1 - section6_A_paperMoment ρ r t) := by
      have h1A_pos : 0 < 1 - section6_A_paperMoment ρ r t := by linarith
      exact mul_pos hρ1_pos h1A_pos
    exact div_nonneg (by norm_num) hden_pos.le
  exact le_trans
    (mul_le_mul_of_nonneg_right h1k_sq hfrac_nonneg)
    (mul_le_mul_of_nonneg_left hfrac_le (by positivity))
end

end Gaussian.RobustBorell
