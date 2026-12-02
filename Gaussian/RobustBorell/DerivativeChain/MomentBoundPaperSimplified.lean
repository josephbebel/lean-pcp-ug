import Gaussian.RobustBorell.DerivativeChain.PaperMomentSimplified

/-!
# The explicit exp-square derivative bound in the form `K(t) · moment(t)^{1/r} ≤ R_t'`

Section 6 of Mossel–Neeman, *Robust optimality of Gaussian noise stability*, one-function case.
This file restates `derivative_lower_bound_1_func_section6_paperMoment_simplified_of_numeric` as

`K(t) * moment(t)^(1/r) ≤ deriv (R_t)(t)`,

the form used by the Section 6 choice of time, with `K(t) = section6_K_paperMoment_simplified`
and `moment(t) = E_ρ[(∑ᵢ (∂ᵢv_t(X) - ∂ᵢv_t(Y))²)^r]`. It also shows that
`6 (r/(1-r)) k_t(t)² ≤ 1` implies `A(t) ≤ 2/3`, and that `K(t) > 0`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory ProbabilityTheory
open Classical

noncomputable section

variable {n : ℕ}

/-- The parameter `A(t) = (4β/(1+ρ)) k_t(t)²`, `β = r/(1-r)`, of the explicit exp-square
bound. -/
noncomputable def section6_A_paperMoment (ρ r t : ℝ) : ℝ :=
  (4 * (r / (1 - r)) / (1 + ρ)) * (k_t t) ^ 2

/-- The factor `K(t)` of the derivative lower bound from the explicit exp-square bound:
`ρ/(2π√(1-ρ²)) · √(2/(1-A))^{-(1-r)/r} · (c·Var f)^{(1+k_t)² · 2/((1+ρ)(1-A))}`, with
`A = section6_A_paperMoment ρ r t`. -/
noncomputable def section6_K_paperMoment_simplified
    (ρ : ℝ) (f : (Fin n → ℝ) → ℝ) (t r : ℝ) : ℝ :=
  (ρ / (2 * Real.pi * Real.sqrt (1 - ρ ^ 2))) *
    ((Real.sqrt (2 / (1 - section6_A_paperMoment ρ r t))) ^ (-(1 - r) / r) *
      (c * gaussianVariance' n f) ^
        (((1 + k_t t) ^ 2) *
          (2 / ((1 + ρ) * (1 - section6_A_paperMoment ρ r t)))))

lemma section6_A_paperMoment_lt_one_of_numeric
    {ρ r t : ℝ} (hρ : 0 < ρ) (hr0 : 0 < r) (hr1 : r < 1)
    (hβL : 6 * (r / (1 - r)) * (k_t t) ^ 2 ≤ 1) :
    section6_A_paperMoment ρ r t < 1 := by
  set β : ℝ := r / (1 - r)
  have hβ0 : 0 ≤ β := by
    have hden : 0 < 1 - r := sub_pos.2 hr1
    exact div_nonneg hr0.le hden.le
  have hβL2 : β * (k_t t) ^ 2 ≤ (1 / 6 : ℝ) := by
    have : 6 * β * (k_t t) ^ 2 ≤ 1 := by
      simpa [β, mul_assoc, mul_left_comm, mul_comm] using hβL
    nlinarith [this]
  have h1ρ_ge_one : (1 : ℝ) ≤ 1 + ρ := by linarith
  have hA_le : section6_A_paperMoment ρ r t ≤ (2 / 3 : ℝ) := by
    have hdiv : (4 * β / (1 + ρ) : ℝ) ≤ 4 * β :=
      div_le_self (by nlinarith [hβ0]) h1ρ_ge_one
    have hmul :
        (4 * β / (1 + ρ)) * (k_t t) ^ 2 ≤ (4 * β) * (k_t t) ^ 2 := by
      exact mul_le_mul_of_nonneg_right hdiv (by nlinarith : 0 ≤ (k_t t) ^ 2)
    have : (4 * β) * (k_t t) ^ 2 ≤ (2 / 3 : ℝ) := by nlinarith [hβL2]
    have := le_trans (by
      simpa [section6_A_paperMoment, β, mul_assoc, mul_left_comm, mul_comm] using hmul) this
    simpa [section6_A_paperMoment, β, mul_assoc, mul_left_comm, mul_comm] using this
  linarith

lemma section6_A_paperMoment_le_two_thirds_of_numeric
    {ρ r t : ℝ} (hρ : 0 < ρ) (hr0 : 0 < r) (hr1 : r < 1)
    (hβL : 6 * (r / (1 - r)) * (k_t t) ^ 2 ≤ 1) :
    section6_A_paperMoment ρ r t ≤ (2 / 3 : ℝ) := by
  set β : ℝ := r / (1 - r)
  have hβ0 : 0 ≤ β := by
    have hden : 0 < 1 - r := sub_pos.2 hr1
    exact div_nonneg hr0.le hden.le
  have hβL2 : β * (k_t t) ^ 2 ≤ (1 / 6 : ℝ) := by
    have : 6 * β * (k_t t) ^ 2 ≤ 1 := by
      simpa [β, mul_assoc, mul_left_comm, mul_comm] using hβL
    nlinarith [this]
  have h1ρ_ge_one : (1 : ℝ) ≤ 1 + ρ := by linarith
  have hdiv : (4 * β / (1 + ρ) : ℝ) ≤ 4 * β :=
    div_le_self (by nlinarith [hβ0]) h1ρ_ge_one
  have hmul :
      (4 * β / (1 + ρ)) * (k_t t) ^ 2 ≤ (4 * β) * (k_t t) ^ 2 := by
    exact mul_le_mul_of_nonneg_right hdiv (by nlinarith : 0 ≤ (k_t t) ^ 2)
  have : (4 * β) * (k_t t) ^ 2 ≤ (2 / 3 : ℝ) := by nlinarith [hβL2]
  have hA_le : section6_A_paperMoment ρ r t ≤ (2 / 3 : ℝ) := by
    have := le_trans (by
      simpa [section6_A_paperMoment, β, mul_assoc, mul_left_comm, mul_comm] using hmul) this
    simpa [section6_A_paperMoment, β, mul_assoc, mul_left_comm, mul_comm] using this
  exact hA_le

/-- `K(t) > 0` when `0 < ρ < 1`, `Var f > 0` and `A(t) < 1`. -/
lemma section6_K_paperMoment_simplified_pos
    {ρ : ℝ} {f : (Fin n → ℝ) → ℝ} {r t : ℝ}
    (hρ : 0 < ρ ∧ ρ < 1)
    (hVar : 0 < gaussianVariance' n f)
    (hA : section6_A_paperMoment ρ r t < 1) :
    0 < section6_K_paperMoment_simplified (n := n) ρ f t r := by
  have hρpos : 0 < ρ := hρ.1
  have hden_pos : 0 < (2 * Real.pi * Real.sqrt (1 - ρ ^ 2) : ℝ) := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have hsqrt : 0 < Real.sqrt (1 - ρ ^ 2) := by
      have hρ0 : 0 ≤ ρ := hρ.1.le
      have habs : |ρ| < |(1 : ℝ)| := by
        simpa [abs_of_nonneg hρ0, abs_of_pos (by norm_num : (0 : ℝ) < (1 : ℝ))] using hρ.2
      have hρ2' : ρ ^ 2 < (1 : ℝ) ^ 2 := (sq_lt_sq).2 habs
      have hρ2 : ρ ^ 2 < (1 : ℝ) := by simpa using hρ2'
      have : 0 < (1 - ρ ^ 2 : ℝ) := sub_pos.2 hρ2
      exact Real.sqrt_pos.2 this
    nlinarith [hpi, hsqrt]
  have hfrac_pos : 0 < (ρ / (2 * Real.pi * Real.sqrt (1 - ρ ^ 2)) : ℝ) :=
    div_pos hρpos hden_pos
  have hsqrt_pos : 0 < Real.sqrt (2 / (1 - section6_A_paperMoment ρ r t)) := by
    have h1A : 0 < 1 - section6_A_paperMoment ρ r t := sub_pos.2 hA
    have : 0 < (2 / (1 - section6_A_paperMoment ρ r t) : ℝ) := by
      exact div_pos (by norm_num) h1A
    exact Real.sqrt_pos.2 this
  have hpow_sqrt_pos :
      0 < (Real.sqrt (2 / (1 - section6_A_paperMoment ρ r t)) : ℝ) ^ (-(1 - r) / r) :=
    Real.rpow_pos_of_pos hsqrt_pos _
  have hbase_pos : 0 < (c * gaussianVariance' n f : ℝ) := by
    exact mul_pos reverseHolderConst_pos hVar
  have hpow_var_pos :
      0 < (c * gaussianVariance' n f) ^
          (((1 + k_t t) ^ 2) * (2 / ((1 + ρ) * (1 - section6_A_paperMoment ρ r t)))) :=
    Real.rpow_pos_of_pos hbase_pos _
  have hinner_pos :
      0 < (Real.sqrt (2 / (1 - section6_A_paperMoment ρ r t)) : ℝ) ^ (-(1 - r) / r) *
          (c * gaussianVariance' n f) ^
            (((1 + k_t t) ^ 2) * (2 / ((1 + ρ) * (1 - section6_A_paperMoment ρ r t)))) :=
    mul_pos hpow_sqrt_pos hpow_var_pos
  simpa [section6_K_paperMoment_simplified, mul_assoc] using mul_pos hfrac_pos hinner_pos

/-- Under the smoothness and interior hypotheses of `derivative_lower_bound_1_func` and the
smallness condition `6 (r/(1-r)) k_t(t)² ≤ 1`,
`K(t) · (E_ρ[(∑ᵢ (∂ᵢv_t(X) - ∂ᵢv_t(Y))²)^r])^{1/r} ≤ d/dt R_t(f, f; ρ)`. -/
lemma section6_h_deriv_lower_paperMoment_simplified_of_numeric
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_smooth : ContDiff ℝ 3 f)
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖^m))
    (hf_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j y, ‖gradient' (gradient' f · i) y j‖ ≤ C * (1 + ‖y‖^m))
    (hf_third_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j k y, ‖gradient' (gradient' (gradient' f · i) · j) y k‖ ≤ C * (1 + ‖y‖^m))
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (ε : ℝ) (hε : 0 < ε) (hε_half : ε ≤ 1/2)
    (hf_uniform_interior : ∀ x, ε ≤ f x ∧ f x ≤ 1 - ε)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (t : ℝ) (ht : 0 < t)
    (hβL : 6 * (r / (1 - r)) * (k_t t) ^ 2 ≤ 1) :
    section6_K_paperMoment_simplified (n := n) ρ f t r *
        (gaussianExpectation (n := n) ρ (fun x y =>
          (∑ i : Fin n, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2) ^ r)) ^ (1 / r) ≤
      deriv (fun s => R_t s f f ρ) t := by
  have h :=
    derivative_lower_bound_1_func_section6_paperMoment_simplified_of_numeric (n := n)
      (f := f) (t := t) (ρ := ρ)
      (hf_meas := hf_meas) (hf_smooth := hf_smooth)
      (hf_grad_growth := hf_grad_growth) (hf_hess_growth := hf_hess_growth)
      (hf_third_growth := hf_third_growth)
      (h_range := hf_range)
      (ε := ε) (hε := hε) (hε_half := hε_half) (hf_uniform_interior := hf_uniform_interior)
      (hρ := hρ) (ht := ht)
      (r := r) (hr0 := hr0) (hr1 := hr1) (hβL := hβL)
  simpa [section6_K_paperMoment_simplified, section6_A_paperMoment, mul_assoc, mul_left_comm, mul_comm]
    using h

end

end Gaussian.RobustBorell
