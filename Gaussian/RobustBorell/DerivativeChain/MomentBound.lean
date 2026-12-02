import Gaussian.RobustBorell.DerivativeChain.TimeChoice.ToMoment
import Gaussian.RobustBorell.DerivativeChain.NumericDischarge

/-!
# Robust Borell (one function): derivative lower bound in moment form

The Section 6 argument of Mossel–Neeman picks a time `t ∈ (0,1)` by a mean-value argument
(`section6_exists_time_moment_le_divK_pow`). That lemma assumes an inequality
`K(t) * (E[Energy(t)^r])^(1/r) ≤ deriv(R_t)(t)` on `t ∈ (0,1)`. The scaled-`D0` derivative lower
bound `derivative_lower_bound_1_func_section6_scaledD0_of_simple_numeric` gives such an
inequality with an explicit `K(t)` depending on `t` and `Var(f)`.

This file defines that factor, `section6_K`, proves it positive, and states the derivative lower
bound in the form `K(t) * (E[Energy(t)^r])^(1/r) ≤ deriv(R_t)(t)`
(`section6_h_deriv_lower_of_simple_numeric`).
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory ProbabilityTheory
open Classical

noncomputable section

variable {n : ℕ}

/-- The factor `K(t) = ρ / (2π sqrt(1-ρ²)) · (c Var_γ(f))^((1+k_t)²)` of the one-function
derivative lower bound, where `c = reverseHolderConst` and `k_t = (e^{2t} - 1)^{-1/2}`. -/
noncomputable def section6_K (ρ : ℝ) (f : (Fin n → ℝ) → ℝ) (t : ℝ) : ℝ :=
  (ρ / (2 * Real.pi * Real.sqrt (1 - ρ ^ 2))) *
    (c * gaussianVariance' n f) ^ ((1 + k_t t) ^ 2)

/-- `K(t) > 0` when `0 < ρ < 1` and `Var_γ(f) > 0`. -/
lemma section6_K_pos
    {ρ : ℝ} {f : (Fin n → ℝ) → ℝ}
    (hρ : 0 < ρ ∧ ρ < 1)
    (hVar : 0 < gaussianVariance' n f)
    (t : ℝ) :
    0 < section6_K (n := n) ρ f t := by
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
  have hbase_pos : 0 < (c * gaussianVariance' n f : ℝ) := by
    have hc : 0 < c := reverseHolderConst_pos
    exact mul_pos hc hVar
  have hpow_pos : 0 < (c * gaussianVariance' n f) ^ ((1 + k_t t) ^ 2) := by
    exact Real.rpow_pos_of_pos hbase_pos _
  simpa [section6_K, mul_assoc] using mul_pos hfrac_pos hpow_pos

/-!
## The derivative lower bound in moment form
-/

/-- One-function derivative lower bound in moment form. Let `f` be `C³` with polynomially
bounded first, second and third derivatives and values in `[ε, 1-ε]`, let `0 < ρ < 1`,
`0 < r < 1`, and assume the three numeric conditions on `k_t` for `t ∈ (0,1)`. Then for every
`t ∈ (0,1)`,
`K(t) · (E_ρ[‖∇v_t(X) - ∇v_t(Y)‖^{2r}])^{1/r} ≤ d/dt R_t`,
with `K = section6_K` and `v_t = Φ⁻¹(P_t f)`.

The numeric hypotheses cannot hold together: with `a = (4(r/(1-r))/(1+ρ)) k_t²`, `hA_le` gives
`0 ≤ a ≤ 1/2`, so `0 < (1+ρ)(1-a) < 2` and `h_inv_le_half` fails. The lemma is therefore
vacuous; `section6_h_deriv_lower_paperMoment_of_numeric` is the version with satisfiable
hypotheses. -/
lemma section6_h_deriv_lower_of_simple_numeric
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
    -- Provide the simple numeric hypotheses for each `t ∈ (0,1)`.
    (hA_le :
      ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        (4 * (r / (1 - r)) / (1 + ρ)) * (k_t t) ^ 2 ≤ (1 / 2 : ℝ))
    (h_exp_ge_one :
      ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        (1 : ℝ) ≤ (r / (1 - r)) * (1 + k_t t) ^ 2)
    (h_inv_le_half :
      ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        (1 : ℝ) /
            ((1 + ρ) * (1 - (4 * (r / (1 - r)) / (1 + ρ)) * (k_t t) ^ 2)) ≤ (1 / 2 : ℝ))
    : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      section6_K (n := n) ρ f t *
          (gaussianExpectation (n := n) ρ (fun x y =>
            (∑ i : Fin n, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2) ^ r)) ^ (1 / r) ≤
        deriv (fun s => R_t s f f ρ) t := by
  intro t ht
  have ht0 : 0 < t := ht.1
  let F : BoundedSmoothGrowth3Input n :=
    { f := f
      measurable := hf_meas
      smooth := hf_smooth
      gradGrowth := hf_grad_growth
      hessGrowth := hf_hess_growth
      thirdGrowth := hf_third_growth
      range01 := hf_range }
  let I : Section6UniformInterior F :=
    { ε := ε
      pos := hε
      le_half := hε_half
      uniform := by
        intro x
        exact hf_uniform_interior x }
  -- Apply the scaled-`D0` derivative lower bound, then rewrite the `K` factor.
  have h :=
    derivative_lower_bound_1_func_section6_scaledD0_of_simple_numeric (n := n)
      (F := F) (I := I) (t := t) (ρ := ρ)
      (hρ := hρ) (ht := ht0)
      (r := r) (hr0 := hr0) (hr1 := hr1)
      (hA_le := hA_le t ht)
      (h_exp_ge_one := h_exp_ge_one t ht)
      (h_inv_le_half := h_inv_le_half t ht)
  -- `h` is `deriv ≥ K * moment^(1/r)`, so rearrange.
  have : section6_K (n := n) ρ f t *
        (gaussianExpectation (n := n) ρ (fun x y =>
          (∑ i : Fin n, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2) ^ r)) ^ (1 / r) ≤
      deriv (fun s => R_t s f f ρ) t := by
    simpa only [section6_K, ge_iff_le] using h
  exact this

end

end Gaussian.RobustBorell
