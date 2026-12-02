import Gaussian.RobustBorell.DerivativeChain.TimeChoice.ToMoment
import Gaussian.RobustBorell.DerivativeChain.MomentBoundPaperSimplified

/-!
# Time choice with the explicit exponential-moment bound

This file combines the time-choice step of Section 6 of Mossel–Neeman, *Robust optimality of
Gaussian noise stability* (`section6_exists_time_moment_le_divK_pow_interval`), with the derivative
lower bound `derivative_lower_bound_1_func_section6_paperMoment_simplified_of_numeric`, which uses
the explicit bound `oneFuncExpSquared_bound_paper_simplified` and assumes only `6 β k_t² ≤ 1`
(not `β ≤ 1/6`). The second theorem needs the condition `6 β k_t² ≤ 1` only at the left endpoint.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory ProbabilityTheory
open Classical

noncomputable section

variable {n : ℕ}

/-- Time choice on `[a,b]` with `(a,b) ⊂ (0,∞)` and the explicit moment bound: let `f` be `C³`
with values in `[ε, 1-ε]` and polynomially growing derivatives, `Var(f) > 0`, `0 < ρ < 1`,
`0 < r < 1` and
`6 β k_t(t)² ≤ 1` for `t ∈ (a,b)`, `β = r/(1-r)`. If `R_t` is continuous on `[a,b]`,
differentiable on `(a,b)` and `R_b - R_a ≤ Δ (b - a)`, then some `t₀ ∈ (a,b)` has
`E_ρ[|∇v_{t₀}(X) - ∇v_{t₀}(Y)|^(2r)] ≤ (Δ / section6_K_paperMoment_simplified ρ f t₀ r)^r`. -/
theorem section6_exists_time_moment_le_paperMoment_simplified_of_inc_le_interval
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_smooth : ContDiff ℝ 3 f)
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖^m))
    (hf_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j y, ‖gradient' (gradient' f · i) y j‖ ≤ C * (1 + ‖y‖^m))
    (hf_third_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j k y, ‖gradient' (gradient' (gradient' f · i) · j) y k‖ ≤ C * (1 + ‖y‖^m))
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    {μ : ℝ}
    (_h_mean : gaussianMean n f = μ)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    -- Interval for the mean-value-theorem step:
    (a b Δ : ℝ) (hab : a < b)
    (hpos : ∀ t ∈ Set.Ioo a b, 0 < t)
    (h_cont : ContinuousOn (fun s => R_t s f f ρ) (Set.Icc a b))
    (h_diff : DifferentiableOn ℝ (fun s => R_t s f f ρ) (Set.Ioo a b))
    (hinc : R_t b f f ρ - R_t a f f ρ ≤ Δ * (b - a))
    -- Regularity inputs for the derivative lower bound:
    (ε : ℝ) (hε : 0 < ε) (hε_half : ε ≤ 1/2)
    (hf_uniform_interior : ∀ x, ε ≤ f x ∧ f x ≤ 1 - ε)
    -- The moment exponent `r ∈ (0,1)`, with `β = r/(1-r)`:
    (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    -- Needed to ensure `K(t) > 0` so we can divide:
    (hVar : 0 < gaussianVariance' n f)
    -- The hypothesis `6 β k_t² ≤ 1` of Lemma 6.4, on the whole interval:
    (hβL : ∀ t ∈ Set.Ioo a b, 6 * (r / (1 - r)) * (k_t t) ^ 2 ≤ 1) :
    ∃ t₀ ∈ Set.Ioo a b,
      gaussianExpectation (n := n) ρ (fun x y =>
          (∑ i : Fin n, (gradient' (v_t t₀ f) x i - gradient' (v_t t₀ f) y i) ^ 2) ^ r) ≤
        (Δ / section6_K_paperMoment_simplified (n := n) ρ f t₀ r) ^ r := by
  -- Positivity of `K` and the derivative lower bound on `(a,b)`.
  have hK_pos :
      ∀ t ∈ Set.Ioo a b, 0 < section6_K_paperMoment_simplified (n := n) ρ f t r := by
    intro t ht
    have hA_lt :
        section6_A_paperMoment ρ r t < 1 :=
      section6_A_paperMoment_lt_one_of_numeric (ρ := ρ) (r := r) (t := t)
        hρ.1 hr0 hr1 (hβL t ht)
    exact section6_K_paperMoment_simplified_pos (n := n) (ρ := ρ) (f := f) (r := r) (t := t)
      hρ hVar hA_lt

  have h_deriv_lower :
      ∀ t ∈ Set.Ioo a b,
        section6_K_paperMoment_simplified (n := n) ρ f t r *
            (gaussianExpectation (n := n) ρ (fun x y =>
              (∑ i : Fin n, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2) ^ r)) ^ (1 / r) ≤
          deriv (fun s => R_t s f f ρ) t := by
    intro t ht
    have ht0 : 0 < t := hpos t ht
    exact section6_h_deriv_lower_paperMoment_simplified_of_numeric (n := n)
      (f := f) (hf_meas := hf_meas) (hf_smooth := hf_smooth)
      (hf_grad_growth := hf_grad_growth) (hf_hess_growth := hf_hess_growth)
      (hf_third_growth := hf_third_growth)
      (hf_range := hf_range)
      (ε := ε) (hε := hε) (hε_half := hε_half) (hf_uniform_interior := hf_uniform_interior)
      (ρ := ρ) (hρ := hρ) (r := r) (hr0 := hr0) (hr1 := hr1)
      (t := t) (ht := ht0) (hβL := hβL t ht)

  -- Apply the interval time-choice lemma with `K := section6_K_paperMoment_simplified`.
  simpa [div_eq_mul_inv] using
    (section6_exists_time_moment_le_divK_pow_interval (n := n)
      (f := f) (_h_mean := _h_mean) (ρ := ρ)
      (a := a) (b := b) (Δ := Δ) (hab := hab)
      (h_cont := h_cont) (h_diff := h_diff) (hinc := hinc)
      (r := r) (hr0 := hr0)
      (K := fun t => section6_K_paperMoment_simplified (n := n) ρ f t r)
      (hK_pos := hK_pos) (h_deriv_lower := h_deriv_lower))

/-- `section6_exists_time_moment_le_paperMoment_simplified_of_inc_le_interval` with the condition
`6 β k_t² ≤ 1` assumed only at `t = a > 0`; since `k_t` is antitone on `(0,∞)`, it then holds at
every `t ≥ a`. -/
theorem section6_exists_time_moment_le_paperMoment_simplified_of_inc_le_interval_of_left_numeric
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_smooth : ContDiff ℝ 3 f)
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖^m))
    (hf_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j y, ‖gradient' (gradient' f · i) y j‖ ≤ C * (1 + ‖y‖^m))
    (hf_third_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j k y, ‖gradient' (gradient' (gradient' f · i) · j) y k‖ ≤ C * (1 + ‖y‖^m))
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    {μ : ℝ}
    (_h_mean : gaussianMean n f = μ)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (a b Δ : ℝ) (hab : a < b) (ha0 : 0 < a)
    (h_cont : ContinuousOn (fun s => R_t s f f ρ) (Set.Icc a b))
    (h_diff : DifferentiableOn ℝ (fun s => R_t s f f ρ) (Set.Ioo a b))
    (hinc : R_t b f f ρ - R_t a f f ρ ≤ Δ * (b - a))
    (ε : ℝ) (hε : 0 < ε) (hε_half : ε ≤ 1/2)
    (hf_uniform_interior : ∀ x, ε ≤ f x ∧ f x ≤ 1 - ε)
    (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (hVar : 0 < gaussianVariance' n f)
    (hβa : 6 * (r / (1 - r)) * (k_t a) ^ 2 ≤ 1) :
    ∃ t₀ ∈ Set.Ioo a b,
      gaussianExpectation (n := n) ρ (fun x y =>
          (∑ i : Fin n, (gradient' (v_t t₀ f) x i - gradient' (v_t t₀ f) y i) ^ 2) ^ r) ≤
        (Δ / section6_K_paperMoment_simplified (n := n) ρ f t₀ r) ^ r := by
  have hβ0 : 0 ≤ (r / (1 - r) : ℝ) := by
    have hden : 0 < 1 - r := sub_pos.2 hr1
    exact div_nonneg hr0.le hden.le
  have hpos : ∀ t ∈ Set.Ioo a b, 0 < t := by
    intro t ht
    exact lt_trans ha0 ht.1
  have hβL : ∀ t ∈ Set.Ioo a b, 6 * (r / (1 - r)) * (k_t t) ^ 2 ≤ 1 := by
    intro t ht
    have haI : a ∈ Set.Ioi (0 : ℝ) := ha0
    have htI : t ∈ Set.Ioi (0 : ℝ) := lt_trans ha0 ht.1
    have hat : a ≤ t := le_of_lt ht.1
    exact six_mul_beta_mul_k_t_sq_le_one_of_le (β := (r / (1 - r))) hβ0 haI htI hat hβa
  exact section6_exists_time_moment_le_paperMoment_simplified_of_inc_le_interval (n := n)
    (f := f) (hf_meas := hf_meas) (hf_smooth := hf_smooth)
    (hf_grad_growth := hf_grad_growth) (hf_hess_growth := hf_hess_growth)
    (hf_third_growth := hf_third_growth)
    (hf_range := hf_range) (_h_mean := _h_mean) (ρ := ρ) (hρ := hρ)
    (a := a) (b := b) (Δ := Δ) (hab := hab) (hpos := hpos)
    (h_cont := h_cont) (h_diff := h_diff) (hinc := hinc)
    (ε := ε) (hε := hε) (hε_half := hε_half) (hf_uniform_interior := hf_uniform_interior)
    (r := r) (hr0 := hr0) (hr1 := hr1) (hVar := hVar)
    (hβL := hβL)

end

end Gaussian.RobustBorell
