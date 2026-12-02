import Gaussian.RobustBorell.DerivativeChain.MomentBound

/-!
# Time choice with the β-scaled moment bound

This file combines two steps of Section 6 of Mossel–Neeman, *Robust optimality of Gaussian noise
stability*:

* the time choice `section6_exists_time_moment_le_divK_pow`: from `R_1 - R_0 ≤ δ`, pick
  `t₀ ∈ (0,1)` with small derivative and turn a derivative lower bound
  `K(t) * E(t)^(1/r) ≤ dR_t/dt` into a bound on the moment `E(t₀)`;
* the derivative lower bound `section6_h_deriv_lower_of_simple_numeric`, built on the β-scaled
  moment bound, with `K(t) = section6_K ρ f t`.

The result is `∃ t₀ ∈ (0,1), E(t₀) ≤ (δ / section6_K ρ f t₀)^r`.

The hypotheses `hA_le` and `h_inv_le_half` contradict each other: `hA_le` gives
`0 < (1+ρ)(1-A) < 2` for `A = 4β k_t²/(1+ρ)`, while `h_inv_le_half` asks for
`1/((1+ρ)(1-A)) ≤ 1/2`. So `section6_exists_time_moment_le_scaledD0` holds vacuously; the usable
forms are in `Gaussian.RobustBorell.DerivativeChain.TimeChoice.PaperMoment` and
`Gaussian.RobustBorell.DerivativeChain.TimeChoice.PaperMomentSimplified`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory ProbabilityTheory
open Classical

noncomputable section

variable {n : ℕ}

/-- Time choice on `[0,1]` from the β-scaled moment bound: under the stated hypotheses, some
`t₀ ∈ (0,1)` has `E_ρ[|∇v_{t₀}(X) - ∇v_{t₀}(Y)|^(2r)] ≤ (δ / section6_K ρ f t₀)^r`. The hypotheses
`hA_le` and `h_inv_le_half` cannot hold together for `0 < ρ < 1` (see the module docstring), so
the statement is vacuous. -/
theorem section6_exists_time_moment_le_scaledD0
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_smooth : ContDiff ℝ 3 f)
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖^m))
    (hf_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j y, ‖gradient' (gradient' f · i) y j‖ ≤ C * (1 + ‖y‖^m))
    (hf_third_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j k y, ‖gradient' (gradient' (gradient' f · i) · j) y k‖ ≤ C * (1 + ‖y‖^m))
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (_h_mean : gaussianMean n f = 1/2)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1) (δ : ℝ)
    -- Regularity of `R_t` on `[0,1]`:
    (h_cont01 : ContinuousOn (fun s => R_t s f f ρ) (Set.Icc (0 : ℝ) 1))
    (h_diff01 : DifferentiableOn ℝ (fun s => R_t s f f ρ) (Set.Ioo (0 : ℝ) 1))
    -- Upper bound at time `1`:
    (hR1_le : R_t 1 f f ρ ≤ borellJ (1/2) (1/2) ρ)
    -- Regularity inputs for the derivative lower bound:
    (ε : ℝ) (hε : 0 < ε) (hε_half : ε ≤ 1/2)
    (hf_uniform_interior : ∀ x, ε ≤ f x ∧ f x ≤ 1 - ε)
    -- The moment exponent `r ∈ (0,1)`, with `β = r/(1-r)`:
    (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    -- Needed to ensure `K(t) > 0` so we can divide:
    (hVar : 0 < gaussianVariance' n f)
    -- Numeric hypotheses, assumed for all `t ∈ (0,1)`:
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
    (h_near_opt : gaussianNoiseStabilityJ' n ρ f f ≥ borellJ (1/2) (1/2) ρ - δ) :
    ∃ t₀ ∈ Set.Ioo (0 : ℝ) 1,
      gaussianExpectation (n := n) ρ (fun x y =>
          (∑ i : Fin n, (gradient' (v_t t₀ f) x i - gradient' (v_t t₀ f) y i) ^ 2) ^ r) ≤
        (δ / section6_K (n := n) ρ f t₀) ^ r := by
  -- Positivity of `K` and the derivative lower bound on `(0,1)`.
  have hK_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < section6_K (n := n) ρ f t := by
    intro t ht
    exact section6_K_pos (n := n) (ρ := ρ) (f := f) hρ hVar t
  have h_deriv_lower :
      ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        section6_K (n := n) ρ f t *
            (gaussianExpectation (n := n) ρ (fun x y =>
              (∑ i : Fin n, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2) ^ r)) ^ (1 / r) ≤
          deriv (fun s => R_t s f f ρ) t :=
    section6_h_deriv_lower_of_simple_numeric (n := n)
      (f := f) (hf_meas := hf_meas) (hf_smooth := hf_smooth)
      (hf_grad_growth := hf_grad_growth) (hf_hess_growth := hf_hess_growth)
      (hf_third_growth := hf_third_growth)
      (hf_range := hf_range)
      (ε := ε) (hε := hε) (hε_half := hε_half) (hf_uniform_interior := hf_uniform_interior)
      (ρ := ρ) (hρ := hρ) (r := r) (hr0 := hr0) (hr1 := hr1)
      (hA_le := hA_le) (h_exp_ge_one := h_exp_ge_one)
      (h_inv_le_half := h_inv_le_half)

  -- Apply the time-choice lemma with `K := section6_K`.
  simpa [div_eq_mul_inv] using
    (section6_exists_time_moment_le_divK_pow (n := n)
      (f := f) (hf_meas := hf_meas) (hf_range := hf_range) (_h_mean := _h_mean)
      (ρ := ρ) (hρ := hρ) (δ := δ)
      (h_cont01 := h_cont01) (h_diff01 := h_diff01) (hR1_le := hR1_le)
      (r := r) (hr0 := hr0) (K := fun t => section6_K (n := n) ρ f t)
      (hK_pos := hK_pos) (h_deriv_lower := h_deriv_lower) (h_near_opt := h_near_opt))

end

end Gaussian.RobustBorell
