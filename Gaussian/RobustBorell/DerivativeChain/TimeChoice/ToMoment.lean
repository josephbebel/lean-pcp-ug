import Gaussian.RobustBorell.Slope.Statements

/-!
# Choosing a time with a small gradient moment

This file proves the mean-value-theorem step (the choice of time) in Section 6 of Mossel–Neeman,
*Robust optimality of Gaussian noise stability*. Write
`E(t) = E_ρ[|∇v_t(X) - ∇v_t(Y)|^(2r)]` for the correlated gradient-difference moment. If the
deficit is at most `δ` (so that `R_1 - R_0 ≤ δ`) and `K(t) * E(t)^(1/r) ≤ dR_t/dt` on `(0,1)`,
then some `t₀ ∈ (0,1)` has `E(t₀) ≤ (δ / K(t₀))^r` (`section6_exists_time_moment_le_divK_pow`).
No other constant depending on `δ` enters, so the bound tends to `0` with `δ`.

The file also proves the increment bound `R_1 - R_0 ≤ δ` (`section6_inc_le_delta_unit`), the same
step on an arbitrary interval `[a,b]` (`section6_exists_time_moment_le_divK_pow_interval`), and the
case `r = 1` (`section6_exists_time_gradEnergy_le_divK`).
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory
open Classical

noncomputable section

variable {n : ℕ}

/-- Time choice on `[0,1]`: let `0 ≤ f ≤ 1`, let `R_t` be continuous on `[0,1]` and differentiable
on `(0,1)` with `R_1 ≤ J(1/2,1/2;ρ)`, and let `K > 0` satisfy `K(t) * E(t)^(1/r) ≤ dR_t/dt` on
`(0,1)`. If `gaussianNoiseStabilityJ' n ρ f f ≥ J(1/2,1/2;ρ) - δ`, then there is `t₀ ∈ (0,1)` with
`E(t₀) ≤ (δ / K(t₀))^r`. -/
lemma section6_exists_time_moment_le_divK_pow
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (_h_mean : gaussianMean n f = 1/2)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1) (δ : ℝ)
    -- Regularity of `R_t` on `[0,1]`:
    (h_cont01 : ContinuousOn (fun s => R_t s f f ρ) (Set.Icc (0 : ℝ) 1))
    (h_diff01 : DifferentiableOn ℝ (fun s => R_t s f f ρ) (Set.Ioo (0 : ℝ) 1))
    -- Upper bound at time `1`:
    (hR1_le : R_t 1 f f ρ ≤ borellJ (1/2) (1/2) ρ)
    -- The derivative lower bound `K(t) * E(t)^(1/r) ≤ dR_t/dt`:
    (r : ℝ) (hr0 : 0 < r)
    (K : ℝ → ℝ)
    (hK_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < K t)
    (h_deriv_lower :
      ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        K t *
            (gaussianExpectation (n := n) ρ (fun x y =>
              (∑ i : Fin n, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2) ^ r)) ^ (1 / r) ≤
          deriv (fun s => R_t s f f ρ) t)
    (h_near_opt : gaussianNoiseStabilityJ' n ρ f f ≥ borellJ (1/2) (1/2) ρ - δ) :
    ∃ t₀ ∈ Set.Ioo (0 : ℝ) 1,
      gaussianExpectation (n := n) ρ (fun x y =>
          (∑ i : Fin n, (gradient' (v_t t₀ f) x i - gradient' (v_t t₀ f) y i) ^ 2) ^ r) ≤
        (δ / (K t₀)) ^ r := by
  -- Identify `R_t 0` with the `J`-noise-stability and bound the increment on `[0,1]` by `δ`.
  let γn : MeasureTheory.Measure (Fin n → ℝ) :=
    MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  have hf_int : MeasureTheory.Integrable f γn := by
    refine MeasureTheory.Integrable.of_bound (hf_meas.aestronglyMeasurable) 1 ?_
    filter_upwards with x
    have hx := hf_range x
    have h_abs : |f x| ≤ 1 := by
      refine abs_le.2 ?_
      exact ⟨by linarith [hx.1], hx.2⟩
    simpa [Real.norm_eq_abs] using h_abs

  have hR0 : R_t 0 f f ρ = gaussianNoiseStabilityJ' n ρ f f :=
    R_t_at_zero (n := n) f f ρ hf_int hf_int
  have hR0_ge : borellJ (1/2) (1/2) ρ - δ ≤ R_t 0 f f ρ := by
    simpa [hR0] using h_near_opt
  have hinc : R_t 1 f f ρ - R_t 0 f f ρ ≤ δ := by
    linarith [hR1_le, hR0_ge]

  -- Choose `t₀ ∈ (0,1)` with `deriv ≤ δ`.
  obtain ⟨t₀, ht₀, hderiv_le⟩ :=
    Gaussian.RobustBorell.exists_time_deriv_le_of_inc_le (R := fun s => R_t s f f ρ) (T := (0 : ℝ)) (δ := δ)
      (by simpa using h_cont01) (by simpa using h_diff01) (by simpa using hinc)
  have ht₀' : t₀ ∈ Set.Ioo (0 : ℝ) 1 := by
    simpa using ht₀

  -- The moment `E(t₀)`.
  set X : ℝ :=
    gaussianExpectation (n := n) ρ (fun x y =>
      (∑ i : Fin n, (gradient' (v_t t₀ f) x i - gradient' (v_t t₀ f) y i) ^ 2) ^ r) with hX
  have hX0 : 0 ≤ X := by
    -- Integral of a nonnegative function.
    have hnonneg :
        0 ≤ᵐ[MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)]
          (fun xy : Fin n → ℝ × ℝ =>
            (∑ i : Fin n,
                (gradient' (v_t t₀ f) (fun i => (xy i).1) i -
                  gradient' (v_t t₀ f) (fun i => (xy i).2) i) ^ 2) ^ r) := by
      refine Filter.Eventually.of_forall (fun xy => ?_)
      have : 0 ≤ ∑ i : Fin n,
          (gradient' (v_t t₀ f) (fun i => (xy i).1) i -
            gradient' (v_t t₀ f) (fun i => (xy i).2) i) ^ 2 :=
        Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      exact Real.rpow_nonneg this _
    subst X
    simpa [gaussianExpectation] using MeasureTheory.integral_nonneg_of_ae hnonneg

  -- Use the lower bound at `t₀` plus `deriv ≤ δ` to bound `X`.
  have hmul_le : K t₀ * X ^ (1 / r) ≤ δ := by
    have hlow : K t₀ * X ^ (1 / r) ≤ deriv (fun s => R_t s f f ρ) t₀ := by
      have := h_deriv_lower t₀ ht₀'
      simpa [hX] using this
    exact le_trans hlow hderiv_le

  have hK0 : 0 < K t₀ := hK_pos t₀ ht₀'
  have hX_le : X ≤ (δ / (K t₀ * 1)) ^ r := by
    have := Gaussian.RobustBorell.rpow_le_of_mul_rpow_le (r := r) (K := K t₀) (W := (1 : ℝ)) (U := δ) (X := X)
      hr0 hK0 (by norm_num : (0 : ℝ) < 1) hX0 (by simpa [mul_assoc] using hmul_le)
    simpa using this

  refine ⟨t₀, ht₀', ?_⟩
  simpa [hX, mul_one] using hX_le

end

/-! ## Increment bound on `[0,1]` from near-optimality -/

/-- If `R_1 ≤ J(1/2,1/2;ρ)` and `gaussianNoiseStabilityJ' n ρ f f ≥ J(1/2,1/2;ρ) - δ`, then
`R_1 - R_0 ≤ δ`. The proof identifies `R_0` with `gaussianNoiseStabilityJ' n ρ f f`
(`R_t_at_zero`). -/
lemma section6_inc_le_delta_unit
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (_h_mean : gaussianMean n f = 1 / 2)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1) (δ : ℝ)
    (hR1_le : R_t 1 f f ρ ≤ borellJ (1 / 2) (1 / 2) ρ)
    (h_near_opt : gaussianNoiseStabilityJ' n ρ f f ≥ borellJ (1 / 2) (1 / 2) ρ - δ) :
    R_t 1 f f ρ - R_t 0 f f ρ ≤ δ := by
  -- Identify `R_t 0` with `gaussianNoiseStabilityJ'`.
  let γn : MeasureTheory.Measure (Fin n → ℝ) :=
    MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  have hf_int : MeasureTheory.Integrable f γn := by
    refine MeasureTheory.Integrable.of_bound (hf_meas.aestronglyMeasurable) 1 ?_
    filter_upwards with x
    have hx := hf_range x
    have h_abs : |f x| ≤ 1 := by
      refine abs_le.2 ?_
      exact ⟨by linarith [hx.1], hx.2⟩
    simpa [Real.norm_eq_abs] using h_abs
  have hR0 : R_t 0 f f ρ = gaussianNoiseStabilityJ' n ρ f f :=
    R_t_at_zero (n := n) f f ρ hf_int hf_int
  have hR0_ge : borellJ (1 / 2) (1 / 2) ρ - δ ≤ R_t 0 f f ρ := by
    simpa [hR0] using h_near_opt
  linarith

/-! ## Time choice on an arbitrary interval -/

/-- Time choice on an interval `[a,b]`: if `R_t` is continuous on `[a,b]`, differentiable on
`(a,b)`, `R_b - R_a ≤ Δ (b - a)`, and `K > 0` satisfies `K(t) * E(t)^(1/r) ≤ dR_t/dt` on `(a,b)`,
then some `t₀ ∈ (a,b)` has `E(t₀) ≤ (Δ / K(t₀))^r`.

Mossel–Neeman apply the mean-value theorem on `[t, t(1+α)]`, where the derivative bound is
`δ/(α t)`. Bounding the increment `R_b - R_a` by the deficit is a separate step. -/
lemma section6_exists_time_moment_le_divK_pow_interval
    (f : (Fin n → ℝ) → ℝ)
    {μ : ℝ}
    (_h_mean : gaussianMean n f = μ)
    (ρ : ℝ)
    (a b Δ : ℝ) (hab : a < b)
    (h_cont : ContinuousOn (fun s => R_t s f f ρ) (Set.Icc a b))
    (h_diff : DifferentiableOn ℝ (fun s => R_t s f f ρ) (Set.Ioo a b))
    (hinc : R_t b f f ρ - R_t a f f ρ ≤ Δ * (b - a))
    (r : ℝ) (hr0 : 0 < r)
    (K : ℝ → ℝ)
    (hK_pos : ∀ t ∈ Set.Ioo a b, 0 < K t)
    (h_deriv_lower :
      ∀ t ∈ Set.Ioo a b,
        K t *
            (gaussianExpectation (n := n) ρ (fun x y =>
              (∑ i : Fin n, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2) ^ r)) ^ (1 / r) ≤
          deriv (fun s => R_t s f f ρ) t) :
    ∃ t₀ ∈ Set.Ioo a b,
      gaussianExpectation (n := n) ρ (fun x y =>
          (∑ i : Fin n, (gradient' (v_t t₀ f) x i - gradient' (v_t t₀ f) y i) ^ 2) ^ r) ≤
        (Δ / (K t₀)) ^ r := by
  -- Choose `t₀` with small derivative on `(a,b)` by MVT.
  obtain ⟨t₀, ht₀, hderiv_le⟩ :=
    Gaussian.RobustBorell.exists_time_deriv_le_of_inc_le_interval
      (R := fun s => R_t s f f ρ) (a := a) (b := b) (δ := Δ)
      hab (by simpa using h_cont) (by simpa using h_diff) (by simpa using hinc)
  have ht₀' : t₀ ∈ Set.Ioo a b := by simpa using ht₀

  -- The moment `E(t₀)`.
  set X : ℝ :=
    gaussianExpectation (n := n) ρ (fun x y =>
      (∑ i : Fin n, (gradient' (v_t t₀ f) x i - gradient' (v_t t₀ f) y i) ^ 2) ^ r) with hX
  have hX0 : 0 ≤ X := by
    have hnonneg :
        0 ≤ᵐ[MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)]
          (fun xy : Fin n → ℝ × ℝ =>
            (∑ i : Fin n,
                (gradient' (v_t t₀ f) (fun i => (xy i).1) i -
                  gradient' (v_t t₀ f) (fun i => (xy i).2) i) ^ 2) ^ r) := by
      refine Filter.Eventually.of_forall (fun xy => ?_)
      have : 0 ≤ ∑ i : Fin n,
          (gradient' (v_t t₀ f) (fun i => (xy i).1) i -
            gradient' (v_t t₀ f) (fun i => (xy i).2) i) ^ 2 :=
        Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      exact Real.rpow_nonneg this _
    subst X
    simpa [gaussianExpectation] using MeasureTheory.integral_nonneg_of_ae hnonneg

  -- Use the lower bound at `t₀` plus `deriv ≤ Δ` to bound `X`.
  have hmul_le : K t₀ * X ^ (1 / r) ≤ Δ := by
    have hlow : K t₀ * X ^ (1 / r) ≤ deriv (fun s => R_t s f f ρ) t₀ := by
      have := h_deriv_lower t₀ ht₀'
      simpa [hX] using this
    exact le_trans hlow hderiv_le

  have hK0 : 0 < K t₀ := hK_pos t₀ ht₀'
  have hX_le : X ≤ (Δ / (K t₀ * 1)) ^ r := by
    have := Gaussian.RobustBorell.rpow_le_of_mul_rpow_le (r := r) (K := K t₀) (W := (1 : ℝ)) (U := Δ) (X := X)
      hr0 hK0 (by norm_num : (0 : ℝ) < 1) hX0 (by simpa [mul_assoc] using hmul_le)
    simpa using this

  refine ⟨t₀, ht₀', ?_⟩
  simpa [hX, mul_one] using hX_le

/-! ## The case `r = 1` -/

/-- The case `r = 1` of `section6_exists_time_moment_le_divK_pow`: under the same hypotheses, with
`K(t) * E_ρ[|∇v_t(X) - ∇v_t(Y)|²] ≤ dR_t/dt` on `(0,1)`, some `t₀ ∈ (0,1)` has
`E_ρ[|∇v_{t₀}(X) - ∇v_{t₀}(Y)|²] ≤ δ / K(t₀)`. -/
lemma section6_exists_time_gradEnergy_le_divK
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (_h_mean : gaussianMean n f = 1/2)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1) (δ : ℝ)
    (h_cont01 : ContinuousOn (fun s => R_t s f f ρ) (Set.Icc (0 : ℝ) 1))
    (h_diff01 : DifferentiableOn ℝ (fun s => R_t s f f ρ) (Set.Ioo (0 : ℝ) 1))
    (hR1_le : R_t 1 f f ρ ≤ borellJ (1/2) (1/2) ρ)
    (K : ℝ → ℝ)
    (hK_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < K t)
    (h_deriv_lower :
      ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        K t *
            gaussianExpectation (n := n) ρ (fun x y =>
              (∑ i : Fin n, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2)) ≤
          deriv (fun s => R_t s f f ρ) t)
    (h_near_opt : gaussianNoiseStabilityJ' n ρ f f ≥ borellJ (1/2) (1/2) ρ - δ) :
    ∃ t₀ ∈ Set.Ioo (0 : ℝ) 1,
      gaussianExpectation (n := n) ρ (fun x y =>
          ∑ i : Fin n, (gradient' (v_t t₀ f) x i - gradient' (v_t t₀ f) y i) ^ 2) ≤
        δ / (K t₀) := by
  -- Apply the general lemma with `r = 1`.
  have hr0 : (0 : ℝ) < 1 := by norm_num
  obtain ⟨t₀, ht₀, h_moment⟩ :=
    section6_exists_time_moment_le_divK_pow (n := n)
      (f := f) (hf_meas := hf_meas) (hf_range := hf_range) (_h_mean := _h_mean)
      (ρ := ρ) (hρ := hρ) (δ := δ)
      (h_cont01 := h_cont01) (h_diff01 := h_diff01) (hR1_le := hR1_le)
      (r := (1 : ℝ)) (hr0 := hr0) (K := K) (hK_pos := hK_pos)
      (h_deriv_lower := by
        intro t ht
        have := h_deriv_lower t ht
        simpa using this)
      (h_near_opt := h_near_opt)
  refine ⟨t₀, ht₀, ?_⟩
  simpa using h_moment

end Gaussian.RobustBorell
