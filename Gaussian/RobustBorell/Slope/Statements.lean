import Gaussian.RobustBorell.Base.MvtRpowHelpers
import Gaussian.RobustBorell.DerivativeBound.OneFunc.Core
import Gaussian.NoiseOp.Limits
import Gaussian.RobustBorell.DerivativeBound.OneFunc.NoMemLp
import Gaussian.RobustBorell.Vt.WeightMoment
import Gaussian.RobustBorell.FirstMoment.Sharp
import Gaussian.RobustBorell.Base.DerivativeChainAlgebra
import Gaussian.RobustBorell.Base.TimeChoiceExistence
import Gaussian.RobustBorell.Weight.Algebra
import Gaussian.RobustBorell.Weight.Analytic
import Gaussian.RobustBorell.Weight.Bridge.Basic
import Gaussian.Borell.RtPath.BoundaryValues

/-!
# Section 6 inputs: sharp Lipschitz bound, weight bound, derivative chain

Three inputs to the one-function robust Borell argument of Section 6 of Mossel–Neeman, *Robust
optimality of Gaussian noise stability*:

* `lipschitzWith_v_t_smooth_sharp`: `v_t = Φ⁻¹ ∘ P_t f` is `k_t t`-Lipschitz for the Euclidean
  metric;
* `vt_h_weight_section6`: the reverse-Hölder weight bound `h_weight` of
  `derivative_lower_bound_1_func`, from the exp-squared moment bound at a median of `v_t`;
* `derivative_lower_bound_chain_section6`: from near-optimality and a lower bound on the
  derivative of `s ↦ R_s`, a time `t` at which the correlated gradient moment of `v_t` is
  bounded by a multiple of the deficit `δ`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

variable {n : ℕ}

/-! ## Section 6: sharp Lipschitz and weight inputs -/

/--
`v_t = Φ⁻¹ ∘ P_t f` is `k_t t`-Lipschitz on `GaussianSpaceEuc n` (Euclidean metric), for
`0 < t` and a `C²` function `f` with values in `[0,1]`, polynomially growing gradient and
`P_t f` valued in `(0,1)`. The constant does not depend on `n`. This restates
`HalfspaceFirstMoment.lipschitzWith_v_t_smooth_sharp_euc`.
-/
lemma lipschitzWith_v_t_smooth_sharp
    (t : ℝ) (ht : 0 < t)
    (f : (Fin n → ℝ) → ℝ)
    (hf_smooth : ContDiff ℝ 2 f)
    (hf_bound : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ j y, ‖gradient' f y j‖ ≤ C * (1 + ‖y‖ ^ m))
    (hf_interior : ∀ x, ornsteinUhlenbeck' n t f x ∈ Set.Ioo (0 : ℝ) 1) :
    LipschitzWith ⟨k_t t, (k_t_pos t ht).le⟩ (fun x : GaussianSpaceEuc n => v_t t f x.ofLp) := by
  exact HalfspaceFirstMoment.lipschitzWith_v_t_smooth_sharp_euc (n := n)
    (t := t) ht (f := f) hf_smooth hf_bound hf_grad_growth hf_interior

/--
The reverse-Hölder weight bound `h_weight` of `derivative_lower_bound_1_func`:
`E_ρ[exp(β Q(v_t(X), v_t(Y)))]^{-(1-r)/r} ≥ (c · Var f)^{(1 + k_t t)²}` with `β = r/(1-r)`
and `c = 1/(32π)`.

The hypotheses are `0 < ρ < 1`, `0 < t`, `0 < r < 1`, `0 < f < 1` everywhere, the smallness
condition `2β k_t² / (1 - ρ) < 1`, the `k_t t`-Lipschitz bound for `v_t`, and the exp-squared
moment bound `E_ρ[exp(β Q)] ≤ (16π)^{β(1 + k_t)²} exp(β M² / 2)` at every median `M` of `v_t`.
-/
lemma vt_h_weight_section6
    (f : (Fin n → ℝ) → ℝ)
    (t ρ r : ℝ)
    (hf_meas : Measurable f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hf_uniform_interior : ∀ x, (0 : ℝ) < f x ∧ f x < 1)
    (_hf_smooth : ContDiff ℝ 2 f)
    (_hf_grad_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖ ^ m))
    (hρ : 0 < ρ ∧ ρ < 1) (ht : 0 < t)
    (hr0 : 0 < r) (hr1 : r < 1)
    -- Smallness of `β = r/(1-r)`: `2β k_t² / (1 - ρ) < 1`, which makes `exp(β Q)` integrable.
    (hβ_small : 0 ≤ (r / (1 - r)) ∧ (2 * (r / (1 - r)) / (1 - ρ)) * (k_t t) ^ 2 < 1)
    -- The `k_t t`-Lipschitz bound for `v_t` (`lipschitzWith_v_t_smooth_sharp`) and the
    -- exp-squared moment bound at every median `M` of `v_t`:
    (hv_lip_euc :
      LipschitzWith ⟨k_t t, (k_t_pos t ht).le⟩ (fun x : GaussianSpaceEuc n => v_t t f x.ofLp))
    (h_moment :
      ∀ M : ℝ,
        (1 / 2 : ENNReal) ≤
            (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))
              {x : Fin n → ℝ | v_t t f x ≤ M} →
          (1 / 2 : ENNReal) ≤
            (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))
              {x : Fin n → ℝ | v_t t f x ≥ M} →
          gaussianExpectation (n := n) ρ (fun x y =>
              Real.exp ((r / (1 - r)) * quadraticFormQ (v_t t f x) (v_t t f y) ρ)) ≤
            (16 * Real.pi) ^ ((r / (1 - r)) * (1 + k_t t) ^ 2) *
              Real.exp ((r / (1 - r)) * M ^ 2 / 2)) :
    (gaussianExpectation (n := n) ρ (fun x y =>
        Real.exp ((r / (1 - r)) * quadraticFormQ (v_t t f x) (v_t t f y) ρ))) ^
        (-(1 - r) / r) ≥ (c * gaussianVariance' n f) ^ ((1 + k_t t) ^ 2) := by
  classical
  -- `P_t f` takes values in `(0,1)`.
  have hf0 : ∀ x, 0 ≤ f x := fun x => (hf_range x).1
  have hf1 : ∀ x, f x ≤ 1 := fun x => (hf_range x).2
  have hPt_interior : ∀ x, ornsteinUhlenbeck' n t f x ∈ Set.Ioo (0 : ℝ) 1 := by
    intro x
    refine ⟨?_, ?_⟩
    · refine ornsteinUhlenbeck'_pos (n := n) (t := t) (f := f) (x := x)
        (hf_pos := fun y => (hf_uniform_interior y).1) (hf_bdd := fun y => (hf_range y).2) hf_meas
    · refine ornsteinUhlenbeck'_lt_one (n := n) (t := t) (f := f) (x := x)
        (hf_lt := fun y => (hf_uniform_interior y).2) (hf_nonneg := fun y => (hf_range y).1) hf_meas

  -- Choose a median `M` for `v_t t f`.
  obtain ⟨M, hMle, hMge⟩ :=
    DerivativeLowerBound.exists_median_half_v_t_gaussianPi (n := n) (t := t) (f := f) hf_meas

  -- Integrability of `exp(β Q)` (`integrable_exp_mul_quadraticFormQ`), from the Lipschitz
  -- bound, the median and the smallness of `β`.
  set β : ℝ := r / (1 - r)
  have hβ0 : 0 ≤ β := hβ_small.1
  have h_int :
      MeasureTheory.Integrable
        (fun xy : Fin n → ℝ × ℝ =>
          Real.exp (β *
            quadraticFormQ (v_t t f (fun i => (xy i).1)) (v_t t f (fun i => (xy i).2)) ρ))
        (MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)) := by
    have hlam :
        (2 * β / (1 - ρ)) * (k_t t) ^ 2 < 1 := by
      simpa [β, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hβ_small.2
    simpa [β] using
      (Gaussian.RobustBorell.integrable_exp_mul_quadraticFormQ (n := n) (ρ := ρ) (β := β) hρ hβ0
        (v := v_t t f) (L := k_t t) (k_t_pos t ht) hv_lip_euc M
        (by simpa using hMle) (by simpa using hMge) hlam)

  -- The exp-squared moment bound at the median `M`.
  have hE_le :
      gaussianExpectation (n := n) ρ (fun x y =>
          Real.exp ((r / (1 - r)) * quadraticFormQ (v_t t f x) (v_t t f y) ρ)) ≤
        (16 * Real.pi) ^ ((r / (1 - r)) * (1 + k_t t) ^ 2) *
          Real.exp ((r / (1 - r)) * M ^ 2 / 2) := by
    simpa [β] using h_moment M hMle hMge

  -- The rest is exponent algebra (`vt_h_weight_of_scaled_D0`).
  have h :=
    Gaussian.RobustBorell.vt_h_weight_of_scaled_D0 (n := n)
      (f := f) (t := t) (ρ := ρ) (r := r)
      (hf_meas := hf_meas) (hf0 := hf0) (hf1 := hf1)
      (ht := ht) (hρ := hρ) (hr0 := hr0) (hr1 := hr1)
      (L := k_t t) (hL := k_t_pos t ht) (hv_lip_euc := hv_lip_euc)
      (M := M) (h_median_le := hMle) (h_median_ge := hMge)
      (hf_interior := hPt_interior)
      (h_int := by simpa [β] using h_int)
      (h_moment := by simpa using hE_le)
  simpa using h

/--
The derivative chain of Section 6. Let `f` be measurable with values in `[0,1]`, `0 < μ < 1`,
`0 < δ`, and suppose that `s ↦ R_s(f, f)` is continuous on `[0,1]` and differentiable on
`(0,1)`, that `R_1 ≤ J(μ, μ; ρ)`, that `f` is `δ`-near-optimal
(`J(f, f; ρ) ≥ J(μ, μ; ρ) - δ`), and that `K s · X_s^{1/r} ≤ (d/ds) R_s` on `(0,1)`, where
`X_s = E_ρ[‖∇v_s(X) - ∇v_s(Y)‖^{2r}]`, `0 < r < 1` and `K > 0`. Then there are `t > 0`,
`r ∈ (0,1)` and `C > 0` with `X_t ≤ C δ`.

The proof picks `t ∈ (0,1)` with `(d/ds) R_s ≤ δ` at `s = t` and takes
`C = (δ / K t)^r / δ`. Since `C` is quantified after `δ`, the conclusion by itself does not
record this dependence.
-/
lemma derivative_lower_bound_chain_section6
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (μ : ℝ) (hμ : 0 < μ ∧ μ < 1)
    (ρ : ℝ)
    (δ : ℝ) (hδ : 0 < δ)
    -- Regularity hypotheses needed to apply the mean value theorem and the derivative lower bound.
    (h_cont01 : ContinuousOn (fun s => R_t s f f ρ) (Set.Icc (0 : ℝ) 1))
    (h_diff01 : DifferentiableOn ℝ (fun s => R_t s f f ρ) (Set.Ioo (0 : ℝ) 1))
    -- Upper bound at time `1`.
    (hR1_le : R_t 1 f f ρ ≤ borellJ μ μ ρ)
    -- The derivative lower bound `K s · X_s^{1/r} ≤ (d/ds) R_s` on `(0,1)`.
    (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (K : ℝ → ℝ)
    (hK_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < K t)
    (h_deriv_lower :
      ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        K t *
            (gaussianExpectation (n := n) ρ (fun x y =>
              (∑ i : Fin n, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2) ^ r)) ^ (1 / r) ≤
          deriv (fun s => R_t s f f ρ) t)
    (h_near_opt : gaussianNoiseStabilityJ' n ρ f f ≥ borellJ μ μ ρ - δ) :
    ∃ (t : ℝ), 0 < t ∧
      ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      ∃ C : ℝ, 0 < C ∧
        gaussianExpectation (n := n) ρ (fun x y =>
            (∑ i : Fin n, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2) ^ r) ≤
          C * δ := by
  classical
  -- Integrability of `f` under `γⁿ`, used to identify `R_t 0` with noise stability.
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
  have hR0_ge : borellJ μ μ ρ - δ ≤ R_t 0 f f ρ := by
    -- rewrite the near-optimality hypothesis in terms of `R_t 0`
    simpa [hR0] using h_near_opt
  have hinc : R_t 1 f f ρ - R_t 0 f f ρ ≤ δ := by
    linarith [hR1_le, hR0_ge]

  -- Choose a time `t0 ∈ (0,1)` with `deriv ≤ δ`.
  obtain ⟨t0, ht0, hderiv_le⟩ :=
    Gaussian.RobustBorell.exists_time_deriv_le_of_inc_le (R := fun s => R_t s f f ρ) (T := (0 : ℝ)) (δ := δ)
      (by simpa using h_cont01) (by simpa using h_diff01) (by simpa using hinc)
  have ht0_pos : 0 < t0 := ht0.1

  -- Abbreviate the correlated gradient' `r`-moment at `t0`.
  set X : ℝ :=
    gaussianExpectation (n := n) ρ (fun x y =>
      (∑ i : Fin n, (gradient' (v_t t0 f) x i - gradient' (v_t t0 f) y i) ^ 2) ^ r) with hX
  have hX0 : 0 ≤ X := by
    -- Integral of a nonnegative function.
    have hnonneg :
        0 ≤ᵐ[MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)]
          (fun xy : Fin n → ℝ × ℝ =>
            (∑ i : Fin n,
                (gradient' (v_t t0 f) (fun i => (xy i).1) i -
                  gradient' (v_t t0 f) (fun i => (xy i).2) i) ^ 2) ^ r) := by
      refine Filter.Eventually.of_forall (fun xy => ?_)
      have : 0 ≤ ∑ i : Fin n,
          (gradient' (v_t t0 f) (fun i => (xy i).1) i -
            gradient' (v_t t0 f) (fun i => (xy i).2) i) ^ 2 :=
        Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      exact Real.rpow_nonneg this _
    subst X
    simpa [gaussianExpectation] using MeasureTheory.integral_nonneg_of_ae hnonneg

  -- Use the lower bound at `t0` plus `deriv ≤ δ` to bound `X`.
  have hmul_le : K t0 * X ^ (1 / r) ≤ δ := by
    have hlow : K t0 * X ^ (1 / r) ≤ deriv (fun s => R_t s f f ρ) t0 := by
      have ht0' : t0 ∈ Set.Ioo (0 : ℝ) 1 := by
        simpa using ht0
      have := h_deriv_lower t0 ht0'
      simpa [hX] using this
    exact le_trans hlow hderiv_le

  have ht0' : t0 ∈ Set.Ioo (0 : ℝ) 1 := by
    simpa using ht0
  have hK0 : 0 < K t0 := hK_pos t0 ht0'
  have hX_le : X ≤ (δ / (K t0 * 1)) ^ r := by
    have := Gaussian.RobustBorell.rpow_le_of_mul_rpow_le (r := r) (K := K t0) (W := (1 : ℝ)) (U := δ) (X := X)
      hr0 hK0 (by norm_num : (0 : ℝ) < 1) hX0 (by simpa [mul_assoc] using hmul_le)
    simpa using this

  -- `C = (δ / K t0)^r / δ`, so that `C δ = (δ / K t0)^r`.
  set C : ℝ := ((δ / (K t0)) ^ r) / δ
  have hC_pos : 0 < C := by
    have hδpos : 0 < δ := hδ
    have hδKpos : 0 < δ / (K t0) := div_pos hδpos hK0
    have : 0 < (δ / (K t0)) ^ r := Real.rpow_pos_of_pos hδKpos _
    exact div_pos this hδpos

  refine ⟨t0, ht0_pos, r, hr0, hr1, C, hC_pos, ?_⟩
  have hC_mul : C * δ = (δ / (K t0)) ^ r := by
    have hδne : δ ≠ 0 := ne_of_gt hδ
    simp [C, div_eq_mul_inv, hδne, mul_comm]
  have hX_le' : X ≤ C * δ := by
    have : X ≤ (δ / (K t0)) ^ r := by
      simpa [mul_one] using hX_le
    simpa [hC_mul] using this
  simpa [hX] using hX_le'

end Gaussian.RobustBorell
