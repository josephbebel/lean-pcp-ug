import Gaussian.RobustBorell.Lipschitz.TailMoment
import Gaussian.RobustBorell.Lipschitz.ExpSq
import Gaussian.RobustBorell.ExpSquared.Basic
import Gaussian.RobustBorell.DerivativeBound.WeightMomentBound
import Gaussian.RobustBorell.ExpSquared.ExpIneq
import Gaussian.RobustBorell.ExpSquared.Numeric
import Gaussian.RobustBorell.ExpSquared.IntegralAlgebra
import Gaussian.RobustBorell.ExpSquared.Dominate
import Gaussian.RobustBorell.ExpSquared.DominateEuc
import Gaussian.RobustBorell.Lipschitz.ExpMomentEuc
import Gaussian.RobustBorell.Vt.SharpLipschitz
import Gaussian.RobustBorell.Vt.Median
import Gaussian.RobustBorell.DerivativeBound.D0PowHelpers
import Gaussian.RobustBorell.DerivativeBound.D0Pow
import Gaussian.RobustBorell.Weight.Bridge.Basic
import Gaussian.Hermite.Expansion.BorellPoincare
import Gaussian.Hermite.Multivariate
import Mathlib.MeasureTheory.Function.L2Space
import Gaussian.Measure.Basic

/-!
# The one-function exponential-moment bound (Lemma 6.4)

This file follows the proof of Lemma 6.4 of Mossel–Neeman, *Robust optimality of Gaussian noise
stability*, which bounds `E_ρ exp(β Q(v(X), v(Y), ρ)) ≤ C * exp(M²/2)` for a Lipschitz `v` with
median `M`, and proves the bound that this proof gives with all constants explicit (the
coefficient of `M²` in the exponent then depends on `β`, `ρ` and the Lipschitz constant). Writing
`β Q = a + b` with `a = β (v(X) - v(Y))²/(2(1-ρ²))` and `b = β v(X) v(Y)/(1+ρ)`, the proof applies
Cauchy–Schwarz and bounds

* `E exp(2a)` by the exponential-moment bound for Lipschitz differences
  (`Gaussian.RobustBorell.lipschitz_exp_moment_bound`, Lemma 6.3 of the paper), and
* `E exp(2b)` by Gaussian concentration around the median
  (`Gaussian.RobustBorell.lipschitz_exp_sq_moment_bound`, Lemma 4.4 of the paper), after
  `2xy ≤ x² + y²`.

## Main results

* `oneFuncExpSquared_bound_paper`, `oneFuncExpSquared_bound_paper_euc`: the explicit bound, for `v`
  Lipschitz for the sup norm and for the Euclidean norm respectively.
* `integrable_exp_mul_quadraticFormQ_paper_euc`: integrability of `exp(β Q)` under
  `(4β/(1+ρ)) L² < 1`.
* `oneFuncExpSquared_bound`: a weaker bound with different constants, from `weight_moment_bound`.
* `vt_h_weight_of_oneFuncExpSquared_bound`: the reverse-Hölder weight bound for `v_t` from a
  β-scaled moment bound.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory ProbabilityTheory

variable {n : ℕ}

noncomputable section

/-!
## Integrability of the product factor

`exp(2b)` is dominated pointwise by the average of `exp((2β/(1+ρ)) v(X)²)` and
`exp((2β/(1+ρ)) v(Y)²)`, each of which is integrable when `exp((4β/(1+ρ)) v²/2)` is
`γⁿ`-integrable.
-/

lemma exp_twoBeta_div_one_add_rho_mul_sq_eq_exp_fourBeta_div_one_add_rho_mul_sq_div_two
    {n : ℕ} (ρ β : ℝ) (v : (Fin n → ℝ) → ℝ) :
    (fun x : Fin n → ℝ => Real.exp ((2 * β / (1 + ρ)) * (v x) ^ 2)) =
      fun x : Fin n → ℝ => Real.exp ((4 * β / (1 + ρ)) * (v x) ^ 2 / 2) := by
  funext x
  congr 1
  ring_nf

/-- If `exp((4β/(1+ρ)) v²/2)` is `γⁿ`-integrable and `exp(2b)` is a.e. strongly measurable and
bounded pointwise by `(exp((2β/(1+ρ)) v(X)²) + exp((2β/(1+ρ)) v(Y)²))/2`, then `exp(2b)` is
integrable under the `ρ`-correlated Gaussian pair. -/
lemma integrable_exp_two_mul_b_of_integrable_exp_sq
    {n : ℕ} {ρ β : ℝ} (hρ : 0 < ρ ∧ ρ < 1)
    (v : (Fin n → ℝ) → ℝ) (b : (Fin n → ℝ × ℝ) → ℝ)
    (hX_int :
      Integrable (fun x : Fin n → ℝ =>
          Real.exp ((4 * β / (1 + ρ)) * (v x) ^ 2 / 2))
        (Measure.pi (fun _ : Fin n => gaussianReal 0 1)))
    (hB_pointwise :
      ∀ xy : Fin n → ℝ × ℝ,
        Real.exp (2 * b xy) ≤
          (Real.exp ((2 * β / (1 + ρ)) * (v (fun i => (xy i).1)) ^ 2) +
              Real.exp ((2 * β / (1 + ρ)) * (v (fun i => (xy i).2)) ^ 2)) / 2)
    (hmeas :
      AEStronglyMeasurable (fun xy : Fin n → ℝ × ℝ => Real.exp (2 * b xy))
        (Measure.pi (fun _ : Fin n => bivariateGaussian ρ))) :
    Integrable (fun xy : Fin n → ℝ × ℝ => Real.exp (2 * b xy))
      (Measure.pi (fun _ : Fin n => bivariateGaussian ρ)) := by
  -- Convert the 1D integrability hypothesis to the parameter `2β/(1+ρ)`.
  have h1d :
      Integrable (fun x : Fin n → ℝ =>
          Real.exp ((2 * β / (1 + ρ)) * (v x) ^ 2))
        (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) := by
    have hfun :=
      exp_twoBeta_div_one_add_rho_mul_sq_eq_exp_fourBeta_div_one_add_rho_mul_sq_div_two
        (n := n) (ρ := ρ) (β := β) (v := v)
    simpa [hfun] using hX_int
  -- Push forward integrability along the coordinate projections `X` and `Y`.
  have hX2 :
      Integrable (fun xy : Fin n → ℝ × ℝ =>
          Real.exp ((2 * β / (1 + ρ)) * (v (fun i => (xy i).1)) ^ 2))
        (Measure.pi (fun _ : Fin n => bivariateGaussian ρ)) := by
    have :=
      Gaussian.integrable_comp_X_of_integrable (n := n) (ρ := ρ)
        (φ := fun x : Fin n → ℝ => Real.exp ((2 * β / (1 + ρ)) * (v x) ^ 2)) h1d
    simpa [Function.comp] using this
  have hY2 :
      Integrable (fun xy : Fin n → ℝ × ℝ =>
          Real.exp ((2 * β / (1 + ρ)) * (v (fun i => (xy i).2)) ^ 2))
        (Measure.pi (fun _ : Fin n => bivariateGaussian ρ)) := by
    have :=
      Gaussian.integrable_comp_Y_of_integrable (n := n) (ρ := ρ) hρ
        (φ := fun x : Fin n → ℝ => Real.exp ((2 * β / (1 + ρ)) * (v x) ^ 2)) h1d
    simpa [Function.comp] using this
  have hdom :
      Integrable
          (fun xy : Fin n → ℝ × ℝ =>
            (Real.exp ((2 * β / (1 + ρ)) * (v (fun i => (xy i).1)) ^ 2) +
                Real.exp ((2 * β / (1 + ρ)) * (v (fun i => (xy i).2)) ^ 2)) / 2)
          (Measure.pi (fun _ : Fin n => bivariateGaussian ρ)) := by
    have hadd :
        Integrable (fun xy : Fin n → ℝ × ℝ =>
            Real.exp ((2 * β / (1 + ρ)) * (v (fun i => (xy i).1)) ^ 2) +
              Real.exp ((2 * β / (1 + ρ)) * (v (fun i => (xy i).2)) ^ 2))
          (Measure.pi (fun _ : Fin n => bivariateGaussian ρ)) :=
      hX2.add hY2
    simpa [div_eq_mul_inv] using hadd.mul_const (1 / 2 : ℝ)
  refine Integrable.mono' hdom hmeas ?_
  refine Filter.Eventually.of_forall ?_
  intro xy
  have h0 : 0 ≤ Real.exp (2 * b xy) := Real.exp_nonneg _
  have hle : Real.exp (2 * b xy) ≤
      (Real.exp ((2 * β / (1 + ρ)) * (v (fun i => (xy i).1)) ^ 2) +
          Real.exp ((2 * β / (1 + ρ)) * (v (fun i => (xy i).2)) ^ 2)) / 2 :=
    hB_pointwise xy
  simpa [Real.norm_eq_abs, abs_of_nonneg h0] using hle

/-- Integrability of `exp(2b)` for `v` Lipschitz in the Euclidean metric with median `M`, when
`(4β/(1+ρ)) L² < 1` and `exp(2b)` satisfies the pointwise bound of
`integrable_exp_two_mul_b_of_integrable_exp_sq`.

It combines integrability of `exp((4β/(1+ρ)) v²/2)` from the Lipschitz exp-square lemma with
`integrable_exp_two_mul_b_of_integrable_exp_sq`.
-/
lemma integrable_exp_two_mul_b_of_lipschitz_exp_sq_integrable_of_lipschitz_euc
    {n : ℕ} {ρ β : ℝ} (hρ : 0 < ρ ∧ ρ < 1) (hβ : 0 ≤ β)
    (v : (Fin n → ℝ) → ℝ) (L : ℝ) (hL : 0 < L)
    (hv_lip_euc :
      LipschitzWith ⟨L, hL.le⟩ (fun x : GaussianSpaceEuc n => v x.ofLp))
    (M : ℝ)
    (h_median_le :
      (1 / 2 : ENNReal) ≤
        (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) {x | v x ≤ M})
    (h_median_ge :
      (1 / 2 : ENNReal) ≤
        (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) {x | v x ≥ M})
    (hlambda : (4 * β / (1 + ρ)) * L ^ 2 < 1)
    (b : (Fin n → ℝ × ℝ) → ℝ)
    (hB_pointwise :
      ∀ xy : Fin n → ℝ × ℝ,
        Real.exp (2 * b xy) ≤
          (Real.exp ((2 * β / (1 + ρ)) * (v (fun i => (xy i).1)) ^ 2) +
              Real.exp ((2 * β / (1 + ρ)) * (v (fun i => (xy i).2)) ^ 2)) / 2)
    (hmeas :
      AEStronglyMeasurable (fun xy : Fin n → ℝ × ℝ => Real.exp (2 * b xy))
        (Measure.pi (fun _ : Fin n => bivariateGaussian ρ))) :
    Integrable (fun xy : Fin n → ℝ × ℝ => Real.exp (2 * b xy))
      (Measure.pi (fun _ : Fin n => bivariateGaussian ρ)) := by
  have hβsq0 : 0 ≤ (4 * β / (1 + ρ)) := by
    have : 0 ≤ 4 * β := by nlinarith
    exact div_nonneg this (le_of_lt (by linarith [hρ.1] : 0 < 1 + ρ))
  have hX_int :
      Integrable (fun x : Fin n → ℝ =>
          Real.exp ((4 * β / (1 + ρ)) * (v x) ^ 2 / 2))
        (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) :=
    DerivativeLowerBound.lipschitz_exp_sq_integrable_of_lipschitz_euc (n := n)
      (v := v) (L := L) hL hv_lip_euc (M := M) h_median_le h_median_ge
      (lambda := (4 * β / (1 + ρ))) hβsq0 hlambda
  exact
    integrable_exp_two_mul_b_of_integrable_exp_sq (n := n) (ρ := ρ) (β := β) hρ v b hX_int
      hB_pointwise hmeas

lemma aestronglyMeasurable_exp_mul_sq_gaussianPi
    {n : ℕ} (v : (Fin n → ℝ) → ℝ) (hv_meas : Measurable v) (c : ℝ) :
    AEStronglyMeasurable (fun x : Fin n → ℝ => Real.exp (c * (v x) ^ 2)) (gaussianPi n) := by
  have hm : Measurable (fun x : Fin n → ℝ => Real.exp (c * (v x) ^ 2)) := by
    fun_prop
  simpa [gaussianPi] using hm.aestronglyMeasurable

lemma gaussianExpectation_fst_eq_integral
    {n : ℕ} (ρ : ℝ) (f : (Fin n → ℝ) → ℝ) (hf : AEStronglyMeasurable f (gaussianPi n)) :
    gaussianExpectation (n := n) ρ (fun x _y => f x) =
      ∫ x : Fin n → ℝ, f x ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) := by
  simpa [gaussianMean] using (Hermite.gaussianExpectation_fst (n := n) ρ f hf)

lemma gaussianExpectation_snd_eq_integral
    {n : ℕ} (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1) (f : (Fin n → ℝ) → ℝ)
    (hf : AEStronglyMeasurable f (gaussianPi n)) :
    gaussianExpectation (n := n) ρ (fun _x y => f y) =
      ∫ x : Fin n → ℝ, f x ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) := by
  simpa [gaussianMean] using (Hermite.gaussianExpectation_snd (n := n) ρ hρ f hf)

lemma integrable_exp_twoBeta_div_one_add_rho_mul_sq_of_integrable_exp_fourBeta_div_one_add_rho_mul_sq_div_two
    {n : ℕ} (ρ β : ℝ) (v : (Fin n → ℝ) → ℝ)
    (hX_int :
      Integrable (fun x : Fin n → ℝ =>
          Real.exp ((4 * β / (1 + ρ)) * (v x) ^ 2 / 2))
        (Measure.pi (fun _ : Fin n => gaussianReal 0 1))) :
      Integrable (fun x : Fin n → ℝ => Real.exp ((2 * β / (1 + ρ)) * (v x) ^ 2))
      (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) := by
  have hfun :=
    exp_twoBeta_div_one_add_rho_mul_sq_eq_exp_fourBeta_div_one_add_rho_mul_sq_div_two
      (n := n) (ρ := ρ) (β := β) (v := v)
  simpa [hfun] using hX_int

/-!
## Lemma 6.4 of Mossel–Neeman

The paper states
`E_ρ exp(β Q(v_t(X), v_t(Y), ρ)) ≤ C * exp(M_t²/2)` for `6β k_t² ≤ 1`.

Here the constants are explicit rather than collected into `C`, because the reverse-Hölder step
raises the bound to the power `-(1-r)/r` and needs the resulting constant.
-/

/--
Lemma 6.4 of Mossel–Neeman with explicit constants, for `v` `L`-Lipschitz for the sup norm with
median `M`: if `0 < ρ < 1`, `β ≥ 0` and `λ L² < 1` with `λ = 4β/(1+ρ)` (stated twice, in the two
forms `4(β/(1+ρ))L² < 1` and `(4β/(1+ρ))L² < 1`), then
`E_ρ exp(β Q) ≤ (1/sqrt(1-λL²))^(1/2) * ((2/sqrt(1-λL²)) * exp(λ M²/(2(1-λL²))))^(1/2)`.

The proof splits `Q = (v-w)²/(2(1-ρ²)) + v w/(1+ρ)` and applies Cauchy–Schwarz. The difference
factor is bounded by `Gaussian.RobustBorell.lipschitz_exp_moment_bound` with parameter
`β/(1+ρ)`. The product factor is bounded pointwise by the average of `exp((2β/(1+ρ)) v(X)²)` and
the corresponding `Y` term; the Gaussian marginals reduce this to a single moment, bounded by
`Gaussian.RobustBorell.lipschitz_exp_sq_moment_bound` with parameter `λ` and median `M`.
-/
lemma oneFuncExpSquared_bound_paper
    (ρ β : ℝ) (hρ : 0 < ρ ∧ ρ < 1) (hβ : 0 ≤ β)
    (v : (Fin n → ℝ) → ℝ) (L : ℝ) (hL : 0 < L)
    (hv_lip : LipschitzWith ⟨L, hL.le⟩ v)
    (M : ℝ)
    (h_median_le :
      (1 / 2 : ENNReal) ≤
        (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) {x | v x ≤ M})
    (h_median_ge :
      (1 / 2 : ENNReal) ≤
        (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) {x | v x ≥ M})
    (hβ_diff : 4 * (β / (1 + ρ)) * L ^ 2 < 1)
    (hβ_sq : (4 * β / (1 + ρ)) * L ^ 2 < 1) :
    gaussianExpectation (n := n) ρ (fun x y => Real.exp (β * quadraticFormQ (v x) (v y) ρ)) ≤
      (1 / Real.sqrt (1 - 4 * (β / (1 + ρ)) * L ^ 2)) ^ (1/2 : ℝ) *
        ((2 / Real.sqrt (1 - (4 * β / (1 + ρ)) * L ^ 2)) *
            Real.exp ((4 * β / (1 + ρ)) * M ^ 2 / (2 * (1 - (4 * β / (1 + ρ)) * L ^ 2)))) ^ (1/2 : ℝ) := by
  classical
  have hρ0 : 0 ≤ ρ := hρ.1.le
  have hρm1 : ρ ≠ -1 := Gaussian.RobustBorell.rho_ne_neg_one_of_pos hρ.1
  have hρ1 : ρ ≠ 1 := ne_of_lt hρ.2
  have h1ρ_pos : 0 < 1 + ρ := Gaussian.RobustBorell.one_add_rho_pos hρ0
  have h1ρ_ne : 1 + ρ ≠ 0 := ne_of_gt h1ρ_pos
  have h1mρ_pos : 0 < 1 - ρ := sub_pos.2 hρ.2

  let μbiv : Measure (Fin n → ℝ × ℝ) := Hermite.μbiv (n := n) ρ
  have : IsProbabilityMeasure μbiv := by
    simpa [μbiv, Hermite.μbiv] using
      (MeasureTheory.Measure.pi.instIsProbabilityMeasure (fun _ : Fin n => bivariateGaussian ρ))

  let X : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := Hermite.X (n := n)
  let Y : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := Hermite.Y (n := n)

  -- Decompose the integrand `exp(β Q)` into "difference" and "product" factors.
  let a : (Fin n → ℝ × ℝ) → ℝ := fun xy =>
    β * (v (X xy) - v (Y xy)) ^ 2 / (2 * (1 - ρ ^ 2))
  let b : (Fin n → ℝ × ℝ) → ℝ := fun xy =>
    β * (v (X xy) * v (Y xy)) / (1 + ρ)

  have hQ_decomp :
      ∀ xy,
        β * quadraticFormQ (v (X xy)) (v (Y xy)) ρ = a xy + b xy := by
    intro xy
    have hQ :=
      Gaussian.RobustBorell.quadraticFormQ_eq_diff_sq_div_add_mul_div (ρ := ρ) (v := v (X xy)) (w := v (Y xy)) hρ1 hρm1
    have h1 : β * quadraticFormQ (v (X xy)) (v (Y xy)) ρ =
        β * ((v (X xy) - v (Y xy)) ^ 2 / (2 * (1 - ρ ^ 2)) + (v (X xy) * v (Y xy)) / (1 + ρ)) := by
      simp [hQ]
    simp [a, b, h1, mul_add, mul_assoc, mul_left_comm, mul_comm, div_eq_mul_inv]

  have h_exp_decomp :
      ∀ xy, Real.exp (β * quadraticFormQ (v (X xy)) (v (Y xy)) ρ) = Real.exp (a xy) * Real.exp (b xy) := by
    intro xy
    simp [hQ_decomp xy, Real.exp_add]

  -- Integrability of the dominating terms.
  have hv_meas : Measurable v := hv_lip.continuous.measurable
  have hX_meas : Measurable X := by
    refine Measurable.of_eval (fun i => ?_)
    exact measurable_fst.comp (measurable_pi_apply i)
  have hY_meas : Measurable Y := by
    refine Measurable.of_eval (fun i => ?_)
    exact measurable_snd.comp (measurable_pi_apply i)
  have hXv_meas : Measurable fun xy => v (X xy) := hv_meas.comp hX_meas
  have hYv_meas : Measurable fun xy => v (Y xy) := hv_meas.comp hY_meas

  -- First term: `exp(2a)` is exactly the exp-moment bound applied at parameter `β/(1+ρ)`.
  have hA_le :
      gaussianExpectation (n := n) ρ (fun x y =>
          Real.exp ((β / (1 + ρ)) * (v x - v y) ^ 2 / (1 - ρ))) ≤
        1 / Real.sqrt (1 - 4 * (β / (1 + ρ)) * L ^ 2) := by
    have hβ' : 0 ≤ β / (1 + ρ) := by
      exact div_nonneg hβ (le_of_lt h1ρ_pos)
    have hβ'' : 4 * (β / (1 + ρ)) * L ^ 2 < 1 := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using hβ_diff
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
      (Gaussian.RobustBorell.lipschitz_exp_moment_bound (n := n) (v := v) (L := L) hL hv_lip
        (ρ := ρ) hρ (β := (β / (1 + ρ))) hβ' hβ'')

  -- Second term: bound `exp(2b)` by a 1D exp-square moment using `2ab ≤ a^2+b^2`.
  have hB_pointwise :
      ∀ xy,
        Real.exp (2 * b xy) ≤
          (Real.exp ((2 * β / (1 + ρ)) * (v (X xy)) ^ 2) +
              Real.exp ((2 * β / (1 + ρ)) * (v (Y xy)) ^ 2)) / 2 := by
    intro xy
    have ht0 : 0 ≤ (2 * β / (1 + ρ)) := Gaussian.RobustBorell.two_beta_div_one_add_rho_nonneg hρ0 hβ
    have h2b : 2 * b xy = (2 * β / (1 + ρ)) * (v (X xy) * v (Y xy)) := by
      simp [b, div_eq_mul_inv]
      ring_nf
    -- Use the general inequality `exp(t*xy) ≤ (exp(t*x^2)+exp(t*y^2))/2`.
    simpa [h2b, mul_assoc] using
      (Gaussian.RobustBorell.exp_mul_le_avg_exp_sq (t := (2 * β / (1 + ρ))) (x := v (X xy)) (y := v (Y xy)) ht0)

  have hB_le :
      gaussianExpectation (n := n) ρ (fun x y => Real.exp (2 * (β * (v x * v y) / (1 + ρ)))) ≤
        (2 / Real.sqrt (1 - (4 * β / (1 + ρ)) * L ^ 2)) *
          Real.exp ((4 * β / (1 + ρ)) * M ^ 2 / (2 * (1 - (4 * β / (1 + ρ)) * L ^ 2))) := by
    -- Bound by average of X-only and Y-only exp-square terms, then use marginal identities.
    have hβsq0 : 0 ≤ (4 * β / (1 + ρ)) := by
      have : 0 ≤ 4 * β := by nlinarith
      exact div_nonneg this (le_of_lt h1ρ_pos)
    have hlambda : (4 * β / (1 + ρ)) * L ^ 2 < 1 := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using hβ_sq
    -- 1D exp-square bound at λ = 4β/(1+ρ).
    have h_exp_sq :
        (∫ x : Fin n → ℝ, Real.exp ((4 * β / (1 + ρ)) * (v x) ^ 2 / 2)
          ∂(Measure.pi (fun _ : Fin n => gaussianReal 0 1))) ≤
          (2 / Real.sqrt (1 - (4 * β / (1 + ρ)) * L ^ 2)) *
            Real.exp ((4 * β / (1 + ρ)) * M ^ 2 / (2 * (1 - (4 * β / (1 + ρ)) * L ^ 2))) :=
      Gaussian.RobustBorell.lipschitz_exp_sq_moment_bound (n := n) (v := v) (L := L) hL hv_lip
        (M := M) h_median_le h_median_ge (lambda := (4 * β / (1 + ρ))) hβsq0 hlambda
    have hbound :
        gaussianExpectation (n := n) ρ (fun x y => Real.exp (2 * (β * (v x * v y) / (1 + ρ)))) ≤
          (gaussianExpectation (n := n) ρ (fun x _y =>
              Real.exp ((2 * β / (1 + ρ)) * (v x) ^ 2)) +
            gaussianExpectation (n := n) ρ (fun _x y =>
              Real.exp ((2 * β / (1 + ρ)) * (v y) ^ 2))) / 2 := by
      have hX_int :
          Integrable (fun x : Fin n → ℝ =>
              Real.exp ((4 * β / (1 + ρ)) * (v x) ^ 2 / 2))
            (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) := by
        have := Gaussian.RobustBorell.lipschitz_exp_sq_integrable (n := n) (v := v) (L := L) hL hv_lip
          (M := M) h_median_le h_median_ge (lambda := (4 * β / (1 + ρ))) hβsq0 hlambda
        simpa using this
      have hX_as : AEStronglyMeasurable (fun x : Fin n → ℝ =>
          Real.exp ((4 * β / (1 + ρ)) * (v x) ^ 2 / 2))
          (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) := by
        have hm : Measurable fun x : Fin n → ℝ => Real.exp ((4 * β / (1 + ρ)) * (v x) ^ 2 / 2) := by
          fun_prop
        exact hm.aestronglyMeasurable
      unfold gaussianExpectation
      have hdominates :
          Integrable
            (fun xy : Fin n → ℝ × ℝ =>
              (Real.exp ((2 * β / (1 + ρ)) * (v (X xy)) ^ 2) +
                    Real.exp ((2 * β / (1 + ρ)) * (v (Y xy)) ^ 2)) / 2)
            μbiv := by
        -- Both summands are integrable by pushing forward the 1D exp-square integrability.
        have h1d :
            Integrable (fun x : Fin n → ℝ =>
                Real.exp ((2 * β / (1 + ρ)) * (v x) ^ 2))
              (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) :=
          integrable_exp_twoBeta_div_one_add_rho_mul_sq_of_integrable_exp_fourBeta_div_one_add_rho_mul_sq_div_two
            (n := n) (ρ := ρ) (β := β) (v := v) hX_int
        have hX2 :
            Integrable (fun xy : Fin n → ℝ × ℝ =>
                Real.exp ((2 * β / (1 + ρ)) * (v (X xy)) ^ 2)) μbiv := by
          have := Gaussian.integrable_comp_X_of_integrable (n := n) (ρ := ρ) (φ := fun x : Fin n → ℝ =>
              Real.exp ((2 * β / (1 + ρ)) * (v x) ^ 2)) h1d
          simpa [μbiv, X, Function.comp] using this
        have hY2 :
            Integrable (fun xy : Fin n → ℝ × ℝ =>
                Real.exp ((2 * β / (1 + ρ)) * (v (Y xy)) ^ 2)) μbiv := by
          have :=
            Gaussian.integrable_comp_Y_of_integrable (n := n) (ρ := ρ) hρ
              (φ := fun x : Fin n → ℝ => Real.exp ((2 * β / (1 + ρ)) * (v x) ^ 2)) h1d
          simpa [μbiv, Y, Function.comp] using this
        have hadd : Integrable (fun xy : Fin n → ℝ × ℝ =>
            Real.exp ((2 * β / (1 + ρ)) * (v (X xy)) ^ 2) +
              Real.exp ((2 * β / (1 + ρ)) * (v (Y xy)) ^ 2)) μbiv :=
          hX2.add hY2
        simpa [div_eq_mul_inv] using hadd.mul_const (1 / 2 : ℝ)
      have hpt :
          ∀ xy : Fin n → ℝ × ℝ,
            Real.exp (2 * (β * (v (X xy) * v (Y xy)) / (1 + ρ))) ≤
              (Real.exp ((2 * β / (1 + ρ)) * (v (X xy)) ^ 2) +
                    Real.exp ((2 * β / (1 + ρ)) * (v (Y xy)) ^ 2)) / 2 := by
        intro xy
        simpa [b, X, Y, mul_assoc, mul_left_comm, mul_comm, div_eq_mul_inv] using hB_pointwise xy
      have hmeas_lhs :
          AEStronglyMeasurable
            (fun xy : Fin n → ℝ × ℝ =>
              Real.exp (2 * (β * (v (X xy) * v (Y xy)) / (1 + ρ)))) μbiv := by
        have hm : Measurable (fun xy : Fin n → ℝ × ℝ =>
            Real.exp (2 * (β * (v (X xy) * v (Y xy)) / (1 + ρ)))) := by
          fun_prop
        exact hm.aestronglyMeasurable
      have hint_lhs :
          Integrable
            (fun xy : Fin n → ℝ × ℝ =>
              Real.exp (2 * (β * (v (X xy) * v (Y xy)) / (1 + ρ)))) μbiv := by
        refine Integrable.mono' hdominates hmeas_lhs ?_
        refine Filter.Eventually.of_forall ?_
        intro xy
        have h0 : 0 ≤ (Real.exp (2 * (β * (v (X xy) * v (Y xy)) / (1 + ρ)))) := by
          exact Real.exp_nonneg _
        have := hpt xy
        simpa [Real.norm_eq_abs, abs_of_nonneg h0] using this
      have hle :
          (fun xy : Fin n → ℝ × ℝ =>
              Real.exp (2 * (β * (v (X xy) * v (Y xy)) / (1 + ρ)))) ≤ᵐ[μbiv]
            (fun xy : Fin n → ℝ × ℝ =>
              (Real.exp ((2 * β / (1 + ρ)) * (v (X xy)) ^ 2) +
                    Real.exp ((2 * β / (1 + ρ)) * (v (Y xy)) ^ 2)) / 2) := by
        exact ae_of_all _ hpt
      have :=
        MeasureTheory.integral_mono_ae hint_lhs hdominates hle
      have h1d :
          Integrable (fun x : Fin n → ℝ =>
              Real.exp ((2 * β / (1 + ρ)) * (v x) ^ 2))
            (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) := by
        exact
          integrable_exp_twoBeta_div_one_add_rho_mul_sq_of_integrable_exp_fourBeta_div_one_add_rho_mul_sq_div_two
            (n := n) (ρ := ρ) (β := β) (v := v) hX_int
      have hX2 :
          Integrable (fun xy : Fin n → ℝ × ℝ =>
              Real.exp ((2 * β / (1 + ρ)) * (v (X xy)) ^ 2)) μbiv := by
        have := Gaussian.integrable_comp_X_of_integrable (n := n) (ρ := ρ)
          (φ := fun x : Fin n → ℝ => Real.exp ((2 * β / (1 + ρ)) * (v x) ^ 2)) h1d
        simpa [μbiv, X, Function.comp] using this
      have hY2 :
          Integrable (fun xy : Fin n → ℝ × ℝ =>
              Real.exp ((2 * β / (1 + ρ)) * (v (Y xy)) ^ 2)) μbiv := by
        have :=
          Gaussian.integrable_comp_Y_of_integrable (n := n) (ρ := ρ) hρ
            (φ := fun x : Fin n → ℝ => Real.exp ((2 * β / (1 + ρ)) * (v x) ^ 2)) h1d
        simpa [μbiv, Y, Function.comp] using this
      have hR :
          (∫ x : Fin n → ℝ × ℝ,
                (Real.exp ((2 * β / (1 + ρ)) * (v (X x)) ^ 2) +
                    Real.exp ((2 * β / (1 + ρ)) * (v (Y x)) ^ 2)) /
                  2 ∂μbiv) =
              ((∫ x : Fin n → ℝ × ℝ,
                    Real.exp ((2 * β / (1 + ρ)) * (v (X x)) ^ 2) ∂μbiv) +
                  ∫ x : Fin n → ℝ × ℝ,
                    Real.exp ((2 * β / (1 + ρ)) * (v (Y x)) ^ 2) ∂μbiv) /
                2 := by
        simpa [div_eq_mul_inv, add_comm, add_left_comm, add_assoc] using
          (Gaussian.RobustBorell.integral_add_div_two (μ := μbiv)
            (f := fun x : Fin n → ℝ × ℝ => Real.exp ((2 * β / (1 + ρ)) * (v (X x)) ^ 2))
            (g := fun x : Fin n → ℝ × ℝ => Real.exp ((2 * β / (1 + ρ)) * (v (Y x)) ^ 2))
            hX2 hY2)
      have := (by simpa [hR] using this)
      simpa [μbiv, X, Y] using this
    -- Use the marginal identities to evaluate both terms to the same 1D integral.
    have hx :
        gaussianExpectation (n := n) ρ (fun x _y =>
            Real.exp ((2 * β / (1 + ρ)) * (v x) ^ 2)) =
          ∫ x : Fin n → ℝ, Real.exp ((2 * β / (1 + ρ)) * (v x) ^ 2)
            ∂(Measure.pi (fun _ : Fin n => gaussianReal 0 1)) := by
      have hf :
          AEStronglyMeasurable
            (fun x : Fin n → ℝ => Real.exp ((2 * β / (1 + ρ)) * (v x) ^ 2)) (gaussianPi n) :=
        aestronglyMeasurable_exp_mul_sq_gaussianPi (n := n) v hv_meas (2 * β / (1 + ρ))
      simpa using gaussianExpectation_fst_eq_integral (n := n) (ρ := ρ)
        (f := fun x : Fin n → ℝ => Real.exp ((2 * β / (1 + ρ)) * (v x) ^ 2)) hf
    have hy :
        gaussianExpectation (n := n) ρ (fun _x y =>
            Real.exp ((2 * β / (1 + ρ)) * (v y) ^ 2)) =
          ∫ x : Fin n → ℝ, Real.exp ((2 * β / (1 + ρ)) * (v x) ^ 2)
            ∂(Measure.pi (fun _ : Fin n => gaussianReal 0 1)) := by
      have hf :
          AEStronglyMeasurable
            (fun x : Fin n → ℝ => Real.exp ((2 * β / (1 + ρ)) * (v x) ^ 2)) (gaussianPi n) :=
        aestronglyMeasurable_exp_mul_sq_gaussianPi (n := n) v hv_meas (2 * β / (1 + ρ))
      simpa using gaussianExpectation_snd_eq_integral (n := n) (ρ := ρ) hρ
        (f := fun x : Fin n → ℝ => Real.exp ((2 * β / (1 + ρ)) * (v x) ^ 2)) hf
    have h1d :
        (∫ x : Fin n → ℝ, Real.exp ((2 * β / (1 + ρ)) * (v x) ^ 2)
          ∂(Measure.pi (fun _ : Fin n => gaussianReal 0 1))) ≤
          (2 / Real.sqrt (1 - (4 * β / (1 + ρ)) * L ^ 2)) *
            Real.exp ((4 * β / (1 + ρ)) * M ^ 2 / (2 * (1 - (4 * β / (1 + ρ)) * L ^ 2))) := by
      have hfun :=
        exp_twoBeta_div_one_add_rho_mul_sq_eq_exp_fourBeta_div_one_add_rho_mul_sq_div_two
          (n := n) (ρ := ρ) (β := β) (v := v)
      simpa [hfun] using h_exp_sq
    have hsum :
        (gaussianExpectation (n := n) ρ (fun x _y =>
              Real.exp ((2 * β / (1 + ρ)) * (v x) ^ 2)) +
            gaussianExpectation (n := n) ρ (fun _x y =>
              Real.exp ((2 * β / (1 + ρ)) * (v y) ^ 2))) / 2 ≤
          (2 / Real.sqrt (1 - (4 * β / (1 + ρ)) * L ^ 2)) *
            Real.exp ((4 * β / (1 + ρ)) * M ^ 2 / (2 * (1 - (4 * β / (1 + ρ)) * L ^ 2))) := by
      have : (gaussianExpectation (n := n) ρ (fun x _y =>
              Real.exp ((2 * β / (1 + ρ)) * (v x) ^ 2)) +
            gaussianExpectation (n := n) ρ (fun _x y =>
              Real.exp ((2 * β / (1 + ρ)) * (v y) ^ 2))) / 2 =
          ∫ x : Fin n → ℝ, Real.exp ((2 * β / (1 + ρ)) * (v x) ^ 2)
            ∂(Measure.pi (fun _ : Fin n => gaussianReal 0 1)) := by
        simp [hx, hy]
      simpa [this] using h1d
    exact le_trans hbound hsum

  -- Cauchy–Schwarz:
  -- `E[exp(a+b)] = E[exp(a) * exp(b)] ≤ (E[exp(2a)])^(1/2) * (E[exp(2b)])^(1/2)`.
  have h2a_eq :
      ∀ xy : Fin n → ℝ × ℝ,
        2 * a xy = (β / (1 + ρ)) * (v (X xy) - v (Y xy)) ^ 2 / (1 - ρ) := by
    intro xy
    have hne1 : (1 + ρ) ≠ 0 := ne_of_gt h1ρ_pos
    have hne2 : (1 - ρ) ≠ 0 := ne_of_gt h1mρ_pos
    have hmul : (1 - ρ ^ 2) = (1 - ρ) * (1 + ρ) := by
      ring_nf
    have hne12 : (1 - ρ ^ 2) ≠ 0 := by
      have : (1 - ρ) * (1 + ρ) ≠ (0 : ℝ) := mul_ne_zero hne2 hne1
      simpa [hmul] using this
    have : 2 * a xy = β * (v (X xy) - v (Y xy)) ^ 2 / (1 - ρ ^ 2) := by
      set s : ℝ := (v (X xy) - v (Y xy)) ^ 2 with hs
      have : 2 * a xy = 2 * (β * s / (2 * (1 - ρ ^ 2))) := by
        simp [a, hs]
      have : 2 * (β * s / (2 * (1 - ρ ^ 2))) = β * s / (1 - ρ ^ 2) := by
        field_simp [hne12]
      simpa [hs] using this.trans rfl
    -- `β * s / ((1-ρ)(1+ρ)) = (β/(1+ρ)) * s / (1-ρ)`
    have hfac : (β * (v (X xy) - v (Y xy)) ^ 2) / (1 - ρ ^ 2) =
        (β / (1 + ρ)) * (v (X xy) - v (Y xy)) ^ 2 / (1 - ρ) := by
      field_simp [hmul, hne1, hne2]
      ring_nf
    simp [this, hfac]

  -- Integrability for the `2a` term (via Lipschitz domination).
  have h2a_int :
      Integrable (fun xy : Fin n → ℝ × ℝ => Real.exp (2 * a xy)) μbiv := by
    have hβ' : 0 ≤ β / (1 + ρ) := div_nonneg hβ (le_of_lt h1ρ_pos)
    have hβL : 4 * ((β / (1 + ρ)) * L ^ 2) < 1 := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using hβ_diff
    simpa [μbiv, X, Y, h2a_eq] using
      (Gaussian.RobustBorell.integrable_exp_mul_lipschitz_diff_sq (n := n) (ρ := ρ) (β := (β / (1 + ρ))) hρ
        (v := v) (L := L) hL hv_lip hβ' hβL)

  -- Integrability for the `2b` term (dominated by exp-square integrable terms).
  have h2b_int :
      Integrable (fun xy : Fin n → ℝ × ℝ => Real.exp (2 * b xy)) μbiv := by
    have hβsq0 : 0 ≤ (4 * β / (1 + ρ)) := by
      have : 0 ≤ 4 * β := by nlinarith
      exact div_nonneg this (le_of_lt h1ρ_pos)
    have hlambda : (4 * β / (1 + ρ)) * L ^ 2 < 1 := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using hβ_sq
    have hX_int :
        Integrable (fun x : Fin n → ℝ =>
            Real.exp ((4 * β / (1 + ρ)) * (v x) ^ 2 / 2))
          (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) :=
      Gaussian.RobustBorell.lipschitz_exp_sq_integrable (n := n) (v := v) (L := L) hL hv_lip
        (M := M) h_median_le h_median_ge (lambda := (4 * β / (1 + ρ))) hβsq0 hlambda
    have hmeas :
        AEStronglyMeasurable (fun xy : Fin n → ℝ × ℝ => Real.exp (2 * b xy)) μbiv := by
      have hm : Measurable (fun xy : Fin n → ℝ × ℝ => Real.exp (2 * b xy)) := by
        fun_prop
      exact hm.aestronglyMeasurable
    have hB_pointwise' :
        ∀ xy : Fin n → ℝ × ℝ,
          Real.exp (2 * b xy) ≤
            (Real.exp ((2 * β / (1 + ρ)) * (v (fun i => (xy i).1)) ^ 2) +
                Real.exp ((2 * β / (1 + ρ)) * (v (fun i => (xy i).2)) ^ 2)) / 2 := by
      intro xy
      simpa [X, Y] using hB_pointwise xy
    simpa [μbiv] using
      (integrable_exp_two_mul_b_of_integrable_exp_sq (n := n) (ρ := ρ) (β := β) hρ v b hX_int
        hB_pointwise' (by simpa [μbiv] using hmeas))

  have h_expA_meas :
      AEStronglyMeasurable (fun xy : Fin n → ℝ × ℝ => Real.exp (a xy)) μbiv := by
    have hm : Measurable (fun xy : Fin n → ℝ × ℝ => Real.exp (a xy)) := by
      fun_prop
    exact hm.aestronglyMeasurable
  have h_expB_meas :
      AEStronglyMeasurable (fun xy : Fin n → ℝ × ℝ => Real.exp (b xy)) μbiv := by
    have hm : Measurable (fun xy : Fin n → ℝ × ℝ => Real.exp (b xy)) := by
      fun_prop
    exact hm.aestronglyMeasurable
  have h_memLpA :
      MemLp (fun xy : Fin n → ℝ × ℝ => Real.exp (a xy)) (ENNReal.ofReal (2 : ℝ)) μbiv := by
    have : MemLp (fun xy : Fin n → ℝ × ℝ => Real.exp (a xy)) (2 : ENNReal) μbiv := by
      refine (memLp_two_iff_integrable_sq h_expA_meas).2 ?_
      simpa [pow_two, Real.exp_add, two_mul] using h2a_int
    simpa using this
  have h_memLpB :
      MemLp (fun xy : Fin n → ℝ × ℝ => Real.exp (b xy)) (ENNReal.ofReal (2 : ℝ)) μbiv := by
    have : MemLp (fun xy : Fin n → ℝ × ℝ => Real.exp (b xy)) (2 : ENNReal) μbiv := by
      refine (memLp_two_iff_integrable_sq h_expB_meas).2 ?_
      simpa [pow_two, Real.exp_add, two_mul] using h2b_int
    simpa using this

  -- Hölder on `μbiv` with `p=q=2`.
  have h_holder :
      (∫ xy : Fin n → ℝ × ℝ, Real.exp (a xy) * Real.exp (b xy) ∂μbiv) ≤
        (∫ xy : Fin n → ℝ × ℝ, (Real.exp (a xy)) ^ (2 : ℝ) ∂μbiv) ^ (1/2 : ℝ) *
          (∫ xy : Fin n → ℝ × ℝ, (Real.exp (b xy)) ^ (2 : ℝ) ∂μbiv) ^ (1/2 : ℝ) := by
    have hf_nonneg : 0 ≤ᵐ[μbiv] fun xy : Fin n → ℝ × ℝ => Real.exp (a xy) :=
      ae_of_all _ (fun _ => Real.exp_nonneg _)
    have hg_nonneg : 0 ≤ᵐ[μbiv] fun xy : Fin n → ℝ × ℝ => Real.exp (b xy) :=
      ae_of_all _ (fun _ => Real.exp_nonneg _)
    have hpq : (2 : ℝ).HolderConjugate (2 : ℝ) := by
      refine (Real.holderConjugate_iff).2 ?_
      constructor <;> norm_num
    simpa using
      (MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μbiv)
        (p := (2 : ℝ)) (q := (2 : ℝ)) hpq hf_nonneg hg_nonneg
        h_memLpA h_memLpB)

  -- Rewrite Hölder's RHS in terms of `exp(2a)` and `exp(2b)`, then apply `hA_le` and `hB_le`.
  have hpowA :
      (fun xy : Fin n → ℝ × ℝ => (Real.exp (a xy)) ^ (2 : ℝ)) =
        fun xy : Fin n → ℝ × ℝ => Real.exp (2 * a xy) := by
    funext xy
    simp [pow_two, Real.exp_add, two_mul]
  have hpowB :
      (fun xy : Fin n → ℝ × ℝ => (Real.exp (b xy)) ^ (2 : ℝ)) =
        fun xy : Fin n → ℝ × ℝ => Real.exp (2 * b xy) := by
    funext xy
    simp [pow_two, Real.exp_add, two_mul]

  have hI2a_le :
      (∫ xy : Fin n → ℝ × ℝ, Real.exp (2 * a xy) ∂μbiv) ≤
        1 / Real.sqrt (1 - 4 * (β / (1 + ρ)) * L ^ 2) := by
    simpa [gaussianExpectation, μbiv, X, Y, h2a_eq] using hA_le
  have hI2b_le :
      (∫ xy : Fin n → ℝ × ℝ, Real.exp (2 * b xy) ∂μbiv) ≤
        (2 / Real.sqrt (1 - (4 * β / (1 + ρ)) * L ^ 2)) *
          Real.exp ((4 * β / (1 + ρ)) * M ^ 2 / (2 * (1 - (4 * β / (1 + ρ)) * L ^ 2))) := by
    have :
        (∫ xy : Fin n → ℝ × ℝ, Real.exp (2 * b xy) ∂μbiv) =
          gaussianExpectation (n := n) ρ (fun x y =>
            Real.exp (2 * (β * (v x * v y) / (1 + ρ)))) := by
      simp [gaussianExpectation, μbiv, Hermite.μbiv]
      refine MeasureTheory.integral_congr_ae ?_
      refine Filter.Eventually.of_forall ?_
      intro xy
      dsimp [b, X, Y, Hermite.X, Hermite.Y]
    simpa [this] using hB_le

  have hI2a_nn : 0 ≤ ∫ xy : Fin n → ℝ × ℝ, Real.exp (2 * a xy) ∂μbiv := by
    refine MeasureTheory.integral_nonneg_of_ae ?_
    exact ae_of_all _ (fun _ => Real.exp_nonneg _)
  have hI2b_nn : 0 ≤ ∫ xy : Fin n → ℝ × ℝ, Real.exp (2 * b xy) ∂μbiv := by
    refine MeasureTheory.integral_nonneg_of_ae ?_
    exact ae_of_all _ (fun _ => Real.exp_nonneg _)
  have hA_nn : 0 ≤ 1 / Real.sqrt (1 - 4 * (β / (1 + ρ)) * L ^ 2) := by
    have hsqrt_pos : 0 < Real.sqrt (1 - 4 * (β / (1 + ρ)) * L ^ 2) := by
      refine Real.sqrt_pos.2 ?_
      linarith [hβ_diff]
    nlinarith [hsqrt_pos.le]
  have hB_nn :
      0 ≤ (2 / Real.sqrt (1 - (4 * β / (1 + ρ)) * L ^ 2)) *
        Real.exp ((4 * β / (1 + ρ)) * M ^ 2 / (2 * (1 - (4 * β / (1 + ρ)) * L ^ 2))) := by
    have hsqrt_pos : 0 < Real.sqrt (1 - (4 * β / (1 + ρ)) * L ^ 2) := by
      refine Real.sqrt_pos.2 ?_
      linarith [hβ_sq]
    have hdiv_nn : 0 ≤ (2 : ℝ) / Real.sqrt (1 - (4 * β / (1 + ρ)) * L ^ 2) := by
      exact div_nonneg (by norm_num) (le_of_lt hsqrt_pos)
    exact mul_nonneg hdiv_nn (Real.exp_nonneg _)

  have hhalf : (0 : ℝ) ≤ (1 / 2 : ℝ) := by norm_num
  have hI2a_half_le :
      (∫ xy : Fin n → ℝ × ℝ, Real.exp (2 * a xy) ∂μbiv) ^ (1/2 : ℝ) ≤
        (1 / Real.sqrt (1 - 4 * (β / (1 + ρ)) * L ^ 2)) ^ (1/2 : ℝ) :=
    Real.rpow_le_rpow hI2a_nn hI2a_le hhalf
  have hI2b_half_le :
      (∫ xy : Fin n → ℝ × ℝ, Real.exp (2 * b xy) ∂μbiv) ^ (1/2 : ℝ) ≤
        ((2 / Real.sqrt (1 - (4 * β / (1 + ρ)) * L ^ 2)) *
            Real.exp ((4 * β / (1 + ρ)) * M ^ 2 / (2 * (1 - (4 * β / (1 + ρ)) * L ^ 2)))) ^
          (1/2 : ℝ) :=
    Real.rpow_le_rpow hI2b_nn hI2b_le hhalf

  have hE_eq :
      gaussianExpectation (n := n) ρ (fun x y => Real.exp (β * quadraticFormQ (v x) (v y) ρ)) =
        ∫ xy : Fin n → ℝ × ℝ, Real.exp (a xy) * Real.exp (b xy) ∂μbiv := by
    simp [gaussianExpectation, μbiv, Hermite.μbiv]
    have hcongr :
        (fun xy : Fin n → ℝ × ℝ =>
            Real.exp (β * quadraticFormQ (v (fun i => (xy i).1)) (v (fun i => (xy i).2)) ρ)) =
          (fun xy : Fin n → ℝ × ℝ => Real.exp (a xy) * Real.exp (b xy)) := by
      funext xy
      simpa [X, Y, Hermite.X, Hermite.Y] using h_exp_decomp xy
    simp_rw [hcongr]

  calc
    gaussianExpectation (n := n) ρ (fun x y => Real.exp (β * quadraticFormQ (v x) (v y) ρ))
        = ∫ xy : Fin n → ℝ × ℝ, Real.exp (a xy) * Real.exp (b xy) ∂μbiv := hE_eq
    _ ≤ (∫ xy : Fin n → ℝ × ℝ, (Real.exp (a xy)) ^ (2 : ℝ) ∂μbiv) ^ (1/2 : ℝ) *
          (∫ xy : Fin n → ℝ × ℝ, (Real.exp (b xy)) ^ (2 : ℝ) ∂μbiv) ^ (1/2 : ℝ) := h_holder
    _ = (∫ xy : Fin n → ℝ × ℝ, Real.exp (2 * a xy) ∂μbiv) ^ (1/2 : ℝ) *
          (∫ xy : Fin n → ℝ × ℝ, Real.exp (2 * b xy) ∂μbiv) ^ (1/2 : ℝ) := by
          simp_rw [hpowA, hpowB]
    _ ≤ (1 / Real.sqrt (1 - 4 * (β / (1 + ρ)) * L ^ 2)) ^ (1/2 : ℝ) *
          ((2 / Real.sqrt (1 - (4 * β / (1 + ρ)) * L ^ 2)) *
              Real.exp ((4 * β / (1 + ρ)) * M ^ 2 / (2 * (1 - (4 * β / (1 + ρ)) * L ^ 2)))) ^
            (1/2 : ℝ) := by
          have hnonneg_c :
              0 ≤ (∫ xy : Fin n → ℝ × ℝ, Real.exp (2 * b xy) ∂μbiv) ^ (1/2 : ℝ) :=
            Real.rpow_nonneg hI2b_nn _
          have hnonneg_b :
              0 ≤ (1 / Real.sqrt (1 - 4 * (β / (1 + ρ)) * L ^ 2)) ^ (1/2 : ℝ) :=
            Real.rpow_nonneg hA_nn _
          exact mul_le_mul hI2a_half_le hI2b_half_le hnonneg_c hnonneg_b

/-- The bound of `oneFuncExpSquared_bound_paper` for `v` `L`-Lipschitz in the Euclidean metric
(on `GaussianSpaceEuc n`) with median `M`, under `A := (4β/(1+ρ)) L² < 1`:
`E_ρ exp(β Q) ≤ (1/sqrt(1-A))^(1/2) * ((2/sqrt(1-A)) * exp((4β/(1+ρ)) M²/(2(1-A))))^(1/2)`. -/
lemma oneFuncExpSquared_bound_paper_euc
    (ρ β : ℝ) (hρ : 0 < ρ ∧ ρ < 1) (hβ : 0 ≤ β)
    (v : (Fin n → ℝ) → ℝ) (L : ℝ) (hL : 0 < L)
    (hv_lip_euc :
      LipschitzWith ⟨L, hL.le⟩ (fun x : GaussianSpaceEuc n => v x.ofLp))
    (M : ℝ)
    (h_median_le :
      (1 / 2 : ENNReal) ≤
        (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) {x | v x ≤ M})
    (h_median_ge :
      (1 / 2 : ENNReal) ≤
        (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) {x | v x ≥ M})
    (hA : (4 * β / (1 + ρ)) * L ^ 2 < 1) :
    gaussianExpectation (n := n) ρ (fun x y => Real.exp (β * quadraticFormQ (v x) (v y) ρ)) ≤
      (1 / Real.sqrt (1 - 4 * (β / (1 + ρ)) * L ^ 2)) ^ (1/2 : ℝ) *
        ((2 / Real.sqrt (1 - (4 * β / (1 + ρ)) * L ^ 2)) *
            Real.exp ((4 * β / (1 + ρ)) * M ^ 2 / (2 * (1 - (4 * β / (1 + ρ)) * L ^ 2)))) ^ (1/2 : ℝ) := by
  classical
  have hρ0 : 0 ≤ ρ := hρ.1.le
  have hρm1 : ρ ≠ -1 := Gaussian.RobustBorell.rho_ne_neg_one_of_pos hρ.1
  have hρ1 : ρ ≠ 1 := ne_of_lt hρ.2
  have h1ρ_pos : 0 < 1 + ρ := Gaussian.RobustBorell.one_add_rho_pos hρ0
  have h1ρ_ne : 1 + ρ ≠ 0 := ne_of_gt h1ρ_pos
  have h1mρ_pos : 0 < 1 - ρ := sub_pos.2 hρ.2

  have hβ_diff : 4 * (β / (1 + ρ)) * L ^ 2 < 1 := by
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hA
  have hβ_sq : (4 * β / (1 + ρ)) * L ^ 2 < 1 := by
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hA

  let μbiv : Measure (Fin n → ℝ × ℝ) := Hermite.μbiv (n := n) ρ
  have : IsProbabilityMeasure μbiv := by
    simpa [μbiv, Hermite.μbiv] using
      (MeasureTheory.Measure.pi.instIsProbabilityMeasure (fun _ : Fin n => bivariateGaussian ρ))

  let X : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := Hermite.X (n := n)
  let Y : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := Hermite.Y (n := n)

  -- Decompose the integrand `exp(β Q)` into "difference" and "product" factors.
  let a : (Fin n → ℝ × ℝ) → ℝ := fun xy =>
    β * (v (X xy) - v (Y xy)) ^ 2 / (2 * (1 - ρ ^ 2))
  let b : (Fin n → ℝ × ℝ) → ℝ := fun xy =>
    β * (v (X xy) * v (Y xy)) / (1 + ρ)

  have hQ_decomp :
      ∀ xy,
        β * quadraticFormQ (v (X xy)) (v (Y xy)) ρ = a xy + b xy := by
    intro xy
    have hQ :=
      Gaussian.RobustBorell.quadraticFormQ_eq_diff_sq_div_add_mul_div (ρ := ρ) (v := v (X xy)) (w := v (Y xy)) hρ1 hρm1
    have h1 : β * quadraticFormQ (v (X xy)) (v (Y xy)) ρ =
        β * ((v (X xy) - v (Y xy)) ^ 2 / (2 * (1 - ρ ^ 2)) + (v (X xy) * v (Y xy)) / (1 + ρ)) := by
      simp [hQ]
    simp [a, b, h1, mul_add, mul_assoc, mul_left_comm, mul_comm, div_eq_mul_inv]

  have h_exp_decomp :
      ∀ xy, Real.exp (β * quadraticFormQ (v (X xy)) (v (Y xy)) ρ) = Real.exp (a xy) * Real.exp (b xy) := by
    intro xy
    simp [hQ_decomp xy, Real.exp_add]

  have hv_meas : Measurable v :=
    DerivativeLowerBound.measurable_of_lipschitz_euc (n := n) v L hL hv_lip_euc
  have hX_meas : Measurable X := by
    refine Measurable.of_eval (fun i => ?_)
    exact measurable_fst.comp (measurable_pi_apply i)
  have hY_meas : Measurable Y := by
    refine Measurable.of_eval (fun i => ?_)
    exact measurable_snd.comp (measurable_pi_apply i)
  have hXv_meas : Measurable fun xy => v (X xy) := hv_meas.comp hX_meas
  have hYv_meas : Measurable fun xy => v (Y xy) := hv_meas.comp hY_meas

  -- First term: `exp(2a)` is exactly the exp-moment bound applied at parameter `β/(1+ρ)`.
  have hA_le :
      gaussianExpectation (n := n) ρ (fun x y =>
          Real.exp ((β / (1 + ρ)) * (v x - v y) ^ 2 / (1 - ρ))) ≤
        1 / Real.sqrt (1 - 4 * (β / (1 + ρ)) * L ^ 2) := by
    have hβ' : 0 ≤ β / (1 + ρ) := by
      exact div_nonneg hβ (le_of_lt h1ρ_pos)
    have hβ'' : 4 * (β / (1 + ρ)) * L ^ 2 < 1 := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using hβ_diff
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
      (DerivativeLowerBound.lipschitz_exp_moment_bound_euc (n := n)
        (v := v) (L := L) hL hv_lip_euc (ρ := ρ) hρ (β := (β / (1 + ρ))) hβ' hβ'')

  -- Second term: bound `exp(2b)` by a 1D exp-square moment using `2ab ≤ a^2+b^2`.
  have hB_pointwise :
      ∀ xy,
        Real.exp (2 * b xy) ≤
          (Real.exp ((2 * β / (1 + ρ)) * (v (X xy)) ^ 2) +
              Real.exp ((2 * β / (1 + ρ)) * (v (Y xy)) ^ 2)) / 2 := by
    intro xy
    have ht0 : 0 ≤ (2 * β / (1 + ρ)) := Gaussian.RobustBorell.two_beta_div_one_add_rho_nonneg hρ0 hβ
    have h2b : 2 * b xy = (2 * β / (1 + ρ)) * (v (X xy) * v (Y xy)) := by
      simp [b, div_eq_mul_inv]
      ring_nf
    simpa [h2b, mul_assoc] using
      (Gaussian.RobustBorell.exp_mul_le_avg_exp_sq (t := (2 * β / (1 + ρ))) (x := v (X xy)) (y := v (Y xy)) ht0)

  have hB_le :
      gaussianExpectation (n := n) ρ (fun x y => Real.exp (2 * (β * (v x * v y) / (1 + ρ)))) ≤
        (2 / Real.sqrt (1 - (4 * β / (1 + ρ)) * L ^ 2)) *
          Real.exp ((4 * β / (1 + ρ)) * M ^ 2 / (2 * (1 - (4 * β / (1 + ρ)) * L ^ 2))) := by
    have hβsq0 : 0 ≤ (4 * β / (1 + ρ)) := by
      have : 0 ≤ 4 * β := by nlinarith
      exact div_nonneg this (le_of_lt h1ρ_pos)
    have hlambda : (4 * β / (1 + ρ)) * L ^ 2 < 1 := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using hβ_sq
    have h_exp_sq :
        (∫ x : Fin n → ℝ, Real.exp ((4 * β / (1 + ρ)) * (v x) ^ 2 / 2)
          ∂(Measure.pi (fun _ : Fin n => gaussianReal 0 1))) ≤
          (2 / Real.sqrt (1 - (4 * β / (1 + ρ)) * L ^ 2)) *
            Real.exp ((4 * β / (1 + ρ)) * M ^ 2 / (2 * (1 - (4 * β / (1 + ρ)) * L ^ 2))) :=
      DerivativeLowerBound.lipschitz_exp_sq_moment_bound_of_lipschitz_euc (n := n)
        (v := v) (L := L) hL hv_lip_euc (M := M) h_median_le h_median_ge
        (lambda := (4 * β / (1 + ρ))) hβsq0 hlambda

    let φ : (Fin n → ℝ) → ℝ :=
      fun x : Fin n → ℝ => Real.exp ((2 * β / (1 + ρ)) * (v x) ^ 2)
    have hφ : AEStronglyMeasurable φ (gaussianPi n) := by
      simpa [φ] using
        aestronglyMeasurable_exp_mul_sq_gaussianPi (n := n) v hv_meas (2 * β / (1 + ρ))

    have hbound :
        gaussianExpectation (n := n) ρ (fun x y => Real.exp (2 * (β * (v x * v y) / (1 + ρ)))) ≤
          (gaussianExpectation (n := n) ρ (fun x _y =>
              Real.exp ((2 * β / (1 + ρ)) * (v x) ^ 2)) +
            gaussianExpectation (n := n) ρ (fun _x y =>
              Real.exp ((2 * β / (1 + ρ)) * (v (y)) ^ 2))) / 2 := by
      have hβsq0' : 0 ≤ (4 * β / (1 + ρ)) := hβsq0
      have hX_int :
          Integrable (fun x : Fin n → ℝ =>
              Real.exp ((4 * β / (1 + ρ)) * (v x) ^ 2 / 2))
            (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) :=
        DerivativeLowerBound.lipschitz_exp_sq_integrable_of_lipschitz_euc (n := n)
          (v := v) (L := L) hL hv_lip_euc (M := M) h_median_le h_median_ge
          (lambda := (4 * β / (1 + ρ))) hβsq0' hlambda
      have h1d :
          Integrable φ (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) := by
        simpa [φ] using
          integrable_exp_twoBeta_div_one_add_rho_mul_sq_of_integrable_exp_fourBeta_div_one_add_rho_mul_sq_div_two
            (n := n) (ρ := ρ) (β := β) (v := v) hX_int
      have hx :
          gaussianExpectation (n := n) ρ (fun x _y => φ x) =
            ∫ x : Fin n → ℝ, φ x ∂(Measure.pi (fun _ : Fin n => gaussianReal 0 1)) := by
        simpa [φ] using
          gaussianExpectation_fst_eq_integral (n := n) (ρ := ρ) (f := φ) hφ
      have hy :
          gaussianExpectation (n := n) ρ (fun _x y => φ y) =
            ∫ y : Fin n → ℝ, φ y ∂(Measure.pi (fun _ : Fin n => gaussianReal 0 1)) := by
        simpa [φ] using
          gaussianExpectation_snd_eq_integral (n := n) (ρ := ρ) hρ (f := φ) hφ
      have hX2 :
          Integrable (fun xy : Fin n → ℝ × ℝ => φ (X xy)) μbiv := by
        have := Gaussian.integrable_comp_X_of_integrable (n := n) (ρ := ρ) (φ := φ) h1d
        simpa [μbiv, X, Function.comp] using this
      have hY2 :
          Integrable (fun xy : Fin n → ℝ × ℝ => φ (Y xy)) μbiv := by
        have :=
          Gaussian.integrable_comp_Y_of_integrable (n := n) (ρ := ρ) hρ (φ := φ) h1d
        simpa [μbiv, Y, Function.comp] using this
      have hdom :
          Integrable (fun xy : Fin n → ℝ × ℝ => (φ (X xy) + φ (Y xy)) / 2) μbiv := by
        have hadd :
            Integrable (fun xy : Fin n → ℝ × ℝ => φ (X xy) + φ (Y xy)) μbiv := hX2.add hY2
        simpa [div_eq_mul_inv] using hadd.mul_const (1 / 2 : ℝ)
      have hmeas :
          AEStronglyMeasurable (fun x : Fin n → ℝ × ℝ =>
              Real.exp (2 * (β * (v (X x) * v (Y x)) / (1 + ρ)))) μbiv := by
        have hm : Measurable (fun x : Fin n → ℝ × ℝ =>
            Real.exp (2 * (β * (v (X x) * v (Y x)) / (1 + ρ)))) := by
          fun_prop
        exact hm.aestronglyMeasurable
      have hpoint :
          (fun x : Fin n → ℝ × ℝ =>
              Real.exp (2 * (β * (v (X x) * v (Y x)) / (1 + ρ)))) ≤ᵐ[μbiv]
            fun x =>
              (φ (X x) + φ (Y x)) / 2 := by
        refine Filter.Eventually.of_forall ?_
        intro xy
        simpa [φ, b, X, Y, mul_assoc, mul_left_comm, mul_comm, div_eq_mul_inv] using hB_pointwise xy
      have hint_lhs :
          Integrable (fun x : Fin n → ℝ × ℝ =>
              Real.exp (2 * (β * (v (X x) * v (Y x)) / (1 + ρ)))) μbiv := by
        refine Integrable.mono' hdom hmeas ?_
        refine Filter.Eventually.of_forall ?_
        intro xy
        have h0 :
            0 ≤ Real.exp (2 * (β * (v (X xy) * v (Y xy)) / (1 + ρ))) := Real.exp_nonneg _
        have := hB_pointwise xy
        simpa [φ, b, X, Y, Real.norm_eq_abs, abs_of_nonneg h0, mul_assoc, mul_left_comm, mul_comm,
          div_eq_mul_inv] using this
      have :=
        MeasureTheory.integral_mono_ae hint_lhs hdom hpoint
      -- Rewrite the RHS integral of an average as the average of integrals.
      have hR :
          (∫ x : Fin n → ℝ × ℝ,
                (φ (X x) + φ (Y x)) /
                  2 ∂μbiv) =
              ((∫ x : Fin n → ℝ × ℝ,
                    φ (X x) ∂μbiv) +
                  ∫ x : Fin n → ℝ × ℝ,
                    φ (Y x) ∂μbiv) /
                2 := by
        simpa [div_eq_mul_inv, add_comm, add_left_comm, add_assoc] using
          (Gaussian.RobustBorell.integral_add_div_two (μ := μbiv)
            (f := fun x : Fin n → ℝ × ℝ => φ (X x))
            (g := fun x : Fin n → ℝ × ℝ => φ (Y x))
            hX2 hY2)
      have := (by simpa [hR] using this)
      simpa [gaussianExpectation, μbiv, Hermite.μbiv, X, Hermite.X, Y, Hermite.Y, φ,
        div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using this

    have h1d :
        ∫ x : Fin n → ℝ, φ x ∂(Measure.pi (fun _ : Fin n => gaussianReal 0 1)) ≤
          (2 / Real.sqrt (1 - (4 * β / (1 + ρ)) * L ^ 2)) *
            Real.exp ((4 * β / (1 + ρ)) * M ^ 2 / (2 * (1 - (4 * β / (1 + ρ)) * L ^ 2))) := by
      have hfun :=
        exp_twoBeta_div_one_add_rho_mul_sq_eq_exp_fourBeta_div_one_add_rho_mul_sq_div_two
          (n := n) (ρ := ρ) (β := β) (v := v)
      simpa [φ, hfun] using h_exp_sq
    have hx :
        gaussianExpectation (n := n) ρ (fun x _y => φ x) =
          ∫ x : Fin n → ℝ, φ x ∂(Measure.pi (fun _ : Fin n => gaussianReal 0 1)) := by
      simpa [φ] using
        gaussianExpectation_fst_eq_integral (n := n) (ρ := ρ) (f := φ) hφ
    have hy :
        gaussianExpectation (n := n) ρ (fun _x y => φ y) =
          ∫ y : Fin n → ℝ, φ y ∂(Measure.pi (fun _ : Fin n => gaussianReal 0 1)) := by
      simpa [φ] using
        gaussianExpectation_snd_eq_integral (n := n) (ρ := ρ) hρ (f := φ) hφ
    have hsum :
        (gaussianExpectation (n := n) ρ (fun x _y => φ x) +
            gaussianExpectation (n := n) ρ (fun _x y => φ y)) / 2 ≤
          (2 / Real.sqrt (1 - (4 * β / (1 + ρ)) * L ^ 2)) *
            Real.exp ((4 * β / (1 + ρ)) * M ^ 2 / (2 * (1 - (4 * β / (1 + ρ)) * L ^ 2))) := by
      have : (gaussianExpectation (n := n) ρ (fun x _y => φ x) +
            gaussianExpectation (n := n) ρ (fun _x y => φ y)) / 2 =
          ∫ x : Fin n → ℝ, φ x ∂(Measure.pi (fun _ : Fin n => gaussianReal 0 1)) := by
        simp [hx, hy]
      simpa [this] using h1d
    exact le_trans hbound hsum

  -- Cauchy–Schwarz: `E[exp(a+b)] ≤ (E[exp(2a)])^(1/2) * (E[exp(2b)])^(1/2)`.
  have h2a_eq :
      ∀ xy : Fin n → ℝ × ℝ,
        2 * a xy = (β / (1 + ρ)) * (v (X xy) - v (Y xy)) ^ 2 / (1 - ρ) := by
    intro xy
    have hne1 : (1 + ρ) ≠ 0 := ne_of_gt h1ρ_pos
    have hne2 : (1 - ρ) ≠ 0 := ne_of_gt h1mρ_pos
    have hmul : (1 - ρ ^ 2) = (1 - ρ) * (1 + ρ) := by
      ring_nf
    have hne12 : (1 - ρ ^ 2) ≠ 0 := by
      have : (1 - ρ) * (1 + ρ) ≠ (0 : ℝ) := mul_ne_zero hne2 hne1
      simpa [hmul] using this
    have : 2 * a xy = β * (v (X xy) - v (Y xy)) ^ 2 / (1 - ρ ^ 2) := by
      set s : ℝ := (v (X xy) - v (Y xy)) ^ 2 with hs
      have : 2 * a xy = 2 * (β * s / (2 * (1 - ρ ^ 2))) := by
        simp [a, hs]
      have : 2 * (β * s / (2 * (1 - ρ ^ 2))) = β * s / (1 - ρ ^ 2) := by
        field_simp [hne12]
      simpa [hs] using this.trans rfl
    have hfac : (β * (v (X xy) - v (Y xy)) ^ 2) / (1 - ρ ^ 2) =
        (β / (1 + ρ)) * (v (X xy) - v (Y xy)) ^ 2 / (1 - ρ) := by
      field_simp [hmul, hne1, hne2]
      ring_nf
    simp [this, hfac]

  have h2a_int :
      Integrable (fun xy : Fin n → ℝ × ℝ => Real.exp (2 * a xy)) μbiv := by
    have hβ' : 0 ≤ β / (1 + ρ) := div_nonneg hβ (le_of_lt h1ρ_pos)
    have hβL : 4 * ((β / (1 + ρ)) * L ^ 2) < 1 := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using hβ_diff
    simpa [μbiv, X, Y, h2a_eq] using
      (Gaussian.RobustBorell.integrable_exp_mul_lipschitz_euc_diff_sq (n := n) (ρ := ρ) (β := (β / (1 + ρ))) hρ
        (v := v) (L := L) hL hv_lip_euc hβ' hβL)

  have h2b_int :
      Integrable (fun xy : Fin n → ℝ × ℝ => Real.exp (2 * b xy)) μbiv := by
    have hlambda : (4 * β / (1 + ρ)) * L ^ 2 < 1 := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using hβ_sq
    have hmeas :
        AEStronglyMeasurable (fun xy : Fin n → ℝ × ℝ => Real.exp (2 * b xy)) μbiv := by
      have hm : Measurable (fun xy : Fin n → ℝ × ℝ => Real.exp (2 * b xy)) := by
        fun_prop
      exact hm.aestronglyMeasurable
    have hB_pointwise' :
        ∀ xy : Fin n → ℝ × ℝ,
          Real.exp (2 * b xy) ≤
            (Real.exp ((2 * β / (1 + ρ)) * (v (fun i => (xy i).1)) ^ 2) +
                Real.exp ((2 * β / (1 + ρ)) * (v (fun i => (xy i).2)) ^ 2)) / 2 := by
      intro xy
      simpa [X, Y] using hB_pointwise xy
    simpa [μbiv] using
      (integrable_exp_two_mul_b_of_lipschitz_exp_sq_integrable_of_lipschitz_euc
        (n := n) (ρ := ρ) (β := β) hρ hβ v L hL hv_lip_euc M
        (by simpa using h_median_le) (by simpa using h_median_ge) hlambda b hB_pointwise'
        (by simpa [μbiv] using hmeas))

  have h_expA_meas :
      AEStronglyMeasurable (fun xy : Fin n → ℝ × ℝ => Real.exp (a xy)) μbiv := by
    have hm : Measurable (fun xy : Fin n → ℝ × ℝ => Real.exp (a xy)) := by
      fun_prop
    exact hm.aestronglyMeasurable
  have h_expB_meas :
      AEStronglyMeasurable (fun xy : Fin n → ℝ × ℝ => Real.exp (b xy)) μbiv := by
    have hm : Measurable (fun xy : Fin n → ℝ × ℝ => Real.exp (b xy)) := by
      fun_prop
    exact hm.aestronglyMeasurable
  have h_memLpA :
      MemLp (fun xy : Fin n → ℝ × ℝ => Real.exp (a xy)) (ENNReal.ofReal (2 : ℝ)) μbiv := by
    have : MemLp (fun xy : Fin n → ℝ × ℝ => Real.exp (a xy)) (2 : ENNReal) μbiv := by
      refine (memLp_two_iff_integrable_sq h_expA_meas).2 ?_
      simpa [pow_two, Real.exp_add, two_mul] using h2a_int
    simpa using this
  have h_memLpB :
      MemLp (fun xy : Fin n → ℝ × ℝ => Real.exp (b xy)) (ENNReal.ofReal (2 : ℝ)) μbiv := by
    have : MemLp (fun xy : Fin n → ℝ × ℝ => Real.exp (b xy)) (2 : ENNReal) μbiv := by
      refine (memLp_two_iff_integrable_sq h_expB_meas).2 ?_
      simpa [pow_two, Real.exp_add, two_mul] using h2b_int
    simpa using this

  -- Hölder on `μbiv` with `p=q=2`.
  have h_holder :
      (∫ xy : Fin n → ℝ × ℝ, Real.exp (a xy) * Real.exp (b xy) ∂μbiv) ≤
        (∫ xy : Fin n → ℝ × ℝ, (Real.exp (a xy)) ^ (2 : ℝ) ∂μbiv) ^ (1/2 : ℝ) *
          (∫ xy : Fin n → ℝ × ℝ, (Real.exp (b xy)) ^ (2 : ℝ) ∂μbiv) ^ (1/2 : ℝ) := by
    have hf_nonneg : 0 ≤ᵐ[μbiv] fun xy : Fin n → ℝ × ℝ => Real.exp (a xy) :=
      ae_of_all _ (fun _ => Real.exp_nonneg _)
    have hg_nonneg : 0 ≤ᵐ[μbiv] fun xy : Fin n → ℝ × ℝ => Real.exp (b xy) :=
      ae_of_all _ (fun _ => Real.exp_nonneg _)
    have hpq : (2 : ℝ).HolderConjugate (2 : ℝ) := by
      refine (Real.holderConjugate_iff).2 ?_
      constructor <;> norm_num
    simpa using
      (MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μbiv)
        (p := (2 : ℝ)) (q := (2 : ℝ)) hpq hf_nonneg hg_nonneg
        h_memLpA h_memLpB)

  -- Rewrite Hölder's RHS in terms of `exp(2a)` and `exp(2b)`, then apply `hA_le` and `hB_le`.
  have hpowA :
      (fun xy : Fin n → ℝ × ℝ => (Real.exp (a xy)) ^ (2 : ℝ)) =
        fun xy : Fin n → ℝ × ℝ => Real.exp (2 * a xy) := by
    funext xy
    simp [pow_two, Real.exp_add, two_mul]
  have hpowB :
      (fun xy : Fin n → ℝ × ℝ => (Real.exp (b xy)) ^ (2 : ℝ)) =
        fun xy : Fin n → ℝ × ℝ => Real.exp (2 * b xy) := by
    funext xy
    simp [pow_two, Real.exp_add, two_mul]

  have hI2a_le :
      ∫ xy : Fin n → ℝ × ℝ, Real.exp (2 * a xy) ∂μbiv ≤
        1 / Real.sqrt (1 - 4 * (β / (1 + ρ)) * L ^ 2) := by
    have hβ' : 0 ≤ β / (1 + ρ) := div_nonneg hβ (le_of_lt h1ρ_pos)
    have hβ'' : 4 * (β / (1 + ρ)) * L ^ 2 < 1 := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using hβ_diff
    have h2aE :
        (∫ xy : Fin n → ℝ × ℝ, Real.exp (2 * a xy) ∂μbiv) =
          gaussianExpectation (n := n) ρ (fun x y =>
            Real.exp ((β / (1 + ρ)) * (v x - v y) ^ 2 / (1 - ρ))) := by
      simp [gaussianExpectation, μbiv, Hermite.μbiv]
      refine MeasureTheory.integral_congr_ae ?_
      refine Filter.Eventually.of_forall ?_
      intro xy
      simp [h2a_eq xy]
      have hX : X xy = (fun i => (xy i).1) := by
        rfl
      have hY : Y xy = (fun i => (xy i).2) := by
        rfl
      simp [hX, hY]
    simpa [h2aE] using hA_le

  have hI2b_le :
      ∫ xy : Fin n → ℝ × ℝ, Real.exp (2 * b xy) ∂μbiv ≤
        (2 / Real.sqrt (1 - (4 * β / (1 + ρ)) * L ^ 2)) *
          Real.exp ((4 * β / (1 + ρ)) * M ^ 2 / (2 * (1 - (4 * β / (1 + ρ)) * L ^ 2))) := by
    have h2bE :
        (∫ xy : Fin n → ℝ × ℝ, Real.exp (2 * b xy) ∂μbiv) =
          gaussianExpectation (n := n) ρ (fun x y =>
            Real.exp (2 * (β * (v x * v y) / (1 + ρ)))) := by
      simp [gaussianExpectation, μbiv, Hermite.μbiv]
      refine MeasureTheory.integral_congr_ae ?_
      refine Filter.Eventually.of_forall ?_
      intro xy
      dsimp [b, X, Y, Hermite.X, Hermite.Y]
    simpa [h2bE] using hB_le

  have hI2a_nn : 0 ≤ ∫ xy : Fin n → ℝ × ℝ, Real.exp (2 * a xy) ∂μbiv := by
    exact integral_nonneg (fun _ => Real.exp_nonneg _)
  have hI2b_nn : 0 ≤ ∫ xy : Fin n → ℝ × ℝ, Real.exp (2 * b xy) ∂μbiv := by
    exact integral_nonneg (fun _ => Real.exp_nonneg _)
  have hA_nn :
      0 ≤ 1 / Real.sqrt (1 - 4 * (β / (1 + ρ)) * L ^ 2) := by
    have hsqrt_pos : 0 < Real.sqrt (1 - 4 * (β / (1 + ρ)) * L ^ 2) := by
      refine Real.sqrt_pos.2 ?_
      linarith [hβ_diff]
    exact div_nonneg (by norm_num) (le_of_lt hsqrt_pos)
  have hB_nn :
      0 ≤ (2 / Real.sqrt (1 - (4 * β / (1 + ρ)) * L ^ 2)) *
        Real.exp ((4 * β / (1 + ρ)) * M ^ 2 / (2 * (1 - (4 * β / (1 + ρ)) * L ^ 2))) := by
    have hsqrt_pos : 0 < Real.sqrt (1 - (4 * β / (1 + ρ)) * L ^ 2) := by
      refine Real.sqrt_pos.2 ?_
      linarith [hβ_sq]
    have hdiv_nn : 0 ≤ (2 : ℝ) / Real.sqrt (1 - (4 * β / (1 + ρ)) * L ^ 2) := by
      exact div_nonneg (by norm_num) (le_of_lt hsqrt_pos)
    exact mul_nonneg hdiv_nn (Real.exp_nonneg _)

  have hhalf : (0 : ℝ) ≤ (1 / 2 : ℝ) := by norm_num
  have hI2a_half_le :
      (∫ xy : Fin n → ℝ × ℝ, Real.exp (2 * a xy) ∂μbiv) ^ (1/2 : ℝ) ≤
        (1 / Real.sqrt (1 - 4 * (β / (1 + ρ)) * L ^ 2)) ^ (1/2 : ℝ) :=
    Real.rpow_le_rpow hI2a_nn hI2a_le hhalf
  have hI2b_half_le :
      (∫ xy : Fin n → ℝ × ℝ, Real.exp (2 * b xy) ∂μbiv) ^ (1/2 : ℝ) ≤
        ((2 / Real.sqrt (1 - (4 * β / (1 + ρ)) * L ^ 2)) *
            Real.exp ((4 * β / (1 + ρ)) * M ^ 2 / (2 * (1 - (4 * β / (1 + ρ)) * L ^ 2)))) ^
          (1/2 : ℝ) :=
    Real.rpow_le_rpow hI2b_nn hI2b_le hhalf

  have hE_eq :
      gaussianExpectation (n := n) ρ (fun x y => Real.exp (β * quadraticFormQ (v x) (v y) ρ)) =
        ∫ xy : Fin n → ℝ × ℝ, Real.exp (a xy) * Real.exp (b xy) ∂μbiv := by
    simp [gaussianExpectation, μbiv, Hermite.μbiv]
    have hcongr :
        (fun xy : Fin n → ℝ × ℝ =>
            Real.exp (β * quadraticFormQ (v (fun i => (xy i).1)) (v (fun i => (xy i).2)) ρ)) =
          (fun xy : Fin n → ℝ × ℝ => Real.exp (a xy) * Real.exp (b xy)) := by
      funext xy
      simpa [X, Y, Hermite.X, Hermite.Y] using h_exp_decomp xy
    simp_rw [hcongr]

  calc
    gaussianExpectation (n := n) ρ (fun x y => Real.exp (β * quadraticFormQ (v x) (v y) ρ))
        = ∫ xy : Fin n → ℝ × ℝ, Real.exp (a xy) * Real.exp (b xy) ∂μbiv := hE_eq
    _ ≤ (∫ xy : Fin n → ℝ × ℝ, (Real.exp (a xy)) ^ (2 : ℝ) ∂μbiv) ^ (1/2 : ℝ) *
          (∫ xy : Fin n → ℝ × ℝ, (Real.exp (b xy)) ^ (2 : ℝ) ∂μbiv) ^ (1/2 : ℝ) := h_holder
    _ = (∫ xy : Fin n → ℝ × ℝ, Real.exp (2 * a xy) ∂μbiv) ^ (1/2 : ℝ) *
          (∫ xy : Fin n → ℝ × ℝ, Real.exp (2 * b xy) ∂μbiv) ^ (1/2 : ℝ) := by
          simp_rw [hpowA, hpowB]
    _ ≤ (1 / Real.sqrt (1 - 4 * (β / (1 + ρ)) * L ^ 2)) ^ (1/2 : ℝ) *
          ((2 / Real.sqrt (1 - (4 * β / (1 + ρ)) * L ^ 2)) *
              Real.exp ((4 * β / (1 + ρ)) * M ^ 2 / (2 * (1 - (4 * β / (1 + ρ)) * L ^ 2)))) ^
            (1/2 : ℝ) := by
          have hnonneg_c :
              0 ≤ (∫ xy : Fin n → ℝ × ℝ, Real.exp (2 * b xy) ∂μbiv) ^ (1/2 : ℝ) :=
            Real.rpow_nonneg hI2b_nn _
          have hnonneg_b :
              0 ≤ (1 / Real.sqrt (1 - 4 * (β / (1 + ρ)) * L ^ 2)) ^ (1/2 : ℝ) :=
            Real.rpow_nonneg hA_nn _
          exact mul_le_mul hI2a_half_le hI2b_half_le hnonneg_c hnonneg_b

/-!
## Integrability of the weight integrand

The reverse-Hölder `MemLp` condition for the second factor amounts to integrability of
`exp(β * Q(v(X), v(Y), ρ))` under the correlated Gaussian measure.

`Gaussian.RobustBorell.integrable_exp_mul_quadraticFormQ` proves this under
`(2β/(1-ρ)) L² < 1`. The lemma below proves it from the Hölder factorization and the Lipschitz
exponential-moment bounds used in `oneFuncExpSquared_bound_paper_euc`, under
`(4β/(1+ρ)) L² < 1`.

For `0 < ρ < 1`, the coefficient `4/(1+ρ)` is smaller than `2/(1-ρ)` when `ρ > 1/3`, equal when
`ρ = 1/3`, and larger when `ρ < 1/3`, so neither condition implies the other for all `ρ`.
-/

/-- For `0 < ρ < 1`, `β ≥ 0` and `v` `L`-Lipschitz in the Euclidean metric with median `M`,
`exp(β * Q(v(X), v(Y), ρ))` is integrable under the correlated Gaussian measure when
`(4β/(1+ρ)) L² < 1`. -/
lemma integrable_exp_mul_quadraticFormQ_paper_euc
    (ρ β : ℝ) (hρ : 0 < ρ ∧ ρ < 1) (hβ : 0 ≤ β)
    (v : (Fin n → ℝ) → ℝ) (L : ℝ) (hL : 0 < L)
    (hv_lip_euc :
      LipschitzWith ⟨L, hL.le⟩ (fun x : GaussianSpaceEuc n => v x.ofLp))
    (M : ℝ)
    (h_median_le :
      (1 / 2 : ENNReal) ≤
        (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) {x | v x ≤ M})
    (h_median_ge :
      (1 / 2 : ENNReal) ≤
        (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) {x | v x ≥ M})
    (hA : (4 * β / (1 + ρ)) * L ^ 2 < 1) :
    Integrable
      (fun xy : Fin n → ℝ × ℝ =>
        Real.exp (β * quadraticFormQ (v (fun i => (xy i).1)) (v (fun i => (xy i).2)) ρ))
      (Measure.pi (fun _ : Fin n => bivariateGaussian ρ)) := by
  classical
  have hρ0 : 0 ≤ ρ := hρ.1.le
  have hρm1 : ρ ≠ -1 := Gaussian.RobustBorell.rho_ne_neg_one_of_pos hρ.1
  have hρ1 : ρ ≠ 1 := ne_of_lt hρ.2
  have h1ρ_pos : 0 < 1 + ρ := Gaussian.RobustBorell.one_add_rho_pos hρ0
  have h1ρ_ne : 1 + ρ ≠ 0 := ne_of_gt h1ρ_pos

  let μbiv : Measure (Fin n → ℝ × ℝ) := Hermite.μbiv (n := n) ρ

  let X : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := Hermite.X (n := n)
  let Y : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := Hermite.Y (n := n)

  -- Split the exponent into the difference part `a` and the product part `b`.
  let a : (Fin n → ℝ × ℝ) → ℝ := fun xy =>
    β * (v (X xy) - v (Y xy)) ^ 2 / (2 * (1 - ρ ^ 2))
  let b : (Fin n → ℝ × ℝ) → ℝ := fun xy =>
    β * (v (X xy) * v (Y xy)) / (1 + ρ)

  have hQ_decomp :
      ∀ xy,
        β * quadraticFormQ (v (X xy)) (v (Y xy)) ρ = a xy + b xy := by
    intro xy
    have hQ :=
      Gaussian.RobustBorell.quadraticFormQ_eq_diff_sq_div_add_mul_div (ρ := ρ) (v := v (X xy)) (w := v (Y xy)) hρ1 hρm1
    have h1 :
        β * quadraticFormQ (v (X xy)) (v (Y xy)) ρ =
          β * ((v (X xy) - v (Y xy)) ^ 2 / (2 * (1 - ρ ^ 2)) + (v (X xy) * v (Y xy)) / (1 + ρ)) := by
      simp [hQ]
    simp [a, b, h1, mul_add, mul_assoc, mul_left_comm, mul_comm, div_eq_mul_inv]

  have h_exp_decomp :
      ∀ xy,
        Real.exp (β * quadraticFormQ (v (X xy)) (v (Y xy)) ρ) = Real.exp (a xy) * Real.exp (b xy) := by
    intro xy
    simp [hQ_decomp xy, Real.exp_add]

  have hv_meas : Measurable v :=
    DerivativeLowerBound.measurable_of_lipschitz_euc (n := n) v L hL hv_lip_euc
  have hX_meas : Measurable X := by
    refine Measurable.of_eval (fun i => ?_)
    exact measurable_fst.comp (measurable_pi_apply i)
  have hY_meas : Measurable Y := by
    refine Measurable.of_eval (fun i => ?_)
    exact measurable_snd.comp (measurable_pi_apply i)
  have hXv_meas : Measurable fun xy => v (X xy) := hv_meas.comp hX_meas
  have hYv_meas : Measurable fun xy => v (Y xy) := hv_meas.comp hY_meas

  -- `exp(2a)` is integrable by Lipschitz domination (`integrable_exp_mul_lipschitz_euc_diff_sq`).
  have h2a_eq :
      ∀ xy,
        2 * a xy = (β / (1 + ρ)) * (v (X xy) - v (Y xy)) ^ 2 / (1 - ρ) := by
    intro xy
    have h1mρ_pos : 0 < 1 - ρ := sub_pos.2 hρ.2
    have h1mρ_ne : 1 - ρ ≠ 0 := ne_of_gt h1mρ_pos
    have hfac : (1 - ρ ^ 2) = (1 - ρ) * (1 + ρ) := by ring
    calc
      2 * a xy
          = β * (v (X xy) - v (Y xy)) ^ 2 / (1 - ρ ^ 2) := by
              simp [a, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
      _ = (β / (1 + ρ)) * (v (X xy) - v (Y xy)) ^ 2 / (1 - ρ) := by
              field_simp [hfac, h1ρ_ne, h1mρ_ne]
              ring_nf
  have h2a_int :
      Integrable (fun xy : Fin n → ℝ × ℝ => Real.exp (2 * a xy)) μbiv := by
    have hβ' : 0 ≤ β / (1 + ρ) := div_nonneg hβ (le_of_lt h1ρ_pos)
    have hβL : 4 * ((β / (1 + ρ)) * L ^ 2) < 1 := by
      simpa [mul_assoc, mul_left_comm, mul_comm, div_eq_mul_inv] using hA
    have :=
      Gaussian.RobustBorell.integrable_exp_mul_lipschitz_euc_diff_sq (n := n) (ρ := ρ) (β := (β / (1 + ρ))) hρ
        (v := v) (L := L) hL hv_lip_euc hβ' (by
          simpa [mul_assoc, mul_left_comm, mul_comm] using hβL)
    refine this.congr ?_
    refine Filter.Eventually.of_forall ?_
    intro xy
    have h :
        2 * a xy =
          (β / (1 + ρ)) *
              (v (fun i : Fin n => (xy i).1) - v (fun i : Fin n => (xy i).2)) ^ 2 /
            (1 - ρ) := by
      simpa [X, Y] using h2a_eq xy
    simp [h]

  -- `exp(2b)` integrable, dominated by exp-square integrable X-only/Y-only terms.
  have hB_pointwise :
      ∀ xy,
        Real.exp (2 * b xy) ≤
          (Real.exp ((2 * β / (1 + ρ)) * (v (X xy)) ^ 2) +
              Real.exp ((2 * β / (1 + ρ)) * (v (Y xy)) ^ 2)) / 2 := by
    intro xy
    have ht0 : 0 ≤ (2 * β / (1 + ρ)) := Gaussian.RobustBorell.two_beta_div_one_add_rho_nonneg hρ0 hβ
    have h2b : 2 * b xy = (2 * β / (1 + ρ)) * (v (X xy) * v (Y xy)) := by
      simp [b, div_eq_mul_inv]
      ring_nf
    simpa [h2b, mul_assoc] using
      (Gaussian.RobustBorell.exp_mul_le_avg_exp_sq (t := (2 * β / (1 + ρ))) (x := v (X xy)) (y := v (Y xy)) ht0)

  have h2b_int :
      Integrable (fun xy : Fin n → ℝ × ℝ => Real.exp (2 * b xy)) μbiv := by
    have hlambda : (4 * β / (1 + ρ)) * L ^ 2 < 1 := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using hA
    have hmeas :
        AEStronglyMeasurable (fun xy : Fin n → ℝ × ℝ => Real.exp (2 * b xy)) μbiv := by
      have hm : Measurable (fun xy : Fin n → ℝ × ℝ => Real.exp (2 * b xy)) := by
        fun_prop
      exact hm.aestronglyMeasurable
    have hB_pointwise' :
        ∀ xy : Fin n → ℝ × ℝ,
          Real.exp (2 * b xy) ≤
            (Real.exp ((2 * β / (1 + ρ)) * (v (fun i => (xy i).1)) ^ 2) +
                Real.exp ((2 * β / (1 + ρ)) * (v (fun i => (xy i).2)) ^ 2)) / 2 := by
      intro xy
      simpa [X, Y] using hB_pointwise xy
    simpa [μbiv] using
      (integrable_exp_two_mul_b_of_lipschitz_exp_sq_integrable_of_lipschitz_euc
        (n := n) (ρ := ρ) (β := β) hρ hβ v L hL hv_lip_euc M
        (by simpa using h_median_le) (by simpa using h_median_ge) hlambda b hB_pointwise'
        (by simpa [μbiv] using hmeas))

  -- Put `exp(a)` and `exp(b)` in `L^2`, then use Cauchy–Schwarz (`MemLp.integrable_mul`).
  have h_expA_meas :
      AEStronglyMeasurable (fun xy : Fin n → ℝ × ℝ => Real.exp (a xy)) μbiv := by
    have hm : Measurable (fun xy : Fin n → ℝ × ℝ => Real.exp (a xy)) := by
      fun_prop
    exact hm.aestronglyMeasurable
  have h_expB_meas :
      AEStronglyMeasurable (fun xy : Fin n → ℝ × ℝ => Real.exp (b xy)) μbiv := by
    have hm : Measurable (fun xy : Fin n → ℝ × ℝ => Real.exp (b xy)) := by
      fun_prop
    exact hm.aestronglyMeasurable
  have h_memLpA : MemLp (fun xy : Fin n → ℝ × ℝ => Real.exp (a xy)) (2 : ENNReal) μbiv := by
    refine (memLp_two_iff_integrable_sq h_expA_meas).2 ?_
    simpa [pow_two, Real.exp_add, two_mul] using h2a_int
  have h_memLpB : MemLp (fun xy : Fin n → ℝ × ℝ => Real.exp (b xy)) (2 : ENNReal) μbiv := by
    refine (memLp_two_iff_integrable_sq h_expB_meas).2 ?_
    simpa [pow_two, Real.exp_add, two_mul] using h2b_int

  have hmul_int :
      Integrable (fun xy : Fin n → ℝ × ℝ => Real.exp (a xy) * Real.exp (b xy)) μbiv :=
    MemLp.integrable_mul h_memLpA h_memLpB

  -- Rewrite the target integrand using the exponential decomposition.
  have hcongr :
      (fun xy : Fin n → ℝ × ℝ =>
          Real.exp (β * quadraticFormQ (v (fun i => (xy i).1)) (v (fun i => (xy i).2)) ρ)) =
        (fun xy : Fin n → ℝ × ℝ => Real.exp (a xy) * Real.exp (b xy)) := by
    funext xy
    simpa [X, Y, Hermite.X, Hermite.Y] using h_exp_decomp xy
  simpa [μbiv, hcongr] using hmul_int

/--
A bound on `E_ρ[exp(β Q(v(X),v(Y),ρ))]` from `Gaussian.RobustBorell.weight_moment_bound`: for
`v` `L`-Lipschitz in the Euclidean metric with median `M` and `μ := 2β/(1-ρ)` with `μ L² < 1`,
`E_ρ exp(β Q) ≤ (2/sqrt(1-μL²)) * exp(μ M²/(2(1-μL²)))`.

This is weaker than Lemma 6.4 of the paper, which gets better constants from the
exponential-moment bound for `v(X) - v(Y)`.
-/
lemma oneFuncExpSquared_bound
    (ρ β : ℝ) (hρ : 0 < ρ ∧ ρ < 1) (hβ : 0 ≤ β)
    (v : (Fin n → ℝ) → ℝ) (L : ℝ) (hL : 0 < L)
    (hv_lip_euc :
      LipschitzWith ⟨L, hL.le⟩ (fun x : GaussianSpaceEuc n => v x.ofLp))
    (M : ℝ)
    (h_median_le :
      (1 / 2 : ENNReal) ≤
        (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) {x | v x ≤ M})
    (h_median_ge :
      (1 / 2 : ENNReal) ≤
        (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) {x | v x ≥ M})
    (hlam : (2 * β / (1 - ρ)) * L ^ 2 < 1) :
    gaussianExpectation (n := n) ρ (fun x y => Real.exp (β * quadraticFormQ (v x) (v y) ρ)) ≤
      (2 / Real.sqrt (1 - (2 * β / (1 - ρ)) * L ^ 2)) *
        Real.exp ((2 * β / (1 - ρ)) * M ^ 2 / (2 * (1 - (2 * β / (1 - ρ)) * L ^ 2))) := by
  simpa using
    (Gaussian.RobustBorell.weight_moment_bound (n := n) (ρ := ρ) (β := β) hρ hβ (v := v) (L := L) hL hv_lip_euc
      (M := M) (h_median_le := by simpa [γn] using h_median_le)
      (h_median_ge := by simpa [γn] using h_median_ge) hlam)

/-! ## The reverse-Hölder weight bound from a β-scaled moment bound -/

/-- The reverse-Hölder weight bound for `v_t`, with `β = r/(1-r)`: if `v_t t f` is `L`-Lipschitz
in the Euclidean metric with median `M`, `P_t f ∈ (0,1)`, `exp(β Q)` is integrable and
`E_ρ exp(β Q) ≤ (16π)^(β(1+L)²) * exp(β M²/2)`, then
`(E_ρ exp(β Q))^(-(1-r)/r) ≥ (c * Var(f))^((1+L)²)`.

This is the input `h_weight` of `Gaussian.RobustBorell.derivative_lower_bound_1_func`. In the
paper it comes from an upper bound on `E exp(β Q)` (Lemma 6.4) and a comparison of the median term
with `m(f)` (Lemma 4.5). -/
lemma vt_h_weight_of_oneFuncExpSquared_bound
    (f : (Fin n → ℝ) → ℝ)
    (t ρ r : ℝ)
    (hf_meas : Measurable f)
    (h_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hρ : 0 < ρ ∧ ρ < 1) (ht : 0 < t)
    (hr0 : 0 < r) (hr1 : r < 1)
    (L : ℝ) (hL : 0 < L)
    (hv_lip_euc :
      LipschitzWith ⟨L, hL.le⟩ (fun x : GaussianSpaceEuc n => v_t t f x.ofLp))
    (M : ℝ)
    (h_median_le :
      (1 / 2 : ENNReal) ≤
        (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) {x : Fin n → ℝ | v_t t f x ≤ M})
    (h_median_ge :
      (1 / 2 : ENNReal) ≤
        (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) {x : Fin n → ℝ | v_t t f x ≥ M})
    (hf_interior : ∀ x, ornsteinUhlenbeck' n t f x ∈ Set.Ioo (0 : ℝ) 1)
    (h_int :
      Integrable
        (fun xy : Fin n → ℝ × ℝ =>
          Real.exp ((r / (1 - r)) *
            quadraticFormQ (v_t t f (fun i => (xy i).1)) (v_t t f (fun i => (xy i).2)) ρ))
        (Measure.pi (fun _ : Fin n => bivariateGaussian ρ)))
    (h_moment :
      gaussianExpectation (n := n) ρ (fun x y =>
          Real.exp ((r / (1 - r)) * quadraticFormQ (v_t t f x) (v_t t f y) ρ)) ≤
        (16 * Real.pi) ^ ((r / (1 - r)) * (1 + L) ^ 2) *
          Real.exp ((r / (1 - r)) * M ^ 2 / 2)) :
    (gaussianExpectation (n := n) ρ (fun x y =>
        Real.exp ((r / (1 - r)) * quadraticFormQ (v_t t f x) (v_t t f y) ρ))) ^
        (-(1 - r) / r) ≥
      (c * gaussianVariance' n f) ^ ((1 + L) ^ 2) := by
  have hf0 : ∀ x, 0 ≤ f x := fun x => (h_range x).1
  have hf1 : ∀ x, f x ≤ 1 := fun x => (h_range x).2

  have h :=
    Gaussian.RobustBorell.vt_h_weight_of_scaled_D0 (n := n)
      (f := f) (t := t) (ρ := ρ) (r := r)
      (hf_meas := hf_meas) (hf0 := hf0) (hf1 := hf1)
      (ht := ht) (hρ := hρ) (hr0 := hr0) (hr1 := hr1)
      (L := L) (hL := hL) (hv_lip_euc := hv_lip_euc)
      (M := M) (h_median_le := h_median_le) (h_median_ge := h_median_ge)
      (hf_interior := by simpa using hf_interior)
      (h_int := h_int) (h_moment := h_moment)
  simpa using h

end

end Gaussian.RobustBorell
