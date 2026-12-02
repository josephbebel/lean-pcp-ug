import Gaussian.Borell.GradientBounds.Arithmetic
import Gaussian.Borell.GradientBounds.DifferentialRules
import Gaussian.Borell.GradientBounds.FStructural
import Gaussian.Borell.GradientBounds.FPoly
import Gaussian.Borell.GradientBounds.FContinuity
import Gaussian.Borell.GradientBounds.Vt
import Gaussian.Borell.GradientBounds.GStructural
import Gaussian.Borell.GradientBounds.GPoly
import Gaussian.Borell.GradientBounds.GContinuity
import Gaussian.RobustBorell.Vt.GradientBound
import Gaussian.RobustBorell.Vt.Median
open Finset

namespace Gaussian.RobustBorell

open Classical
open scoped BigOperators
open BigOperators Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

/-!
# `MemLp` lemmas for the one-function reverse-Hölder step

In `Gaussian.RobustBorell.derivative_lower_bound_1_func`, the reverse-Hölder lemma is applied with
two `MemLp` hypotheses:

* `h_memlp_f` for the integrand `(exp(-Q) * gradEnergy)^r` in `L^{1/r}`
* `h_memlp_g` for the integrand `(exp(-Q))^{-r}` in `L^{1/(1-r)}`

This file proves `h_memlp_f` (`memLp_reverseHolder_f_of_v_t`), by a uniform boundedness argument
using the coordinate-wise gradient bound `|∂ᵢ v_t| ≤ k_t(t)`.

The `h_memlp_g` hypothesis is where the weight moment bound enters; it is proved in
`Gaussian.RobustBorell.Vt.MemLpG`.
-/

section Projections

variable {n : ℕ}

/-- The `x`-projection `xy ↦ (fun i => (xy i).1)` is measurable. -/
lemma measurable_fst_pi : Measurable (fun xy : Fin n → ℝ × ℝ => fun i : Fin n => (xy i).1) := by
  classical
  refine Measurable.of_eval (fun i => ?_)
  exact (measurable_pi_apply i).fst

/-- The `y`-projection `xy ↦ (fun i => (xy i).2)` is measurable. -/
lemma measurable_snd_pi : Measurable (fun xy : Fin n → ℝ × ℝ => fun i : Fin n => (xy i).2) := by
  classical
  refine Measurable.of_eval (fun i => ?_)
  exact (measurable_pi_apply i).snd

end Projections

section GradientMeasurability

variable {n : ℕ}

/-- Measurability of `x ↦ ∂ᵢ (v_t t f)(x)` from continuity. -/
lemma measurable_gradient_v_t
    (f : (Fin n → ℝ) → ℝ) (t : ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hf_interior : ∀ x, 0 < f x ∧ f x < 1)
    (ht : 0 < t)
    (hf_smooth : ContDiff ℝ 2 f)
    (hf_meas : Measurable f)
    (hf_grad_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖ ^ m))
    (i : Fin n) :
    Measurable (fun x => gradient' (v_t t f) x i) := by
  exact (v_t_gradient_continuous (n := n) (f := f) (t := t)
    (hf := hf) (hf_interior := hf_interior) (ht := ht)
    (hf_smooth := hf_smooth) (hf_meas := hf_meas) (hf_grad_growth := hf_grad_growth) (i := i)).measurable

end GradientMeasurability

section MemLpF

variable {n : ℕ}

/-- The product over `n` coordinates of the bivariate Gaussian with correlation `ρ`: the law of a
`ρ`-correlated pair `(X, Y)` of standard Gaussian vectors in `ℝⁿ`. -/
private abbrev μbiv (n : ℕ) (ρ : ℝ) : Measure (Fin n → ℝ × ℝ) :=
  Measure.pi (fun _ : Fin n => bivariateGaussian ρ)

/--
The reverse-Hölder integrability hypothesis `h_memlp_f`: for `t > 0`, `0 < ρ < 1`, `r > 0` and a
`C²` function `f` with values in `(0,1)` and polynomially growing gradient,
`(exp(-Q) * gradEnergy)^r ∈ L^{1/r}` for `v = v_t t f`, under the product of bivariate
Gaussians of correlation `ρ`.

This is proved by bounding `exp(-Q) ≤ 1` (since `Q ≥ 0`) and bounding the gradient-energy term
uniformly using `|∂ᵢ v_t| ≤ k_t(t)`. -/
lemma memLp_reverseHolder_f_of_v_t
    (f : (Fin n → ℝ) → ℝ)
    (t : ℝ) (ht : 0 < t)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (r : ℝ) (hr0 : 0 < r)
    (hf_meas : Measurable f)
    (hf_smooth : ContDiff ℝ 2 f)
    (hf_bound : ∀ x, f x ∈ Set.Icc 0 1)
    (hf_grad_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖ ^ m))
    (hf_interior : ∀ x, 0 < f x ∧ f x < 1) :
    MemLp
      (fun xy : Fin n → ℝ × ℝ =>
        (Real.exp (-quadraticFormQ (v_t t f (fun i => (xy i).1)) (v_t t f (fun i => (xy i).2)) ρ) *
            (∑ i : Fin n,
              (gradient' (v_t t f) (fun i => (xy i).1) i - gradient' (v_t t f) (fun i => (xy i).2) i) ^ 2)) ^ r)
      (ENNReal.ofReal (1 / r))
      (μbiv n ρ) := by
  classical
  have hρabs : |ρ| < 1 := by
    rw [abs_lt]
    exact ⟨by linarith [hρ.1], hρ.2⟩

  have hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1 := fun x => ⟨(hf_bound x).1, (hf_bound x).2⟩

  -- `P_t f` takes values in `(0,1)`, as the gradient bound below requires.
  have hPt_interior : ∀ x, ornsteinUhlenbeck' n t f x ∈ Set.Ioo (0 : ℝ) 1 := by
    intro x
    refine ⟨?_, ?_⟩
    · -- `0 < P_t f`
      refine ornsteinUhlenbeck'_pos (n := n) (t := t) (f := f) (x := x) ?_ ?_ hf_meas
      · intro y; exact (hf_interior y).1
      · intro y; exact (hf01 y).2
    · -- `P_t f < 1`
      refine ornsteinUhlenbeck'_lt_one (n := n) (t := t) (f := f) (x := x) ?_ ?_ hf_meas
      · intro y; exact (hf_interior y).2
      · intro y; exact (hf01 y).1

  -- Pointwise coordinate gradient' bound `|∂ᵢ v_t| ≤ k_t(t)`.
  have hgrad_vt : ∀ x i, |gradient' (v_t t f) x i| ≤ k_t t :=
    abs_gradient_v_t_le_k_t_of_halfspace_extremality_smooth (n := n) t ht f
      (hf_smooth := hf_smooth) (hf_bound := hf_bound) (hf_grad_growth := hf_grad_growth)
      (hf_interior := hPt_interior)

  have hKt0 : 0 ≤ k_t t := (k_t_pos t ht).le

  -- A global bound on the squared gradient-difference energy.
  have hEnergy_le :
      ∀ x y,
        (∑ i : Fin n, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2) ≤
          (n : ℝ) * (2 * k_t t) ^ 2 :=
    sum_sq_gradient_sub_le_of_abs_gradient_le (n := n) (v := v_t t f) (K := k_t t) hKt0 hgrad_vt

  -- A global bound on the full integrand (before raising to `r`).
  have hbase_le :
      ∀ x y,
        Real.exp (-quadraticFormQ (v_t t f x) (v_t t f y) ρ) *
            (∑ i : Fin n, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2)
          ≤ (n : ℝ) * (2 * k_t t) ^ 2 := by
    intro x y
    have hexp_le : Real.exp (-quadraticFormQ (v_t t f x) (v_t t f y) ρ) ≤ 1 :=
      exp_neg_quadraticFormQ_le_one (a := v_t t f x) (b := v_t t f y) (hρ := hρabs)
    have hexp_nn : 0 ≤ Real.exp (-quadraticFormQ (v_t t f x) (v_t t f y) ρ) :=
      Real.exp_nonneg _
    have henergy_nn :
        0 ≤ ∑ i : Fin n, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    -- bound the product by `1 * Emax`
    calc
        Real.exp (-quadraticFormQ (v_t t f x) (v_t t f y) ρ) *
            (∑ i : Fin n, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2)
          ≤ 1 * (∑ i : Fin n, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2) := by
              exact mul_le_mul_of_nonneg_right hexp_le henergy_nn
      _ ≤ 1 * ((n : ℝ) * (2 * k_t t) ^ 2) := by
              gcongr
              exact hEnergy_le x y
      _ = (n : ℝ) * (2 * k_t t) ^ 2 := by simp

  -- Now bound the `r`-power of the product by a constant.
  set C : ℝ := ((n : ℝ) * (2 * k_t t) ^ 2) ^ r
  have hC_nn : 0 ≤ C := by
    have : 0 ≤ (n : ℝ) * (2 * k_t t) ^ 2 := by
      have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      have : 0 ≤ (2 * k_t t) ^ 2 := sq_nonneg _
      exact mul_nonneg hn this
    exact Real.rpow_nonneg this r

  have hbound :
      ∀ xy : Fin n → ℝ × ℝ,
        ‖(Real.exp (-quadraticFormQ (v_t t f (fun i => (xy i).1))
              (v_t t f (fun i => (xy i).2)) ρ) *
            (∑ i : Fin n,
              (gradient' (v_t t f) (fun i => (xy i).1) i -
                gradient' (v_t t f) (fun i => (xy i).2) i) ^ 2)) ^ r‖ ≤ C := by
    intro xy
    -- abbreviate `x` and `y`
    let x : Fin n → ℝ := fun i => (xy i).1
    let y : Fin n → ℝ := fun i => (xy i).2
    have h0 :
        0 ≤ Real.exp (-quadraticFormQ (v_t t f x) (v_t t f y) ρ) *
            (∑ i : Fin n, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2) := by
      exact mul_nonneg (Real.exp_nonneg _) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    have hle :
        (Real.exp (-quadraticFormQ (v_t t f x) (v_t t f y) ρ) *
            (∑ i : Fin n, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2)) ^ r
          ≤ ((n : ℝ) * (2 * k_t t) ^ 2) ^ r := by
      have : (Real.exp (-quadraticFormQ (v_t t f x) (v_t t f y) ρ) *
            (∑ i : Fin n, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2))
          ≤ (n : ℝ) * (2 * k_t t) ^ 2 := hbase_le x y
      exact Real.rpow_le_rpow h0 this hr0.le
    -- turn it into a norm bound
    have habs : ‖(Real.exp (-quadraticFormQ (v_t t f x) (v_t t f y) ρ) *
            (∑ i : Fin n, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2)) ^ r‖
          = (Real.exp (-quadraticFormQ (v_t t f x) (v_t t f y) ρ) *
            (∑ i : Fin n, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2)) ^ r := by
      -- the expression is nonnegative
      have : 0 ≤
          (Real.exp (-quadraticFormQ (v_t t f x) (v_t t f y) ρ) *
            (∑ i : Fin n, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2)) ^ r :=
        Real.rpow_nonneg h0 r
      simp [Real.norm_eq_abs, abs_of_nonneg this]
    simpa [C, x, y, habs] using hle

  -- Measurability of the integrand (needed for `MemLp.of_bound`).
  have hMeas_vt : Measurable (v_t t f) := DerivativeLowerBound.measurable_v_t (n := n) t f hf_meas
  have hX_meas : Measurable (fun xy : Fin n → ℝ × ℝ => fun i : Fin n => (xy i).1) := measurable_fst_pi
  have hY_meas : Measurable (fun xy : Fin n → ℝ × ℝ => fun i : Fin n => (xy i).2) := measurable_snd_pi
  have hMeas_grad_vt :
      ∀ i : Fin n, Measurable (fun x => gradient' (v_t t f) x i) := by
    intro i
    exact measurable_gradient_v_t (n := n) (f := f) (t := t)
      (hf := hf01) (hf_interior := hf_interior) (ht := ht)
      (hf_smooth := hf_smooth) (hf_meas := hf_meas) (hf_grad_growth := hf_grad_growth) i

  have hAesm :
      AEStronglyMeasurable
        (fun xy : Fin n → ℝ × ℝ =>
          (Real.exp (-quadraticFormQ (v_t t f (fun i => (xy i).1)) (v_t t f (fun i => (xy i).2)) ρ) *
              (∑ i : Fin n,
                (gradient' (v_t t f) (fun i => (xy i).1) i -
                  gradient' (v_t t f) (fun i => (xy i).2) i) ^ 2)) ^ r)
        (μbiv n ρ) := by
    -- `Measurable` suffices since the target is `ℝ`.
    refine (Measurable.aestronglyMeasurable ?_)
    -- We build this measurability with explicit compositions.
    have hvX : Measurable (fun xy : Fin n → ℝ × ℝ => v_t t f (fun i => (xy i).1)) :=
      hMeas_vt.comp hX_meas
    have hvY : Measurable (fun xy : Fin n → ℝ × ℝ => v_t t f (fun i => (xy i).2)) :=
      hMeas_vt.comp hY_meas
    have hgradX : ∀ i : Fin n,
        Measurable (fun xy : Fin n → ℝ × ℝ => gradient' (v_t t f) (fun j => (xy j).1) i) := fun i =>
      (hMeas_grad_vt i).comp hX_meas
    have hgradY : ∀ i : Fin n,
        Measurable (fun xy : Fin n → ℝ × ℝ => gradient' (v_t t f) (fun j => (xy j).2) i) := fun i =>
      (hMeas_grad_vt i).comp hY_meas
    have hQmeas :
        Measurable (fun xy : Fin n → ℝ × ℝ =>
          quadraticFormQ (v_t t f (fun i => (xy i).1)) (v_t t f (fun i => (xy i).2)) ρ) := by
      -- unfold `quadraticFormQ` and build measurability from `hvX` and `hvY`
      have hnum :
          Measurable (fun xy : Fin n → ℝ × ℝ =>
            (v_t t f (fun i => (xy i).1)) * (v_t t f (fun i => (xy i).1)) +
              (v_t t f (fun i => (xy i).2)) * (v_t t f (fun i => (xy i).2)) -
              2 * ρ * (v_t t f (fun i => (xy i).1)) * (v_t t f (fun i => (xy i).2))) := by
        -- `(2*ρ) * (vX* vY)` is measurable
        have hmul :
            Measurable (fun xy : Fin n → ℝ × ℝ =>
              2 * ρ * (v_t t f (fun i => (xy i).1)) * (v_t t f (fun i => (xy i).2))) := by
          -- note: `2*ρ*vX*vY = (2*ρ) * (vX*vY)`
          have : Measurable (fun xy : Fin n → ℝ × ℝ =>
              (v_t t f (fun i => (xy i).1)) * (v_t t f (fun i => (xy i).2))) :=
            hvX.mul hvY
          simpa [mul_assoc] using this.const_mul (2 * ρ)
        have hx2 : Measurable (fun xy : Fin n → ℝ × ℝ =>
            (v_t t f (fun i => (xy i).1)) * (v_t t f (fun i => (xy i).1))) := hvX.mul hvX
        have hy2 : Measurable (fun xy : Fin n → ℝ × ℝ =>
            (v_t t f (fun i => (xy i).2)) * (v_t t f (fun i => (xy i).2))) := hvY.mul hvY
        exact (hx2.add hy2).sub hmul
      have hdiv : Measurable (fun xy : Fin n → ℝ × ℝ =>
          ((v_t t f (fun i => (xy i).1)) * (v_t t f (fun i => (xy i).1)) +
                (v_t t f (fun i => (xy i).2)) * (v_t t f (fun i => (xy i).2)) -
                2 * ρ * (v_t t f (fun i => (xy i).1)) * (v_t t f (fun i => (xy i).2))) /
              (2 * (1 - ρ ^ 2))) := hnum.div_const (2 * (1 - ρ ^ 2))
      simpa [quadraticFormQ, pow_two, mul_assoc, mul_left_comm, mul_comm] using hdiv
    have hExp : Measurable (fun xy : Fin n → ℝ × ℝ =>
        Real.exp (-quadraticFormQ (v_t t f (fun i => (xy i).1)) (v_t t f (fun i => (xy i).2)) ρ)) := by
      change Measurable (Real.exp ∘ fun xy : Fin n → ℝ × ℝ =>
        -quadraticFormQ (v_t t f (fun i => (xy i).1)) (v_t t f (fun i => (xy i).2)) ρ)
      exact Real.measurable_exp.comp hQmeas.neg
    have hEnergy :
        Measurable (fun xy : Fin n → ℝ × ℝ =>
          ∑ i : Fin n,
            (gradient' (v_t t f) (fun j => (xy j).1) i - gradient' (v_t t f) (fun j => (xy j).2) i) ^ 2) := by
      classical
      -- rewrite `∑ i : Fin n, ...` as a `Finset.sum` and apply measurability of finite sums
      apply Finset.measurable_sum
      intro i _
      exact ((hgradX i).sub (hgradY i)).pow_const 2
    have hProd :
        Measurable (fun xy : Fin n → ℝ × ℝ =>
          Real.exp (-quadraticFormQ (v_t t f (fun i => (xy i).1)) (v_t t f (fun i => (xy i).2)) ρ) *
            (∑ i : Fin n,
              (gradient' (v_t t f) (fun j => (xy j).1) i - gradient' (v_t t f) (fun j => (xy j).2) i) ^ 2)) :=
      hExp.mul hEnergy
    -- measurability of `Real.rpow` with constant exponent (use continuity).
    exact (Real.continuous_rpow_const hr0.le).measurable.comp hProd

  -- `MemLp` by boundedness.
  have : MeasureTheory.IsFiniteMeasure (μbiv n ρ) := by
    refine ⟨by simp [μbiv]⟩
  refine MeasureTheory.MemLp.of_bound hAesm C ?_
  refine ae_of_all _ (fun xy => ?_)
  -- `hbound` is a pointwise bound.
  simpa using hbound xy

end MemLpF

end

end Gaussian.RobustBorell
