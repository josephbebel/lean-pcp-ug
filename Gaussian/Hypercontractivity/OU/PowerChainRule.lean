import Gaussian.Hypercontractivity.Aeps.SmoothCore
import Gaussian.Hypercontractivity.RpowBounds
import Gaussian.BakryLedoux.ChainRule
import Gaussian.Borell.BivariateIBP.Measurability
import Gaussian.Borell.GradientBounds.Arithmetic
import Gaussian.Borell.GradientBounds.DifferentialRules
import Gaussian.Borell.GradientBounds.FStructural
import Gaussian.Borell.GradientBounds.FPoly
import Gaussian.Borell.GradientBounds.FContinuity
import Gaussian.Borell.GradientBounds.Vt
import Gaussian.Borell.GradientBounds.GStructural
import Gaussian.Borell.GradientBounds.GPoly
import Gaussian.Borell.GradientBounds.GContinuity
import Gaussian.Calculus.Gradient.Basic
import Gaussian.Calculus.Gradient.Bridge
import Gaussian.RobustBorell.BakryLedouxF.CalcHelpers
import Gaussian.BakryLedoux.Arithmetic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Smooth inputs are closed under real powers

The third-order chain rule for `φ ∘ g` on `ℝⁿ` in coordinates (`third_derivative_comp_scalar`),
its specialisation to `φ(y) = y^q`, and the resulting closure of the class
`MooGaussianAεSmoothInput` under `g ↦ g^q` for every real `q ≥ 2` when `g` is bounded below by
some `c > 0` (`MooGaussianAεSmoothInput.rpow_const_of_two_le`). The point is the polynomial
growth bound on the third partial derivatives of `g^q`.
-/

namespace Gaussian

open MeasureTheory Gaussian

noncomputable section

/-- The third derivative of `y ↦ y^q`: `q(q-1)(q-2) y^(q-3)`. -/
lemma iteratedDeriv_three_rpow_const (q x : ℝ) :
    iteratedDeriv 3 (fun y : ℝ => y ^ q) x = q * (q - 1) * (q - 2) * x ^ (q - 3) := by
  rw [iteratedDeriv_eq_iterate, Real.iter_deriv_rpow_const q x 3]
  have hpoly : Polynomial.eval q (descPochhammer ℝ 3) = q * (q - 1) * (q - 2) := by
    norm_num [descPochhammer]
    ring
  rw [hpoly]
  norm_num

lemma abs_iteratedDeriv_three_rpow_const_le_six_div
    {c q x : ℝ}
    (hc : 0 < c) (hcx : c ≤ x) (hx1 : x ≤ 1) (hq2 : 2 ≤ q) (hq3 : q ≤ 3) :
    |iteratedDeriv 3 (fun y : ℝ => y ^ q) x| ≤ 6 / c := by
  rw [iteratedDeriv_three_rpow_const, abs_mul, abs_mul, abs_mul]
  have hq_nonneg : 0 ≤ q := by linarith
  have hqm1_nonneg : 0 ≤ q - 1 := by linarith
  have hqm2_nonneg : 0 ≤ q - 2 := by linarith
  have hx_pos : 0 < x := lt_of_lt_of_le hc hcx
  have hxpow_nonneg : 0 ≤ x ^ (q - 3) := Real.rpow_nonneg (le_trans hc.le hcx) _
  have hxpow_le_inv : x ^ (q - 3) ≤ x ^ (-1 : ℝ) := by
    have hexp : (-1 : ℝ) ≤ q - 3 := by linarith
    exact Real.rpow_le_rpow_of_exponent_ge hx_pos hx1 hexp
  have hxpow_le_inv' : x ^ (q - 3) ≤ x⁻¹ := by
    simpa [Real.rpow_neg_one] using hxpow_le_inv
  have hinv_le : x⁻¹ ≤ c⁻¹ := by
    simpa [one_div] using (one_div_le_one_div_of_le hc hcx : 1 / x ≤ 1 / c)
  rw [abs_of_nonneg hq_nonneg, abs_of_nonneg hqm1_nonneg, abs_of_nonneg hqm2_nonneg,
    abs_of_nonneg hxpow_nonneg]
  have hcoeff : q * (q - 1) * (q - 2) ≤ 6 := by
    have hmul1 : q * (q - 1) ≤ 3 * 2 := by
      exact mul_le_mul hq3 (by linarith) hqm1_nonneg (by positivity)
    have hmul2 : q * (q - 1) * (q - 2) ≤ (3 * 2) * 1 := by
      exact mul_le_mul hmul1 (by linarith) hqm2_nonneg (by positivity)
    nlinarith
  have hpow_bd : x ^ (q - 3) ≤ c⁻¹ := hxpow_le_inv'.trans hinv_le
  have hc_inv_eq : c⁻¹ = 1 / c := by simp [one_div]
  rw [hc_inv_eq] at hpow_bd
  have hc_nonneg : 0 ≤ c := hc.le
  have h_rhs : q * (q - 1) * (q - 2) * x ^ (q - 3) ≤ (6 : ℝ) * (1 / c) := by
    exact mul_le_mul hcoeff hpow_bd hxpow_nonneg (by positivity)
  have h_rhs' : q * (q - 1) * (q - 2) * x ^ (q - 3) ≤ 6 / c := by
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using h_rhs
  exact h_rhs'

/-- General-`q` version of `abs_iteratedDeriv_three_rpow_const_le_six_div`.

For `c ≤ x ≤ 1` and `q ≥ 2` we have `|φ'''(x)| = q(q-1)(q-2) * x^(q-3) ≤ q(q-1)(q-2)/c`,
using `x ^ (q - 3) ≤ x ^ (-1) = x⁻¹ ≤ c⁻¹` (valid because `-1 ≤ q - 3` exactly when `2 ≤ q`).
No upper cap on `q` is needed. -/
lemma abs_iteratedDeriv_three_rpow_const_le_div
    {c q x : ℝ}
    (hc : 0 < c) (hcx : c ≤ x) (hx1 : x ≤ 1) (hq2 : 2 ≤ q) :
    |iteratedDeriv 3 (fun y : ℝ => y ^ q) x| ≤ q * (q - 1) * (q - 2) / c := by
  rw [iteratedDeriv_three_rpow_const, abs_mul, abs_mul, abs_mul]
  have hq_nonneg : 0 ≤ q := by linarith
  have hqm1_nonneg : 0 ≤ q - 1 := by linarith
  have hqm2_nonneg : 0 ≤ q - 2 := by linarith
  have hx_pos : 0 < x := lt_of_lt_of_le hc hcx
  have hxpow_nonneg : 0 ≤ x ^ (q - 3) := Real.rpow_nonneg (le_trans hc.le hcx) _
  have hxpow_le_inv : x ^ (q - 3) ≤ x ^ (-1 : ℝ) := by
    have hexp : (-1 : ℝ) ≤ q - 3 := by linarith
    exact Real.rpow_le_rpow_of_exponent_ge hx_pos hx1 hexp
  have hxpow_le_inv' : x ^ (q - 3) ≤ x⁻¹ := by
    simpa [Real.rpow_neg_one] using hxpow_le_inv
  have hinv_le : x⁻¹ ≤ c⁻¹ := by
    simpa [one_div] using (one_div_le_one_div_of_le hc hcx : 1 / x ≤ 1 / c)
  rw [abs_of_nonneg hq_nonneg, abs_of_nonneg hqm1_nonneg, abs_of_nonneg hqm2_nonneg,
    abs_of_nonneg hxpow_nonneg]
  have hcoeff_nonneg : 0 ≤ q * (q - 1) * (q - 2) :=
    mul_nonneg (mul_nonneg hq_nonneg hqm1_nonneg) hqm2_nonneg
  have hpow_bd : x ^ (q - 3) ≤ 1 / c := by
    simpa [one_div] using hxpow_le_inv'.trans hinv_le
  have h_rhs : q * (q - 1) * (q - 2) * x ^ (q - 3) ≤ (q * (q - 1) * (q - 2)) * (1 / c) :=
    mul_le_mul_of_nonneg_left hpow_bd hcoeff_nonneg
  have hdiv : q * (q - 1) * (q - 2) / c = (q * (q - 1) * (q - 2)) * (1 / c) := by
    ring
  rw [hdiv]
  exact h_rhs

/-- The third-order chain rule in coordinates: the third partial derivative `∂ₖ∂ⱼ∂ᵢ (φ ∘ g)`
in terms of the first three derivatives of `φ` at `g x` and the partial derivatives of `g`, for
`φ` and `g` of class `C³`. -/
lemma third_derivative_comp_scalar
    {n : ℕ} (φ : ℝ → ℝ) (g : (Fin n → ℝ) → ℝ)
    (hφ : ContDiff ℝ 3 φ) (hg : ContDiff ℝ 3 g)
    (x : Fin n → ℝ) (i j k : Fin n) :
    gradient' (fun y => gradient' (fun z => gradient' (φ ∘ g) z i) y j) x k =
      deriv (iteratedDeriv 2 φ) (g x) * gradient' g x k * gradient' g x j *
        gradient' g x i +
      iteratedDeriv 2 φ (g x) *
        (gradient' (fun y => gradient' g y j) x k * gradient' g x i +
          gradient' g x j * gradient' (fun y => gradient' g y i) x k) +
      iteratedDeriv 2 φ (g x) * gradient' g x k *
        gradient' (fun y => gradient' g y i) x j +
      deriv φ (g x) *
        gradient' (fun y => gradient' (fun z => gradient' g z i) y j) x k := by
  have hφ_c2 : ContDiff ℝ 2 φ := hφ.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  have hφ_c1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
  have hg_c2 : ContDiff ℝ 2 g := hg.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  have hg_c1 : ContDiff ℝ 1 g := hg.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
  have hφ_diff : Differentiable ℝ φ := hφ_c1.differentiable (by norm_num)
  have hderivφ_c2 : ContDiff ℝ 2 (deriv φ) := by
    have hφ3 : ContDiff ℝ (2 + 1) φ := by
      norm_num
      exact hφ
    exact (contDiff_succ_iff_deriv.mp hφ3).2.2
  have hderivderivφ_c1 : ContDiff ℝ 1 (deriv (deriv φ)) := by
    have hderivφ_c2' : ContDiff ℝ (1 + 1) (deriv φ) := by
      norm_num
      exact hderivφ_c2
    exact (contDiff_succ_iff_deriv.mp hderivφ_c2').2.2
  have hφ2_c1 : ContDiff ℝ 1 (iteratedDeriv 2 φ) := by
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using hderivderivφ_c1
  have hφ2_diff : Differentiable ℝ (iteratedDeriv 2 φ) := hφ2_c1.differentiable (by norm_num)
  have hderivφ_diff : Differentiable ℝ (deriv φ) :=
    (hderivφ_c2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiable (by norm_num)
  have hderivderivφ_diff : Differentiable ℝ (deriv (deriv φ)) :=
    hderivderivφ_c1.differentiable (by norm_num)
  have hgji_c1 :
      ContDiff ℝ 1 (fun y => gradient' g y i) := by
    exact Gaussian.contDiff_one_gradient_component (n := n) (i := i) hg_c2
  have hgjj_c1 :
      ContDiff ℝ 1 (fun y => gradient' g y j) := by
    exact Gaussian.contDiff_one_gradient_component (n := n) (i := j) hg_c2
  have hgij_diff :
      DifferentiableAt ℝ (fun y => gradient' g y i) x :=
    (hgji_c1.differentiable (by norm_num)).differentiableAt
  have hgjj_diff :
      DifferentiableAt ℝ (fun y => gradient' g y j) x :=
    (hgjj_c1.differentiable (by norm_num)).differentiableAt
  have hgk_diff :
      DifferentiableAt ℝ g x := (hg_c1.differentiable (by norm_num)).differentiableAt
  have hsecond :
      (fun y => gradient' (fun z => gradient' (φ ∘ g) z i) y j)
        = fun y =>
            deriv (deriv φ) (g y) * gradient' g y j * gradient' g y i +
              deriv φ (g y) * gradient' (fun z => gradient' g z i) y j := by
    funext y
    simpa [iteratedDeriv_succ, iteratedDeriv_one, mul_assoc, mul_left_comm, mul_comm] using
      (Gaussian.RobustBorell.BakryLedouxFCalcHelpers.hessian_comp_scalar (n := n) φ g hφ_c2 hg_c2 y i j)
  rw [hsecond]
  have hA :
      gradient' (fun y => deriv (deriv φ) (g y)) x k =
        deriv (iteratedDeriv 2 φ) (g x) * gradient' g x k := by
    simpa [Function.comp_def, iteratedDeriv_succ, iteratedDeriv_one] using
      (Gaussian.gradient_comp_scalar
        (n := n) (deriv (deriv φ)) g hderivderivφ_diff hg_c1 x k)
  have hB :
      gradient' (fun y => gradient' g y j * gradient' g y i) x k =
        gradient' (fun y => gradient' g y j) x k * gradient' g x i +
          gradient' g x j * gradient' (fun y => gradient' g y i) x k := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      (Gaussian.gradient_mul (n := n)
        (A := fun y => gradient' g y j)
        (B := fun y => gradient' g y i)
        x k hgjj_diff hgij_diff)
  have hC :
      gradient' (fun y => deriv φ (g y)) x k =
        iteratedDeriv 2 φ (g x) * gradient' g x k := by
    simpa [Function.comp_def, iteratedDeriv_succ, iteratedDeriv_one] using
      (Gaussian.gradient_comp_scalar (n := n) (deriv φ) g
        hderivφ_diff
        hg_c1 x k)
  have hprod1 :=
    Gaussian.gradient_mul (n := n)
      (A := fun y => deriv (deriv φ) (g y))
      (B := fun y => gradient' g y j * gradient' g y i)
      x k
      ((hderivderivφ_diff (g x)).comp x hgk_diff)
      ((hgjj_c1.differentiable (by norm_num)).mul (hgji_c1.differentiable (by norm_num)) |>.differentiableAt)
  have hgijj_c1 :
      ContDiff ℝ 1 (fun y => gradient' (fun z => gradient' g z i) y j) := by
    exact Gaussian.contDiff_one_gradient_component (n := n) (i := j)
      (Gaussian.contDiff_gradient_component (n := n) (i := i) hg)
  have hprod2 :=
    Gaussian.gradient_mul (n := n)
      (A := fun y => deriv φ (g y))
      (B := fun y => gradient' (fun z => gradient' g z i) y j)
      x k
      ((hderivφ_diff (g x)).comp x hgk_diff)
      ((hgijj_c1.differentiable (by norm_num)).differentiableAt)
  have hadd :
      gradient'
          (fun y =>
            deriv (deriv φ) (g y) * gradient' g y j * gradient' g y i +
              deriv φ (g y) * gradient' (fun z => gradient' g z i) y j)
          x k =
        gradient' (fun y => deriv (deriv φ) (g y) * gradient' g y j * gradient' g y i) x k +
          gradient' (fun y => deriv φ (g y) * gradient' (fun z => gradient' g z i) y j) x k := by
    have hleft_diff :
      DifferentiableAt ℝ
          (fun y => deriv (deriv φ) (g y) * gradient' g y j * gradient' g y i) x := by
      change DifferentiableAt ℝ
        (((fun y => deriv (deriv φ) (g y)) * (fun y => gradient' g y j)) *
          fun y => gradient' g y i) x
      exact (((hderivderivφ_diff (g x)).comp x hgk_diff).mul hgjj_diff).mul hgij_diff
    have hright_diff :
        DifferentiableAt ℝ
          (fun y => deriv φ (g y) * gradient' (fun z => gradient' g z i) y j) x := by
      change DifferentiableAt ℝ
        ((fun y => deriv φ (g y)) * fun y => gradient' (fun z => gradient' g z i) y j) x
      exact (((hderivφ_diff (g x)).comp x hgk_diff).mul
        ((hgijj_c1.differentiable (by norm_num)).differentiableAt))
    exact Gaussian.gradient'_add
      (fun y => deriv (deriv φ) (g y) * gradient' g y j * gradient' g y i)
      (fun y => deriv φ (g y) * gradient' (fun z => gradient' g z i) y j)
      x
      hleft_diff
      hright_diff
      k
  have hprod1' :
      gradient' (fun y => deriv (deriv φ) (g y) * gradient' g y j * gradient' g y i) x k =
        gradient' (fun y => deriv (deriv φ) (g y)) x k * (gradient' g x j * gradient' g x i) +
          deriv (deriv φ) (g x) *
            (gradient' (fun y => gradient' g y j) x k * gradient' g x i +
              gradient' g x j * gradient' (fun y => gradient' g y i) x k) := by
    calc
      gradient' (fun y => deriv (deriv φ) (g y) * gradient' g y j * gradient' g y i) x k
          = gradient' (fun y => deriv (deriv φ) (g y)) x k * (gradient' g x j * gradient' g x i) +
              deriv (deriv φ) (g x) * gradient' (fun y => gradient' g y j * gradient' g y i) x k := by
                simpa [mul_assoc, mul_left_comm, mul_comm] using hprod1
      _ = gradient' (fun y => deriv (deriv φ) (g y)) x k * (gradient' g x j * gradient' g x i) +
            deriv (deriv φ) (g x) *
              (gradient' (fun y => gradient' g y j) x k * gradient' g x i +
                gradient' g x j * gradient' (fun y => gradient' g y i) x k) := by
                  rw [hB]
  have hprod2' :
      gradient' (fun y => deriv φ (g y) * gradient' (fun z => gradient' g z i) y j) x k =
        gradient' (fun y => deriv φ (g y)) x k * gradient' (fun z => gradient' g z i) x j +
          deriv φ (g x) * gradient' (fun y => gradient' (fun z => gradient' g z i) y j) x k := by
    simpa using hprod2
  rw [hadd, hprod1', hprod2', hA, hC]
  simp [iteratedDeriv_succ, mul_assoc, mul_left_comm, mul_comm,
    add_assoc, add_left_comm, add_comm]

/-- The third-order chain rule `third_derivative_comp_scalar` for `φ(y) = y^q` with `q ≥ 2` and
`g > 0` of class `C³`. -/
lemma third_derivative_rpow_comp_scalar
    {n : ℕ} {q : ℝ} (g : (Fin n → ℝ) → ℝ)
    (hq2 : 2 ≤ q)
    (hg : ContDiff ℝ 3 g) (hg_pos : ∀ x, 0 < g x)
    (x : Fin n → ℝ) (i j k : Fin n) :
    gradient' (fun y => gradient' (fun z => gradient' (fun w => g w ^ q) z i) y j) x k =
      deriv (iteratedDeriv 2 (fun y : ℝ => y ^ q)) (g x) *
        gradient' g x k * gradient' g x j * gradient' g x i +
      iteratedDeriv 2 (fun y : ℝ => y ^ q) (g x) *
        (gradient' (fun y => gradient' g y j) x k * gradient' g x i +
          gradient' g x j * gradient' (fun y => gradient' g y i) x k) +
      iteratedDeriv 2 (fun y : ℝ => y ^ q) (g x) * gradient' g x k *
        gradient' (fun y => gradient' g y i) x j +
      deriv (fun y : ℝ => y ^ q) (g x) *
        gradient' (fun y => gradient' (fun z => gradient' g z i) y j) x k := by
  have hq2_cd : ContDiff ℝ 2 (fun y : ℝ => y ^ q) := by
    simpa using Real.contDiff_rpow_const_of_le hq2
  have hg_c2 : ContDiff ℝ 2 g := hg.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  have hg_c1 : ContDiff ℝ 1 g := hg.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
  have hg_diff : DifferentiableAt ℝ g x := (hg_c1.differentiable (by norm_num)).differentiableAt
  have hgji_c1 :
      ContDiff ℝ 1 (fun y => gradient' g y i) := by
    exact Gaussian.contDiff_one_gradient_component (n := n) (i := i) hg_c2
  have hgjj_c1 :
      ContDiff ℝ 1 (fun y => gradient' g y j) := by
    exact Gaussian.contDiff_one_gradient_component (n := n) (i := j) hg_c2
  have hgij_diff :
      DifferentiableAt ℝ (fun y => gradient' g y i) x :=
    (hgji_c1.differentiable (by norm_num)).differentiableAt
  have hgjj_diff :
      DifferentiableAt ℝ (fun y => gradient' g y j) x :=
    (hgjj_c1.differentiable (by norm_num)).differentiableAt
  have hsecond :
      (fun y => gradient' (fun z => gradient' (fun w => g w ^ q) z i) y j)
        = fun y =>
            deriv (deriv (fun w : ℝ => w ^ q)) (g y) * gradient' g y j * gradient' g y i +
              deriv (fun w : ℝ => w ^ q) (g y) * gradient' (fun z => gradient' g z i) y j := by
    funext y
    simpa [Function.comp_def, iteratedDeriv_succ, iteratedDeriv_one, mul_assoc, mul_left_comm,
      mul_comm] using
      (Gaussian.RobustBorell.BakryLedouxFCalcHelpers.hessian_comp_scalar (n := n) (fun w : ℝ => w ^ q) g hq2_cd hg_c2 y i j)
  rw [hsecond]
  have hiter2_diff :
      DifferentiableAt ℝ (fun y : ℝ => iteratedDeriv 2 (fun w : ℝ => w ^ q) y) (g x) := by
    have hxne : g x ≠ 0 := (hg_pos x).ne'
    have hrpow :
        DifferentiableAt ℝ (fun y : ℝ => y ^ (q - 2)) (g x) := by
      simpa using
        (Real.contDiffAt_rpow_const (x := g x) (p := q - 2) (n := 1) (Or.inl hxne)).differentiableAt
    have heq :
        (fun y : ℝ => iteratedDeriv 2 (fun w : ℝ => w ^ q) y) =
          fun y : ℝ => q * (q - 1) * y ^ (q - 2) := by
      funext y
      simpa using Gaussian.iteratedDeriv_two_rpow_const_core q y
    rw [heq]
    simpa [mul_assoc] using hrpow.const_mul (q * (q - 1))
  have hA :
      gradient' (fun y => iteratedDeriv 2 (fun w : ℝ => w ^ q) (g y)) x k =
        deriv (iteratedDeriv 2 (fun w : ℝ => w ^ q)) (g x) * gradient' g x k := by
    exact Gaussian.gradient_comp (n := n)
      (fun y : ℝ => iteratedDeriv 2 (fun w : ℝ => w ^ q) y) g x k hiter2_diff hg_diff
  have hB :
      gradient' (fun y => gradient' g y j * gradient' g y i) x k =
        gradient' (fun y => gradient' g y j) x k * gradient' g x i +
          gradient' g x j * gradient' (fun y => gradient' g y i) x k := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      (Gaussian.gradient_mul (n := n)
        (A := fun y => gradient' g y j)
        (B := fun y => gradient' g y i)
        x k hgjj_diff hgij_diff)
  have hderiv_diff :
      DifferentiableAt ℝ (fun y : ℝ => deriv (fun w : ℝ => w ^ q) y) (g x) := by
    have hq1 : ((1 : ℕ) : ℝ) ≤ q - 1 := by
      have hsub : (2 : ℝ) - 1 ≤ q - 1 := sub_le_sub_right hq2 1
      norm_num at hsub ⊢
      exact hsub
    have hrpow :
        ContDiff ℝ 1 (fun y : ℝ => y ^ (q - 1)) := by
      simpa using Real.contDiff_rpow_const_of_le (n := (1 : ℕ)) hq1
    have heq :
        (fun y : ℝ => deriv (fun w : ℝ => w ^ q) y) = fun y : ℝ => q * y ^ (q - 1) := by
      funext y
      rw [Real.deriv_rpow_const]
    rw [heq]
    simpa [mul_assoc] using (hrpow.differentiable (by norm_num) (g x)).const_mul q
  have hC :
      gradient' (fun y => deriv (fun w : ℝ => w ^ q) (g y)) x k =
        iteratedDeriv 2 (fun w : ℝ => w ^ q) (g x) * gradient' g x k := by
    have hderiv_eq : deriv (fun w : ℝ => w ^ q) = fun y : ℝ => q * y ^ (q - 1) := by
      funext y
      rw [Real.deriv_rpow_const]
    have := Gaussian.gradient_comp (n := n) (fun y : ℝ => deriv (fun w : ℝ => w ^ q) y) g x k hderiv_diff hg_diff
    simpa [Function.comp_def, iteratedDeriv_succ, iteratedDeriv_one, hderiv_eq, mul_assoc,
      mul_left_comm, mul_comm] using this
  have hprod1 :=
    Gaussian.gradient_mul (n := n)
      (A := fun y => deriv (deriv (fun w : ℝ => w ^ q)) (g y))
      (B := fun y => gradient' g y j * gradient' g y i)
      x k
      (by
        have hiter2_comp :
            DifferentiableAt ℝ (fun y => iteratedDeriv 2 (fun w : ℝ => w ^ q) (g y)) x :=
          hiter2_diff.comp x hg_diff
        have hiter2_comp' :
            DifferentiableAt ℝ (fun y => deriv (deriv (fun w : ℝ => w ^ q)) (g y)) x := by
          simpa [iteratedDeriv_succ, iteratedDeriv_one] using hiter2_comp
        exact hiter2_comp')
      ((hgjj_c1.differentiable (by norm_num)).mul
        (hgji_c1.differentiable (by norm_num)) |>.differentiableAt)
  have hiter2_comp' :
      DifferentiableAt ℝ (fun y => deriv (deriv (fun w : ℝ => w ^ q)) (g y)) x := by
    have hiter2_comp :
        DifferentiableAt ℝ (fun y => iteratedDeriv 2 (fun w : ℝ => w ^ q) (g y)) x :=
      hiter2_diff.comp x hg_diff
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using hiter2_comp
  have hgijj_c1 :
      ContDiff ℝ 1 (fun y => gradient' (fun z => gradient' g z i) y j) := by
    exact Gaussian.contDiff_one_gradient_component (n := n) (i := j)
      (Gaussian.contDiff_gradient_component (n := n) (i := i) hg)
  have hprod2 :=
    Gaussian.gradient_mul (n := n)
      (A := fun y => deriv (fun w : ℝ => w ^ q) (g y))
      (B := fun y => gradient' (fun z => gradient' g z i) y j)
      x k
      (hderiv_diff.comp x hg_diff)
      ((hgijj_c1.differentiable (by norm_num)).differentiableAt)
  have hadd :
      gradient'
          (fun y =>
            deriv (deriv (fun w : ℝ => w ^ q)) (g y) * gradient' g y j * gradient' g y i +
              deriv (fun w : ℝ => w ^ q) (g y) * gradient' (fun z => gradient' g z i) y j)
          x k =
        gradient' (fun y => deriv (deriv (fun w : ℝ => w ^ q)) (g y) * gradient' g y j * gradient' g y i) x k +
          gradient' (fun y => deriv (fun w : ℝ => w ^ q) (g y) * gradient' (fun z => gradient' g z i) y j) x k := by
    have hleft_diff :
      DifferentiableAt ℝ
          (fun y => deriv (deriv (fun w : ℝ => w ^ q)) (g y) * gradient' g y j * gradient' g y i) x := by
      change DifferentiableAt ℝ
        (((fun y => deriv (deriv (fun w : ℝ => w ^ q)) (g y)) *
            (fun y => gradient' g y j)) *
          fun y => gradient' g y i) x
      exact (hiter2_comp'.mul hgjj_diff).mul hgij_diff
    have hright_diff :
        DifferentiableAt ℝ
          (fun y => deriv (fun w : ℝ => w ^ q) (g y) * gradient' (fun z => gradient' g z i) y j) x := by
      change DifferentiableAt ℝ
        ((fun y => deriv (fun w : ℝ => w ^ q) (g y)) *
          fun y => gradient' (fun z => gradient' g z i) y j) x
      exact (hderiv_diff.comp x hg_diff).mul
        ((hgijj_c1.differentiable (by norm_num)).differentiableAt)
    exact Gaussian.gradient'_add
      (fun y => deriv (deriv (fun w : ℝ => w ^ q)) (g y) * gradient' g y j * gradient' g y i)
      (fun y => deriv (fun w : ℝ => w ^ q) (g y) * gradient' (fun z => gradient' g z i) y j)
      x hleft_diff hright_diff k
  have hprod1' :
      gradient'
          (fun y => deriv (deriv (fun w : ℝ => w ^ q)) (g y) * gradient' g y j * gradient' g y i)
          x k =
        gradient' (fun y => deriv (deriv (fun w : ℝ => w ^ q)) (g y)) x k *
            (gradient' g x j * gradient' g x i) +
          deriv (deriv (fun w : ℝ => w ^ q)) (g x) *
            (gradient' (fun y => gradient' g y j) x k * gradient' g x i +
              gradient' g x j * gradient' (fun y => gradient' g y i) x k) := by
    calc
      gradient'
          (fun y => deriv (deriv (fun w : ℝ => w ^ q)) (g y) * gradient' g y j * gradient' g y i)
          x k
          = gradient' (fun y => deriv (deriv (fun w : ℝ => w ^ q)) (g y)) x k *
              (gradient' g x j * gradient' g x i) +
              deriv (deriv (fun w : ℝ => w ^ q)) (g x) *
                gradient' (fun y => gradient' g y j * gradient' g y i) x k := by
                  simpa [mul_assoc, mul_left_comm, mul_comm] using hprod1
      _ = gradient' (fun y => deriv (deriv (fun w : ℝ => w ^ q)) (g y)) x k *
            (gradient' g x j * gradient' g x i) +
            deriv (deriv (fun w : ℝ => w ^ q)) (g x) *
              (gradient' (fun y => gradient' g y j) x k * gradient' g x i +
                gradient' g x j * gradient' (fun y => gradient' g y i) x k) := by
                  rw [hB]
  have hprod2' :
      gradient'
          (fun y => deriv (fun w : ℝ => w ^ q) (g y) * gradient' (fun z => gradient' g z i) y j)
          x k =
        gradient' (fun y => deriv (fun w : ℝ => w ^ q) (g y)) x k * gradient' (fun z => gradient' g z i) x j +
          deriv (fun w : ℝ => w ^ q) (g x) *
            gradient' (fun y => gradient' (fun z => gradient' g z i) y j) x k := by
    simpa using hprod2
  have hiter2_val :
      deriv (deriv (fun w : ℝ => w ^ q)) (g x) =
        iteratedDeriv 2 (fun w : ℝ => w ^ q) (g x) := by
    simp [iteratedDeriv_succ]
  have hA' :
      gradient' (fun y => deriv (deriv (fun w : ℝ => w ^ q)) (g y)) x k =
        deriv (iteratedDeriv 2 (fun w : ℝ => w ^ q)) (g x) * gradient' g x k := by
    simp [iteratedDeriv_succ] at hA ⊢
    exact hA
  rw [hadd, hprod1', hprod2', hA', hC, hiter2_val]
  simp [iteratedDeriv_succ, mul_assoc, mul_left_comm, mul_comm,
    add_assoc, add_left_comm, add_comm]

lemma rpow_growth_cube_le {a m : ℝ} (ha : 0 ≤ a) (hm : 0 ≤ m) :
    (1 + a ^ m) ^ (3 : ℕ) ≤ 16 * (1 + a ^ (3 * m)) := by
  have hsq : (1 + a ^ m) ^ (2 : ℕ) ≤ 4 * (1 + a ^ (2 * m)) := by
    simpa [pow_two] using Gaussian.Arithmetic.rpow_growth_sq_le ha hm
  have hprod : (1 + a ^ (2 * m)) * (1 + a ^ m) ≤ 4 * (1 + a ^ (2 * m + m)) := by
    simpa [two_mul, add_comm, add_left_comm, add_assoc] using
      Gaussian.Arithmetic.rpow_growth_prod_le ha (by linarith : 0 ≤ 2 * m) hm
  calc
    (1 + a ^ m) ^ (3 : ℕ) = (1 + a ^ m) ^ (2 : ℕ) * (1 + a ^ m) := by ring
    _ ≤ (4 * (1 + a ^ (2 * m))) * (1 + a ^ m) := by
      gcongr
    _ = 4 * ((1 + a ^ (2 * m)) * (1 + a ^ m)) := by ring
    _ ≤ 4 * (4 * (1 + a ^ (2 * m + m))) := by
      gcongr
    _ = 16 * (1 + a ^ (3 * m)) := by ring_nf

/-- For a smooth input `g ≥ c > 0` and `2 ≤ q ≤ 3`, the third partial derivatives of `g^q` grow
at most polynomially. -/
theorem mooGaussianAepsSmoothInput_rpow_third_growth
    {n : ℕ} {g : (Fin n → ℝ) → ℝ}
    (hg : MooGaussianAεSmoothInput n g)
    {c q : ℝ}
    (hc : 0 < c) (hlower : ∀ x, c ≤ g x)
    (hq2 : 2 ≤ q) (hq3 : q ≤ 3) :
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j k x,
        ‖gradient' (gradient' (gradient' (fun y => g y ^ q) · i) · j) x k‖
          ≤ C * (1 + ‖x‖ ^ m) := by
  rcases hg.grad_growth with ⟨Cg, mg, hCg, hmg, hgrad⟩
  rcases hg.hess_growth with ⟨Ch, mh, hCh, hmh, hhess⟩
  rcases hg.third_growth with ⟨Ct, mt, hCt, hmt, hthird⟩
  let M : ℝ := max (3 * mg) (max (mg + mh) mt)
  have hM : 0 ≤ M := le_max_iff.mpr <| Or.inl (by linarith)
  refine ⟨192 * Cg ^ 3 / c + 144 * Ch * Cg + 6 * Ct + 1, M, by positivity, hM, ?_⟩
  intro i j k x
  have hg_pos : ∀ y, 0 < g y := fun y => lt_of_lt_of_le hc (hlower y)
  have hx := hg.range x
  have hcomp := third_derivative_rpow_comp_scalar (g := g) hq2 hg.smooth hg_pos x i j k
  have hcoef2 :
      |iteratedDeriv 2 (fun y : ℝ => y ^ q) (g x)| ≤ 6 := by
    simpa using Gaussian.abs_iteratedDeriv_two_rpow_const_le_six_of_mem_Icc_core
      hx.1 hx.2 hq2 hq3
  have hcoef1 :
      |deriv (fun y : ℝ => y ^ q) (g x)| ≤ 3 := by
    exact Gaussian.abs_deriv_rpow_const_le_three_of_mem_Icc_core
      hx.1 hx.2 hq2 hq3
  have hcoef3 :
      |deriv (iteratedDeriv 2 (fun y : ℝ => y ^ q)) (g x)| ≤ 6 / c := by
    simpa [iteratedDeriv_succ] using
      abs_iteratedDeriv_three_rpow_const_le_six_div hc (hlower x) hx.2 hq2 hq3
  have hgi : |gradient' g x i| ≤ Cg * (1 + ‖x‖ ^ mg) := by
    simpa [Real.norm_eq_abs] using hgrad i x
  have hgj : |gradient' g x j| ≤ Cg * (1 + ‖x‖ ^ mg) := by
    simpa [Real.norm_eq_abs] using hgrad j x
  have hgk : |gradient' g x k| ≤ Cg * (1 + ‖x‖ ^ mg) := by
    simpa [Real.norm_eq_abs] using hgrad k x
  have hhki : |gradient' (fun y => gradient' g y i) x k| ≤ Ch * (1 + ‖x‖ ^ mh) := by
    simpa [Real.norm_eq_abs] using hhess i k x
  have hhkj : |gradient' (fun y => gradient' g y j) x k| ≤ Ch * (1 + ‖x‖ ^ mh) := by
    simpa [Real.norm_eq_abs] using hhess j k x
  have hhji : |gradient' (fun y => gradient' g y i) x j| ≤ Ch * (1 + ‖x‖ ^ mh) := by
    simpa [Real.norm_eq_abs] using hhess i j x
  have hthirdijk :
      |gradient' (fun y => gradient' (fun z => gradient' g z i) y j) x k|
        ≤ Ct * (1 + ‖x‖ ^ mt) := by
    simpa [Real.norm_eq_abs] using hthird i j k x
  rw [hcomp]
  have hgrad3 :
      |gradient' g x k * gradient' g x j * gradient' g x i|
        ≤ 16 * Cg ^ 3 * (1 + ‖x‖ ^ (3 * mg)) := by
    calc
      |gradient' g x k * gradient' g x j * gradient' g x i|
          = |gradient' g x k| * |gradient' g x j| * |gradient' g x i| := by
              rw [abs_mul, abs_mul]
      _ ≤ (Cg * (1 + ‖x‖ ^ mg)) * (Cg * (1 + ‖x‖ ^ mg)) * (Cg * (1 + ‖x‖ ^ mg)) := by
            gcongr
      _ = Cg ^ 3 * (1 + ‖x‖ ^ mg) ^ (3 : ℕ) := by ring
      _ ≤ Cg ^ 3 * (16 * (1 + ‖x‖ ^ (3 * mg))) := by
            gcongr
            exact rpow_growth_cube_le (norm_nonneg x) hmg
      _ = 16 * Cg ^ 3 * (1 + ‖x‖ ^ (3 * mg)) := by ring
  have hmix1 :
      |gradient' (fun y => gradient' g y j) x k * gradient' g x i|
        ≤ 4 * Ch * Cg * (1 + ‖x‖ ^ (mg + mh)) := by
    calc
      |gradient' (fun y => gradient' g y j) x k * gradient' g x i|
          = |gradient' (fun y => gradient' g y j) x k| * |gradient' g x i| := by
              rw [abs_mul]
      _ ≤ (Ch * (1 + ‖x‖ ^ mh)) * (Cg * (1 + ‖x‖ ^ mg)) := by
            gcongr
      _ = (Ch * Cg) * ((1 + ‖x‖ ^ mh) * (1 + ‖x‖ ^ mg)) := by ring
      _ ≤ (Ch * Cg) * (4 * (1 + ‖x‖ ^ (mh + mg))) := by
            have hprod :
                (1 + ‖x‖ ^ mh) * (1 + ‖x‖ ^ mg) ≤ 4 * (1 + ‖x‖ ^ (mh + mg)) :=
              Gaussian.Arithmetic.rpow_growth_prod_le (norm_nonneg x) hmh hmg
            exact mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = 4 * Ch * Cg * (1 + ‖x‖ ^ (mg + mh)) := by ring_nf
  have hmix2 :
      |gradient' g x j * gradient' (fun y => gradient' g y i) x k|
        ≤ 4 * Ch * Cg * (1 + ‖x‖ ^ (mg + mh)) := by
    calc
      |gradient' g x j * gradient' (fun y => gradient' g y i) x k|
          = |gradient' g x j| * |gradient' (fun y => gradient' g y i) x k| := by
              rw [abs_mul]
      _ ≤ (Cg * (1 + ‖x‖ ^ mg)) * (Ch * (1 + ‖x‖ ^ mh)) := by
            gcongr
      _ = (Ch * Cg) * ((1 + ‖x‖ ^ mg) * (1 + ‖x‖ ^ mh)) := by ring
      _ ≤ (Ch * Cg) * (4 * (1 + ‖x‖ ^ (mg + mh))) := by
            have hprod :
                (1 + ‖x‖ ^ mg) * (1 + ‖x‖ ^ mh) ≤ 4 * (1 + ‖x‖ ^ (mg + mh)) :=
              Gaussian.Arithmetic.rpow_growth_prod_le (norm_nonneg x) hmg hmh
            exact mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = 4 * Ch * Cg * (1 + ‖x‖ ^ (mg + mh)) := by ring
  have hmix3 :
      |gradient' g x k * gradient' (fun y => gradient' g y i) x j|
        ≤ 4 * Ch * Cg * (1 + ‖x‖ ^ (mg + mh)) := by
    calc
      |gradient' g x k * gradient' (fun y => gradient' g y i) x j|
          = |gradient' g x k| * |gradient' (fun y => gradient' g y i) x j| := by
              rw [abs_mul]
      _ ≤ (Cg * (1 + ‖x‖ ^ mg)) * (Ch * (1 + ‖x‖ ^ mh)) := by
            gcongr
      _ = (Ch * Cg) * ((1 + ‖x‖ ^ mg) * (1 + ‖x‖ ^ mh)) := by ring
      _ ≤ (Ch * Cg) * (4 * (1 + ‖x‖ ^ (mg + mh))) := by
            have hprod :
                (1 + ‖x‖ ^ mg) * (1 + ‖x‖ ^ mh) ≤ 4 * (1 + ‖x‖ ^ (mg + mh)) :=
              Gaussian.Arithmetic.rpow_growth_prod_le (norm_nonneg x) hmg hmh
            exact mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = 4 * Ch * Cg * (1 + ‖x‖ ^ (mg + mh)) := by ring
  let A :=
    deriv (iteratedDeriv 2 (fun y : ℝ => y ^ q)) (g x) * gradient' g x k *
      gradient' g x j * gradient' g x i
  let B :=
    iteratedDeriv 2 (fun y : ℝ => y ^ q) (g x) *
      (gradient' (fun y => gradient' g y j) x k * gradient' g x i +
        gradient' g x j * gradient' (fun y => gradient' g y i) x k)
  let C :=
    iteratedDeriv 2 (fun y : ℝ => y ^ q) (g x) * gradient' g x k *
      gradient' (fun y => gradient' g y i) x j
  let D :=
    deriv (fun y : ℝ => y ^ q) (g x) *
      gradient' (fun y => gradient' (fun z => gradient' g z i) y j) x k
  have hnorm1 : ‖A‖ ≤ (6 / c) * (16 * Cg ^ 3 * (1 + ‖x‖ ^ (3 * mg))) := by
    have h1 :
        |deriv (iteratedDeriv 2 (fun y : ℝ => y ^ q)) (g x)| *
            |gradient' g x k * gradient' g x j * gradient' g x i|
          ≤ (6 / c) * (16 * Cg ^ 3 * (1 + ‖x‖ ^ (3 * mg))) := by
      exact mul_le_mul hcoef3 hgrad3 (abs_nonneg _) (by positivity)
    simpa [A, Real.norm_eq_abs, abs_mul, mul_assoc, mul_left_comm, mul_comm] using h1
  have hs :
      |gradient' (fun y => gradient' g y j) x k * gradient' g x i +
          gradient' g x j * gradient' (fun y => gradient' g y i) x k|
        ≤ 4 * Ch * Cg * (1 + ‖x‖ ^ (mg + mh)) +
          4 * Ch * Cg * (1 + ‖x‖ ^ (mg + mh)) := by
    have hsum :
        |gradient' (fun y => gradient' g y j) x k * gradient' g x i +
            gradient' g x j * gradient' (fun y => gradient' g y i) x k|
          ≤
            |gradient' (fun y => gradient' g y j) x k * gradient' g x i| +
            |gradient' g x j * gradient' (fun y => gradient' g y i) x k| := by
      exact abs_add_le _ _
    exact le_trans hsum (add_le_add hmix1 hmix2)
  have hnorm2 :
      ‖B‖ ≤ 6 * (4 * Ch * Cg * (1 + ‖x‖ ^ (mg + mh)) +
          4 * Ch * Cg * (1 + ‖x‖ ^ (mg + mh))) := by
    change
      ‖iteratedDeriv 2 (fun y : ℝ => y ^ q) (g x) *
          (gradient' (fun y => gradient' g y j) x k * gradient' g x i +
            gradient' g x j * gradient' (fun y => gradient' g y i) x k)‖ ≤
        6 * (4 * Ch * Cg * (1 + ‖x‖ ^ (mg + mh)) +
          4 * Ch * Cg * (1 + ‖x‖ ^ (mg + mh)))
    have h1 :
        |iteratedDeriv 2 (fun y : ℝ => y ^ q) (g x)| *
            |gradient' (fun y => gradient' g y j) x k * gradient' g x i +
              gradient' g x j * gradient' (fun y => gradient' g y i) x k|
          ≤ 6 * (4 * Ch * Cg * (1 + ‖x‖ ^ (mg + mh)) +
              4 * Ch * Cg * (1 + ‖x‖ ^ (mg + mh))) := by
      exact mul_le_mul hcoef2 hs (abs_nonneg _) (by positivity)
    rw [norm_mul, Real.norm_eq_abs]
    exact h1
  have hnorm3 :
      ‖C‖ ≤ 6 * (4 * Ch * Cg * (1 + ‖x‖ ^ (mg + mh))) := by
    change
      ‖iteratedDeriv 2 (fun y : ℝ => y ^ q) (g x) * gradient' g x k *
          gradient' (fun y => gradient' g y i) x j‖ ≤
        6 * (4 * Ch * Cg * (1 + ‖x‖ ^ (mg + mh)))
    have h1 :
        |iteratedDeriv 2 (fun y : ℝ => y ^ q) (g x)| *
            |gradient' g x k * gradient' (fun y => gradient' g y i) x j|
          ≤ 6 * (4 * Ch * Cg * (1 + ‖x‖ ^ (mg + mh))) := by
      exact mul_le_mul hcoef2 hmix3 (abs_nonneg _) (by positivity)
    rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    have habs :
        |gradient' g x k * gradient' (fun y => gradient' g y i) x j|
          = |gradient' g x k| * |gradient' (fun y => gradient' g y i) x j| := by
      rw [abs_mul]
    rw [habs] at h1
    convert h1 using 1
    ring
  have hnorm4 :
      ‖D‖ ≤ 3 * (Ct * (1 + ‖x‖ ^ mt)) := by
    change
      ‖deriv (fun y : ℝ => y ^ q) (g x) *
          gradient' (fun y => gradient' (fun z => gradient' g z i) y j) x k‖ ≤
        3 * (Ct * (1 + ‖x‖ ^ mt))
    have h1 :
        |deriv (fun y : ℝ => y ^ q) (g x)| *
            |gradient' (fun y => gradient' (fun z => gradient' g z i) y j) x k|
          ≤ 3 * (Ct * (1 + ‖x‖ ^ mt)) := by
      exact mul_le_mul hcoef1 hthirdijk (abs_nonneg _) (by positivity)
    rw [norm_mul, Real.norm_eq_abs]
    exact h1
  let R1 := (6 / c) * (16 * Cg ^ 3 * (1 + ‖x‖ ^ (3 * mg)))
  let R2 := 6 * (4 * Ch * Cg * (1 + ‖x‖ ^ (mg + mh)) +
    4 * Ch * Cg * (1 + ‖x‖ ^ (mg + mh)))
  let R3 := 6 * (4 * Ch * Cg * (1 + ‖x‖ ^ (mg + mh)))
  let R4 := 3 * (Ct * (1 + ‖x‖ ^ mt))
  calc
    ‖deriv (iteratedDeriv 2 (fun y : ℝ => y ^ q)) (g x) * gradient' g x k *
          gradient' g x j * gradient' g x i +
        iteratedDeriv 2 (fun y : ℝ => y ^ q) (g x) *
            (gradient' (fun y => gradient' g y j) x k * gradient' g x i +
              gradient' g x j * gradient' (fun y => gradient' g y i) x k) +
        iteratedDeriv 2 (fun y : ℝ => y ^ q) (g x) * gradient' g x k *
            gradient' (fun y => gradient' g y i) x j +
        deriv (fun y : ℝ => y ^ q) (g x) *
            gradient' (fun y => gradient' (fun z => gradient' g z i) y j) x k‖
        = ‖((A + B) + C) + D‖ := by
            simp [A, B, C, D, add_assoc]
    _ ≤ ((‖A‖ + ‖B‖) + ‖C‖) + ‖D‖ := by
          calc
            ‖((A + B) + C) + D‖ ≤ ‖(A + B) + C‖ + ‖D‖ := norm_add_le _ _
            _ ≤ (‖A + B‖ + ‖C‖) + ‖D‖ := by
                  gcongr
                  exact norm_add_le _ _
            _ ≤ ((‖A‖ + ‖B‖) + ‖C‖) + ‖D‖ := by
                  gcongr
                  exact norm_add_le _ _
    _ ≤ ((R1 + R2) + R3) + R4 := by
          exact add_le_add (add_le_add (add_le_add hnorm1 hnorm2) hnorm3) hnorm4
    _ = R1 + R2 + R3 + R4 := by ring
    _ ≤ (192 * Cg ^ 3 / c + 144 * Ch * Cg + 6 * Ct) * (1 + ‖x‖ ^ M) := by
          have hpow1 : 1 + ‖x‖ ^ (3 * mg) ≤ 2 * (1 + ‖x‖ ^ M) := by
            exact Gaussian.Arithmetic.rpow_growth_exp_mono (norm_nonneg x) (by linarith) (le_max_left _ _)
          have hpow2 : 1 + ‖x‖ ^ (mg + mh) ≤ 2 * (1 + ‖x‖ ^ M) := by
            exact Gaussian.Arithmetic.rpow_growth_exp_mono (norm_nonneg x) (by linarith)
              (le_trans (le_max_left _ _) (le_max_right _ _))
          have hpow3 : 1 + ‖x‖ ^ mt ≤ 2 * (1 + ‖x‖ ^ M) := by
            exact Gaussian.Arithmetic.rpow_growth_exp_mono (norm_nonneg x) hmt
              (le_trans (le_max_right _ _) (le_max_right _ _))
          have hmain1 :
              (6 / c) * (16 * Cg ^ 3 * (1 + ‖x‖ ^ (3 * mg)))
                ≤ (6 / c) * (16 * Cg ^ 3 * (2 * (1 + ‖x‖ ^ M))) := by
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hpow1 (by positivity)) (by positivity)
          have hmain2 :
              6 * (4 * Ch * Cg * (1 + ‖x‖ ^ (mg + mh)) +
                  4 * Ch * Cg * (1 + ‖x‖ ^ (mg + mh)))
                ≤ 6 * (4 * Ch * Cg * (2 * (1 + ‖x‖ ^ M)) +
                  4 * Ch * Cg * (2 * (1 + ‖x‖ ^ M))) := by
            exact mul_le_mul_of_nonneg_left
              (add_le_add
                (mul_le_mul_of_nonneg_left hpow2 (by positivity))
                (mul_le_mul_of_nonneg_left hpow2 (by positivity))) (by positivity)
          have hmain3 :
              6 * (4 * Ch * Cg * (1 + ‖x‖ ^ (mg + mh)))
                ≤ 6 * (4 * Ch * Cg * (2 * (1 + ‖x‖ ^ M))) := by
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hpow2 (by positivity)) (by positivity)
          have hmain4 :
              3 * (Ct * (1 + ‖x‖ ^ mt))
                ≤ 3 * (Ct * (2 * (1 + ‖x‖ ^ M))) := by
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hpow3 (by positivity)) (by positivity)
          have hmain5 :
              (6 / c) * (16 * Cg ^ 3 * (2 * (1 + ‖x‖ ^ M))) +
                  6 * (4 * Ch * Cg * (2 * (1 + ‖x‖ ^ M)) +
                    4 * Ch * Cg * (2 * (1 + ‖x‖ ^ M))) +
                  6 * (4 * Ch * Cg * (2 * (1 + ‖x‖ ^ M))) +
                  3 * (Ct * (2 * (1 + ‖x‖ ^ M)))
                = (192 * Cg ^ 3 / c + 144 * Ch * Cg + 6 * Ct) * (1 + ‖x‖ ^ M) := by
            ring
          have hsum :
              R1 + R2 + R3 + R4 ≤
                (6 / c) * (16 * Cg ^ 3 * (2 * (1 + ‖x‖ ^ M))) +
                  6 * (4 * Ch * Cg * (2 * (1 + ‖x‖ ^ M)) +
                    4 * Ch * Cg * (2 * (1 + ‖x‖ ^ M))) +
                  6 * (4 * Ch * Cg * (2 * (1 + ‖x‖ ^ M))) +
                  3 * (Ct * (2 * (1 + ‖x‖ ^ M))) := by
            dsimp [R1, R2, R3, R4]
            linarith
          exact le_trans hsum (by simp [hmain5])
    _ ≤ (192 * Cg ^ 3 / c + 144 * Ch * Cg + 6 * Ct + 1) * (1 + ‖x‖ ^ M) := by
          have hnonneg : 0 ≤ 1 + ‖x‖ ^ M := by positivity
          nlinarith

/-- General-`q` version of `mooGaussianAepsSmoothInput_rpow_third_growth`, with no cap `q ≤ 3`;
the (existentially quantified) growth constant becomes symbolic in `q`.

The three scalar derivative bounds `|φ'| ≤ q`, `|φ''| ≤ q(q-1)` and `|φ'''| ≤ q(q-1)(q-2)/c`
take the place of the constants `3`, `6`, `6/c` of the `q ≤ 3` version. -/
theorem mooGaussianAepsSmoothInput_rpow_third_growth_general
    {n : ℕ} {g : (Fin n → ℝ) → ℝ}
    (hg : MooGaussianAεSmoothInput n g)
    {c q : ℝ}
    (hc : 0 < c) (hlower : ∀ x, c ≤ g x)
    (hq2 : 2 ≤ q) :
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j k x,
        ‖gradient' (gradient' (gradient' (fun y => g y ^ q) · i) · j) x k‖
          ≤ C * (1 + ‖x‖ ^ m) := by
  rcases hg.grad_growth with ⟨Cg, mg, hCg, hmg, hgrad⟩
  rcases hg.hess_growth with ⟨Ch, mh, hCh, hmh, hhess⟩
  rcases hg.third_growth with ⟨Ct, mt, hCt, hmt, hthird⟩
  have hK1 : (0 : ℝ) ≤ q := by linarith
  have hK2 : (0 : ℝ) ≤ q * (q - 1) := by nlinarith
  have hK3 : (0 : ℝ) ≤ q * (q - 1) * (q - 2) / c := by
    have hnum : (0 : ℝ) ≤ q * (q - 1) * (q - 2) :=
      mul_nonneg hK2 (by linarith)
    exact div_nonneg hnum hc.le
  let M : ℝ := max (3 * mg) (max (mg + mh) mt)
  have hM : 0 ≤ M := le_max_iff.mpr <| Or.inl (by linarith)
  refine ⟨32 * (q * (q - 1) * (q - 2) / c) * Cg ^ 3 + 24 * (q * (q - 1)) * Ch * Cg +
      2 * q * Ct + 1, M, ?_, hM, ?_⟩
  · have ha : (0 : ℝ) ≤ 32 * (q * (q - 1) * (q - 2) / c) * Cg ^ 3 :=
      mul_nonneg (mul_nonneg (by norm_num) hK3) (by positivity)
    have hb : (0 : ℝ) ≤ 24 * (q * (q - 1)) * Ch * Cg :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK2) hCh.le) hCg.le
    have hd : (0 : ℝ) ≤ 2 * q * Ct :=
      mul_nonneg (mul_nonneg (by norm_num) hK1) hCt.le
    linarith
  intro i j k x
  have hg_pos : ∀ y, 0 < g y := fun y => lt_of_lt_of_le hc (hlower y)
  have hx := hg.range x
  have hcomp := third_derivative_rpow_comp_scalar (g := g) hq2 hg.smooth hg_pos x i j k
  have hcoef2 :
      |iteratedDeriv 2 (fun y : ℝ => y ^ q) (g x)| ≤ q * (q - 1) := by
    simpa using Gaussian.abs_iteratedDeriv_two_rpow_const_le_of_mem_Icc
      hx.1 hx.2 hq2
  have hcoef1 :
      |deriv (fun y : ℝ => y ^ q) (g x)| ≤ q := by
    exact Gaussian.abs_deriv_rpow_const_le_of_mem_Icc
      hx.1 hx.2 (by linarith)
  have hcoef3 :
      |deriv (iteratedDeriv 2 (fun y : ℝ => y ^ q)) (g x)| ≤ q * (q - 1) * (q - 2) / c := by
    have h := abs_iteratedDeriv_three_rpow_const_le_div hc (hlower x) hx.2 hq2
    rwa [iteratedDeriv_succ] at h
  have hgi : |gradient' g x i| ≤ Cg * (1 + ‖x‖ ^ mg) := by
    simpa [Real.norm_eq_abs] using hgrad i x
  have hgj : |gradient' g x j| ≤ Cg * (1 + ‖x‖ ^ mg) := by
    simpa [Real.norm_eq_abs] using hgrad j x
  have hgk : |gradient' g x k| ≤ Cg * (1 + ‖x‖ ^ mg) := by
    simpa [Real.norm_eq_abs] using hgrad k x
  have hhki : |gradient' (fun y => gradient' g y i) x k| ≤ Ch * (1 + ‖x‖ ^ mh) := by
    simpa [Real.norm_eq_abs] using hhess i k x
  have hhkj : |gradient' (fun y => gradient' g y j) x k| ≤ Ch * (1 + ‖x‖ ^ mh) := by
    simpa [Real.norm_eq_abs] using hhess j k x
  have hhji : |gradient' (fun y => gradient' g y i) x j| ≤ Ch * (1 + ‖x‖ ^ mh) := by
    simpa [Real.norm_eq_abs] using hhess i j x
  have hthirdijk :
      |gradient' (fun y => gradient' (fun z => gradient' g z i) y j) x k|
        ≤ Ct * (1 + ‖x‖ ^ mt) := by
    simpa [Real.norm_eq_abs] using hthird i j k x
  rw [hcomp]
  have hgrad3 :
      |gradient' g x k * gradient' g x j * gradient' g x i|
        ≤ 16 * Cg ^ 3 * (1 + ‖x‖ ^ (3 * mg)) := by
    calc
      |gradient' g x k * gradient' g x j * gradient' g x i|
          = |gradient' g x k| * |gradient' g x j| * |gradient' g x i| := by
              rw [abs_mul, abs_mul]
      _ ≤ (Cg * (1 + ‖x‖ ^ mg)) * (Cg * (1 + ‖x‖ ^ mg)) * (Cg * (1 + ‖x‖ ^ mg)) := by
            gcongr
      _ = Cg ^ 3 * (1 + ‖x‖ ^ mg) ^ (3 : ℕ) := by ring
      _ ≤ Cg ^ 3 * (16 * (1 + ‖x‖ ^ (3 * mg))) := by
            gcongr
            exact rpow_growth_cube_le (norm_nonneg x) hmg
      _ = 16 * Cg ^ 3 * (1 + ‖x‖ ^ (3 * mg)) := by ring
  have hmix1 :
      |gradient' (fun y => gradient' g y j) x k * gradient' g x i|
        ≤ 4 * Ch * Cg * (1 + ‖x‖ ^ (mg + mh)) := by
    calc
      |gradient' (fun y => gradient' g y j) x k * gradient' g x i|
          = |gradient' (fun y => gradient' g y j) x k| * |gradient' g x i| := by
              rw [abs_mul]
      _ ≤ (Ch * (1 + ‖x‖ ^ mh)) * (Cg * (1 + ‖x‖ ^ mg)) := by
            gcongr
      _ = (Ch * Cg) * ((1 + ‖x‖ ^ mh) * (1 + ‖x‖ ^ mg)) := by ring
      _ ≤ (Ch * Cg) * (4 * (1 + ‖x‖ ^ (mh + mg))) := by
            have hprod :
                (1 + ‖x‖ ^ mh) * (1 + ‖x‖ ^ mg) ≤ 4 * (1 + ‖x‖ ^ (mh + mg)) :=
              Gaussian.Arithmetic.rpow_growth_prod_le (norm_nonneg x) hmh hmg
            exact mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = 4 * Ch * Cg * (1 + ‖x‖ ^ (mg + mh)) := by ring_nf
  have hmix2 :
      |gradient' g x j * gradient' (fun y => gradient' g y i) x k|
        ≤ 4 * Ch * Cg * (1 + ‖x‖ ^ (mg + mh)) := by
    calc
      |gradient' g x j * gradient' (fun y => gradient' g y i) x k|
          = |gradient' g x j| * |gradient' (fun y => gradient' g y i) x k| := by
              rw [abs_mul]
      _ ≤ (Cg * (1 + ‖x‖ ^ mg)) * (Ch * (1 + ‖x‖ ^ mh)) := by
            gcongr
      _ = (Ch * Cg) * ((1 + ‖x‖ ^ mg) * (1 + ‖x‖ ^ mh)) := by ring
      _ ≤ (Ch * Cg) * (4 * (1 + ‖x‖ ^ (mg + mh))) := by
            have hprod :
                (1 + ‖x‖ ^ mg) * (1 + ‖x‖ ^ mh) ≤ 4 * (1 + ‖x‖ ^ (mg + mh)) :=
              Gaussian.Arithmetic.rpow_growth_prod_le (norm_nonneg x) hmg hmh
            exact mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = 4 * Ch * Cg * (1 + ‖x‖ ^ (mg + mh)) := by ring
  have hmix3 :
      |gradient' g x k * gradient' (fun y => gradient' g y i) x j|
        ≤ 4 * Ch * Cg * (1 + ‖x‖ ^ (mg + mh)) := by
    calc
      |gradient' g x k * gradient' (fun y => gradient' g y i) x j|
          = |gradient' g x k| * |gradient' (fun y => gradient' g y i) x j| := by
              rw [abs_mul]
      _ ≤ (Cg * (1 + ‖x‖ ^ mg)) * (Ch * (1 + ‖x‖ ^ mh)) := by
            gcongr
      _ = (Ch * Cg) * ((1 + ‖x‖ ^ mg) * (1 + ‖x‖ ^ mh)) := by ring
      _ ≤ (Ch * Cg) * (4 * (1 + ‖x‖ ^ (mg + mh))) := by
            have hprod :
                (1 + ‖x‖ ^ mg) * (1 + ‖x‖ ^ mh) ≤ 4 * (1 + ‖x‖ ^ (mg + mh)) :=
              Gaussian.Arithmetic.rpow_growth_prod_le (norm_nonneg x) hmg hmh
            exact mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = 4 * Ch * Cg * (1 + ‖x‖ ^ (mg + mh)) := by ring
  let A :=
    deriv (iteratedDeriv 2 (fun y : ℝ => y ^ q)) (g x) * gradient' g x k *
      gradient' g x j * gradient' g x i
  let B :=
    iteratedDeriv 2 (fun y : ℝ => y ^ q) (g x) *
      (gradient' (fun y => gradient' g y j) x k * gradient' g x i +
        gradient' g x j * gradient' (fun y => gradient' g y i) x k)
  let C :=
    iteratedDeriv 2 (fun y : ℝ => y ^ q) (g x) * gradient' g x k *
      gradient' (fun y => gradient' g y i) x j
  let D :=
    deriv (fun y : ℝ => y ^ q) (g x) *
      gradient' (fun y => gradient' (fun z => gradient' g z i) y j) x k
  have hnorm1 :
      ‖A‖ ≤ (q * (q - 1) * (q - 2) / c) * (16 * Cg ^ 3 * (1 + ‖x‖ ^ (3 * mg))) := by
    have h1 :
        |deriv (iteratedDeriv 2 (fun y : ℝ => y ^ q)) (g x)| *
            |gradient' g x k * gradient' g x j * gradient' g x i|
          ≤ (q * (q - 1) * (q - 2) / c) * (16 * Cg ^ 3 * (1 + ‖x‖ ^ (3 * mg))) := by
      exact mul_le_mul hcoef3 hgrad3 (abs_nonneg _) hK3
    simpa [A, Real.norm_eq_abs, abs_mul, mul_assoc, mul_left_comm, mul_comm] using h1
  have hs :
      |gradient' (fun y => gradient' g y j) x k * gradient' g x i +
          gradient' g x j * gradient' (fun y => gradient' g y i) x k|
        ≤ 4 * Ch * Cg * (1 + ‖x‖ ^ (mg + mh)) +
          4 * Ch * Cg * (1 + ‖x‖ ^ (mg + mh)) := by
    have hsum :
        |gradient' (fun y => gradient' g y j) x k * gradient' g x i +
            gradient' g x j * gradient' (fun y => gradient' g y i) x k|
          ≤
            |gradient' (fun y => gradient' g y j) x k * gradient' g x i| +
            |gradient' g x j * gradient' (fun y => gradient' g y i) x k| := by
      exact abs_add_le _ _
    exact le_trans hsum (add_le_add hmix1 hmix2)
  have hnorm2 :
      ‖B‖ ≤ (q * (q - 1)) * (4 * Ch * Cg * (1 + ‖x‖ ^ (mg + mh)) +
          4 * Ch * Cg * (1 + ‖x‖ ^ (mg + mh))) := by
    change
      ‖iteratedDeriv 2 (fun y : ℝ => y ^ q) (g x) *
          (gradient' (fun y => gradient' g y j) x k * gradient' g x i +
            gradient' g x j * gradient' (fun y => gradient' g y i) x k)‖ ≤
        (q * (q - 1)) * (4 * Ch * Cg * (1 + ‖x‖ ^ (mg + mh)) +
          4 * Ch * Cg * (1 + ‖x‖ ^ (mg + mh)))
    have h1 :
        |iteratedDeriv 2 (fun y : ℝ => y ^ q) (g x)| *
            |gradient' (fun y => gradient' g y j) x k * gradient' g x i +
              gradient' g x j * gradient' (fun y => gradient' g y i) x k|
          ≤ (q * (q - 1)) * (4 * Ch * Cg * (1 + ‖x‖ ^ (mg + mh)) +
              4 * Ch * Cg * (1 + ‖x‖ ^ (mg + mh))) := by
      exact mul_le_mul hcoef2 hs (abs_nonneg _) hK2
    rw [norm_mul, Real.norm_eq_abs]
    exact h1
  have hnorm3 :
      ‖C‖ ≤ (q * (q - 1)) * (4 * Ch * Cg * (1 + ‖x‖ ^ (mg + mh))) := by
    change
      ‖iteratedDeriv 2 (fun y : ℝ => y ^ q) (g x) * gradient' g x k *
          gradient' (fun y => gradient' g y i) x j‖ ≤
        (q * (q - 1)) * (4 * Ch * Cg * (1 + ‖x‖ ^ (mg + mh)))
    have h1 :
        |iteratedDeriv 2 (fun y : ℝ => y ^ q) (g x)| *
            |gradient' g x k * gradient' (fun y => gradient' g y i) x j|
          ≤ (q * (q - 1)) * (4 * Ch * Cg * (1 + ‖x‖ ^ (mg + mh))) := by
      exact mul_le_mul hcoef2 hmix3 (abs_nonneg _) hK2
    rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    have habs :
        |gradient' g x k * gradient' (fun y => gradient' g y i) x j|
          = |gradient' g x k| * |gradient' (fun y => gradient' g y i) x j| := by
      rw [abs_mul]
    rw [habs] at h1
    convert h1 using 1
    ring
  have hnorm4 :
      ‖D‖ ≤ q * (Ct * (1 + ‖x‖ ^ mt)) := by
    change
      ‖deriv (fun y : ℝ => y ^ q) (g x) *
          gradient' (fun y => gradient' (fun z => gradient' g z i) y j) x k‖ ≤
        q * (Ct * (1 + ‖x‖ ^ mt))
    have h1 :
        |deriv (fun y : ℝ => y ^ q) (g x)| *
            |gradient' (fun y => gradient' (fun z => gradient' g z i) y j) x k|
          ≤ q * (Ct * (1 + ‖x‖ ^ mt)) := by
      exact mul_le_mul hcoef1 hthirdijk (abs_nonneg _) hK1
    rw [norm_mul, Real.norm_eq_abs]
    exact h1
  let R1 := (q * (q - 1) * (q - 2) / c) * (16 * Cg ^ 3 * (1 + ‖x‖ ^ (3 * mg)))
  let R2 := (q * (q - 1)) * (4 * Ch * Cg * (1 + ‖x‖ ^ (mg + mh)) +
    4 * Ch * Cg * (1 + ‖x‖ ^ (mg + mh)))
  let R3 := (q * (q - 1)) * (4 * Ch * Cg * (1 + ‖x‖ ^ (mg + mh)))
  let R4 := q * (Ct * (1 + ‖x‖ ^ mt))
  calc
    ‖deriv (iteratedDeriv 2 (fun y : ℝ => y ^ q)) (g x) * gradient' g x k *
          gradient' g x j * gradient' g x i +
        iteratedDeriv 2 (fun y : ℝ => y ^ q) (g x) *
            (gradient' (fun y => gradient' g y j) x k * gradient' g x i +
              gradient' g x j * gradient' (fun y => gradient' g y i) x k) +
        iteratedDeriv 2 (fun y : ℝ => y ^ q) (g x) * gradient' g x k *
            gradient' (fun y => gradient' g y i) x j +
        deriv (fun y : ℝ => y ^ q) (g x) *
            gradient' (fun y => gradient' (fun z => gradient' g z i) y j) x k‖
        = ‖((A + B) + C) + D‖ := by
            simp [A, B, C, D, add_assoc]
    _ ≤ ((‖A‖ + ‖B‖) + ‖C‖) + ‖D‖ := by
          calc
            ‖((A + B) + C) + D‖ ≤ ‖(A + B) + C‖ + ‖D‖ := norm_add_le _ _
            _ ≤ (‖A + B‖ + ‖C‖) + ‖D‖ := by
                  gcongr
                  exact norm_add_le _ _
            _ ≤ ((‖A‖ + ‖B‖) + ‖C‖) + ‖D‖ := by
                  gcongr
                  exact norm_add_le _ _
    _ ≤ ((R1 + R2) + R3) + R4 := by
          exact add_le_add (add_le_add (add_le_add hnorm1 hnorm2) hnorm3) hnorm4
    _ = R1 + R2 + R3 + R4 := by ring
    _ ≤ (32 * (q * (q - 1) * (q - 2) / c) * Cg ^ 3 + 24 * (q * (q - 1)) * Ch * Cg +
          2 * q * Ct) * (1 + ‖x‖ ^ M) := by
          have hpow1 : 1 + ‖x‖ ^ (3 * mg) ≤ 2 * (1 + ‖x‖ ^ M) := by
            exact Gaussian.Arithmetic.rpow_growth_exp_mono (norm_nonneg x) (by linarith) (le_max_left _ _)
          have hpow2 : 1 + ‖x‖ ^ (mg + mh) ≤ 2 * (1 + ‖x‖ ^ M) := by
            exact Gaussian.Arithmetic.rpow_growth_exp_mono (norm_nonneg x) (by linarith)
              (le_trans (le_max_left _ _) (le_max_right _ _))
          have hpow3 : 1 + ‖x‖ ^ mt ≤ 2 * (1 + ‖x‖ ^ M) := by
            exact Gaussian.Arithmetic.rpow_growth_exp_mono (norm_nonneg x) hmt
              (le_trans (le_max_right _ _) (le_max_right _ _))
          have hmain1 :
              (q * (q - 1) * (q - 2) / c) * (16 * Cg ^ 3 * (1 + ‖x‖ ^ (3 * mg)))
                ≤ (q * (q - 1) * (q - 2) / c) * (16 * Cg ^ 3 * (2 * (1 + ‖x‖ ^ M))) := by
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hpow1 (by positivity)) hK3
          have hmain2 :
              (q * (q - 1)) * (4 * Ch * Cg * (1 + ‖x‖ ^ (mg + mh)) +
                  4 * Ch * Cg * (1 + ‖x‖ ^ (mg + mh)))
                ≤ (q * (q - 1)) * (4 * Ch * Cg * (2 * (1 + ‖x‖ ^ M)) +
                  4 * Ch * Cg * (2 * (1 + ‖x‖ ^ M))) := by
            exact mul_le_mul_of_nonneg_left
              (add_le_add
                (mul_le_mul_of_nonneg_left hpow2 (by positivity))
                (mul_le_mul_of_nonneg_left hpow2 (by positivity))) hK2
          have hmain3 :
              (q * (q - 1)) * (4 * Ch * Cg * (1 + ‖x‖ ^ (mg + mh)))
                ≤ (q * (q - 1)) * (4 * Ch * Cg * (2 * (1 + ‖x‖ ^ M))) := by
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hpow2 (by positivity)) hK2
          have hmain4 :
              q * (Ct * (1 + ‖x‖ ^ mt))
                ≤ q * (Ct * (2 * (1 + ‖x‖ ^ M))) := by
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hpow3 (by positivity)) hK1
          have hmain5 :
              (q * (q - 1) * (q - 2) / c) * (16 * Cg ^ 3 * (2 * (1 + ‖x‖ ^ M))) +
                  (q * (q - 1)) * (4 * Ch * Cg * (2 * (1 + ‖x‖ ^ M)) +
                    4 * Ch * Cg * (2 * (1 + ‖x‖ ^ M))) +
                  (q * (q - 1)) * (4 * Ch * Cg * (2 * (1 + ‖x‖ ^ M))) +
                  q * (Ct * (2 * (1 + ‖x‖ ^ M)))
                = (32 * (q * (q - 1) * (q - 2) / c) * Cg ^ 3 +
                    24 * (q * (q - 1)) * Ch * Cg + 2 * q * Ct) * (1 + ‖x‖ ^ M) := by
            ring
          have hsum :
              R1 + R2 + R3 + R4 ≤
                (q * (q - 1) * (q - 2) / c) * (16 * Cg ^ 3 * (2 * (1 + ‖x‖ ^ M))) +
                  (q * (q - 1)) * (4 * Ch * Cg * (2 * (1 + ‖x‖ ^ M)) +
                    4 * Ch * Cg * (2 * (1 + ‖x‖ ^ M))) +
                  (q * (q - 1)) * (4 * Ch * Cg * (2 * (1 + ‖x‖ ^ M))) +
                  q * (Ct * (2 * (1 + ‖x‖ ^ M))) := by
            dsimp [R1, R2, R3, R4]
            linarith
          exact le_trans hsum (by simp [hmain5])
    _ ≤ (32 * (q * (q - 1) * (q - 2) / c) * Cg ^ 3 + 24 * (q * (q - 1)) * Ch * Cg +
          2 * q * Ct + 1) * (1 + ‖x‖ ^ M) := by
          have hnonneg : 0 ≤ 1 + ‖x‖ ^ M := by positivity
          nlinarith

/-- Smooth inputs are closed under `g ↦ g^q` for every real `q ≥ 2`, provided `g ≥ c > 0`.

No cap `q ≤ 3` is needed: the growth constants are existentially quantified, so they become
symbolic in `q`. -/
theorem MooGaussianAεSmoothInput.rpow_const_of_two_le
    {n : ℕ} {g : (Fin n → ℝ) → ℝ}
    (hg : MooGaussianAεSmoothInput n g)
    {c q : ℝ}
    (hc : 0 < c) (hlower : ∀ x, c ≤ g x)
    (hq2 : 2 ≤ q) :
    MooGaussianAεSmoothInput n (fun x => g x ^ q) := by
  have hK1 : (0 : ℝ) ≤ q := by linarith
  have hK2 : (0 : ℝ) ≤ q * (q - 1) := by nlinarith
  refine
    { range := ?_
      smooth := ?_
      grad_growth := ?_
      hess_growth := ?_
      third_growth := ?_ }
  · intro x
    have hx := hg.range x
    constructor
    · exact Real.rpow_nonneg hx.1 q
    · exact Real.rpow_le_one hx.1 hx.2 (by linarith)
  · exact hg.smooth.rpow_const_of_ne (fun x => (lt_of_lt_of_le hc (hlower x)).ne')
  · rcases hg.grad_growth with ⟨Cg, mg, hCg, hmg, hgrad⟩
    have hCpos : (0 : ℝ) < q * Cg + 1 := by
      have : (0 : ℝ) ≤ q * Cg := mul_nonneg hK1 hCg.le
      linarith
    refine ⟨q * Cg + 1, mg, hCpos, hmg, ?_⟩
    intro i x
    have hq1 : ((1 : ℕ) : ℝ) ≤ q := by
      have hsub : (2 : ℝ) - 1 ≤ q - 1 := sub_le_sub_right hq2 1
      norm_num at hsub ⊢
      linarith
    have hdiff : Differentiable ℝ (fun y : ℝ => y ^ q) := by
      simpa using
        (Real.contDiff_rpow_const_of_le (n := (1 : ℕ)) hq1 :
          ContDiff ℝ 1 (fun y : ℝ => y ^ q)).differentiable
          (by norm_num)
    have hgrad_eq :=
      Gaussian.gradient_comp_scalar (n := n) (fun y : ℝ => y ^ q) g hdiff
        (hg.smooth.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)) x i
    have hx := hg.range x
    have hcoef : |deriv (fun y : ℝ => y ^ q) (g x)| ≤ q := by
      exact Gaussian.abs_deriv_rpow_const_le_of_mem_Icc
        hx.1 hx.2 (by linarith)
    calc
      ‖gradient' (fun y => g y ^ q) x i‖
          = ‖deriv (fun y : ℝ => y ^ q) (g x) * gradient' g x i‖ := by
              simpa [Function.comp_def] using congrArg norm hgrad_eq
      _ = |deriv (fun y : ℝ => y ^ q) (g x)| * ‖gradient' g x i‖ := by
            rw [norm_mul, Real.norm_eq_abs]
      _ ≤ q * (Cg * (1 + ‖x‖ ^ mg)) := by
            have hgi : ‖gradient' g x i‖ ≤ Cg * (1 + ‖x‖ ^ mg) := hgrad i x
            have hcoef_norm : ‖deriv (fun y : ℝ => y ^ q) (g x)‖ ≤ q := by
              simpa [Real.norm_eq_abs] using hcoef
            have hmul :
                ‖deriv (fun y : ℝ => y ^ q) (g x)‖ * ‖gradient' g x i‖ ≤
                  q * (Cg * (1 + ‖x‖ ^ mg)) := by
              exact mul_le_mul hcoef_norm hgi (norm_nonneg _) hK1
            simpa [Real.norm_eq_abs] using hmul
      _ ≤ (q * Cg + 1) * (1 + ‖x‖ ^ mg) := by
            have hnonneg : 0 ≤ 1 + ‖x‖ ^ mg := by positivity
            nlinarith
  · rcases hg.grad_growth with ⟨Cg, mg, hCg, hmg, hgrad⟩
    rcases hg.hess_growth with ⟨Ch, mh, hCh, hmh, hhess⟩
    let M : ℝ := max (2 * mg) mh
    have hM : 0 ≤ M := le_max_iff.mpr <| Or.inl (by linarith)
    have hCpos : (0 : ℝ) < 8 * (q * (q - 1)) * Cg ^ 2 + 2 * q * Ch + 1 := by
      have ha : (0 : ℝ) ≤ 8 * (q * (q - 1)) * Cg ^ 2 :=
        mul_nonneg (mul_nonneg (by norm_num) hK2) (by positivity)
      have hb : (0 : ℝ) ≤ 2 * q * Ch :=
        mul_nonneg (mul_nonneg (by norm_num) hK1) hCh.le
      linarith
    refine ⟨8 * (q * (q - 1)) * Cg ^ 2 + 2 * q * Ch + 1, M, hCpos, hM, ?_⟩
    intro i j x
    have hx := hg.range x
    have hcomp :=
      Gaussian.RobustBorell.BakryLedouxFCalcHelpers.hessian_comp_scalar (n := n) (fun y : ℝ => y ^ q) g
        (by simpa using (Real.contDiff_rpow_const_of_le hq2 : ContDiff ℝ 2 (fun y : ℝ => y ^ q)))
        (hg.smooth.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)) x i j
    have hcoef1 :
        |iteratedDeriv 2 (fun y : ℝ => y ^ q) (g x)| ≤ q * (q - 1) := by
      simpa [iteratedDeriv_one, iteratedDeriv_succ] using
        Gaussian.abs_iteratedDeriv_two_rpow_const_le_of_mem_Icc
          hx.1 hx.2 hq2
    have hcoef1' :
        |deriv (deriv (fun y : ℝ => y ^ q)) (g x)| ≤ q * (q - 1) := by
      simpa [iteratedDeriv_succ, iteratedDeriv_one] using hcoef1
    have hcoef0 :
        |deriv (fun y : ℝ => y ^ q) (g x)| ≤ q := by
      exact Gaussian.abs_deriv_rpow_const_le_of_mem_Icc
        hx.1 hx.2 (by linarith)
    have hgi : |gradient' g x i| ≤ Cg * (1 + ‖x‖ ^ mg) := by
      simpa [Real.norm_eq_abs] using hgrad i x
    have hgj : |gradient' g x j| ≤ Cg * (1 + ‖x‖ ^ mg) := by
      simpa [Real.norm_eq_abs] using hgrad j x
    have hhij : |gradient' (fun y => gradient' g y i) x j| ≤ Ch * (1 + ‖x‖ ^ mh) := by
      simpa [Real.norm_eq_abs] using hhess i j x
    have hcomp' :
        gradient' (fun x => gradient' (fun x => g x ^ q) x i) x j =
          deriv (deriv (fun y : ℝ => y ^ q)) (g x) * gradient' g x j * gradient' g x i +
            deriv (fun y : ℝ => y ^ q) (g x) * gradient' (fun y => gradient' g y i) x j := by
      simpa [Function.comp_def] using hcomp
    rw [hcomp']
    calc
      ‖deriv (deriv (fun y : ℝ => y ^ q)) (g x) * gradient' g x j * gradient' g x i +
          deriv (fun y : ℝ => y ^ q) (g x) * gradient' (fun y => gradient' g y i) x j‖
          ≤ ‖deriv (deriv (fun y : ℝ => y ^ q)) (g x) * gradient' g x j * gradient' g x i‖ +
              ‖deriv (fun y : ℝ => y ^ q) (g x) * gradient' (fun y => gradient' g y i) x j‖ := by
                exact norm_add_le _ _
      _ ≤ (q * (q - 1)) * (4 * Cg ^ 2 * (1 + ‖x‖ ^ (2 * mg))) + q * (Ch * (1 + ‖x‖ ^ mh)) := by
            have hsq :
                |gradient' g x j * gradient' g x i|
                  ≤ 4 * Cg ^ 2 * (1 + ‖x‖ ^ (2 * mg)) := by
              calc
                |gradient' g x j * gradient' g x i|
                    = |gradient' g x j| * |gradient' g x i| := by rw [abs_mul]
                _ ≤ (Cg * (1 + ‖x‖ ^ mg)) * (Cg * (1 + ‖x‖ ^ mg)) := by
                    gcongr
                _ = Cg ^ 2 * (1 + ‖x‖ ^ mg) ^ (2 : ℕ) := by ring
                _ ≤ Cg ^ 2 * (4 * (1 + ‖x‖ ^ (2 * mg))) := by
                    gcongr
                    exact Gaussian.Arithmetic.rpow_growth_sq_le (norm_nonneg x) hmg
                _ = 4 * Cg ^ 2 * (1 + ‖x‖ ^ (2 * mg)) := by ring
            have hterm1 :
                ‖deriv (deriv (fun y : ℝ => y ^ q)) (g x) * gradient' g x j * gradient' g x i‖
                  ≤ (q * (q - 1)) * (4 * Cg ^ 2 * (1 + ‖x‖ ^ (2 * mg))) := by
              rw [norm_mul, norm_mul, Real.norm_eq_abs]
              have h1 :
                  |deriv (deriv (fun y : ℝ => y ^ q)) (g x)| * |gradient' g x j * gradient' g x i|
                    ≤ (q * (q - 1)) * (4 * Cg ^ 2 * (1 + ‖x‖ ^ (2 * mg))) := by
                exact mul_le_mul hcoef1' hsq (abs_nonneg _) hK2
              simpa [abs_mul, mul_assoc, mul_left_comm, mul_comm] using h1
            have hterm2 :
                ‖deriv (fun y : ℝ => y ^ q) (g x) * gradient' (fun y => gradient' g y i) x j‖
                  ≤ q * (Ch * (1 + ‖x‖ ^ mh)) := by
              rw [norm_mul, Real.norm_eq_abs]
              have h1 :
                  |deriv (fun y : ℝ => y ^ q) (g x)| *
                      |gradient' (fun y => gradient' g y i) x j|
                    ≤ q * (Ch * (1 + ‖x‖ ^ mh)) := by
                exact mul_le_mul hcoef0 hhij (abs_nonneg _) hK1
              simpa [mul_assoc, mul_left_comm, mul_comm] using h1
            linarith
      _ ≤ (8 * (q * (q - 1)) * Cg ^ 2 + 2 * q * Ch) * (1 + ‖x‖ ^ M) := by
            have hpow1 :
                1 + ‖x‖ ^ (2 * mg) ≤ 2 * (1 + ‖x‖ ^ M) := by
              exact Gaussian.Arithmetic.rpow_growth_exp_mono (norm_nonneg x) (by linarith) (le_max_left _ _)
            have hpow2 :
                1 + ‖x‖ ^ mh ≤ 2 * (1 + ‖x‖ ^ M) := by
              exact Gaussian.Arithmetic.rpow_growth_exp_mono (norm_nonneg x) hmh (le_max_right _ _)
            have hmain1 :
                (q * (q - 1)) * (4 * Cg ^ 2 * (1 + ‖x‖ ^ (2 * mg)))
                  ≤ (q * (q - 1)) * (4 * Cg ^ 2 * (2 * (1 + ‖x‖ ^ M))) := by
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hpow1 (by positivity)) hK2
            have hmain2 :
                q * (Ch * (1 + ‖x‖ ^ mh))
                  ≤ q * (Ch * (2 * (1 + ‖x‖ ^ M))) := by
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hpow2 (by positivity)) hK1
            have hmain3 :
                (q * (q - 1)) * (4 * Cg ^ 2 * (2 * (1 + ‖x‖ ^ M))) +
                    q * (Ch * (2 * (1 + ‖x‖ ^ M)))
                  = (8 * (q * (q - 1)) * Cg ^ 2 + 2 * q * Ch) * (1 + ‖x‖ ^ M) := by
              ring
            exact le_trans (add_le_add hmain1 hmain2) (by simp [hmain3])
      _ ≤ (8 * (q * (q - 1)) * Cg ^ 2 + 2 * q * Ch + 1) * (1 + ‖x‖ ^ M) := by
            have hnonneg : 0 ≤ 1 + ‖x‖ ^ M := by positivity
            nlinarith
  · exact mooGaussianAepsSmoothInput_rpow_third_growth_general hg hc hlower hq2

/-- Alias of `MooGaussianAεSmoothInput.rpow_const_of_two_le`. Despite the name, the statement
assumes only `2 ≤ q`. -/
theorem MooGaussianAεSmoothInput.rpow_const_of_two_le_three
    {n : ℕ} {g : (Fin n → ℝ) → ℝ}
    (hg : MooGaussianAεSmoothInput n g)
    {c q : ℝ}
    (hc : 0 < c) (hlower : ∀ x, c ≤ g x)
    (hq2 : 2 ≤ q) :
    MooGaussianAεSmoothInput n (fun x => g x ^ q) :=
  hg.rpow_const_of_two_le hc hlower hq2

/-- The `2 ≤ q ≤ 3` case with the explicit constants `3`, `6`, `6/c`, proved directly; the
general case is `MooGaussianAεSmoothInput.rpow_const_of_two_le`. -/
theorem MooGaussianAεSmoothInput.rpow_const_of_two_le_three_orig
    {n : ℕ} {g : (Fin n → ℝ) → ℝ}
    (hg : MooGaussianAεSmoothInput n g)
    {c q : ℝ}
    (hc : 0 < c) (hlower : ∀ x, c ≤ g x)
    (hq2 : 2 ≤ q) (hq3 : q ≤ 3) :
    MooGaussianAεSmoothInput n (fun x => g x ^ q) := by
  refine
    { range := ?_
      smooth := ?_
      grad_growth := ?_
      hess_growth := ?_
      third_growth := ?_ }
  · intro x
    have hx := hg.range x
    constructor
    · exact Real.rpow_nonneg hx.1 q
    · exact Real.rpow_le_one hx.1 hx.2 (by linarith)
  · exact hg.smooth.rpow_const_of_ne (fun x => (lt_of_lt_of_le hc (hlower x)).ne')
  · rcases hg.grad_growth with ⟨Cg, mg, hCg, hmg, hgrad⟩
    refine ⟨3 * Cg + 1, mg, by positivity, hmg, ?_⟩
    intro i x
    have hq1 : ((1 : ℕ) : ℝ) ≤ q := by
      have hsub : (2 : ℝ) - 1 ≤ q - 1 := sub_le_sub_right hq2 1
      norm_num at hsub ⊢
      linarith
    have hdiff : Differentiable ℝ (fun y : ℝ => y ^ q) := by
      simpa using
        (Real.contDiff_rpow_const_of_le (n := (1 : ℕ)) hq1 :
          ContDiff ℝ 1 (fun y : ℝ => y ^ q)).differentiable
          (by norm_num)
    have hgrad_eq :=
      Gaussian.gradient_comp_scalar (n := n) (fun y : ℝ => y ^ q) g hdiff
        (hg.smooth.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)) x i
    have hx := hg.range x
    have hcoef : |deriv (fun y : ℝ => y ^ q) (g x)| ≤ 3 := by
      exact Gaussian.abs_deriv_rpow_const_le_three_of_mem_Icc_core
        hx.1 hx.2 hq2 hq3
    calc
      ‖gradient' (fun y => g y ^ q) x i‖
          = ‖deriv (fun y : ℝ => y ^ q) (g x) * gradient' g x i‖ := by
              simpa [Function.comp_def] using congrArg norm hgrad_eq
      _ = |deriv (fun y : ℝ => y ^ q) (g x)| * ‖gradient' g x i‖ := by
            rw [norm_mul, Real.norm_eq_abs]
      _ ≤ 3 * (Cg * (1 + ‖x‖ ^ mg)) := by
            have hgi : ‖gradient' g x i‖ ≤ Cg * (1 + ‖x‖ ^ mg) := hgrad i x
            have hcoef_norm : ‖deriv (fun y : ℝ => y ^ q) (g x)‖ ≤ 3 := by
              simpa [Real.norm_eq_abs] using hcoef
            have hmul :
                ‖deriv (fun y : ℝ => y ^ q) (g x)‖ * ‖gradient' g x i‖ ≤
                  3 * (Cg * (1 + ‖x‖ ^ mg)) := by
              exact mul_le_mul hcoef_norm hgi (norm_nonneg _) (by positivity)
            simpa [Real.norm_eq_abs] using hmul
      _ ≤ (3 * Cg + 1) * (1 + ‖x‖ ^ mg) := by
            have hnonneg : 0 ≤ 1 + ‖x‖ ^ mg := by positivity
            nlinarith
  · rcases hg.grad_growth with ⟨Cg, mg, hCg, hmg, hgrad⟩
    rcases hg.hess_growth with ⟨Ch, mh, hCh, hmh, hhess⟩
    let M : ℝ := max (2 * mg) mh
    have hM : 0 ≤ M := le_max_iff.mpr <| Or.inl (by linarith)
    refine ⟨48 * Cg ^ 2 + 6 * Ch + 1, M, by positivity, hM, ?_⟩
    intro i j x
    have hx := hg.range x
    have hcomp :=
      Gaussian.RobustBorell.BakryLedouxFCalcHelpers.hessian_comp_scalar (n := n) (fun y : ℝ => y ^ q) g
        (by simpa using (Real.contDiff_rpow_const_of_le hq2 : ContDiff ℝ 2 (fun y : ℝ => y ^ q)))
        (hg.smooth.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)) x i j
    have hcoef1 :
        |iteratedDeriv 2 (fun y : ℝ => y ^ q) (g x)| ≤ 6 := by
      simpa [iteratedDeriv_one, iteratedDeriv_succ] using
        Gaussian.abs_iteratedDeriv_two_rpow_const_le_six_of_mem_Icc_core
          hx.1 hx.2 hq2 hq3
    have hcoef1' :
        |deriv (deriv (fun y : ℝ => y ^ q)) (g x)| ≤ 6 := by
      simpa [iteratedDeriv_succ, iteratedDeriv_one] using hcoef1
    have hcoef0 :
        |deriv (fun y : ℝ => y ^ q) (g x)| ≤ 3 := by
      exact Gaussian.abs_deriv_rpow_const_le_three_of_mem_Icc_core
        hx.1 hx.2 hq2 hq3
    have hgi : |gradient' g x i| ≤ Cg * (1 + ‖x‖ ^ mg) := by
      simpa [Real.norm_eq_abs] using hgrad i x
    have hgj : |gradient' g x j| ≤ Cg * (1 + ‖x‖ ^ mg) := by
      simpa [Real.norm_eq_abs] using hgrad j x
    have hhij : |gradient' (fun y => gradient' g y i) x j| ≤ Ch * (1 + ‖x‖ ^ mh) := by
      simpa [Real.norm_eq_abs] using hhess i j x
    have hcomp' :
        gradient' (fun x => gradient' (fun x => g x ^ q) x i) x j =
          deriv (deriv (fun y : ℝ => y ^ q)) (g x) * gradient' g x j * gradient' g x i +
            deriv (fun y : ℝ => y ^ q) (g x) * gradient' (fun y => gradient' g y i) x j := by
      simpa [Function.comp_def] using hcomp
    rw [hcomp']
    calc
      ‖deriv (deriv (fun y : ℝ => y ^ q)) (g x) * gradient' g x j * gradient' g x i +
          deriv (fun y : ℝ => y ^ q) (g x) * gradient' (fun y => gradient' g y i) x j‖
          ≤ ‖deriv (deriv (fun y : ℝ => y ^ q)) (g x) * gradient' g x j * gradient' g x i‖ +
              ‖deriv (fun y : ℝ => y ^ q) (g x) * gradient' (fun y => gradient' g y i) x j‖ := by
                exact norm_add_le _ _
      _ ≤ 6 * (4 * Cg ^ 2 * (1 + ‖x‖ ^ (2 * mg))) + 3 * (Ch * (1 + ‖x‖ ^ mh)) := by
            have hsq :
                |gradient' g x j * gradient' g x i|
                  ≤ 4 * Cg ^ 2 * (1 + ‖x‖ ^ (2 * mg)) := by
              calc
                |gradient' g x j * gradient' g x i|
                    = |gradient' g x j| * |gradient' g x i| := by rw [abs_mul]
                _ ≤ (Cg * (1 + ‖x‖ ^ mg)) * (Cg * (1 + ‖x‖ ^ mg)) := by
                    gcongr
                _ = Cg ^ 2 * (1 + ‖x‖ ^ mg) ^ (2 : ℕ) := by ring
                _ ≤ Cg ^ 2 * (4 * (1 + ‖x‖ ^ (2 * mg))) := by
                    gcongr
                    exact Gaussian.Arithmetic.rpow_growth_sq_le (norm_nonneg x) hmg
                _ = 4 * Cg ^ 2 * (1 + ‖x‖ ^ (2 * mg)) := by ring
            have hterm1 :
                ‖deriv (deriv (fun y : ℝ => y ^ q)) (g x) * gradient' g x j * gradient' g x i‖
                  ≤ 6 * (4 * Cg ^ 2 * (1 + ‖x‖ ^ (2 * mg))) := by
              rw [norm_mul, norm_mul, Real.norm_eq_abs]
              have h1 :
                  |deriv (deriv (fun y : ℝ => y ^ q)) (g x)| * |gradient' g x j * gradient' g x i|
                    ≤ 6 * (4 * Cg ^ 2 * (1 + ‖x‖ ^ (2 * mg))) := by
                exact mul_le_mul hcoef1' hsq (abs_nonneg _) (by positivity)
              simpa [abs_mul, mul_assoc, mul_left_comm, mul_comm] using h1
            have hterm2 :
                ‖deriv (fun y : ℝ => y ^ q) (g x) * gradient' (fun y => gradient' g y i) x j‖
                  ≤ 3 * (Ch * (1 + ‖x‖ ^ mh)) := by
              rw [norm_mul, Real.norm_eq_abs]
              have h1 :
                  |deriv (fun y : ℝ => y ^ q) (g x)| *
                      |gradient' (fun y => gradient' g y i) x j|
                    ≤ 3 * (Ch * (1 + ‖x‖ ^ mh)) := by
                exact mul_le_mul hcoef0 hhij (abs_nonneg _) (by positivity)
              simpa [mul_assoc, mul_left_comm, mul_comm] using h1
            linarith
      _ ≤ (48 * Cg ^ 2 + 6 * Ch) * (1 + ‖x‖ ^ M) := by
            have hpow1 :
                1 + ‖x‖ ^ (2 * mg) ≤ 2 * (1 + ‖x‖ ^ M) := by
              exact Gaussian.Arithmetic.rpow_growth_exp_mono (norm_nonneg x) (by linarith) (le_max_left _ _)
            have hpow2 :
                1 + ‖x‖ ^ mh ≤ 2 * (1 + ‖x‖ ^ M) := by
              exact Gaussian.Arithmetic.rpow_growth_exp_mono (norm_nonneg x) hmh (le_max_right _ _)
            have hmain1 :
                6 * (4 * Cg ^ 2 * (1 + ‖x‖ ^ (2 * mg)))
                  ≤ 6 * (4 * Cg ^ 2 * (2 * (1 + ‖x‖ ^ M))) := by
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hpow1 (by positivity)) (by positivity)
            have hmain2 :
                3 * (Ch * (1 + ‖x‖ ^ mh))
                  ≤ 3 * (Ch * (2 * (1 + ‖x‖ ^ M))) := by
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hpow2 (by positivity)) (by positivity)
            have hmain3 :
                6 * (4 * Cg ^ 2 * (2 * (1 + ‖x‖ ^ M))) +
                    3 * (Ch * (2 * (1 + ‖x‖ ^ M)))
                  = (48 * Cg ^ 2 + 6 * Ch) * (1 + ‖x‖ ^ M) := by
              ring
            exact le_trans (add_le_add hmain1 hmain2) (by simp [hmain3])
      _ ≤ (48 * Cg ^ 2 + 6 * Ch + 1) * (1 + ‖x‖ ^ M) := by
            have hnonneg : 0 ≤ 1 + ‖x‖ ^ M := by positivity
            nlinarith
  · exact mooGaussianAepsSmoothInput_rpow_third_growth hg hc hlower hq2 hq3

end

end Gaussian
