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
import Gaussian.OU.Differentiation.Block
import Gaussian.Calculus.Gradient.Chain
import Gaussian.Calculus.Gradient.FinsetSum
open Finset

namespace Gaussian.RobustBorell

open BigOperators Real _root_.MeasureTheory
open Classical
open scoped BigOperators

noncomputable section

/-!
# Derivative formulas and polynomial growth bounds for the Bakry–Ledoux quantity

This file collects the calculus used to control the Hessian of the Bakry–Ledoux quantity
`bakryLedouxF` of Mossel–Neeman, *Robust optimality of Gaussian noise stability*, which is built
from the carré du champ `Γ(u) = ∑ᵢ (∂ᵢ u)²` and from `I² = φ(v)²` with `v = Φ⁻¹(u)`. Partial
derivatives are written with the coordinate gradient `gradient'`.

## Main results

* `gradient_Gamma`, `hessian_Gamma`: formulas for `∂ⱼ Γ(u)` and `∂ⱼ∂ᵢ Γ(u)`.
* `hessian_const_smul`, `hessian_sub`, `hessian_comp_scalar`: Hessians of `c * f`, `f - g` and
  `φ ∘ g`.
* `hessian_quantile_from_cdf_general`: the Hessian of `v` in terms of that of `u = Φ(v)`.
* `hessian_v_poly_bound`, `hessian_I_squared_poly_bound`: polynomial growth bounds for the
  Hessians of `v` and of `I² = φ(v)²`.
-/

namespace BakryLedouxFCalcHelpers

variable {n : ℕ}

/-- Coordinate carré-du-champ functional: `Γ(u)(x) = ∑ᵢ (∂ᵢ u(x))²`. -/
noncomputable def Gamma (u : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (gradient' u x i) ^ 2

lemma Gamma_def (u : (Fin n → ℝ) → ℝ) :
    Gamma (n := n) u = fun x => ∑ i : Fin n, (gradient' u x i) ^ 2 := rfl

private lemma differentiableAt_gradient_component
    (u : (Fin n → ℝ) → ℝ) (hu2 : ContDiff ℝ 2 u) (x : Fin n → ℝ) (i : Fin n) :
    DifferentiableAt ℝ (fun y => gradient' u y i) x := by
  have hC1 : ContDiff ℝ 1 (fun y => gradient' u y i) :=
    contDiff_one_gradient_component (n := n) (i := i) hu2
  exact (hC1.differentiable (by norm_num)).differentiableAt

private lemma differentiableAt_hessian_component
    (u : (Fin n → ℝ) → ℝ) (hu3 : ContDiff ℝ 3 u) (x : Fin n → ℝ) (i k : Fin n) :
    DifferentiableAt ℝ (fun y => gradient' (fun z => gradient' u z k) y i) x := by
  have hk_c2 : ContDiff ℝ 2 (fun y => gradient' u y k) :=
    contDiff_gradient_component (n := n) (i := k) hu3
  have hC1 : ContDiff ℝ 1 (fun y => gradient' (fun z => gradient' u z k) y i) :=
    contDiff_one_gradient_component (n := n) (i := i) hk_c2
  exact (hC1.differentiable (by norm_num)).differentiableAt

/-- Gradient of a square: `∂ⱼ(A²) = 2·A·∂ⱼA`. -/
lemma gradient_pow_two (A : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (j : Fin n)
    (hA : DifferentiableAt ℝ A x) :
    gradient' (fun x' => (A x') ^ 2) x j = 2 * A x * gradient' A x j := by
  have hmul := gradient_mul (n := n) (A := A) (B := A) x j hA hA
  have hsq : (fun x' => (A x') ^ 2) = fun x' => A x' * A x' := by
    ext x'; simp [pow_two]
  calc
    gradient' (fun x' => (A x') ^ 2) x j
        = gradient' (fun x' => A x' * A x') x j := by simp [hsq]
    _ = gradient' A x j * A x + A x * gradient' A x j := hmul
    _ = 2 * A x * gradient' A x j := by ring

/-- Coordinate Hessian entry of a square:

`∂ⱼ∂ᵢ (A^2) = 2 (∂ⱼ A)(∂ᵢ A) + 2 A (∂ⱼ∂ᵢ A)`,

with `∂ᵢ A = gradient' A x i` and `∂ⱼ∂ᵢ A = gradient' (fun y => gradient' A y i) x j`. -/
lemma hessian_pow_two (A : (Fin n → ℝ) → ℝ) (hA2 : ContDiff ℝ 2 A)
    (x : Fin n → ℝ) (i j : Fin n) :
    gradient' (fun y => gradient' (fun z => (A z) ^ 2) y i) x j =
        2 * (gradient' A x j) * (gradient' A x i) +
          2 * A x * gradient' (fun y => gradient' A y i) x j := by
  -- Rewrite `y ↦ ∂ᵢ(A^2)(y)` as `y ↦ 2 * A(y) * ∂ᵢA(y)`.
  have hA_diff : ∀ y, DifferentiableAt ℝ A y :=
    fun y => (hA2.differentiable (by decide : (2 : WithTop ℕ∞) ≠ 0)).differentiableAt
  have hgradA_c1 : ContDiff ℝ 1 (fun y => gradient' A y i) :=
    contDiff_one_gradient_component (n := n) (i := i) hA2
  have hgradA_diff : ∀ y, DifferentiableAt ℝ (fun y => gradient' A y i) y :=
    fun y => (hgradA_c1.differentiable (by norm_num : (1 : WithTop ℕ∞) ≠ 0)).differentiableAt
  have hrewrite :
      (fun y => gradient' (fun z => (A z) ^ 2) y i) =
        fun y => 2 * A y * gradient' A y i := by
    funext y
    simpa using gradient_pow_two (n := n) (A := A) (x := y) (j := i) (hA := hA_diff y)
  -- Differentiate `y ↦ (2*A(y)) * (∂ᵢA(y))` using the product rule.
  have hmul :
      gradient' (fun y => 2 * A y * gradient' A y i) x j =
        gradient' (fun y => 2 * A y) x j * gradient' A x i +
          (2 * A x) * gradient' (fun y => gradient' A y i) x j := by
    have hA1 : DifferentiableAt ℝ (fun y => 2 * A y) x := (hA_diff x).const_mul 2
    have hB : DifferentiableAt ℝ (fun y => gradient' A y i) x := hgradA_diff x
    simpa [mul_assoc] using
      (gradient_mul (n := n) (A := fun y => 2 * A y) (B := fun y => gradient' A y i) x j hA1 hB)
  have hgrad2A : gradient' (fun y => 2 * A y) x j = 2 * gradient' A x j := by
    -- Scalar multiple pulls out of the gradient.
    have hvec :=
      gradient_const_smul' (n := n) (f := A) (y := x) (c := (2 : ℝ)) (hA_diff x)
    simpa [Pi.smul_apply, smul_eq_mul] using congrArg (fun g => g j) hvec
  calc
    gradient' (fun y => gradient' (fun z => (A z) ^ 2) y i) x j
        = gradient' (fun y => 2 * A y * gradient' A y i) x j := by simp [hrewrite]
    _ = (2 * gradient' A x j) * gradient' A x i + (2 * A x) * gradient' (fun y => gradient' A y i) x j := by
          simpa [hgrad2A] using hmul
    _ = 2 * (gradient' A x j) * (gradient' A x i) + 2 * A x * gradient' (fun y => gradient' A y i) x j := by
          ring

/-- Formula for `∂ⱼ Γ(u)` in terms of `gradient'`. -/
lemma gradient_Gamma
    (u : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (j : Fin n)
    (hu2 : ContDiff ℝ 2 u) :
    gradient' (Gamma (n := n) u) x j =
      ∑ i : Fin n, 2 * gradient' u x i * gradient' (fun y => gradient' u y i) x j := by
  classical
  -- Expand Γ(u) as a sum of squares and differentiate termwise.
  have hsum :
      gradient' (Gamma (n := n) u) x j =
        ∑ i : Fin n, gradient' (fun x' => (gradient' u x' i) ^ 2) x j := by
    have hA : ∀ i : Fin n, DifferentiableAt ℝ (fun x' => (gradient' u x' i) ^ 2) x := by
      intro i
      have hi : DifferentiableAt ℝ (fun y => gradient' u y i) x :=
        differentiableAt_gradient_component (n := n) u hu2 x i
      have hmul : DifferentiableAt ℝ ((fun y => gradient' u y i) * fun y => gradient' u y i) x :=
        hi.mul hi
      have hfun :
          (fun x' => (gradient' u x' i) ^ 2) =
            ((fun y => gradient' u y i) * fun y => gradient' u y i) := by
        funext y
        simp [pow_two]
      rw [hfun]
      exact hmul
    change gradient' (fun x' => ∑ i : Fin n, gradient' u x' i ^ 2) x j =
      ∑ i : Fin n, gradient' (fun x' => gradient' u x' i ^ 2) x j
    exact
      gradient_finset_sum (n := n) (s := (Finset.univ : Finset (Fin n)))
        (A := fun i => fun x' => (gradient' u x' i) ^ 2) (x := x) (j := j)
        (hA := by intro i hi; exact hA i)
  have hterm :
      ∀ i : Fin n,
        gradient' (fun x' => (gradient' u x' i) ^ 2) x j =
          2 * gradient' u x i * gradient' (fun y => gradient' u y i) x j := by
    intro i
    have hi : DifferentiableAt ℝ (fun y => gradient' u y i) x :=
      differentiableAt_gradient_component (n := n) u hu2 x i
    simpa using
      (gradient_pow_two (n := n) (A := fun y => gradient' u y i) (x := x) (j := j) hi)
  simpa [hsum] using (Finset.sum_congr rfl (fun i _ => hterm i))

/-- Formula for the Hessian entries `∂ⱼ∂ᵢ Γ(u)` in terms of `gradient'`.

This is the term-by-term identity used in the Hessian bounds for `bakryLedouxF`.
-/
lemma hessian_Gamma
    (u : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (i j : Fin n)
    (hu3 : ContDiff ℝ 3 u) :
    gradient' (fun y => gradient' (Gamma (n := n) u) y i) x j =
      ∑ k : Fin n,
        2 *
          (gradient' (fun y => gradient' u y k) x j * gradient' (fun y => gradient' u y k) x i +
            gradient' u x k *
              gradient' (fun y => gradient' (fun z => gradient' u z k) y i) x j) := by
  classical
  -- Start from the first-derivative formula `gradient_Gamma` and differentiate termwise.
  have hΓ1 :
      (fun y => gradient' (Gamma (n := n) u) y i) =
        fun y => ∑ k : Fin n, 2 * gradient' u y k * gradient' (fun z => gradient' u z k) y i := by
    funext y
    have hu2 : ContDiff ℝ 2 u := hu3.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
    simpa using (gradient_Gamma (n := n) (u := u) (x := y) (j := i) hu2)
  have hdiff_term : ∀ k : Fin n,
      DifferentiableAt ℝ (fun y => 2 * gradient' u y k * gradient' (fun z => gradient' u z k) y i) x := by
    intro k
    have hk1 : DifferentiableAt ℝ (fun y => gradient' u y k) x :=
      differentiableAt_gradient_component (n := n) u (hu3.of_le (by norm_num)) x k
    have hk2 : DifferentiableAt ℝ (fun y => gradient' (fun z => gradient' u z k) y i) x :=
      differentiableAt_hessian_component (n := n) u hu3 x i k
    exact (hk1.const_mul 2).mul hk2
  have hsum :=
    gradient_finset_sum (n := n) (s := (Finset.univ : Finset (Fin n)))
      (A := fun k => fun y => 2 * gradient' u y k * gradient' (fun z => gradient' u z k) y i)
      (x := x) (j := j) (hA := by intro k hk; simpa using hdiff_term k)
  -- Each summand is `2 * (A(y) * B(y))` with `A = ∂ₖu`, `B = ∂ᵢ∂ₖu`.
  have hterm :
      ∀ k : Fin n,
        gradient' (fun y => 2 * gradient' u y k * gradient' (fun z => gradient' u z k) y i) x j =
          2 *
            (gradient' (fun y => gradient' u y k) x j * gradient' (fun z => gradient' u z k) x i +
              gradient' u x k *
                gradient' (fun y => gradient' (fun z => gradient' u z k) y i) x j) := by
    intro k
    have hk1 : DifferentiableAt ℝ (fun y => gradient' u y k) x :=
      differentiableAt_gradient_component (n := n) u (hu3.of_le (by norm_num)) x k
    have hk2 : DifferentiableAt ℝ (fun y => gradient' (fun z => gradient' u z k) y i) x :=
      differentiableAt_hessian_component (n := n) u hu3 x i k
    have hmul :=
      gradient_mul (n := n) (A := fun y => gradient' u y k) (B := fun y => gradient' (fun z => gradient' u z k) y i)
        x j hk1 hk2
    have h2A : (fun y => 2 * gradient' u y k * gradient' (fun z => gradient' u z k) y i) =
        fun y => (2 * gradient' u y k) * gradient' (fun z => gradient' u z k) y i := by
      rfl
    have hk1' : DifferentiableAt ℝ (fun y => 2 * gradient' u y k) x := hk1.const_mul 2
    have hmul2 :=
      @gradient_mul n (fun y => 2 * gradient' u y k) (fun y => gradient' (fun z => gradient' u z k) y i)
        x j hk1' hk2
    -- `∂(2*A) = 2*∂A`.
    have hgrad2A :
        gradient' (fun y => 2 * gradient' u y k) x j = 2 * gradient' (fun y => gradient' u y k) x j := by
      simp [gradient_eq_fderiv (n := n) j hk1', gradient_eq_fderiv (n := n) j hk1,
        fderiv_const_mul hk1]
    have hmul2_simp :
        gradient' (fun y => (2 * gradient' u y k) * gradient' (fun z => gradient' u z k) y i) x j =
          (2 * gradient' (fun y => gradient' u y k) x j) * gradient' (fun z => gradient' u z k) x i +
            (2 * gradient' u x k) *
              gradient' (fun y => gradient' (fun z => gradient' u z k) y i) x j := by
      rw [hgrad2A] at hmul2
      convert hmul2 using 2
    calc
      gradient' (fun y => 2 * gradient' u y k * gradient' (fun z => gradient' u z k) y i) x j
          = gradient' (fun y => (2 * gradient' u y k) * gradient' (fun z => gradient' u z k) y i) x j := rfl
      _ = (2 * gradient' (fun y => gradient' u y k) x j) * gradient' (fun z => gradient' u z k) x i +
            (2 * gradient' u x k) *
              gradient' (fun y => gradient' (fun z => gradient' u z k) y i) x j := hmul2_simp
      _ = 2 *
            (gradient' (fun y => gradient' u y k) x j * gradient' (fun y => gradient' u y k) x i +
              gradient' u x k *
                gradient' (fun y => gradient' (fun z => gradient' u z k) y i) x j) := by
            ring
  calc
    gradient' (fun y => gradient' (Gamma (n := n) u) y i) x j
        = gradient' (fun y => ∑ k : Fin n, 2 * gradient' u y k * gradient' (fun z => gradient' u z k) y i) x j := by
            simp [hΓ1]
    _ = ∑ k : Fin n, gradient' (fun y => 2 * gradient' u y k * gradient' (fun z => gradient' u z k) y i) x j := by
            simpa using hsum
    _ = ∑ k : Fin n,
          2 *
            (gradient' (fun y => gradient' u y k) x j * gradient' (fun y => gradient' u y k) x i +
              gradient' u x k *
                gradient' (fun y => gradient' (fun z => gradient' u z k) y i) x j) := by
            refine Finset.sum_congr rfl ?_
            intro k _; simp [hterm k]

/-! ### Hessians of `c * f` and `f - g` -/

/-- Hessian of `c * f` equals `c * Hess(f)` for constant `c`. -/
lemma hessian_const_smul {n : ℕ} (c : ℝ) (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 2 f)
    (x : Fin n → ℝ) (i j : Fin n) :
    gradient' (fun y => gradient' (fun z => c * f z) y i) x j =
      c * gradient' (fun y => gradient' f y i) x j := by
  -- First gradient: ∂ᵢ(c*f) = c * ∂ᵢf
  have hf_diff : Differentiable ℝ f := hf.differentiable (by decide)
  have hgrad_f_c1 : ContDiff ℝ 1 (fun y => gradient' f y i) :=
    contDiff_one_gradient_component (n := n) (i := i) hf
  have hgrad_f_diff : Differentiable ℝ (fun y => gradient' f y i) :=
    hgrad_f_c1.differentiable (by norm_num)
  have h_first :
      (fun y => gradient' (fun z => c * f z) y i) = fun y => c * gradient' f y i := by
    funext y
    have h := gradient_const_smul' (n := n) (f := f) (y := y) c (hf_diff y)
    simpa [Pi.smul_apply, smul_eq_mul] using congrArg (fun g => g i) h
  -- Second gradient: ∂ⱼ(c * ∂ᵢf) = c * ∂ⱼ∂ᵢf
  have h_second :
      gradient' (fun y => c * gradient' f y i) x j = c * gradient' (fun y => gradient' f y i) x j := by
    have h := gradient_const_smul' (n := n) (f := fun y => gradient' f y i) (y := x) c (hgrad_f_diff x)
    simpa [Pi.smul_apply, smul_eq_mul] using congrArg (fun g => g j) h
  simp [h_first, h_second]

/-- Hessian of `f - g` equals `Hess(f) - Hess(g)`. -/
lemma hessian_sub {n : ℕ} (f g : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (x : Fin n → ℝ) (i j : Fin n) :
    gradient' (fun y => gradient' (fun z => f z - g z) y i) x j =
      gradient' (fun y => gradient' f y i) x j - gradient' (fun y => gradient' g y i) x j := by
  have hf_diff : Differentiable ℝ f := hf.differentiable (by decide)
  have hg_diff : Differentiable ℝ g := hg.differentiable (by decide)
  have hgrad_f_diff : Differentiable ℝ (fun y => gradient' f y i) :=
    (contDiff_one_gradient_component (n := n) (i := i) hf).differentiable (by norm_num)
  have hgrad_g_diff : Differentiable ℝ (fun y => gradient' g y i) :=
    (contDiff_one_gradient_component (n := n) (i := i) hg).differentiable (by norm_num)
  -- First gradient: ∂ᵢ(f - g) = ∂ᵢf - ∂ᵢg
  have h_first :
      (fun y => gradient' (fun z => f z - g z) y i) = fun y => gradient' f y i - gradient' g y i := by
    funext y
    have hsub : DifferentiableAt ℝ (fun z => f z - g z) y := (hf_diff y).sub (hg_diff y)
    have hfderiv_sub : fderiv ℝ (fun z => f z - g z) y = fderiv ℝ f y - fderiv ℝ g y :=
      fderiv_sub (hf_diff y) (hg_diff y)
    rw [gradient_eq_fderiv (n := n) i hsub, hfderiv_sub]
    simp [gradient_eq_fderiv (n := n) i (hf_diff y), gradient_eq_fderiv (n := n) i (hg_diff y)]
  -- Second gradient: ∂ⱼ(∂ᵢf - ∂ᵢg) = ∂ⱼ∂ᵢf - ∂ⱼ∂ᵢg
  have h_second :
      gradient' (fun y => gradient' f y i - gradient' g y i) x j =
        gradient' (fun y => gradient' f y i) x j - gradient' (fun y => gradient' g y i) x j := by
    have hsub : DifferentiableAt ℝ (fun y => gradient' f y i - gradient' g y i) x :=
      (hgrad_f_diff x).sub (hgrad_g_diff x)
    have hfderiv_sub : fderiv ℝ (fun y => gradient' f y i - gradient' g y i) x =
        fderiv ℝ (fun y => gradient' f y i) x - fderiv ℝ (fun y => gradient' g y i) x :=
      fderiv_sub (hgrad_f_diff x) (hgrad_g_diff x)
    rw [gradient_eq_fderiv (n := n) j hsub, hfderiv_sub]
    simp [gradient_eq_fderiv (n := n) j (hgrad_f_diff x), gradient_eq_fderiv (n := n) j (hgrad_g_diff x)]
  simp [h_first, h_second]

/-- Second-order chain rule for `φ ∘ g`:
    `∂ⱼ∂ᵢ(φ ∘ g) = φ''(g) * (∂ⱼg) * (∂ᵢg) + φ'(g) * (∂ⱼ∂ᵢg)`

    It computes Hessians of composite functions such as `I = φ ∘ v`, where `φ` is the Gaussian
    density and `v = Φ⁻¹ ∘ u`.

    Proof sketch: Differentiate `∂ᵢ(φ ∘ g) = φ'(g) * ∂ᵢg` using the product rule, then apply
    the first-order chain rule to `φ' ∘ g`. -/
lemma hessian_comp_scalar {n : ℕ} (φ : ℝ → ℝ) (g : (Fin n → ℝ) → ℝ)
    (hφ : ContDiff ℝ 2 φ) (hg : ContDiff ℝ 2 g)
    (x : Fin n → ℝ) (i j : Fin n) :
    gradient' (fun y => gradient' (φ ∘ g) y i) x j =
      deriv (deriv φ) (g x) * gradient' g x j * gradient' g x i +
        deriv φ (g x) * gradient' (fun y => gradient' g y i) x j := by
  have hφ_diff : Differentiable ℝ φ := hφ.differentiable (by decide)
  have hg_c1 : ContDiff ℝ 1 g := hg.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hg_diff : Differentiable ℝ g := hg_c1.differentiable (by norm_num)
  -- For ContDiff ℝ 2 φ, we have ContDiff ℝ 1 (deriv φ) by the characterization of C^{n+1}
  have hφ_c1_deriv : ContDiff ℝ 1 (deriv φ) := by
    have hφ' : ContDiff ℝ (1 + 1) φ := by
      change ContDiff ℝ 2 φ
      exact hφ
    exact (contDiff_succ_iff_deriv.mp hφ').2.2
  have hderivφ_diff : Differentiable ℝ (deriv φ) := hφ_c1_deriv.differentiable (by norm_num)

  -- `∂ᵢ(φ ∘ g) = φ'(g) ∂ᵢg`
  have h_first : (fun y => gradient' (φ ∘ g) y i) = fun y => deriv φ (g y) * gradient' g y i := by
    funext y
    exact gradient_comp_scalar (n := n) φ g hφ_diff hg_c1 y i
  rw [h_first]

  -- product rule for `∂ⱼ(φ'(g) ∂ᵢg)`
  have hderivφ_comp_g_diff : DifferentiableAt ℝ (fun y => deriv φ (g y)) x :=
    (hderivφ_diff (g x)).comp x (hg_diff x)
  have hgrad_g_i_diff : DifferentiableAt ℝ (fun y => gradient' g y i) x :=
    (contDiff_one_gradient_component (n := n) (i := i) hg).differentiable (by norm_num) |>.differentiableAt
  have hmul := gradient_mul (n := n) (A := fun y => deriv φ (g y)) (B := fun y => gradient' g y i)
    x j hderivφ_comp_g_diff hgrad_g_i_diff
  rw [hmul]

  -- `∂ⱼ(φ' ∘ g) = φ''(g) ∂ⱼg`
  have hgrad_derivφ : gradient' (fun y => deriv φ (g y)) x j = deriv (deriv φ) (g x) * gradient' g x j :=
    gradient_comp_scalar (n := n) (deriv φ) g hderivφ_diff hg_c1 x j
  rw [hgrad_derivφ]

/-- Norm bound for first derivative using chain rule:
    `‖∂ᵢ(φ ∘ g)(y)‖ ≤ |φ'(g(y))| * ‖∂ᵢg(y)‖` -/
lemma norm_gradient_comp_scalar_le {n : ℕ} (φ : ℝ → ℝ) (g : (Fin n → ℝ) → ℝ)
    (hφ : Differentiable ℝ φ) (hg : ContDiff ℝ 1 g)
    (x : Fin n → ℝ) (i : Fin n) :
    ‖gradient' (φ ∘ g) x i‖ ≤ |deriv φ (g x)| * ‖gradient' g x i‖ := by
  rw [gradient_comp_scalar (n := n) φ g hφ hg x i]
  rw [norm_mul, Real.norm_eq_abs]

/-! ### The Hessian of the quantile `v = Φ⁻¹(u)`, with `I = φ(v)` and `u = Φ(v)` -/

/-- The Hessian of `v` can be computed from `u` via the identity `u = Φ(v)`.
    Differentiating `u = Φ(v)` once: `∂ᵢu = I * ∂ᵢv` where `I = φ(v) = Φ'(v)`.
    Differentiating again: `∂ⱼ∂ᵢu = I * ∂ⱼ∂ᵢv + φ'(v) * ∂ⱼv * ∂ᵢv`.
    Solving: `∂ⱼ∂ᵢv = (∂ⱼ∂ᵢu - φ'(v) * ∂ⱼv * ∂ᵢv) / I`.

    The relation between `u` and `v` enters only through the hypotheses:
    - `hgrad_rel`: The first-derivative relationship `∂ᵢu = I * ∂ᵢv` from `u = Φ(v)`
    - `hI_grad`: The derivative of `I` follows the chain rule `∂ⱼI = φ'(v) * ∂ⱼv` -/
lemma hessian_quantile_from_cdf_general {n : ℕ}
    (u v : (Fin n → ℝ) → ℝ) (I : (Fin n → ℝ) → ℝ) (φ' : ℝ → ℝ)
    (hv : ContDiff ℝ 2 v)
    (hI_pos : ∀ y, 0 < I y)
    (hI_eq : ∀ y, I y = ProbabilityTheory.gaussianPDFReal 0 1 (v y))
    -- first-derivative relation from `u = Φ(v)`
    (hgrad_rel : ∀ y k, gradient' u y k = I y * gradient' v y k)
    -- chain rule for `I = φ ∘ v`
    (hI_grad : ∀ y k, gradient' I y k = φ' (v y) * gradient' v y k)
    (x : Fin n → ℝ) (i j : Fin n) :
    gradient' (fun y => gradient' v y i) x j =
      (gradient' (fun y => gradient' u y i) x j -
        φ' (v x) * gradient' v x j * gradient' v x i) / I x := by

  have hI_ne : I x ≠ 0 := ne_of_gt (hI_pos x)

  have hv_diff : Differentiable ℝ v := (hv.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiable (by norm_num)
  have hgrad_v_i_diff : DifferentiableAt ℝ (fun y => gradient' v y i) x :=
    (contDiff_one_gradient_component (n := n) (i := i) hv).differentiable (by norm_num) |>.differentiableAt

  have h_grad_u_i : (fun y => gradient' u y i) = fun y => I y * gradient' v y i := by
    funext y; exact hgrad_rel y i

  -- I is differentiable because I = φ ∘ v where φ is the Gaussian PDF (smooth) and v is C²
  have hI_diff : DifferentiableAt ℝ I x := by
    have hv_c1 : ContDiff ℝ 1 v := hv.of_le (by norm_num)
    have hv_diff : DifferentiableAt ℝ v x := (hv_c1.differentiable (by norm_num)).differentiableAt
    have h_eq : I = fun y => ProbabilityTheory.gaussianPDFReal 0 1 (v y) := by
      funext y; exact hI_eq y
    rw [h_eq]
    simp only [ProbabilityTheory.gaussianPDFReal]
    fun_prop

  -- Apply product rule: ∂ⱼ(I * ∂ᵢv) = (∂ⱼI) * (∂ᵢv) + I * (∂ⱼ∂ᵢv)
  have hprod := gradient_mul (n := n) (A := I) (B := fun y => gradient' v y i)
    x j hI_diff hgrad_v_i_diff

  have h_hess_u :
      gradient' (fun y => gradient' u y i) x j =
        gradient' (fun y => I y * gradient' v y i) x j := by
    simp only [h_grad_u_i]

  rw [h_hess_u, hprod]

  have h_grad_I : gradient' I x j = φ' (v x) * gradient' v x j := hI_grad x j
  rw [h_grad_I]

  -- Solve for ∂ⱼ∂ᵢv
  field_simp [hI_ne]
  ring

/-! ### Polynomial growth helper lemmas -/

/-- `(1 + t)² ≤ 2 * (1 + t²)` for every real `t`, since `2t ≤ 1 + t²`. -/
lemma one_add_sq_le (t : ℝ) : (1 + t) ^ 2 ≤ 2 * (1 + t ^ 2) := by
  have h : 2 * t ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg (t - 1)]
  calc (1 + t) ^ 2 = 1 + 2 * t + t ^ 2 := by ring
    _ ≤ 1 + (1 + t ^ 2) + t ^ 2 := by linarith
    _ = 2 + 2 * t ^ 2 := by ring
    _ = 2 * (1 + t ^ 2) := by ring

/-- `(1 + t^m)² ≤ 2 * (1 + t^(2m))` for `t ≥ 0` and every real exponent `m`. -/
lemma one_add_pow_sq_le (t m : ℝ) (ht : 0 ≤ t) :
    (1 + t ^ m) ^ 2 ≤ 2 * (1 + t ^ (2 * m)) := by
  have h2m : t ^ (2 * m) = (t ^ m) ^ 2 := by rw [← Real.rpow_natCast, ← Real.rpow_mul ht]; ring_nf
  rw [h2m]
  exact one_add_sq_le (t ^ m)

/-- Product of polynomial bounds: for `C₁, C₂, t ≥ 0`,
`C₁*(1+t^m) * C₂*(1+t^m) ≤ 2*C₁*C₂*(1+t^(2m))`. -/
lemma poly_bound_mul (C₁ C₂ t m : ℝ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (ht : 0 ≤ t) :
    C₁ * (1 + t ^ m) * (C₂ * (1 + t ^ m)) ≤ 2 * C₁ * C₂ * (1 + t ^ (2 * m)) := by
  have h1 : 0 ≤ 1 + t ^ m := by positivity
  have hpow_sq := one_add_pow_sq_le t m ht
  have hC₁C₂ : 0 ≤ C₁ * C₂ := mul_nonneg hC₁ hC₂
  calc C₁ * (1 + t ^ m) * (C₂ * (1 + t ^ m))
      = C₁ * C₂ * (1 + t ^ m) ^ 2 := by ring
    _ ≤ C₁ * C₂ * (2 * (1 + t ^ (2 * m))) := by
        apply mul_le_mul_of_nonneg_left hpow_sq hC₁C₂
    _ = 2 * C₁ * C₂ * (1 + t ^ (2 * m)) := by ring

/-- Absorbing a lower exponent into a higher one: if `m₁ ≤ m₂` and `t ≥ 1`, then
`1 + t^m₁ ≤ 2 * (1 + t^m₂)`. -/
lemma poly_bound_absorb (t m₁ m₂ : ℝ) (ht : 1 ≤ t) (hm : m₁ ≤ m₂) :
    1 + t ^ m₁ ≤ 2 * (1 + t ^ m₂) := by
  have h1 : t ^ m₁ ≤ t ^ m₂ := Real.rpow_le_rpow_of_exponent_le ht hm
  have h2 : 0 ≤ t ^ m₂ := by positivity
  linarith

/-- Division by lower bound: if `a ≤ b` and `0 < c ≤ d`, then `a / d ≤ b / c`. -/
lemma div_le_div_of_bounds {a b c d : ℝ} (hab : a ≤ b) (hc : 0 < c) (hcd : c ≤ d) (hb : 0 ≤ b) :
    a / d ≤ b / c := by
  have hd : 0 < d := lt_of_lt_of_le hc hcd
  calc a / d ≤ b / d := by apply div_le_div_of_nonneg_right hab (le_of_lt hd)
    _ ≤ b / c := by apply div_le_div_of_nonneg_left hb hc hcd

/-- Simple division bound: if `a ≤ b` and `0 < c`, then `a / c ≤ b / c`. -/
lemma div_le_div_of_le_of_pos {a b c : ℝ} (hab : a ≤ b) (hc : 0 < c) : a / c ≤ b / c :=
  div_le_div_of_nonneg_right hab (le_of_lt hc)

/-- Polynomial bound on the Hessian of `v` from bounds on the Hessian of `u`, the gradient of
    `v`, the derivative of the Gaussian density along `v`, and a lower bound on `I`.

    If `|∂ⱼ∂ᵢu| ≤ Cu (1 + ‖y‖^m)`, `|∂ᵢv| ≤ Cv (1 + ‖y‖^m)`, `|φ'(v)| ≤ Cφ`, `I ≥ cI > 0`, and
    the identity `∂ⱼ∂ᵢv = (∂ⱼ∂ᵢu - φ'(v) * ∂ⱼv * ∂ᵢv) / I` of
    `hessian_quantile_from_cdf_general` holds, then there is `Cvv > 0` with
    `|∂ⱼ∂ᵢv(y)| ≤ Cvv (1 + ‖y‖^(2m))`.

    The bound follows by the triangle inequality and absorbing products of polynomial bounds. -/
lemma hessian_v_poly_bound {n : ℕ}
    (u v : (Fin n → ℝ) → ℝ) (I : (Fin n → ℝ) → ℝ)
    {Cu Cv cI m : ℝ}
    (hCu_pos : 0 < Cu) (hCv_pos : 0 < Cv) (hcI_pos : 0 < cI) (hm_nn : 0 ≤ m)
    (hhess_u : ∀ i j (y : Fin n → ℝ), ‖gradient' (fun x => gradient' u x i) y j‖ ≤ Cu * (1 + ‖y‖ ^ m))
    (hgrad_v : ∀ i (y : Fin n → ℝ), ‖gradient' v y i‖ ≤ Cv * (1 + ‖y‖ ^ m))
    (hI_lower : ∀ (y : Fin n → ℝ), cI ≤ I y)
    (hφ'_bound : ∃ Cφ : ℝ, 0 ≤ Cφ ∧ ∀ y, |deriv (ProbabilityTheory.gaussianPDFReal 0 1) (v y)| ≤ Cφ)
    -- the Hessian identity from `u = Φ(v)`
    (hhess_identity : ∀ i j (y : Fin n → ℝ),
        gradient' (fun x => gradient' v x i) y j =
          (gradient' (fun x => gradient' u x i) y j -
            deriv (ProbabilityTheory.gaussianPDFReal 0 1) (v y) * gradient' v y j * gradient' v y i) / I y) :
    ∃ Cvv : ℝ, 0 < Cvv ∧
      ∀ i j (y : Fin n → ℝ), ‖gradient' (fun x => gradient' v x i) y j‖ ≤ Cvv * (1 + ‖y‖ ^ (2 * m)) := by
  -- The proof uses:
  -- 1. Rewrite using hhess_identity
  -- 2. Triangle inequality: |a - b| / I ≤ (|a| + |b|) / cI
  -- 3. Bound each term: |Hess u| ≤ Cu*(1+‖y‖^m), |φ'||∇v|² ≤ Cφ*Cv²*(1+‖y‖^m)²
  -- 4. Use poly_bound_mul to absorb (1+‖y‖^m)² into (1+‖y‖^(2m))
  -- 5. Combine: Cvv = (2*Cu + 2*Cφ*Cv²)/cI + 1
  obtain ⟨Cφ, hCφ_nn, hCφ_bound⟩ := hφ'_bound
  refine ⟨(2 * Cu + 2 * Cφ * Cv ^ 2) / cI + 1, ?_, ?_⟩
  · -- Cvv > 0
    have h1 : 0 ≤ Cu := le_of_lt hCu_pos
    have h2 : 0 ≤ Cφ * Cv ^ 2 := by positivity
    have h3 : 0 ≤ 2 * Cu + 2 * Cφ * Cv ^ 2 := by linarith
    have h4 : 0 ≤ (2 * Cu + 2 * Cφ * Cv ^ 2) / cI := div_nonneg h3 (le_of_lt hcI_pos)
    linarith
  · -- the bound on `∂ⱼ∂ᵢv`
    intro i j y
    rw [hhess_identity i j y]
    have hI_pos : 0 < I y := lt_of_lt_of_le hcI_pos (hI_lower y)
    have hI_ne : I y ≠ 0 := ne_of_gt hI_pos
    rw [norm_div, Real.norm_eq_abs]
    -- |Hess_u - φ'*∇v_j*∇v_i| ≤ |Hess_u| + |φ'|*|∇v_j|*|∇v_i|
    have htri : ‖gradient' (fun x => gradient' u x i) y j -
        deriv (ProbabilityTheory.gaussianPDFReal 0 1) (v y) * gradient' v y j * gradient' v y i‖ ≤
        ‖gradient' (fun x => gradient' u x i) y j‖ +
        ‖deriv (ProbabilityTheory.gaussianPDFReal 0 1) (v y) * gradient' v y j * gradient' v y i‖ :=
      norm_sub_le _ _
    have hprod : ‖deriv (ProbabilityTheory.gaussianPDFReal 0 1) (v y) * gradient' v y j * gradient' v y i‖ ≤
        |deriv (ProbabilityTheory.gaussianPDFReal 0 1) (v y)| * ‖gradient' v y j‖ * ‖gradient' v y i‖ := by
      have h1 : ‖deriv (ProbabilityTheory.gaussianPDFReal 0 1) (v y) * gradient' v y j * gradient' v y i‖ =
          ‖deriv (ProbabilityTheory.gaussianPDFReal 0 1) (v y) * (gradient' v y j * gradient' v y i)‖ := by
        congr 1; ring
      rw [h1, norm_mul, Real.norm_eq_abs]
      calc |deriv (ProbabilityTheory.gaussianPDFReal 0 1) (v y)| * ‖gradient' v y j * gradient' v y i‖
        _ ≤ |deriv (ProbabilityTheory.gaussianPDFReal 0 1) (v y)| * (‖gradient' v y j‖ * ‖gradient' v y i‖) := by
            apply mul_le_mul_of_nonneg_left (norm_mul_le _ _) (abs_nonneg _)
        _ = |deriv (ProbabilityTheory.gaussianPDFReal 0 1) (v y)| * ‖gradient' v y j‖ * ‖gradient' v y i‖ := by ring
    have h_hess_u_bd := hhess_u i j y
    have h_grad_vj_bd := hgrad_v j y
    have h_grad_vi_bd := hgrad_v i y
    have hCφ_bd := hCφ_bound y
    -- |φ'|*|∇v_j|*|∇v_i| ≤ Cφ * Cv * (1+‖y‖^m) * Cv * (1+‖y‖^m)
    have h_prod_bd : |deriv (ProbabilityTheory.gaussianPDFReal 0 1) (v y)| * ‖gradient' v y j‖ * ‖gradient' v y i‖ ≤
        Cφ * Cv * (1 + ‖y‖ ^ m) * (Cv * (1 + ‖y‖ ^ m)) := by
      have h1 : ‖gradient' v y j‖ * ‖gradient' v y i‖ ≤ Cv * (1 + ‖y‖ ^ m) * (Cv * (1 + ‖y‖ ^ m)) := by
        have hnn1 : 0 ≤ ‖gradient' v y i‖ := norm_nonneg _
        have hnn2 : 0 ≤ Cv * (1 + ‖y‖ ^ m) := by positivity
        exact mul_le_mul h_grad_vj_bd h_grad_vi_bd hnn1 hnn2
      have h2 : |deriv (ProbabilityTheory.gaussianPDFReal 0 1) (v y)| * (‖gradient' v y j‖ * ‖gradient' v y i‖) ≤
          Cφ * (Cv * (1 + ‖y‖ ^ m) * (Cv * (1 + ‖y‖ ^ m))) := by
        have hnn : 0 ≤ ‖gradient' v y j‖ * ‖gradient' v y i‖ := by positivity
        have hnn' : 0 ≤ Cv * (1 + ‖y‖ ^ m) * (Cv * (1 + ‖y‖ ^ m)) := by positivity
        exact mul_le_mul hCφ_bd h1 hnn hCφ_nn
      calc |deriv (ProbabilityTheory.gaussianPDFReal 0 1) (v y)| * ‖gradient' v y j‖ * ‖gradient' v y i‖
          = |deriv (ProbabilityTheory.gaussianPDFReal 0 1) (v y)| * (‖gradient' v y j‖ * ‖gradient' v y i‖) := by ring
        _ ≤ Cφ * (Cv * (1 + ‖y‖ ^ m) * (Cv * (1 + ‖y‖ ^ m))) := h2
        _ = Cφ * Cv * (1 + ‖y‖ ^ m) * (Cv * (1 + ‖y‖ ^ m)) := by ring
    have h_poly_sq : Cv * (1 + ‖y‖ ^ m) * (Cv * (1 + ‖y‖ ^ m)) ≤ 2 * Cv * Cv * (1 + ‖y‖ ^ (2 * m)) := by
      exact poly_bound_mul Cv Cv ‖y‖ m (le_of_lt hCv_pos) (le_of_lt hCv_pos) (norm_nonneg _)
    have h_prod_bd' : |deriv (ProbabilityTheory.gaussianPDFReal 0 1) (v y)| * ‖gradient' v y j‖ * ‖gradient' v y i‖ ≤
        2 * Cφ * Cv ^ 2 * (1 + ‖y‖ ^ (2 * m)) := by
      calc |deriv (ProbabilityTheory.gaussianPDFReal 0 1) (v y)| * ‖gradient' v y j‖ * ‖gradient' v y i‖
          ≤ Cφ * Cv * (1 + ‖y‖ ^ m) * (Cv * (1 + ‖y‖ ^ m)) := h_prod_bd
        _ ≤ Cφ * (2 * Cv * Cv * (1 + ‖y‖ ^ (2 * m))) := by
            have hnn : 0 ≤ 1 + ‖y‖ ^ m := by positivity
            have hCφCv : 0 ≤ Cφ * Cv := by positivity
            calc Cφ * Cv * (1 + ‖y‖ ^ m) * (Cv * (1 + ‖y‖ ^ m))
                = Cφ * (Cv * (1 + ‖y‖ ^ m) * (Cv * (1 + ‖y‖ ^ m))) := by ring
              _ ≤ Cφ * (2 * Cv * Cv * (1 + ‖y‖ ^ (2 * m))) := by
                  apply mul_le_mul_of_nonneg_left h_poly_sq hCφ_nn
        _ = 2 * Cφ * Cv ^ 2 * (1 + ‖y‖ ^ (2 * m)) := by ring
    -- The numerator is bounded by Cu*(1+‖y‖^m) + 2*Cφ*Cv²*(1+‖y‖^(2m))
    -- `1 + ‖y‖^m ≤ 2 (1 + ‖y‖^(2m))`, by cases on `‖y‖ < 1`
    have h_exp_mono : 1 + ‖y‖ ^ m ≤ 2 * (1 + ‖y‖ ^ (2 * m)) := by
      by_cases h : ‖y‖ < 1
      · have h1 : ‖y‖ ^ m ≤ 1 := by
          apply Real.rpow_le_one (norm_nonneg _) (le_of_lt h) hm_nn
        have h2 : ‖y‖ ^ (2 * m) ≥ 0 := by positivity
        linarith
      · push Not at h
        exact poly_bound_absorb ‖y‖ m (2 * m) h (by linarith)
    have h_hess_u_bd' : Cu * (1 + ‖y‖ ^ m) ≤ 2 * Cu * (1 + ‖y‖ ^ (2 * m)) := by
      calc Cu * (1 + ‖y‖ ^ m) ≤ Cu * (2 * (1 + ‖y‖ ^ (2 * m))) := by
            apply mul_le_mul_of_nonneg_left h_exp_mono (le_of_lt hCu_pos)
        _ = 2 * Cu * (1 + ‖y‖ ^ (2 * m)) := by ring
    have h_numer : ‖gradient' (fun x => gradient' u x i) y j -
        deriv (ProbabilityTheory.gaussianPDFReal 0 1) (v y) * gradient' v y j * gradient' v y i‖ ≤
        (2 * Cu + 2 * Cφ * Cv ^ 2) * (1 + ‖y‖ ^ (2 * m)) := by
      calc ‖gradient' (fun x => gradient' u x i) y j -
            deriv (ProbabilityTheory.gaussianPDFReal 0 1) (v y) * gradient' v y j * gradient' v y i‖
          ≤ ‖gradient' (fun x => gradient' u x i) y j‖ +
            ‖deriv (ProbabilityTheory.gaussianPDFReal 0 1) (v y) * gradient' v y j * gradient' v y i‖ := htri
        _ ≤ Cu * (1 + ‖y‖ ^ m) +
            |deriv (ProbabilityTheory.gaussianPDFReal 0 1) (v y)| * ‖gradient' v y j‖ * ‖gradient' v y i‖ := by
            apply add_le_add h_hess_u_bd hprod
        _ ≤ 2 * Cu * (1 + ‖y‖ ^ (2 * m)) + 2 * Cφ * Cv ^ 2 * (1 + ‖y‖ ^ (2 * m)) := by
            apply add_le_add h_hess_u_bd' h_prod_bd'
        _ = (2 * Cu + 2 * Cφ * Cv ^ 2) * (1 + ‖y‖ ^ (2 * m)) := by ring
    -- Now divide by |I y| ≥ cI
    have hI_abs : |I y| = I y := abs_of_pos hI_pos
    have hI_norm : ‖I y‖ = I y := by rw [Real.norm_eq_abs, hI_abs]
    have h_numer_abs : |gradient' (fun x => gradient' u x i) y j -
        deriv (ProbabilityTheory.gaussianPDFReal 0 1) (v y) * gradient' v y j * gradient' v y i| ≤
        (2 * Cu + 2 * Cφ * Cv ^ 2) * (1 + ‖y‖ ^ (2 * m)) := by
      rw [← Real.norm_eq_abs]; exact h_numer
    rw [hI_norm]
    have h_div : |gradient' (fun x => gradient' u x i) y j -
        deriv (ProbabilityTheory.gaussianPDFReal 0 1) (v y) * gradient' v y j * gradient' v y i| / I y ≤
        (2 * Cu + 2 * Cφ * Cv ^ 2) * (1 + ‖y‖ ^ (2 * m)) / cI := by
      have hI_lower_y : cI ≤ I y := hI_lower y
      apply div_le_div_of_bounds h_numer_abs hcI_pos hI_lower_y
      apply mul_nonneg
      · have h1 : 0 < Cu := hCu_pos
        have h2 : 0 ≤ Cφ := hCφ_nn
        have h3 : 0 ≤ Cv ^ 2 := sq_nonneg Cv
        nlinarith [h1, h2, h3]
      · positivity
    calc |gradient' (fun x => gradient' u x i) y j -
          deriv (ProbabilityTheory.gaussianPDFReal 0 1) (v y) * gradient' v y j * gradient' v y i| / I y
        ≤ (2 * Cu + 2 * Cφ * Cv ^ 2) * (1 + ‖y‖ ^ (2 * m)) / cI := h_div
      _ = (2 * Cu + 2 * Cφ * Cv ^ 2) / cI * (1 + ‖y‖ ^ (2 * m)) := by ring
      _ ≤ ((2 * Cu + 2 * Cφ * Cv ^ 2) / cI + 1) * (1 + ‖y‖ ^ (2 * m)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have hnn : 0 ≤ (2 * Cu + 2 * Cφ * Cv ^ 2) / cI := by positivity
          linarith

/-! ### Hessian bound for I² where I = φ ∘ v -/

/-- Constants for the polynomial bound on the Hessian of `I² = φ(v)²` in
`hessian_I_squared_poly_bound`: growth exponent and constants for `∇v` and `Hess(v)`, and
uniform bounds for `φ(v)` and `|v|`. -/
structure I2HessBoundData (n : ℕ) where
  /-- Growth exponent: `|∂ᵢv(y)| ≤ Cv (1 + ‖y‖^m)` and `|∂ⱼ∂ᵢv(y)| ≤ Cvv (1 + ‖y‖^(2m))`. -/
  m : ℝ
  /-- Bound constant for ∇v -/
  Cv : ℝ
  /-- Bound constant for Hess(v) -/
  Cvv : ℝ
  /-- Uniform bound for `|φ(v(y))|` -/
  constPdf : ℝ
  /-- Uniform bound for `|v(y)|` -/
  v_max : ℝ
  /-- `Cv` is positive. -/
  hCv_pos : 0 < Cv
  hCvv_pos : 0 < Cvv
  hconstPdf_pos : 0 < constPdf
  /-- Exponent is nonnegative -/
  hm_nn : 0 ≤ m

/-- Polynomial bound on the Hessian of `I² = φ(v)²`: if `v` is `C²` with `|v| ≤ v_max`,
    `|φ(v)| ≤ constPdf`, `|∂ᵢv(y)| ≤ Cv (1 + ‖y‖^m)` and `|∂ⱼ∂ᵢv(y)| ≤ Cvv (1 + ‖y‖^(2m))`,
    then there is `C > 0` with `|∂ⱼ∂ᵢ(φ(v)²)(y)| ≤ C (1 + ‖y‖^(2m))`. -/
lemma hessian_I_squared_poly_bound {n : ℕ}
    (data : I2HessBoundData n)
    (v : (Fin n → ℝ) → ℝ) (hv : ContDiff ℝ 2 v)
    (hgrad_v : ∀ i (y : Fin n → ℝ), ‖gradient' v y i‖ ≤ data.Cv * (1 + ‖y‖ ^ data.m))
    (hhess_v : ∀ i j (y : Fin n → ℝ), ‖gradient' (fun x => gradient' v x i) y j‖ ≤ data.Cvv * (1 + ‖y‖ ^ (2 * data.m)))
    (hv_bound : ∀ y, |v y| ≤ data.v_max)
    (hφ_bound : ∀ y, |ProbabilityTheory.gaussianPDFReal 0 1 (v y)| ≤ data.constPdf) :
    ∃ C : ℝ, 0 < C ∧
      ∀ i j (y : Fin n → ℝ),
        ‖gradient' (fun z => gradient' (fun x => (ProbabilityTheory.gaussianPDFReal 0 1 (v x)) ^ 2) z i) y j‖ ≤
          C * (1 + ‖y‖ ^ (2 * data.m)) := by
  /-
  Proof outline, with `I = φ ∘ v`:

  Step 1: `hessian_pow_two` gives
    ∂ⱼ∂ᵢ(I²) = 2 * (∂ⱼI) * (∂ᵢI) + 2 * I * (∂ⱼ∂ᵢI).

  Step 2: By the chain rule `∂ᵢI = φ'(v) * ∂ᵢv`, and `φ'(r) = -r φ(r)`, so
    |∂ᵢI| ≤ v_max * constPdf * Cv * (1 + ‖y‖^m).

  Step 3: By the second-order chain rule
    ∂ⱼ∂ᵢI = φ''(v) * (∂ⱼv) * (∂ᵢv) + φ'(v) * (∂ⱼ∂ᵢv),
    with φ''(r) = (r² - 1) φ(r), so |φ''(v)| ≤ (v_max² + 1) * constPdf.

  Step 4: Products of factors `(1+‖y‖^m)` are absorbed into `(1+‖y‖^(2m))`.
  -/
  -- The bound has exponent `m' = 2m`, the exponent of the Hessian bound on `v`.
  let m' := 2 * data.m
  -- Constants in the bounds on `∇I` and on `Hess I`.
  let Kgrad : ℝ := data.v_max * data.constPdf * data.Cv
  let Khess : ℝ := ((data.v_max ^ 2 + 1) * data.constPdf) * (4 * data.Cv ^ 2) +
    (data.v_max * data.constPdf) * data.Cvv
  -- A single constant dominating both the `∇I`-product and the `I * Hess(I)` term.
  let C : ℝ := 8 * Kgrad ^ 2 + 2 * data.constPdf * Khess
  refine ⟨C + 1, ?_, ?_⟩
  · -- C + 1 > 0
    have hC_nn : 0 ≤ C := by
      have hvmax_nn : 0 ≤ data.v_max :=
        le_trans (abs_nonneg (v 0)) (hv_bound 0)
      have hconst_nn : 0 ≤ data.constPdf := le_of_lt data.hconstPdf_pos
      have hCv_nn : 0 ≤ data.Cv := le_of_lt data.hCv_pos
      have hCvv_nn : 0 ≤ data.Cvv := le_of_lt data.hCvv_pos
      have hKgrad_nn : 0 ≤ Kgrad := by
        dsimp [Kgrad]
        exact mul_nonneg (mul_nonneg hvmax_nn hconst_nn) hCv_nn
      have hKhess_nn : 0 ≤ Khess := by
        have hvmax2 : 0 ≤ data.v_max ^ 2 + 1 := by nlinarith [sq_nonneg data.v_max]
        have hCv2 : 0 ≤ 4 * data.Cv ^ 2 := by nlinarith [sq_nonneg data.Cv]
        have h1 : 0 ≤ ((data.v_max ^ 2 + 1) * data.constPdf) * (4 * data.Cv ^ 2) :=
          mul_nonneg (mul_nonneg hvmax2 hconst_nn) hCv2
        have h2 : 0 ≤ (data.v_max * data.constPdf) * data.Cvv :=
          mul_nonneg (mul_nonneg hvmax_nn hconst_nn) hCvv_nn
        dsimp [Khess]
        exact add_nonneg h1 h2
      dsimp [C]
      refine add_nonneg (mul_nonneg (by nlinarith : 0 ≤ (8 : ℝ)) (sq_nonneg Kgrad)) ?_
      simpa [mul_assoc] using (mul_nonneg hconst_nn hKhess_nn)
    linarith
  · -- the bound on `∂ⱼ∂ᵢ(I²)`
    intro i j y
    classical
    let φ : ℝ → ℝ := ProbabilityTheory.gaussianPDFReal 0 1
    let I : (Fin n → ℝ) → ℝ := fun x => φ (v x)
    have hvmax_nn : 0 ≤ data.v_max :=
      le_trans (abs_nonneg (v 0)) (hv_bound 0)
    have hconst_nn : 0 ≤ data.constPdf := le_of_lt data.hconstPdf_pos

    -- Smoothness of `φ` and hence of `I`.
    have hφ_eq : φ = fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
      ext x
      unfold φ ProbabilityTheory.gaussianPDFReal
      simp only [sub_zero, NNReal.coe_one, mul_one]
    have hφ_c2 : ContDiff ℝ 2 φ := by
      -- `φ(x) = c * exp(-x^2/2)` is smooth.
      rw [hφ_eq]
      apply ContDiff.mul contDiff_const
      refine Real.contDiff_exp.comp ?_
      have hx2 : ContDiff ℝ 2 (fun x : ℝ => x ^ 2) := contDiff_id.pow 2
      have : (fun x : ℝ => -x ^ 2 / 2) = fun x : ℝ => (-(1 : ℝ) / 2) * (x ^ 2) := by
        funext x
        ring
      simpa [this] using (contDiff_const.mul hx2)
    have hI_c2 : ContDiff ℝ 2 I := by
      -- `I = φ ∘ v`.
      change ContDiff ℝ 2 (φ ∘ v)
      exact hφ_c2.comp hv

    -- Bounds on `φ'` and `φ''` on the range of `v`.
    have hφ'_bd : ∀ y, |deriv φ (v y)| ≤ data.v_max * data.constPdf := by
      intro y
      -- `φ'(z) = -z * φ(z)` and `|φ(z)| ≤ constPdf`, `|z| ≤ v_max`.
      have hderiv : deriv φ (v y) = -(v y) * φ (v y) := by
        simpa [φ] using (deriv_gaussianPDFReal_standard (z := v y))
      have hvb : |v y| ≤ data.v_max := hv_bound y
      have hφb : |φ (v y)| ≤ data.constPdf := hφ_bound y
      calc
        |deriv φ (v y)| = |-(v y) * φ (v y)| := by simp [hderiv]
        _ = |v y| * |φ (v y)| := by simp [abs_mul]
        _ ≤ data.v_max * data.constPdf := by
              exact mul_le_mul hvb hφb (abs_nonneg _) hvmax_nn

    have hφ''_formula : ∀ z, deriv (deriv φ) z = (z ^ 2 - 1) * φ z := by
      intro z
      -- From `φ' = (-z) * φ(z)`, differentiate once more.
      have hderivφ : deriv φ = fun u : ℝ => (-u) * φ u := by
        ext u
        simpa [φ, mul_assoc, mul_left_comm, mul_comm] using (deriv_gaussianPDFReal_standard (z := u))
      have : deriv (deriv φ) z = deriv (fun u : ℝ => (-u) * φ u) z := by
        simp [hderivφ]
      rw [this]
      -- Differentiate `u ↦ (-u) * φ u` at `z`.
      have hneg : HasDerivAt (fun u : ℝ => -u) (-1 : ℝ) z := by
        change HasDerivAt (-id) (-1 : ℝ) z
        exact (hasDerivAt_id z).neg
      have hφ_diff : DifferentiableAt ℝ φ z :=
        (hφ_c2.differentiable (by decide : (2 : WithTop ℕ∞) ≠ 0)).differentiableAt
      have hφ_hasDeriv : HasDerivAt φ (deriv φ z) z := hφ_diff.hasDerivAt
      have hmul :
          HasDerivAt (fun u : ℝ => (-u) * φ u) ((-1) * φ z + (-z) * deriv φ z) z :=
        hneg.mul hφ_hasDeriv
      have hφ'_z : deriv φ z = -z * φ z := by
        simpa [φ] using (deriv_gaussianPDFReal_standard (z := z))
      calc
        deriv (fun u : ℝ => (-u) * φ u) z
            = (-1) * φ z + (-z) * deriv φ z := hmul.deriv
        _ = (-1) * φ z + (-z) * (-z * φ z) := by simp [hφ'_z]
        _ = (z ^ 2 - 1) * φ z := by ring

    have hφ''_bd : ∀ y, |deriv (deriv φ) (v y)| ≤ (data.v_max ^ 2 + 1) * data.constPdf := by
      intro y
      have hvb : |v y| ≤ data.v_max := hv_bound y
      have hφb : |φ (v y)| ≤ data.constPdf := hφ_bound y
      have hform := hφ''_formula (v y)
      -- `|(z^2 - 1) * φ z| ≤ (z^2 + 1) * |φ z| ≤ (v_max^2 + 1) * constPdf`.
      have habs_sub : |(v y) ^ 2 - 1| ≤ (v y) ^ 2 + 1 := by
        have h := abs_sub_le ((v y) ^ 2) (0 : ℝ) (1 : ℝ)
        -- `|a - 1| ≤ |a - 0| + |0 - 1| = |a| + 1 = a + 1` since `a = (v y)^2 ≥ 0`.
        have hnonneg : 0 ≤ (v y) ^ 2 := sq_nonneg (v y)
        simpa [abs_of_nonneg hnonneg, abs_one] using h
      have hsq_le : (v y) ^ 2 ≤ data.v_max ^ 2 := by
        have hmul : |v y| * |v y| ≤ data.v_max * data.v_max :=
          mul_le_mul hvb hvb (abs_nonneg _) hvmax_nn
        simpa [pow_two, sq_abs] using hmul
      calc
        |deriv (deriv φ) (v y)| = |((v y) ^ 2 - 1) * φ (v y)| := by simp [hform, abs_mul]
        _ = |(v y) ^ 2 - 1| * |φ (v y)| := by simp [abs_mul]
        _ ≤ ((v y) ^ 2 + 1) * data.constPdf := by
              refine mul_le_mul habs_sub hφb (abs_nonneg _) ?_
              have : 0 ≤ (v y) ^ 2 + 1 := by nlinarith [sq_nonneg (v y)]
              exact this
        _ ≤ (data.v_max ^ 2 + 1) * data.constPdf := by
              have : (v y) ^ 2 + 1 ≤ data.v_max ^ 2 + 1 := by linarith
              exact mul_le_mul_of_nonneg_right this hconst_nn

    -- Bound the gradient of `I`.
    have hI_grad : ∀ k, ‖gradient' I y k‖ ≤ (data.v_max * data.constPdf) * (data.Cv * (1 + ‖y‖ ^ data.m)) := by
      intro k
      have hφ_diff : Differentiable ℝ φ := hφ_c2.differentiable (by decide)
      have hv_c1 : ContDiff ℝ 1 v := hv.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
      have hgrad_eq : gradient' I y k = deriv φ (v y) * gradient' v y k := by
        change gradient' (φ ∘ v) y k = deriv φ (v y) * gradient' v y k
        exact gradient_comp_scalar (n := n) φ v hφ_diff hv_c1 y k
      have hgrad_v_bd : ‖gradient' v y k‖ ≤ data.Cv * (1 + ‖y‖ ^ data.m) := hgrad_v k y
      calc
        ‖gradient' I y k‖ = ‖deriv φ (v y) * gradient' v y k‖ := by simp [hgrad_eq]
        _ ≤ |deriv φ (v y)| * ‖gradient' v y k‖ := by
              simp [norm_mul, Real.norm_eq_abs]
        _ ≤ (data.v_max * data.constPdf) * (data.Cv * (1 + ‖y‖ ^ data.m)) := by
              have hφ' := hφ'_bd y
              have hCv : 0 ≤ data.Cv * (1 + ‖y‖ ^ data.m) := by
                have : 0 ≤ (1 + ‖y‖ ^ data.m) := by
                  have : 0 ≤ ‖y‖ ^ data.m := Real.rpow_nonneg (norm_nonneg y) _
                  linarith
                nlinarith [data.hCv_pos.le, this]
              exact mul_le_mul hφ' hgrad_v_bd (by positivity) (mul_nonneg hvmax_nn hconst_nn)

    -- Bound the Hessian entry of `I` using the second-order chain rule.
    have hI_hess :
        ‖gradient' (fun x => gradient' I x i) y j‖ ≤
          ((data.v_max ^ 2 + 1) * data.constPdf) * (4 * data.Cv ^ 2) * (1 + ‖y‖ ^ (2 * data.m)) +
            (data.v_max * data.constPdf) * (data.Cvv * (1 + ‖y‖ ^ (2 * data.m))) := by
      have hess_eq :
          gradient' (fun x => gradient' I x i) y j =
            deriv (deriv φ) (v y) * gradient' v y j * gradient' v y i +
              deriv φ (v y) * gradient' (fun x => gradient' v x i) y j := by
        -- second-order chain rule `hessian_comp_scalar`
        change gradient' (fun x => gradient' (φ ∘ v) x i) y j =
          deriv (deriv φ) (v y) * gradient' v y j * gradient' v y i +
            deriv φ (v y) * gradient' (fun x => gradient' v x i) y j
        exact hessian_comp_scalar (n := n) φ v hφ_c2 hv y i j
      have hvj : ‖gradient' v y j‖ ≤ data.Cv * (1 + ‖y‖ ^ data.m) := hgrad_v j y
      have hvi : ‖gradient' v y i‖ ≤ data.Cv * (1 + ‖y‖ ^ data.m) := hgrad_v i y
      have hvij : ‖gradient' (fun x => gradient' v x i) y j‖ ≤ data.Cvv * (1 + ‖y‖ ^ (2 * data.m)) :=
        hhess_v i j y
      -- square absorption: (1 + a^m)^2 ≤ 4 (1 + a^(2m)) for a ≥ 0.
      have hsq :
          (1 + ‖y‖ ^ data.m) ^ 2 ≤ 4 * (1 + ‖y‖ ^ (2 * data.m)) := by
        have ha : 0 ≤ ‖y‖ ^ data.m := Real.rpow_nonneg (norm_nonneg y) _
        have hpoly : (1 + ‖y‖ ^ data.m) ^ 2 ≤ 4 * (1 + (‖y‖ ^ data.m) ^ 2) := by
          nlinarith [ha]
        have hmul :
            ‖y‖ ^ (2 * data.m) = (‖y‖ ^ data.m) * (‖y‖ ^ data.m) := by
          simpa [two_mul] using
            (Real.rpow_add_of_nonneg (x := ‖y‖) (y := data.m) (z := data.m)
              (norm_nonneg y) data.hm_nn data.hm_nn)
        have hrpow : (‖y‖ ^ data.m) ^ 2 = ‖y‖ ^ (2 * data.m) := by
          simpa [pow_two] using hmul.symm
        simpa [hrpow] using hpoly
      have hgrad_prod :
          ‖gradient' v y j‖ * ‖gradient' v y i‖ ≤ (4 * data.Cv ^ 2) * (1 + ‖y‖ ^ (2 * data.m)) := by
        -- Combine the two gradient bounds and absorb the square.
        have hmul :
            ‖gradient' v y j‖ * ‖gradient' v y i‖ ≤
              (data.Cv * (1 + ‖y‖ ^ data.m)) * (data.Cv * (1 + ‖y‖ ^ data.m)) :=
          mul_le_mul hvj hvi (by positivity)
            (by
              have : 0 ≤ data.Cv * (1 + ‖y‖ ^ data.m) := by
                have : 0 ≤ (1 + ‖y‖ ^ data.m) := by
                  have : 0 ≤ ‖y‖ ^ data.m := Real.rpow_nonneg (norm_nonneg y) _
                  linarith
                nlinarith [data.hCv_pos.le, this]
              exact this)
        have : (data.Cv * (1 + ‖y‖ ^ data.m)) * (data.Cv * (1 + ‖y‖ ^ data.m)) =
            (data.Cv ^ 2) * (1 + ‖y‖ ^ data.m) ^ 2 := by ring
        calc
          ‖gradient' v y j‖ * ‖gradient' v y i‖
              ≤ (data.Cv * (1 + ‖y‖ ^ data.m)) * (data.Cv * (1 + ‖y‖ ^ data.m)) := hmul
          _ = (data.Cv ^ 2) * (1 + ‖y‖ ^ data.m) ^ 2 := by simp [this]
          _ ≤ (data.Cv ^ 2) * (4 * (1 + ‖y‖ ^ (2 * data.m))) := by
                gcongr
          _ = (4 * data.Cv ^ 2) * (1 + ‖y‖ ^ (2 * data.m)) := by ring

      rw [hess_eq]
      have h1 :
          ‖deriv (deriv φ) (v y) * gradient' v y j * gradient' v y i‖ ≤
            ((data.v_max ^ 2 + 1) * data.constPdf) * (4 * data.Cv ^ 2) * (1 + ‖y‖ ^ (2 * data.m)) := by
        -- Bound the scalar coefficient and the gradient product.
        have hcoef : |deriv (deriv φ) (v y)| ≤ (data.v_max ^ 2 + 1) * data.constPdf := hφ''_bd y
        calc
          ‖deriv (deriv φ) (v y) * gradient' v y j * gradient' v y i‖
              = |deriv (deriv φ) (v y)| * (‖gradient' v y j‖ * ‖gradient' v y i‖) := by
                    simp [norm_mul, Real.norm_eq_abs, mul_assoc]
          _ ≤ ((data.v_max ^ 2 + 1) * data.constPdf) * ((4 * data.Cv ^ 2) * (1 + ‖y‖ ^ (2 * data.m))) := by
                gcongr
          _ = ((data.v_max ^ 2 + 1) * data.constPdf) * (4 * data.Cv ^ 2) * (1 + ‖y‖ ^ (2 * data.m)) := by ring
      have h2 :
          ‖deriv φ (v y) * gradient' (fun x => gradient' v x i) y j‖ ≤
            (data.v_max * data.constPdf) * (data.Cvv * (1 + ‖y‖ ^ (2 * data.m))) := by
        have hcoef : |deriv φ (v y)| ≤ data.v_max * data.constPdf := hφ'_bd y
        calc
          ‖deriv φ (v y) * gradient' (fun x => gradient' v x i) y j‖
              = |deriv φ (v y)| * ‖gradient' (fun x => gradient' v x i) y j‖ := by
                    simp [norm_mul, Real.norm_eq_abs]
          _ ≤ (data.v_max * data.constPdf) * (data.Cvv * (1 + ‖y‖ ^ (2 * data.m))) := by
                gcongr
      -- triangle inequality
      have hsum :=
        norm_add_le
          (deriv (deriv φ) (v y) * gradient' v y j * gradient' v y i)
          (deriv φ (v y) * gradient' (fun x => gradient' v x i) y j)
      nlinarith [hsum, h1, h2]

    -- Hessian of `I²` by `hessian_pow_two`.
    have hpow :
        gradient' (fun x => gradient' (fun z => (I z) ^ 2) x i) y j =
          2 * (gradient' I y j) * (gradient' I y i) +
            2 * I y * gradient' (fun x => gradient' I x i) y j := by
      simpa using (hessian_pow_two (n := n) (A := I) hI_c2 y i j)

    have hpoly : 0 ≤ 1 + ‖y‖ ^ (2 * data.m) := by
      have : 0 ≤ ‖y‖ ^ (2 * data.m) := Real.rpow_nonneg (norm_nonneg y) _
      linarith
    have hI_abs : |I y| ≤ data.constPdf := by
      simpa [I, φ] using hφ_bound y

    have hgradI_j : ‖gradient' I y j‖ ≤ Kgrad * (1 + ‖y‖ ^ data.m) := by
      simpa [Kgrad, mul_assoc, mul_left_comm, mul_comm] using (hI_grad j)
    have hgradI_i : ‖gradient' I y i‖ ≤ Kgrad * (1 + ‖y‖ ^ data.m) := by
      simpa [Kgrad, mul_assoc, mul_left_comm, mul_comm] using (hI_grad i)
    have hI_hess' : ‖gradient' (fun x => gradient' I x i) y j‖ ≤ Khess * (1 + ‖y‖ ^ (2 * data.m)) := by
      -- collect the Hessian bound for `I` into the constant `Khess`
      have h := hI_hess
      have : (((data.v_max ^ 2 + 1) * data.constPdf) * (4 * data.Cv ^ 2) * (1 + ‖y‖ ^ (2 * data.m)) +
          (data.v_max * data.constPdf) * (data.Cvv * (1 + ‖y‖ ^ (2 * data.m)))) =
          Khess * (1 + ‖y‖ ^ (2 * data.m)) := by
        dsimp [Khess]
        ring
      simpa [this] using h

    have hsq :
        (1 + ‖y‖ ^ data.m) ^ 2 ≤ 4 * (1 + ‖y‖ ^ (2 * data.m)) := by
      have ha : 0 ≤ ‖y‖ ^ data.m := Real.rpow_nonneg (norm_nonneg y) _
      have hpoly : (1 + ‖y‖ ^ data.m) ^ 2 ≤ 4 * (1 + (‖y‖ ^ data.m) ^ 2) := by
        nlinarith [ha]
      have hmul :
          ‖y‖ ^ (2 * data.m) = (‖y‖ ^ data.m) * (‖y‖ ^ data.m) := by
        simpa [two_mul] using
          (Real.rpow_add_of_nonneg (x := ‖y‖) (y := data.m) (z := data.m)
            (norm_nonneg y) data.hm_nn data.hm_nn)
      have hrpow : (‖y‖ ^ data.m) ^ 2 = ‖y‖ ^ (2 * data.m) := by
        simpa [pow_two] using hmul.symm
      simpa [hrpow] using hpoly

    have hterm1 :
        ‖2 * (gradient' I y j) * (gradient' I y i)‖ ≤ 8 * Kgrad ^ 2 * (1 + ‖y‖ ^ (2 * data.m)) := by
      have hKgrad_nn : 0 ≤ Kgrad := by
        dsimp [Kgrad]
        exact mul_nonneg (mul_nonneg hvmax_nn hconst_nn) (le_of_lt data.hCv_pos)
      have hpoly_nn : 0 ≤ (1 + ‖y‖ ^ data.m) := by
        have : 0 ≤ ‖y‖ ^ data.m := Real.rpow_nonneg (norm_nonneg y) _
        linarith
      have hKpoly_nn : 0 ≤ Kgrad * (1 + ‖y‖ ^ data.m) := mul_nonneg hKgrad_nn hpoly_nn
      calc
        ‖2 * (gradient' I y j) * (gradient' I y i)‖
            = 2 * (‖gradient' I y j‖ * ‖gradient' I y i‖) := by
              simp [norm_mul, mul_assoc]
        _ ≤ 2 * ((Kgrad * (1 + ‖y‖ ^ data.m)) * (Kgrad * (1 + ‖y‖ ^ data.m))) := by
              have hprod :
                  ‖gradient' I y j‖ * ‖gradient' I y i‖ ≤
                    (Kgrad * (1 + ‖y‖ ^ data.m)) * (Kgrad * (1 + ‖y‖ ^ data.m)) :=
                mul_le_mul hgradI_j hgradI_i (norm_nonneg _) hKpoly_nn
              exact mul_le_mul_of_nonneg_left hprod (by norm_num)
        _ = 2 * (Kgrad ^ 2 * (1 + ‖y‖ ^ data.m) ^ 2) := by ring
        _ ≤ 2 * (Kgrad ^ 2 * (4 * (1 + ‖y‖ ^ (2 * data.m)))) := by gcongr
        _ = 8 * Kgrad ^ 2 * (1 + ‖y‖ ^ (2 * data.m)) := by ring

    have hterm2 :
        ‖2 * I y * gradient' (fun x => gradient' I x i) y j‖ ≤
          2 * data.constPdf * Khess * (1 + ‖y‖ ^ (2 * data.m)) := by
      have hconst_nn : 0 ≤ data.constPdf := le_of_lt data.hconstPdf_pos
      calc
        ‖2 * I y * gradient' (fun x => gradient' I x i) y j‖
            = 2 * (|I y| * ‖gradient' (fun x => gradient' I x i) y j‖) := by
              simp [norm_mul, Real.norm_eq_abs, mul_assoc]
        _ ≤ 2 * (data.constPdf * (Khess * (1 + ‖y‖ ^ (2 * data.m)))) := by
              have hmul :
                  |I y| * ‖gradient' (fun x => gradient' I x i) y j‖ ≤
                    data.constPdf * (Khess * (1 + ‖y‖ ^ (2 * data.m))) :=
                mul_le_mul hI_abs hI_hess' (norm_nonneg _) hconst_nn
              exact mul_le_mul_of_nonneg_left hmul (by norm_num)
        _ = 2 * data.constPdf * Khess * (1 + ‖y‖ ^ (2 * data.m)) := by ring

    -- Put everything together and absorb into `C+1`.
    have hmain :
        ‖gradient' (fun z => gradient' (fun x => (φ (v x)) ^ 2) z i) y j‖ ≤
          C * (1 + ‖y‖ ^ (2 * data.m)) := by
      have : gradient' (fun z => gradient' (fun x => (φ (v x)) ^ 2) z i) y j =
          2 * (gradient' I y j) * (gradient' I y i) +
            2 * I y * gradient' (fun x => gradient' I x i) y j := by
        simpa [I] using hpow
      rw [this]
      have hsum :=
        norm_add_le
          (2 * gradient' I y j * gradient' I y i)
          (2 * I y * gradient' (fun x => gradient' I x i) y j)
      have hle :
          ‖2 * gradient' I y j * gradient' I y i +
              2 * I y * gradient' (fun x => gradient' I x i) y j‖ ≤
            (8 * Kgrad ^ 2) * (1 + ‖y‖ ^ (2 * data.m)) +
              (2 * data.constPdf * Khess) * (1 + ‖y‖ ^ (2 * data.m)) :=
        le_trans hsum (add_le_add hterm1 hterm2)
      have hfac :
          (8 * Kgrad ^ 2) * (1 + ‖y‖ ^ (2 * data.m)) +
              (2 * data.constPdf * Khess) * (1 + ‖y‖ ^ (2 * data.m)) =
            C * (1 + ‖y‖ ^ (2 * data.m)) := by
        dsimp [C]
        ring
      simpa [hfac] using hle

    have habsorb :
        C * (1 + ‖y‖ ^ (2 * data.m)) ≤ (C + 1) * (1 + ‖y‖ ^ (2 * data.m)) := by
      have hC : C ≤ C + 1 := by linarith
      exact mul_le_mul_of_nonneg_right hC hpoly
    have hfinal :
        ‖gradient' (fun z => gradient' (fun x => (φ (v x)) ^ 2) z i) y j‖ ≤
          (C + 1) * (1 + ‖y‖ ^ (2 * data.m)) :=
      le_trans hmain habsorb
    have hfinal' := hfinal
    dsimp [φ] at hfinal'
    exact hfinal'

end BakryLedouxFCalcHelpers

end

end Gaussian.RobustBorell
