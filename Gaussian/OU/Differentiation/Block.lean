import Gaussian.Calculus.Gradient.Bridge
import Mathlib.Analysis.Calculus.Deriv.Pi

/-!
# Coordinate gradients and second derivatives

Identities relating the coordinate gradient `gradient'` to Fréchet derivatives: `∂ⱼ f(y)` is
`fderiv f y eⱼ`, gradients commute with constant multiples, and for `C²` functions the iterated
coordinate gradient `∂ⱼ(∂ᵢ g)(x)` equals `iteratedFDeriv ℝ 2 g x ![eⱼ, eᵢ]`. These are used to
differentiate the Ornstein–Uhlenbeck semigroup and to evaluate its generator.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

variable {n r : ℕ}

open Classical

/-! ### Gradients and Fréchet derivatives -/

/-- For a differentiable `f`, the coordinate `gradient` agrees with the Fréchet derivative applied
to the basis vector `Pi.single j 1`. -/
lemma gradient_eq_fderiv {n : ℕ} {f : (Fin n → ℝ) → ℝ} {y : Fin n → ℝ} (j : Fin n)
    (hf : DifferentiableAt ℝ f y) :
    gradient' f y j = fderiv ℝ f y (Pi.single j 1) := by
  unfold gradient'
  have hf' : DifferentiableAt ℝ f (Function.update y j (y j)) := by
    simpa [Function.update_eq_self] using hf
  have hupd_diff : DifferentiableAt ℝ (fun s : ℝ => Function.update y j s) (y j) :=
    (hasDerivAt_update y j (y j)).differentiableAt
  rw [fderiv_comp (y j) hf' hupd_diff, Function.update_eq_self]
  simp only [ContinuousLinearMap.comp_apply]
  congr 1
  rw [fderiv_update y (y j)]
  ext k
  simp only [ContinuousLinearMap.pi_apply, Pi.single_apply]
  split_ifs with hk
  · simp only [ContinuousLinearMap.id_apply]
  · simp only [zero_apply]

/-- Gradient of a constant times a function equals the constant times the gradient. -/
lemma gradient_const_smul' {n : ℕ} {f : (Fin n → ℝ) → ℝ} {y : Fin n → ℝ} (c : ℝ)
    (hf : DifferentiableAt ℝ f y) :
    gradient' (fun x => c * f x) y = c • gradient' f y := by
  ext j
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [gradient_eq_fderiv j (hf.const_mul c), gradient_eq_fderiv j hf]
  simp only [fderiv_const_mul hf, smul_apply, smul_eq_mul]

/-- Gradient of a scalar multiple (scalar on right) equals the scalar times the gradient. -/
lemma gradient_mul_const {n : ℕ} {f : (Fin n → ℝ) → ℝ} {y : Fin n → ℝ} (c : ℝ)
    (hf : DifferentiableAt ℝ f y) :
    gradient' (fun x => f x * c) y = c • gradient' f y := by
  simp only [mul_comm _ c]
  exact gradient_const_smul' c hf

/-!
## Second derivatives

The Ornstein–Uhlenbeck generator `ouGenerator` is defined using `iteratedFDeriv ℝ 2 g x ![eᵢ,eᵢ]`.
In computations it is often more convenient to write this as the coordinatewise Hessian
`∂ᵢ(∂ᵢ g)(x) = gradient' (fun y => gradient' g y i) x i`. The lemmas below identify the two.
-/

/-- For `C²` `g`, `∂ᵢ(∂ᵢ g)(x) = D²g(x)[eᵢ, eᵢ]`. -/
lemma gradient_gradient_eq_iteratedFDeriv {n : ℕ} (g : (Fin n → ℝ) → ℝ)
    (hg : ContDiff ℝ 2 g) (x : Fin n → ℝ) (i : Fin n) :
    gradient' (fun y => gradient' g y i) x i =
      iteratedFDeriv ℝ 2 g x ![Pi.single i (1 : ℝ), Pi.single i (1 : ℝ)] := by
  let e_i : Fin n → ℝ := Pi.single i 1
  have hg_diff : Differentiable ℝ g := hg.differentiable (by decide)
  have hfderiv_c1 : ContDiff ℝ 1 (fderiv ℝ g) :=
    hg.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hgi_c1 : ContDiff ℝ 1 (fun y : Fin n → ℝ => gradient' g y i) := by
    have h_eq : (fun y : Fin n → ℝ => gradient' g y i) = fun y => fderiv ℝ g y e_i := by
      ext y
      simpa [e_i] using (Gaussian.gradient'_eq_fderiv_single (n := n) (g := g) hg y i)
    rw [h_eq]
    exact hfderiv_c1.clm_apply contDiff_const
  have h_outer :
      gradient' (fun y => gradient' g y i) x i =
        fderiv ℝ (fun y => gradient' g y i) x e_i := by
    -- Use the coordinate gradient' = fderiv-on-basis identity.
    have hdiff : DifferentiableAt ℝ (fun y : Fin n → ℝ => gradient' g y i) x :=
      (hgi_c1.differentiable (by decide : (1 : WithTop ℕ∞) ≠ 0)).differentiableAt
    simpa [e_i] using (gradient_eq_fderiv (n := n) (y := x) i hdiff)
  have h_inner : ∀ y, gradient' g y i = fderiv ℝ g y e_i := by
    intro y
    -- `gradient` agrees with `fderiv` on basis vectors for C² functions.
    simpa [e_i] using (Gaussian.gradient'_eq_fderiv_single (n := n) (g := g) hg y i)
  have h_iter :
      iteratedFDeriv ℝ 2 g x ![e_i, e_i] = (fderiv ℝ (fderiv ℝ g) x) e_i e_i := by
    rw [iteratedFDeriv_two_apply]
    simp
  -- Reduce to the chain rule for `x ↦ (fderiv g x) e_i`.
  rw [h_outer, h_iter]
  have h_func_eq :
      (fun y => gradient' g y i) = (fun y => fderiv ℝ g y e_i) := funext h_inner
  rw [h_func_eq]
  -- `fderiv_clm_apply`: differentiate a CLM-valued function applied to a constant vector.
  have h_fderiv_diff : Differentiable ℝ (fderiv ℝ g) :=
    (hg.fderiv_right (m := 1) le_rfl).differentiable (by decide : (1 : WithTop ℕ∞) ≠ 0)
  have h_const_diff : DifferentiableAt ℝ (fun _ : Fin n → ℝ => e_i) x :=
    differentiableAt_const _
  rw [fderiv_clm_apply (h_fderiv_diff x) h_const_diff]
  simp

/-- For `C²` `g`, `∂ⱼ(∂ᵢ g)(x) = D²g(x)[eⱼ, eᵢ]`. -/
lemma gradient_gradient_eq_iteratedFDeriv_mixed {n : ℕ} (g : (Fin n → ℝ) → ℝ)
    (hg : ContDiff ℝ 2 g) (x : Fin n → ℝ) (i j : Fin n) :
    gradient' (fun y => gradient' g y i) x j =
      iteratedFDeriv ℝ 2 g x ![Pi.single j (1 : ℝ), Pi.single i (1 : ℝ)] := by
  -- Same proof as `gradient_gradient_eq_iteratedFDeriv`, but with a mixed basis direction.
  let e_i : Fin n → ℝ := Pi.single i 1
  let e_j : Fin n → ℝ := Pi.single j 1
  have hfderiv_c1 : ContDiff ℝ 1 (fderiv ℝ g) :=
    hg.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hgi_c1 : ContDiff ℝ 1 (fun y : Fin n → ℝ => gradient' g y i) := by
    have h_eq : (fun y : Fin n → ℝ => gradient' g y i) = fun y => fderiv ℝ g y e_i := by
      ext y
      simpa [e_i] using (Gaussian.gradient'_eq_fderiv_single (n := n) (g := g) hg y i)
    rw [h_eq]
    exact hfderiv_c1.clm_apply contDiff_const
  have h_outer :
      gradient' (fun y => gradient' g y i) x j =
        fderiv ℝ (fun y => gradient' g y i) x e_j := by
    have hdiff : DifferentiableAt ℝ (fun y : Fin n → ℝ => gradient' g y i) x :=
      (hgi_c1.differentiable (by decide : (1 : WithTop ℕ∞) ≠ 0)).differentiableAt
    simpa [e_j] using (gradient_eq_fderiv (n := n) (y := x) j hdiff)
  have h_inner : ∀ y, gradient' g y i = fderiv ℝ g y e_i := by
    intro y
    simpa [e_i] using (Gaussian.gradient'_eq_fderiv_single (n := n) (g := g) hg y i)
  have h_iter :
      iteratedFDeriv ℝ 2 g x ![e_j, e_i] = (fderiv ℝ (fderiv ℝ g) x) e_j e_i := by
    rw [iteratedFDeriv_two_apply]
    simp
  rw [h_outer, h_iter]
  have h_func_eq :
      (fun y => gradient' g y i) = (fun y => fderiv ℝ g y e_i) := funext h_inner
  rw [h_func_eq]
  have h_fderiv_diff : Differentiable ℝ (fderiv ℝ g) :=
    (hg.fderiv_right (m := 1) le_rfl).differentiable (by decide : (1 : WithTop ℕ∞) ≠ 0)
  have h_const_diff : DifferentiableAt ℝ (fun _ : Fin n → ℝ => e_i) x :=
    differentiableAt_const _
  rw [fderiv_clm_apply (h_fderiv_diff x) h_const_diff]
  simp [e_j]



end Gaussian
