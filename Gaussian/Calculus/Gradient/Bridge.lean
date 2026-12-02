import Mathlib.Analysis.InnerProductSpace.PiL2
import Gaussian.Calculus.Gradient.Basic
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Order.BourbakiWitt
/-!
# The coordinate gradient `gradient'` and `fderiv`

This file relates the coordinate gradient `gradient'` (component-wise partial derivatives along
coordinate lines) to the Fréchet derivative: its `i`-th component is `fderiv ℝ f x (Pi.single i 1)`.
It then derives the algebraic rules (sum, scalar multiple, constant, product), continuity and
differentiability of the components, and the second derivatives `∂ⱼ∂ᵢ g` as entries of
`iteratedFDeriv ℝ 2 g`.

## Main results

* `gradient'_apply_eq_fderiv_pi_single` (alias: `gradient'_apply`): the i-th component of
  `gradient' f x` equals `fderiv ℝ f x (Pi.single i 1)` when `f` is differentiable at `x`.
* `inner_gradient'_eq_fderiv`: the identity `∑ᵢ (∇f)ᵢ * vᵢ = Df(x)(v)` for C¹ functions.
* `gradient'_gradient'_eq_iteratedFDeriv`: `∂ⱼ(∂ᵢ g)(x) = D²g(x)(eⱼ, eᵢ)` for C² functions.
* `norm_fderiv_gradient'_le_iteratedFDeriv`: `‖D(∂ᵢ g)(z)‖ ≤ ‖D²g(z)‖`.

## Usage

`gradient'_apply_eq_fderiv_pi_single` is a `@[simp]` lemma; when `simp` can discharge its
differentiability hypothesis, it rewrites
```
gradient' f x i  →  fderiv ℝ f x (Pi.single i 1)
```
so that mathlib's `fderiv` API (chain rule, linearity, derivatives of specific functions)
applies to `gradient'`.

## Implementation notes

The coordinate gradient is defined as:
```
gradient' f x i = fderiv ℝ (f ∘ (fun t => Function.update x i t)) (x i) 1
```

The mathlib gradient is defined on an inner product space as:
```
gradient f x = (toDual ℝ F).symm (fderiv ℝ f x)
```
On `EuclideanSpace ℝ (Fin n)` its i-th component is also `fderiv ℝ f x (Pi.single i 1)`, by the
Riesz representation. `gradient'` itself is defined on `Fin n → ℝ`, whose norm is the sup norm,
so no inner product structure is needed.
-/

open InnerProductSpace Function

noncomputable section

namespace Gaussian

variable {n : ℕ}

/-! ### Components of `gradient'` as directional derivatives -/

/-- The coordinate gradient `gradient'` at coordinate i equals the fderiv applied to the i-th
basis vector.

This is a simp lemma, normalizing `gradient'` expressions to fderiv form so that mathlib's
fderiv API applies. -/
@[simp]
lemma gradient'_apply_eq_fderiv_pi_single (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ)
    (hf : DifferentiableAt ℝ f x) (i : Fin n) :
    gradient' f x i = fderiv ℝ f x (Pi.single i 1) := by
  simp only [gradient']
  have h_upd : Function.update x i (x i) = x := Function.update_eq_self i x
  have h_diff_upd : DifferentiableAt ℝ (fun t => Function.update x i t) (x i) :=
    (hasFDerivAt_update x (x i)).differentiableAt
  rw [fderiv_comp (x i) (by rwa [h_upd]) h_diff_upd, h_upd, fderiv_update x (x i)]
  simp only [ContinuousLinearMap.comp_apply]
  congr 1; ext j; by_cases h : j = i
  · subst h; simp [ContinuousLinearMap.pi_apply, Pi.single_eq_same]
  · simp only [ContinuousLinearMap.pi_apply, Pi.single_eq_of_ne h,
             zero_apply]

/-- `gradient'_apply_eq_fderiv_pi_single` with the hypothesis that `f` is `C²` in place of
differentiability at `x`. -/
@[simp]
lemma gradient'_apply_eq_fderiv_pi_single' (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 2 f)
    (x : Fin n → ℝ) (i : Fin n) :
    gradient' f x i = fderiv ℝ f x (Pi.single i 1) :=
  gradient'_apply_eq_fderiv_pi_single f x (hf.of_le (by norm_num)).differentiable_one.differentiableAt i

/-- Short alias for `gradient'_apply_eq_fderiv_pi_single`. -/
alias gradient'_apply := gradient'_apply_eq_fderiv_pi_single

/-! ### Inner product characterization -/

/-- For a C¹ function on `Fin n → ℝ`, the inner product of `gradient'` with any vector
equals the fderiv applied to that vector. -/
theorem inner_gradient'_eq_fderiv (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 1 f)
    (x v : Fin n → ℝ) :
    ∑ i, gradient' f x i * v i = fderiv ℝ f x v := by
  have h_diff : DifferentiableAt ℝ f x := hf.differentiable_one.differentiableAt
  -- Express v as sum of components times basis vectors
  have h_v : v = ∑ i : Fin n, v i • (Pi.single i (1 : ℝ) : Fin n → ℝ) := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp [Pi.single_eq_same]
    · intro i _ hi
      simp [Pi.single_eq_of_ne (Ne.symm hi)]
    · intro hj
      exact (hj (Finset.mem_univ j)).elim
  conv_rhs => rw [h_v]
  rw [map_sum]
  congr 1
  ext i
  rw [ContinuousLinearMap.map_smul, smul_eq_mul, mul_comm]
  congr 1
  exact gradient'_apply_eq_fderiv_pi_single f x h_diff i

/-! ### Continuity, differentiability and algebraic rules -/

/-- Each component of `gradient'` is continuous for C² functions. -/
theorem continuous_gradient' (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (i : Fin n) :
    Continuous (fun x => gradient' f x i) := by
  have h : (fun x => gradient' f x i) = (fun x => (fderiv ℝ f x) (Pi.single i (1 : ℝ))) := by
    ext x
    exact gradient'_apply_eq_fderiv_pi_single' f hf x i
  rw [h]
  have h_fderiv_cont : Continuous (fderiv ℝ f) :=
    (hf.fderiv_right (m := 0) (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 2)).continuous
  exact h_fderiv_cont.clm_apply continuous_const

/-- Each component of `gradient'` is continuous for C¹ functions. -/
theorem continuous_gradient'_one (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 1 f) (i : Fin n) :
    Continuous (fun x => gradient' f x i) := by
  have h : (fun x => gradient' f x i) = (fun x => (fderiv ℝ f x) (Pi.single i (1 : ℝ))) := by
    ext x
    exact gradient'_apply_eq_fderiv_pi_single f x (hf.differentiable (by norm_num) x) i
  rw [h]
  have h_fderiv_cont : Continuous (fderiv ℝ f) :=
    (hf.fderiv_right (m := 0) (by simp : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
  exact h_fderiv_cont.clm_apply continuous_const

/-- Each component of `gradient'` is differentiable for C² functions. -/
theorem differentiable_gradient' (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (i : Fin n) :
    Differentiable ℝ (fun x => gradient' f x i) := fun x => by
  have h_grad_eq : (fun z => gradient' f z i) = (fun z => fderiv ℝ f z (Pi.single i 1)) := by
    ext z; exact gradient'_apply_eq_fderiv_pi_single' f hf z i
  have h_fderiv_diff : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
  rw [h_grad_eq]
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).differentiableAt.comp x (h_fderiv_diff x)

/-- The gradient' of a sum is the sum of gradient's. -/
theorem gradient'_add (f g : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin n) :
    gradient' (f + g) x i = gradient' f x i + gradient' g x i := by
  simp only [gradient']
  have h_upd : Function.update x i (x i) = x := Function.update_eq_self i x
  have hf' : DifferentiableAt ℝ (f ∘ (fun t => Function.update x i t)) (x i) := by
    apply DifferentiableAt.comp
    · rwa [h_upd]
    · exact (hasFDerivAt_update x (x i)).differentiableAt
  have hg' : DifferentiableAt ℝ (g ∘ (fun t => Function.update x i t)) (x i) := by
    apply DifferentiableAt.comp
    · rwa [h_upd]
    · exact (hasFDerivAt_update x (x i)).differentiableAt
  have h_add : (f + g) ∘ (fun t => Function.update x i t) =
      (f ∘ (fun t => Function.update x i t)) + (g ∘ (fun t => Function.update x i t)) := rfl
  simp only [h_add]
  rw [fderiv_add hf' hg']
  simp only [add_apply]

/-- The gradient' of a scalar multiple is the scalar times the gradient'. -/
theorem gradient'_const_smul (c : ℝ) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ)
    (hf : DifferentiableAt ℝ f x) (i : Fin n) :
    gradient' (c • f) x i = c * gradient' f x i := by
  simp only [gradient']
  have h_upd : Function.update x i (x i) = x := Function.update_eq_self i x
  have hf' : DifferentiableAt ℝ (f ∘ (fun t => Function.update x i t)) (x i) := by
    apply DifferentiableAt.comp
    · rwa [h_upd]
    · exact (hasFDerivAt_update x (x i)).differentiableAt
  have h_smul : (c • f) ∘ (fun t => Function.update x i t) =
      c • (f ∘ (fun t => Function.update x i t)) := rfl
  simp only [h_smul]
  rw [fderiv_const_smul hf' c]
  simp only [smul_apply, smul_eq_mul]

/-- The gradient' of a constant function is zero. -/
theorem gradient'_const (c : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    gradient' (fun _ => c) x i = 0 := by
  simp only [gradient']
  -- The composition is a constant function ℝ → ℝ
  have h_eq : ((fun _ : Fin n → ℝ => c) ∘ (fun t => Function.update x i t)) =
      (fun _ : ℝ => c) := rfl
  rw [h_eq]
  -- The fderiv of a constant function is 0
  rw [fderiv_const_apply]
  simp

/-- The gradient' of a product follows the product rule: ∂_i(f·g) = (∂_i f)·g + f·(∂_i g). -/
theorem gradient'_mul (f g : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin n) :
    gradient' (f * g) x i = gradient' f x i * g x + f x * gradient' g x i := by
  rw [gradient'_apply_eq_fderiv_pi_single _ _ (hf.mul hg) i]
  rw [gradient'_apply_eq_fderiv_pi_single _ _ hf i]
  rw [gradient'_apply_eq_fderiv_pi_single _ _ hg i]
  have h_fderiv_mul := fderiv_mul hf hg
  -- fderiv (f * g) x = f x • fderiv g x + (fderiv f x).smulRight (g x)
  rw [h_fderiv_mul]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- The norm of a gradient' component is bounded by the operator norm of fderiv.
This follows from ‖fderiv f x (e_i)‖ ≤ ‖fderiv f x‖ · ‖e_i‖ = ‖fderiv f x‖. -/
lemma norm_gradient'_le_norm_fderiv (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ)
    (hf : DifferentiableAt ℝ f x) (i : Fin n) :
    ‖gradient' f x i‖ ≤ ‖fderiv ℝ f x‖ := by
  rw [gradient'_apply_eq_fderiv_pi_single _ _ hf i]
  have hnorm_single : ‖(Pi.single i (1 : ℝ) : Fin n → ℝ)‖ = 1 := by
    simpa using (Pi.norm_single (ι := Fin n) (G := fun _ : Fin n => ℝ) (i := i) (y := (1 : ℝ)))
  calc ‖fderiv ℝ f x (Pi.single i (1 : ℝ))‖
      ≤ ‖fderiv ℝ f x‖ * ‖(Pi.single i (1 : ℝ) : Fin n → ℝ)‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = ‖fderiv ℝ f x‖ * 1 := by rw [hnorm_single]
    _ = ‖fderiv ℝ f x‖ := mul_one _

/-! ### Relation to mathlib's `gradient` and second derivatives -/

/-- The Euclidean space `EuclideanSpace ℝ (Fin n)`, i.e. `Fin n → ℝ` with the standard inner
product and `L²` norm. -/
abbrev EuclideanSpaceFinReal (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- For a C¹ function `f`, the i-th component of `gradient' f x` is `fderiv ℝ f x (eᵢ)`, where
`eᵢ` is the i-th standard basis vector. These are also the components of mathlib's `gradient`
on `EuclideanSpace ℝ (Fin n)`: by the Riesz representation `⟪∇f(x), v⟫ = Df(x)(v)` for all `v`,
so `(∇f(x))ᵢ = ⟪∇f(x), eᵢ⟫ = Df(x)(eᵢ)`. Only the first identity is stated here. -/
theorem gradient'_components_agree (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 1 f)
    (x : Fin n → ℝ) (i : Fin n) :
    gradient' f x i = fderiv ℝ f x (Pi.single i 1) :=
  gradient'_apply_eq_fderiv_pi_single f x hf.differentiable_one.differentiableAt i

/-- For a C² function g, gradient' g x i equals fderiv g x applied to the i-th basis vector. -/
lemma gradient'_eq_fderiv_single {n : ℕ} (g : (Fin n → ℝ) → ℝ) (hg : ContDiff ℝ 2 g)
    (x : Fin n → ℝ) (i : Fin n) :
    gradient' g x i = fderiv ℝ g x (Pi.single i (1 : ℝ)) :=
  gradient'_apply_eq_fderiv_pi_single g x
    (hg.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiable_one.differentiableAt i

/-- The gradient of a gradient component equals the corresponding Hessian entry.
For C² function g: ∂_j(∂_i g) = (∂²g/∂x_j∂x_i) = iteratedFDeriv 2 g x ![e_j, e_i]. -/
lemma gradient'_gradient'_eq_iteratedFDeriv {n : ℕ} (g : (Fin n → ℝ) → ℝ) (hg : ContDiff ℝ 2 g)
    (x : Fin n → ℝ) (i j : Fin n) :
    gradient' (fun z => gradient' g z i) x j =
    iteratedFDeriv ℝ 2 g x ![Pi.single j (1 : ℝ), Pi.single i (1 : ℝ)] := by
  let e_i : Fin n → ℝ := Pi.single i 1
  let e_j : Fin n → ℝ := Pi.single j 1
  -- gradient' g · i = fderiv g · e_i for smooth g
  have h_grad_eq : (fun z => gradient' g z i) = (fun z => fderiv ℝ g z e_i) := by
    ext z; exact gradient'_eq_fderiv_single g hg z i
  have h_fderiv_g_diff : Differentiable ℝ (fderiv ℝ g) :=
    (hg.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
  have h_grad_i_diff : DifferentiableAt ℝ (fun z => gradient' g z i) x := by
    rw [h_grad_eq]
    exact (ContinuousLinearMap.apply ℝ ℝ e_i).differentiableAt.comp x (h_fderiv_g_diff x)
  rw [gradient'_apply_eq_fderiv_pi_single _ _ h_grad_i_diff j]
  rw [h_grad_eq]
  -- `∂ⱼ` of `z ↦ Dg(z)(eᵢ)` at `x` is `D²g(x)(eⱼ, eᵢ)`
  have h_iter2 : iteratedFDeriv ℝ 2 g x ![e_j, e_i] = (fderiv ℝ (fderiv ℝ g) x) e_j e_i := by
    rw [iteratedFDeriv_two_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [h_iter2]
  have h_const_diff : DifferentiableAt ℝ (fun _ : Fin n → ℝ => e_i) x := differentiableAt_const e_i
  rw [fderiv_clm_apply (h_fderiv_g_diff x) h_const_diff]
  have h_e_const : fderiv ℝ (fun _ : Fin n → ℝ => e_i) x = 0 := (hasFDerivAt_const e_i x).fderiv
  simp only [e_j, h_e_const, ContinuousLinearMap.comp_zero, zero_add,
             ContinuousLinearMap.flip_apply]

/-- The diagonal case `i = j` of `gradient'_gradient'_eq_iteratedFDeriv`. -/
lemma gradient'_gradient'_eq_iteratedFDeriv_diag {n : ℕ} (g : (Fin n → ℝ) → ℝ) (hg : ContDiff ℝ 2 g)
    (x : Fin n → ℝ) (i : Fin n) :
    gradient' (fun z => gradient' g z i) x i =
    iteratedFDeriv ℝ 2 g x ![Pi.single i (1 : ℝ), Pi.single i (1 : ℝ)] :=
  gradient'_gradient'_eq_iteratedFDeriv g hg x i i

/-- For a C² function g, gradient' g x i equals fderiv g x applied to the i-th basis vector.
    Same statement as `gradient'_eq_fderiv_single`, proved directly from the chain rule for
    `Function.update`. -/
lemma gradient'_eq_fderiv_single' {n : ℕ} (g : (Fin n → ℝ) → ℝ) (hg : ContDiff ℝ 2 g)
    (x : Fin n → ℝ) (i : Fin n) :
    gradient' g x i = fderiv ℝ g x (Pi.single i (1 : ℝ)) := by
  simp only [gradient']
  have h_upd : Function.update x i (x i) = x := Function.update_eq_self i x
  have h_diff_g : DifferentiableAt ℝ g x :=
    (hg.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiable_one.differentiableAt
  have h_diff_upd : DifferentiableAt ℝ (fun t => Function.update x i t) (x i) :=
    (hasFDerivAt_update x (x i)).differentiableAt
  rw [fderiv_comp (x i) (by rwa [h_upd]) h_diff_upd, h_upd, fderiv_update x (x i)]
  simp only [ContinuousLinearMap.comp_apply]
  congr 1; ext j; by_cases h : j = i
  · subst h; simp [ContinuousLinearMap.pi_apply, Pi.single_eq_same]
  · simp only [ContinuousLinearMap.pi_apply, Pi.single_eq_of_ne h,
             zero_apply]

/-- The norm of fderiv of (gradient' g i) is bounded by the norm of iteratedFDeriv 2 g. -/
lemma norm_fderiv_gradient'_le_iteratedFDeriv {n : ℕ} (g : (Fin n → ℝ) → ℝ)
    (hg : ContDiff ℝ 2 g) (z : Fin n → ℝ) (i : Fin n) :
    ‖fderiv ℝ (fun x => gradient' g x i) z‖ ≤ ‖iteratedFDeriv ℝ 2 g z‖ := by
  have h_eq : (fun x => gradient' g x i) = (fun x => (fderiv ℝ g x) (Pi.single i (1 : ℝ))) := by
    ext x; exact gradient'_eq_fderiv_single g hg x i
  rw [h_eq]
  have h_fderiv_g_diff : Differentiable ℝ (fderiv ℝ g) :=
    (hg.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
  let v : Fin n → ℝ := Pi.single i (1 : ℝ)
  -- The derivative of x ↦ (fderiv g x)(v) for constant v
  have h_chain : fderiv ℝ (fun x => (fderiv ℝ g x) v) z =
      (ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ g) z) := by
    have h_eval_diff : DifferentiableAt ℝ (fun L : (Fin n → ℝ) →L[ℝ] ℝ => L v) (fderiv ℝ g z) :=
      (ContinuousLinearMap.apply ℝ ℝ v).differentiableAt
    have h_fderiv_g_at : DifferentiableAt ℝ (fderiv ℝ g) z := h_fderiv_g_diff z
    have h1 : fderiv ℝ (fun x => (fderiv ℝ g x) v) z =
        fderiv ℝ ((fun L : (Fin n → ℝ) →L[ℝ] ℝ => L v) ∘ (fderiv ℝ g)) z := rfl
    have h2 : fderiv ℝ ((fun L : (Fin n → ℝ) →L[ℝ] ℝ => L v) ∘ (fderiv ℝ g)) z =
        (fderiv ℝ (fun L : (Fin n → ℝ) →L[ℝ] ℝ => L v) (fderiv ℝ g z)).comp
        (fderiv ℝ (fderiv ℝ g) z) := fderiv_comp z h_eval_diff h_fderiv_g_at
    rw [h1, h2]
    congr 1
    -- The function L ↦ L v is a continuous linear map, so its fderiv is itself
    have h3 : fderiv ℝ (fun L : (Fin n → ℝ) →L[ℝ] ℝ => L v) (fderiv ℝ g z) =
        ContinuousLinearMap.apply ℝ ℝ v :=
      (ContinuousLinearMap.apply ℝ ℝ v).fderiv
    exact h3
  have h_apply_bound : ‖ContinuousLinearMap.apply ℝ ℝ v‖ ≤ ‖v‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro L
    simp only [ContinuousLinearMap.apply_apply]
    calc ‖L v‖ ≤ ‖L‖ * ‖v‖ := L.le_opNorm v
      _ = ‖v‖ * ‖L‖ := mul_comm _ _
  -- `‖D²g(z)‖ ≤ ‖iteratedFDeriv ℝ 2 g z‖`, comparing both on pairs `(v, w)`
  have h_fderiv_le_iterated : ‖fderiv ℝ (fderiv ℝ g) z‖ ≤ ‖iteratedFDeriv ℝ 2 g z‖ := by
    have h2 : ContDiff ℝ 2 g := hg
    have hfderiv_bound : ∀ m : (Fin 2 → Fin n → ℝ),
        ‖(fderiv ℝ (fderiv ℝ g) z) (m 0) (m 1)‖ ≤ ‖iteratedFDeriv ℝ 2 g z‖ * ‖m 0‖ * ‖m 1‖ := by
      intro m
      have heq : (fderiv ℝ (fderiv ℝ g) z) (m 0) (m 1) = iteratedFDeriv ℝ 2 g z m := by
        rw [iteratedFDeriv_two_apply]
      rw [heq]
      calc ‖iteratedFDeriv ℝ 2 g z m‖
          ≤ ‖iteratedFDeriv ℝ 2 g z‖ * ∏ i, ‖m i‖ := (iteratedFDeriv ℝ 2 g z).le_opNorm m
        _ = ‖iteratedFDeriv ℝ 2 g z‖ * (‖m 0‖ * ‖m 1‖) := by
            simp only [Fin.prod_univ_two]
        _ = ‖iteratedFDeriv ℝ 2 g z‖ * ‖m 0‖ * ‖m 1‖ := by ring
    -- The operator norm of fderiv ℝ (fderiv ℝ g) z is bounded by ‖iteratedFDeriv ℝ 2 g z‖
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro v
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro w
    specialize hfderiv_bound (![v, w])
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hfderiv_bound
    calc ‖(fderiv ℝ (fderiv ℝ g) z) v w‖
        ≤ ‖iteratedFDeriv ℝ 2 g z‖ * ‖v‖ * ‖w‖ := hfderiv_bound
      _ = ‖iteratedFDeriv ℝ 2 g z‖ * ‖v‖ * ‖w‖ := rfl
  calc ‖fderiv ℝ (fun x => (fderiv ℝ g x) v) z‖
      = ‖(ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ g) z)‖ := by rw [h_chain]
    _ ≤ ‖ContinuousLinearMap.apply ℝ ℝ v‖ * ‖fderiv ℝ (fderiv ℝ g) z‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖v‖ * ‖fderiv ℝ (fderiv ℝ g) z‖ := by gcongr
    _ = ‖fderiv ℝ (fderiv ℝ g) z‖ * ‖v‖ := mul_comm _ _
    _ = ‖fderiv ℝ (fderiv ℝ g) z‖ * 1 := by
        have hvnorm : ‖v‖ = 1 := by
          simpa [v] using
            (Pi.norm_single (ι := Fin n) (G := fun _ : Fin n => ℝ) (i := i) (y := (1 : ℝ)))
        rw [hvnorm]
    _ = ‖fderiv ℝ (fderiv ℝ g) z‖ := mul_one _
    _ ≤ ‖iteratedFDeriv ℝ 2 g z‖ := h_fderiv_le_iterated

end Gaussian

end
