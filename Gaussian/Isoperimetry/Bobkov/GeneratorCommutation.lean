import Gaussian.Isoperimetry.Bobkov.OUDifferentiation
import Gaussian.Calculus.Gradient.FinsetSum
open Finset

/-!
# Ornstein–Uhlenbeck generator commutation and the Bobkov integrand derivative

Calculus for the Bakry–Ledoux semigroup proof of Bobkov's inequality. Write `P_t` for the
Ornstein–Uhlenbeck (O-U) semigroup and `L = Δ - x·∇` for its generator.

## Main results

* `gradient_ouGenerator_comm`: for `C³` functions `u`, `∂ᵢ(Lu) = L(∂ᵢu) - ∂ᵢu`.
* `eGrad_ornsteinUhlenbeckEuc_deriv_eq_eGrad_ouGenerator` and
  `eGrad_ornsteinUhlenbeckEuc_hasDerivAt`: for `t > 0`, the time derivative of
  `s ↦ ∂ᵢ(P_s f)(x)` is `∂ᵢ(L P_t f)(x)`.
* `eGradNormSq_ornsteinUhlenbeckEuc_hasDerivAt` and `ornsteinUhlenbeckEuc_hasDerivAt`: the time
  derivatives of `|∇P_s f(x)|²` and of `P_s f(x)`.
* `bobkovIntegrand_hasDerivAt`: the pointwise time derivative of the Bobkov integrand
  `√(I(P_s f(x))² + |∇P_s f(x)|²)`, where `I` is the Gaussian isoperimetric profile, equals
  `bobkovVelocity f t x` divided by the integrand.
-/

namespace Gaussian

open BigOperators Real _root_.MeasureTheory Asymptotics

variable {n r : ℕ}

open Classical

/-! ### Calculus lemmas for the generator–gradient commutation -/

/-- Time derivative of `s ↦ e^{-s} P_s g(x)` at `t > 0`, for `C³` functions `g` whose
derivatives up to order three grow at most polynomially: with `h = P_t g`, the derivative is
`e^{-t} (L_h - h x)`, where `L_h = -∑ᵢ xᵢ ∂ᵢh(x) + ∑ᵢ ∂ᵢᵢh(x)` is the O-U generator applied to `h`
at `x`. -/
lemma hasDerivAt_rho_mul_ou {n : ℕ} (g : (Fin n → ℝ) → ℝ) (t : ℝ) (x : Fin n → ℝ)
    (ht : 0 < t)
    (hg_smooth : ContDiff ℝ 3 g)
    (hg_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ y, ‖g y‖ ≤ C * (1 + ‖y‖^m))
    (hg_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' g y i‖ ≤ C * (1 + ‖y‖^m))
    (hg_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j y, ‖gradient' (gradient' g · i) y j‖ ≤ C * (1 + ‖y‖^m))
    (hg_third_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j k y, ‖gradient' (gradient' (gradient' g · i) · j) y k‖ ≤ C * (1 + ‖y‖^m)) :
    let ρ := fun s => Real.exp (-s)
    let h := ornsteinUhlenbeck' n t g
    -- The generator applied to `P_t g` at `x`: `-∑ xᵢ ∂ᵢ(P_t g) + ∑ ∂ᵢᵢ(P_t g)`
    let L_h := -∑ i, x i * gradient' h x i + ∑ i, gradient' (gradient' h · i) x i
    HasDerivAt (fun s => ρ s * ornsteinUhlenbeck' n s g x)
      (ρ t * (L_h - h x)) t := by
  intro ρ h L_h
  -- ρ' = -ρ
  have hρ_deriv : HasDerivAt ρ (-ρ t) t := by
    simp only [ρ]
    have := Real.hasDerivAt_exp (-t) |>.comp t (hasDerivAt_neg t)
    simp at this; exact this
  -- Time derivative of the semigroup, by `ornsteinUhlenbeck_deriv_poly`
  have hg_c2 : ContDiff ℝ 2 g := hg_smooth.of_le (by norm_num)
  have hg_diff := ornsteinUhlenbeck'_differentiableAt g t x ht hg_c2 hg_growth hg_grad_growth
  have h_ou_deriv : deriv (fun s => ornsteinUhlenbeck' n s g x) t = L_h :=
    ornsteinUhlenbeck_deriv_poly g t x ht hg_smooth hg_growth hg_grad_growth
        hg_hess_growth hg_third_growth
  have h_ou_hasDerivAt : HasDerivAt (fun s => ornsteinUhlenbeck' n s g x) L_h t :=
    hg_diff.hasDerivAt.congr_deriv h_ou_deriv
  -- Product rule: (ρ * P)' = ρ' * P + ρ * P'
  have h_prod := hρ_deriv.mul h_ou_hasDerivAt
  -- ρ' * P_t + ρ * L_h = -ρ * P_t + ρ * L_h = ρ * (L_h - P_t)
  change HasDerivAt (ρ * fun s => ornsteinUhlenbeck' n s g x) (ρ t * (L_h - h x)) t
  exact h_prod.congr_deriv (by
    change -ρ t * h x + ρ t * L_h = ρ t * (L_h - h x)
    ring)

/-- `y ↦ ∂ⱼⱼu(y)`, written `iteratedFDeriv ℝ 2 u y ![e_j, e_j]`, is `C¹` when `u` is `C³`. -/
lemma contDiff_iteratedFDeriv2_apply {n : ℕ} (u : (Fin n → ℝ) → ℝ) (j : Fin n)
    (hu : ContDiff ℝ 3 u) :
    ContDiff ℝ 1 (fun y => iteratedFDeriv ℝ 2 u y ![Pi.single j 1, Pi.single j 1]) := by
  have h_fderiv_c2 : ContDiff ℝ 2 (fderiv ℝ u) :=
    hu.fderiv_right (m := 2) (by norm_num : (1 : WithTop ℕ∞) + 2 ≤ 3)
  have h_grad_j_c2 : ContDiff ℝ 2 (fun y => fderiv ℝ u y (Pi.single j 1)) :=
    h_fderiv_c2.clm_apply contDiff_const
  have h_fderiv_grad_c1 : ContDiff ℝ 1 (fderiv ℝ (fun y => fderiv ℝ u y (Pi.single j 1))) :=
    h_grad_j_c2.fderiv_right (m := 1) (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have h_result : ContDiff ℝ 1 (fun y => fderiv ℝ (fun z => fderiv ℝ u z (Pi.single j 1)) y (Pi.single j 1)) :=
    h_fderiv_grad_c1.clm_apply contDiff_const
  -- `iteratedFDeriv ℝ 2 u y ![e_j, e_j] = fderiv (fderiv u · e_j) y e_j`
  have h_eq : ∀ y, iteratedFDeriv ℝ 2 u y ![Pi.single j 1, Pi.single j 1] =
      fderiv ℝ (fun z => fderiv ℝ u z (Pi.single j 1)) y (Pi.single j 1) := by
    intro y
    rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_one_apply]
    simp only [Fin.init, Fin.last]
    have h_diff : Differentiable ℝ (fderiv ℝ u) := h_fderiv_c2.differentiable (by decide : (2 : WithTop ℕ∞) ≠ 0)
    rw [fderiv_clm_apply (h_diff y) (differentiableAt_const _)]
    have h_fderiv_zero : fderiv ℝ (fun _ : Fin n → ℝ => (Pi.single j (1 : ℝ) : Fin n → ℝ)) y = 0 := by
      rw [show (fun _ : Fin n → ℝ => (Pi.single j (1 : ℝ) : Fin n → ℝ)) =
          Function.const (Fin n → ℝ) (Pi.single j (1 : ℝ) : Fin n → ℝ) from rfl, fderiv_const]
      rfl
    rw [h_fderiv_zero, ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
    simp only [Fin.castSucc_zero, Matrix.cons_val_zero]
    rfl
  simp_rw [h_eq]
  exact h_result

/-- `y ↦ ∂ᵢu(y)` is `C²` when `u` is `C³`. -/
lemma gradient_c2_of_c3 {n : ℕ} (u : (Fin n → ℝ) → ℝ) (i : Fin n)
    (hu : ContDiff ℝ 3 u) :
    ContDiff ℝ 2 (fun y => gradient' u y i) := by
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have hu_diff : Differentiable ℝ u := hu2.differentiable (by decide)
  have h_eq : (fun y => gradient' u y i) = fun y => fderiv ℝ u y (Pi.single i 1) := by
    ext y; exact gradient_eq_fderiv i (hu_diff y)
  rw [h_eq]
  have h_fderiv_c2 : ContDiff ℝ 2 (fderiv ℝ u) :=
    hu.fderiv_right (m := 2) (by norm_num : (1 : WithTop ℕ∞) + 2 ≤ 3)
  exact h_fderiv_c2.clm_apply contDiff_const

/-- The O-U generator `L u` is differentiable when `u` is `C³`. -/
lemma differentiableAt_ouGenerator {n : ℕ} (u : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ)
    (hu : ContDiff ℝ 3 u) :
    DifferentiableAt ℝ (ouGenerator u) x := by
  have h_grad_u_diff : ∀ j, Differentiable ℝ (fun y => gradient' u y j) :=
    fun j => differentiable_gradient' u (hu.of_le (by norm_num)) j
  have h_ou_c1 : ContDiff ℝ 1 (ouGenerator u) := by
    unfold ouGenerator
    apply ContDiff.sum
    intro j _
    apply ContDiff.sub
    · exact contDiff_iteratedFDeriv2_apply u j hu
    · have h_xj : ContDiff ℝ 1 (fun y : Fin n → ℝ => y j) :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).contDiff
      have h_grad_c1 : ContDiff ℝ 1 (fun y => gradient' u y j) :=
        (gradient_c2_of_c3 u j hu).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
      exact h_xj.mul h_grad_c1
  exact h_ou_c1.differentiable one_ne_zero x

/-- Product rule for a coordinate times a function: `∂ᵢ(yⱼ f(y))(x) = δᵢⱼ f(x) + xⱼ ∂ᵢf(x)`. -/
lemma gradient_coord_mul {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (i j : Fin n)
    (hf : DifferentiableAt ℝ f x) :
    gradient' (fun y => y j * f y) x i =
      (if i = j then f x else 0) + x j * gradient' f x i := by
  have h_yj_diff : DifferentiableAt ℝ (fun y : Fin n → ℝ => y j) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).differentiableAt
  have h_prod_diff : DifferentiableAt ℝ (fun y => y j * f y) x := h_yj_diff.mul hf
  rw [gradient_eq_fderiv i h_prod_diff, gradient_eq_fderiv i hf]
  -- Product rule
  have h_eq : (fun y => y j * f y) = (fun y => y j) * f := rfl
  rw [h_eq, fderiv_mul h_yj_diff hf]
  simp only [add_apply, smul_apply, smul_eq_mul]
  have h_fderiv_yj : fderiv ℝ (fun y : Fin n → ℝ => y j) x (Pi.single i 1) = if i = j then 1 else 0 := by
    have h_lin : fderiv ℝ (fun y : Fin n → ℝ => y j) x =
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j := by
      have heq : (fun y : Fin n → ℝ => y j) =
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j : (Fin n → ℝ) →L[ℝ] ℝ) := rfl
      rw [heq, ContinuousLinearMap.fderiv]
    rw [h_lin]
    simp only [ContinuousLinearMap.proj_apply, Pi.single_apply]
    by_cases h : i = j
    · simp [h]
    · simp [h, Ne.symm h]
  rw [h_fderiv_yj]
  by_cases hij : i = j
  · simp only [hij, ↓reduceIte, mul_one]; ring
  · simp only [hij, ↓reduceIte, mul_zero]; ring

/-- Mixed partials commute for `C²` functions: `∂ᵢ∂ⱼu = ∂ⱼ∂ᵢu`. -/
lemma gradient_gradient_symm {n : ℕ} (u : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (i j : Fin n)
    (hu : ContDiff ℝ 2 u) :
    gradient' (fun y => gradient' u y j) x i = gradient' (fun y => gradient' u y i) x j := by
  have hu_diff : Differentiable ℝ u := hu.differentiable (by decide)
  -- Symmetry of the second derivative of a `C²` function: mixed partials commute
  have h_symm := hu.contDiffAt (x := x) |>.isSymmSndFDerivAt (by simp : minSmoothness ℝ 2 ≤ 2)
  have h_fderiv_c1 : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (m := 1) (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have h_gradj_diff : DifferentiableAt ℝ (fun y => gradient' u y j) x := by
    have h_eq : (fun y => gradient' u y j) = fun y => fderiv ℝ u y (Pi.single j 1) := by
      ext y; exact gradient_eq_fderiv j (hu_diff y)
    rw [h_eq]
    exact h_fderiv_c1.differentiable one_ne_zero x |>.clm_apply (differentiableAt_const _)
  have h_gradi_diff : DifferentiableAt ℝ (fun y => gradient' u y i) x := by
    have h_eq : (fun y => gradient' u y i) = fun y => fderiv ℝ u y (Pi.single i 1) := by
      ext y; exact gradient_eq_fderiv i (hu_diff y)
    rw [h_eq]
    exact h_fderiv_c1.differentiable one_ne_zero x |>.clm_apply (differentiableAt_const _)
  rw [gradient_eq_fderiv i h_gradj_diff, gradient_eq_fderiv j h_gradi_diff]
  have h_lhs : fderiv ℝ (fun y => gradient' u y j) x (Pi.single i 1) =
      fderiv ℝ (fderiv ℝ u) x (Pi.single i 1) (Pi.single j 1) := by
    have h_grad_eq : ∀ y, gradient' u y j = fderiv ℝ u y (Pi.single j 1) := fun y => gradient_eq_fderiv j (hu_diff y)
    have h_func_eq : (fun y => gradient' u y j) = fun y => fderiv ℝ u y (Pi.single j 1) := funext h_grad_eq
    rw [h_func_eq]
    have h_clm : fderiv ℝ (fun y => fderiv ℝ u y (Pi.single j 1)) x =
        (fderiv ℝ (fderiv ℝ u) x).flip (Pi.single j 1) := by
      ext v
      rw [fderiv_clm_apply (h_fderiv_c1.differentiable one_ne_zero x) (differentiableAt_const _)]
      simp only [ContinuousLinearMap.flip_apply, add_apply]
      have h_fderiv_zero : fderiv ℝ (fun _ : Fin n → ℝ => (Pi.single j (1 : ℝ) : Fin n → ℝ)) x = 0 := by
        rw [show (fun _ : Fin n → ℝ => (Pi.single j (1 : ℝ) : Fin n → ℝ)) =
            Function.const (Fin n → ℝ) (Pi.single j (1 : ℝ) : Fin n → ℝ) from rfl, fderiv_const]
        rfl
      rw [h_fderiv_zero]
      simp only [ContinuousLinearMap.comp_zero, zero_apply, zero_add]
    rw [h_clm]
    simp only [ContinuousLinearMap.flip_apply]
  have h_rhs : fderiv ℝ (fun y => gradient' u y i) x (Pi.single j 1) =
      fderiv ℝ (fderiv ℝ u) x (Pi.single j 1) (Pi.single i 1) := by
    have h_grad_eq : ∀ y, gradient' u y i = fderiv ℝ u y (Pi.single i 1) := fun y => gradient_eq_fderiv i (hu_diff y)
    have h_func_eq : (fun y => gradient' u y i) = fun y => fderiv ℝ u y (Pi.single i 1) := funext h_grad_eq
    rw [h_func_eq]
    have h_clm : fderiv ℝ (fun y => fderiv ℝ u y (Pi.single i 1)) x =
        (fderiv ℝ (fderiv ℝ u) x).flip (Pi.single i 1) := by
      ext v
      rw [fderiv_clm_apply (h_fderiv_c1.differentiable one_ne_zero x) (differentiableAt_const _)]
      simp only [ContinuousLinearMap.flip_apply, add_apply]
      have h_fderiv_zero : fderiv ℝ (fun _ : Fin n → ℝ => (Pi.single i (1 : ℝ) : Fin n → ℝ)) x = 0 := by
        rw [show (fun _ : Fin n → ℝ => (Pi.single i (1 : ℝ) : Fin n → ℝ)) =
            Function.const (Fin n → ℝ) (Pi.single i (1 : ℝ) : Fin n → ℝ) from rfl, fderiv_const]
        rfl
      rw [h_fderiv_zero]
      simp only [ContinuousLinearMap.comp_zero, zero_apply, zero_add]
    rw [h_clm]
    simp only [ContinuousLinearMap.flip_apply]
  rw [h_lhs, h_rhs]
  exact h_symm (Pi.single i 1) (Pi.single j 1)

/-- `∂ᵢ(f - g) = ∂ᵢf - ∂ᵢg` at a point where `f` and `g` are differentiable. -/
lemma gradient_sub' {n : ℕ} (f g : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (i : Fin n)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    gradient' (fun y => f y - g y) x i = gradient' f x i - gradient' g x i := by
  have h_sub_diff : DifferentiableAt ℝ (fun y => f y - g y) x := hf.sub hg
  rw [gradient_eq_fderiv i h_sub_diff]
  have h_fderiv_sub : fderiv ℝ (fun y => f y - g y) x = fderiv ℝ f x - fderiv ℝ g x := by
    apply fderiv_sub hf hg
  rw [h_fderiv_sub]
  simp only [sub_apply]
  rw [← gradient_eq_fderiv i hf, ← gradient_eq_fderiv i hg]

-- Symmetry of third derivatives

/-- For C³ functions, fderiv u is C². -/
lemma contDiff_fderiv_of_contDiff3 {n : ℕ} (u : (Fin n → ℝ) → ℝ) (hu : ContDiff ℝ 3 u) :
    ContDiff ℝ 2 (fderiv ℝ u) :=
  hu.fderiv_right (show (2 : WithTop ℕ∞) + 1 ≤ 3 by norm_num)

/-- For C³ functions, fderiv (fderiv u) is C¹. -/
lemma contDiff_fderiv_fderiv_of_contDiff3 {n : ℕ} (u : (Fin n → ℝ) → ℝ) (hu : ContDiff ℝ 3 u) :
    ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ u)) :=
  (contDiff_fderiv_of_contDiff3 u hu).fderiv_right (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)

/-- Differentiability of fderiv u for C³ functions. -/
lemma differentiableAt_fderiv_of_contDiff3 {n : ℕ} (u : (Fin n → ℝ) → ℝ) (hu : ContDiff ℝ 3 u)
    (y : Fin n → ℝ) : DifferentiableAt ℝ (fderiv ℝ u) y :=
  (contDiff_fderiv_of_contDiff3 u hu).differentiable (by decide) y

/-- Differentiability of fderiv (fderiv u) for C³ functions. -/
lemma differentiableAt_fderiv_fderiv_of_contDiff3 {n : ℕ} (u : (Fin n → ℝ) → ℝ) (hu : ContDiff ℝ 3 u)
    (x : Fin n → ℝ) : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ u)) x :=
  (contDiff_fderiv_fderiv_of_contDiff3 u hu).differentiable (by norm_num) x

/-- Second derivative symmetry holds at every point for C² functions. -/
lemma isSymmSndFDerivAt_of_contDiff2 {n : ℕ} (u : (Fin n → ℝ) → ℝ) (hu : ContDiff ℝ 2 u)
    (y : Fin n → ℝ) : IsSymmSndFDerivAt ℝ u y := by
  apply ContDiffAt.isSymmSndFDerivAt hu.contDiffAt
  simp only [minSmoothness_of_isRCLikeNormedField]
  norm_num

/-- The derivative of `y ↦ c y v` is `(fderiv c x).flip v`, for a differentiable map `c` into
continuous linear maps and a fixed vector `v`. -/
lemma fderiv_clm_apply_const {X F G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (c : X → (F →L[ℝ] G)) (v : F) (x : X) (hc : DifferentiableAt ℝ c x) :
    fderiv ℝ (fun y => c y v) x = (fderiv ℝ c x).flip v := by
  have hu : DifferentiableAt ℝ (fun _ : X => v) x := differentiableAt_const v
  have h := fderiv_clm_apply hc hu
  rw [fderiv_const_apply] at h
  simp only [ContinuousLinearMap.comp_zero, zero_add] at h
  exact h

/-- Composing with flip preserves differentiability since flip is a linear isometry. -/
lemma differentiableAt_flip {n : ℕ} {f : (Fin n → ℝ) → ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ)}
    {x : Fin n → ℝ} (hf : DifferentiableAt ℝ f x) :
    DifferentiableAt ℝ (fun y => (f y).flip) x := by
  -- We must use the `SeminormedAddCommGroup`/`Module` instances induced from the normed structure
  -- in order to apply calculus lemmas about `LinearIsometryEquiv`s.
  let E := ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ)
  let : SeminormedAddCommGroup E := (inferInstance : NormedAddCommGroup E).toSeminormedAddCommGroup
  let : Module ℝ E := (inferInstance : NormedSpace ℝ E).toModule
  let iso : E ≃ₗᵢ[ℝ] E := ContinuousLinearMap.flipₗᵢ ℝ (Fin n → ℝ) (Fin n → ℝ) ℝ
  change DifferentiableAt ℝ ((fun z : E => iso z) ∘ f) x
  exact (iso.comp_differentiableAt_iff (𝕜 := ℝ) (f := f) (x := x)).2 hf

/-- Derivative of `y ↦ D²u(y)(v₂)(v₃)` is `D³u(x)(v₁)(v₂)(v₃)`. -/
lemma fderiv_fderiv_fderiv_apply_const {n : ℕ} (u : (Fin n → ℝ) → ℝ) (hu : ContDiff ℝ 3 u)
    (x v₁ v₂ v₃ : Fin n → ℝ) :
    fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ u) y v₂ v₃) x v₁ =
      fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x v₁ v₂ v₃ := by
  have h2diff : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ u)) x :=
    differentiableAt_fderiv_fderiv_of_contDiff3 u hu x
  have h_inner_v2 : DifferentiableAt ℝ (fun y => fderiv ℝ (fderiv ℝ u) y v₂) x :=
    h2diff.clm_apply (differentiableAt_const _)
  rw [fderiv_clm_apply_const _ v₃ x h_inner_v2]
  rw [fderiv_clm_apply_const _ v₂ x h2diff]
  simp only [ContinuousLinearMap.flip_apply]

/-- For C³ functions, the third derivative D³u(x)(v₁)(v₂)(v₃) is symmetric in v₁, v₂.
    This follows from symmetry of the second derivative of (fderiv u). -/
lemma third_deriv_symm_12 {n : ℕ} (u : (Fin n → ℝ) → ℝ) (hu : ContDiff ℝ 3 u)
    (x : Fin n → ℝ) (v₁ v₂ v₃ : Fin n → ℝ) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x v₁ v₂ v₃ = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x v₂ v₁ v₃ := by
  -- fderiv u is C², so its second derivative is symmetric
  have h_fderiv_u_c2 : ContDiff ℝ 2 (fderiv ℝ u) := contDiff_fderiv_of_contDiff3 u hu
  have h_symm : IsSymmSndFDerivAt ℝ (fderiv ℝ u) x := by
    apply ContDiffAt.isSymmSndFDerivAt h_fderiv_u_c2.contDiffAt
    simp only [minSmoothness_of_isRCLikeNormedField]
    norm_num
  have h_eq : fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x v₁ v₂ = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x v₂ v₁ :=
    h_symm v₁ v₂
  exact congrFun (congrArg DFunLike.coe h_eq) v₃

/-- For C³ functions, the third derivative D³u(x)(v₁)(v₂)(v₃) is symmetric in v₂, v₃.
    This follows from second derivative symmetry of u applied pointwise. -/
lemma third_deriv_symm_23 {n : ℕ} (u : (Fin n → ℝ) → ℝ) (hu : ContDiff ℝ 3 u)
    (x : Fin n → ℝ) (v₁ v₂ v₃ : Fin n → ℝ) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x v₁ v₂ v₃ = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x v₁ v₃ v₂ := by
  -- Since u is C², D²u(y)(v₂)(v₃) = D²u(y)(v₃)(v₂) for all y
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  have h_symm_all : ∀ y, fderiv ℝ (fderiv ℝ u) y v₂ v₃ = fderiv ℝ (fderiv ℝ u) y v₃ v₂ := fun y =>
    isSymmSndFDerivAt_of_contDiff2 u hu2 y v₂ v₃
  have h_fn_eq : (fun y => fderiv ℝ (fderiv ℝ u) y v₂ v₃) = (fun y => fderiv ℝ (fderiv ℝ u) y v₃ v₂) := by
    ext y; exact h_symm_all y
  have h2diff : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ u)) x :=
    differentiableAt_fderiv_fderiv_of_contDiff3 u hu x
  have h_inner_v2 : DifferentiableAt ℝ (fun y => fderiv ℝ (fderiv ℝ u) y v₂) x :=
    h2diff.clm_apply (differentiableAt_const _)
  have h_inner_v3 : DifferentiableAt ℝ (fun y => fderiv ℝ (fderiv ℝ u) y v₃) x :=
    h2diff.clm_apply (differentiableAt_const _)
  -- fderiv (y ↦ D²u(y)(v₂)(v₃)) x v₁ = D³u(x)(v₁)(v₂)(v₃)
  -- Using fderiv_clm_apply_const twice:
  -- fderiv (y ↦ M(y)(v)) x = (fderiv M x).flip v
  -- So fderiv (y ↦ D²u(y)(v₂)) x = (D³u x).flip v₂
  --    fderiv (y ↦ D²u(y)(v₂)(v₃)) x = ((D³u x).flip v₂).flip v₃
  -- Applied to v₁: ((D³u x).flip v₂).flip v₃ v₁ = (D³u x).flip v₂ v₁ v₃ = D³u x v₁ v₂ v₃
  have h_lhs : fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ u) y v₂ v₃) x v₁ =
      fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x v₁ v₂ v₃ := by
    rw [fderiv_clm_apply_const _ v₃ x h_inner_v2]
    rw [fderiv_clm_apply_const _ v₂ x h2diff]
    simp only [ContinuousLinearMap.flip_apply]
  have h_rhs : fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ u) y v₃ v₂) x v₁ =
      fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x v₁ v₃ v₂ := by
    rw [fderiv_clm_apply_const _ v₂ x h_inner_v3]
    rw [fderiv_clm_apply_const _ v₃ x h2diff]
    simp only [ContinuousLinearMap.flip_apply]
  rw [← h_lhs, ← h_rhs, h_fn_eq]

/-- Third mixed partials commute for `C³` functions: `∂ᵢ(∂ⱼⱼu) = ∂ⱼⱼ(∂ᵢu)`. -/
lemma gradient_iteratedFDeriv2_comm {n : ℕ} (u : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (i j : Fin n)
    (hu : ContDiff ℝ 3 u) :
    gradient' (fun y => iteratedFDeriv ℝ 2 u y ![Pi.single j 1, Pi.single j 1]) x i =
    iteratedFDeriv ℝ 2 (fun y => gradient' u y i) x ![Pi.single j 1, Pi.single j 1] := by
  -- Both sides are third mixed partials: ∂ᵢ∂ⱼⱼu vs ∂ⱼⱼ∂ᵢu.
  -- We rewrite both sides as evaluations of `D³u` and use symmetry:
  --   (i,j,j) → (j,i,j) → (j,j,i).
  set eᵢ : Fin n → ℝ := Pi.single i 1
  set eⱼ : Fin n → ℝ := Pi.single j 1

  have h_iter2_diff :
      DifferentiableAt ℝ (fun y => iteratedFDeriv ℝ 2 u y ![eⱼ, eⱼ]) x :=
    (contDiff_iteratedFDeriv2_apply u j hu).differentiable (by norm_num) x

  have h_lhs_fn :
      (fun y => iteratedFDeriv ℝ 2 u y ![eⱼ, eⱼ]) =
        (fun y => fderiv ℝ (fderiv ℝ u) y eⱼ eⱼ) := by
    ext y
    simp [iteratedFDeriv_two_apply]

  have hL :
      gradient' (fun y => iteratedFDeriv ℝ 2 u y ![eⱼ, eⱼ]) x i =
        fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x eᵢ eⱼ eⱼ := by
    rw [gradient_eq_fderiv i h_iter2_diff]
    rw [h_lhs_fn]
    simpa [eᵢ, eⱼ] using (fderiv_fderiv_fderiv_apply_const u hu x eᵢ eⱼ eⱼ)

  have h_rhs_iter :
      iteratedFDeriv ℝ 2 (fun y => gradient' u y i) x ![eⱼ, eⱼ] =
        fderiv ℝ (fderiv ℝ (fun y => gradient' u y i)) x eⱼ eⱼ :=
    iteratedFDeriv_two_apply (fun y => gradient' u y i) x ![eⱼ, eⱼ]

  have hR :
      fderiv ℝ (fderiv ℝ (fun y => gradient' u y i)) x eⱼ eⱼ =
        fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x eⱼ eⱼ eᵢ := by
    -- Rewrite `fderiv (fderiv (∂ᵢu)) x eⱼ eⱼ` as a single derivative of the mixed second derivative.
    -- Step 1: `fderiv (fderiv g) x eⱼ eⱼ = fderiv (y ↦ fderiv g y eⱼ) x eⱼ`.
    let g : (Fin n → ℝ) → ℝ := fun y => gradient' u y i
    have hg_c2 : ContDiff ℝ 2 g := gradient_c2_of_c3 u i hu
    have hg_fderiv_diff : DifferentiableAt ℝ (fderiv ℝ g) x := by
      have : ContDiff ℝ 1 (fderiv ℝ g) := hg_c2.fderiv_right (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)
      exact this.differentiable (by norm_num) x
    have h_apply :
        fderiv ℝ (fun y => (fderiv ℝ g y) eⱼ) x eⱼ =
          fderiv ℝ (fderiv ℝ g) x eⱼ eⱼ := by
      have h :=
        congrArg (fun L : (Fin n → ℝ) →L[ℝ] ℝ => L eⱼ)
          (fderiv_clm_apply_const (fderiv ℝ g) eⱼ x hg_fderiv_diff)
      simpa only [ContinuousLinearMap.flip_apply] using h

    -- Step 2: pointwise `fderiv g y eⱼ = D²u(y)(eⱼ)(eᵢ)`.
    have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
    have hu_diff : Differentiable ℝ u := hu2.differentiable (by decide)
    have hg_eq : g = fun y => fderiv ℝ u y eᵢ := by
      ext y
      exact gradient_eq_fderiv i (hu_diff y)
    have h_pointwise : (fun y => fderiv ℝ g y eⱼ) = fun y => fderiv ℝ (fderiv ℝ u) y eⱼ eᵢ := by
      ext y
      have h1diff : DifferentiableAt ℝ (fderiv ℝ u) y := differentiableAt_fderiv_of_contDiff3 u hu y
      have h_fderiv : fderiv ℝ g y = (fderiv ℝ (fderiv ℝ u) y).flip eᵢ := by
        simpa [hg_eq, g] using (fderiv_clm_apply_const (fderiv ℝ u) eᵢ y h1diff)
      simp [h_fderiv, ContinuousLinearMap.flip_apply]

    -- Step 3: differentiate `y ↦ D²u(y)(eⱼ)(eᵢ)` in direction `eⱼ`.
    rw [← h_apply]
    rw [h_pointwise]
    simpa [eᵢ, eⱼ] using (fderiv_fderiv_fderiv_apply_const u hu x eⱼ eⱼ eᵢ)

  rw [hL, h_rhs_iter, hR]
  calc fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x eᵢ eⱼ eⱼ
      = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x eⱼ eᵢ eⱼ := third_deriv_symm_12 u hu x eᵢ eⱼ eⱼ
    _ = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x eⱼ eⱼ eᵢ := third_deriv_symm_23 u hu x eⱼ eᵢ eⱼ

/-- Commutation of the O-U generator `L = Δ - x·∇` with partial derivatives: for `C³` functions `u`,
`∂ᵢ(Lu) = L(∂ᵢu) - ∂ᵢu`.

`∂ᵢ` commutes with `Δ` because third mixed partials commute (`gradient_iteratedFDeriv2_comm`),
and the product rule gives `∂ᵢ(xⱼ ∂ⱼu) = δᵢⱼ ∂ⱼu + xⱼ ∂ⱼ∂ᵢu` (`gradient_coord_mul`,
`gradient_gradient_symm`); summing over `j` yields the extra `-∂ᵢu`. -/
lemma gradient_ouGenerator_comm {n : ℕ} (u : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (i : Fin n)
    (hu : ContDiff ℝ 3 u) :
    gradient' (ouGenerator u) x i = ouGenerator (fun y => gradient' u y i) x - gradient' u x i := by
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have hu_diff : Differentiable ℝ u := hu2.differentiable (by decide)
  have h_grad_i_c2 : ContDiff ℝ 2 (fun y => gradient' u y i) := gradient_c2_of_c3 u i hu
  -- ouGenerator u x = ∑ⱼ (∂ⱼⱼu - xⱼ∂ⱼu)
  unfold ouGenerator
  have h_diff_each : ∀ j, DifferentiableAt ℝ (fun y => iteratedFDeriv ℝ 2 u y
      ![Pi.single j 1, Pi.single j 1] - y j * gradient' u y j) x := fun j => by
    apply DifferentiableAt.sub
    · exact (contDiff_iteratedFDeriv2_apply u j hu).differentiable (by norm_num) x
    · apply DifferentiableAt.mul
      · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).differentiableAt
      · exact (gradient_c2_of_c3 u j hu).differentiable (by decide) x
  rw [gradient_finset_sum Finset.univ _ x i (fun j _ => h_diff_each j)]
  -- ouGenerator (∂ᵢu) x - ∂ᵢu x = ∑ⱼ (∂ⱼⱼ(∂ᵢu) - xⱼ∂ⱼ(∂ᵢu)) - ∂ᵢu x
  -- For each j: gradient' (∂ⱼⱼu - xⱼ∂ⱼu) x i = ∂ⱼⱼ(∂ᵢu) - xⱼ∂ⱼ(∂ᵢu) - δᵢⱼ∂ⱼu
  have h_summand : ∀ j, gradient' (fun y => iteratedFDeriv ℝ 2 u y ![Pi.single j 1, Pi.single j 1] -
      y j * gradient' u y j) x i =
      iteratedFDeriv ℝ 2 (fun y => gradient' u y i) x ![Pi.single j 1, Pi.single j 1] -
      x j * gradient' (fun y => gradient' u y i) x j -
      (if i = j then gradient' u x j else 0) := fun j => by
    have h_iter_diff : DifferentiableAt ℝ (fun y => iteratedFDeriv ℝ 2 u y
        ![Pi.single j 1, Pi.single j 1]) x :=
      (contDiff_iteratedFDeriv2_apply u j hu).differentiable (by norm_num) x
    have h_prod_diff : DifferentiableAt ℝ (fun y => y j * gradient' u y j) x := by
      apply DifferentiableAt.mul
      · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).differentiableAt
      · exact (gradient_c2_of_c3 u j hu).differentiable (by decide) x
    rw [gradient_sub' _ _ x i h_iter_diff h_prod_diff]
    -- Third-derivative symmetry: `∂ᵢ∂ⱼⱼu = ∂ⱼⱼ∂ᵢu`
    rw [gradient_iteratedFDeriv2_comm u x i j hu]
    -- Product rule for `xⱼ ∂ⱼu`
    rw [gradient_coord_mul (fun y => gradient' u y j) x i j
        ((gradient_c2_of_c3 u j hu).differentiable (by decide) x)]
    -- Mixed-partial symmetry: `∂ᵢ∂ⱼu = ∂ⱼ∂ᵢu`
    rw [gradient_gradient_symm u x i j hu2]
    ring
  simp_rw [h_summand]
  -- Sum: ∑ⱼ (∂ⱼⱼ(∂ᵢu) - xⱼ∂ⱼ(∂ᵢu) - δᵢⱼ∂ⱼu)
  --        = ∑ⱼ (∂ⱼⱼ(∂ᵢu) - xⱼ∂ⱼ(∂ᵢu)) - ∑ⱼ δᵢⱼ∂ⱼu
  --        = ouGenerator(∂ᵢu) x - ∂ᵢu x  (since ∑ⱼ δᵢⱼ∂ⱼu = ∂ᵢu)
  rw [Finset.sum_sub_distrib]
  congr 1
  -- The δᵢⱼ sum: ∑ⱼ (if i = j then ∂ⱼu else 0) = ∂ᵢu
  simp_rw [show ∀ j : Fin n, (i = j) = (j = i) from fun j => propext eq_comm]
  rw [Finset.sum_ite_eq' Finset.univ i (fun j => gradient' u x j)]
  simp only [Finset.mem_univ, ↓reduceIte]

/-- Time and space derivatives commute along the O-U semigroup: for `t > 0`,
`d/dt ∂ᵢ(P_t f)(x) = ∂ᵢ(L P_t f)(x)`, i.e.
`deriv (fun s => eGrad (ornsteinUhlenbeckEuc n s f) x i) t =
  eGrad (ouGeneratorEuc (ornsteinUhlenbeckEuc n t f)) x i`,
for `C⁴` functions `f` with values in `[0, 1]` whose derivatives up to order four grow at most
polynomially.

Proof: by the gradient formula `∂ᵢ(P_s f) = e^{-s} P_s(∂ᵢf)` (`gradient_ornsteinUhlenbeck'`) the
left side is the derivative of `s ↦ e^{-s} P_s(∂ᵢf)(x)`, which `hasDerivAt_rho_mul_ou` computes as
`e^{-t} (L P_t(∂ᵢf) - P_t(∂ᵢf))(x)`. On the right, the commutation identity
`gradient_ouGenerator_comm` gives `∂ᵢ(L P_t f) = L(∂ᵢ P_t f) - ∂ᵢ P_t f`, and the gradient formula
together with linearity of `L` turns this into the same expression. -/
lemma eGrad_ornsteinUhlenbeckEuc_deriv_eq_eGrad_ouGenerator {n : ℕ} (f : GaussianSpaceEuc n → ℝ)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hf_smooth : ContDiff ℝ 4 f)
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖eGrad f y i‖ ≤ C * (1 + ‖y.ofLp‖^m))
    (hf_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j y, ‖eGrad (fun z => eGrad f z i) y j‖ ≤ C * (1 + ‖y.ofLp‖^m))
    (hf_third_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j k y, ‖eGrad (fun z => eGrad (fun w => eGrad f w i) z j) y k‖ ≤ C * (1 + ‖y.ofLp‖^m))
    (hf_fourth_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j k l y, ‖eGrad (fun z => eGrad (fun w => eGrad (fun v => eGrad f v i) w j) z k) y l‖ ≤
        C * (1 + ‖y.ofLp‖^m))
    (t : ℝ) (ht : 0 < t) (x : GaussianSpaceEuc n) (i : Fin n) :
    deriv (fun s => eGrad (ornsteinUhlenbeckEuc n s f) x i) t =
      eGrad (ouGeneratorEuc (ornsteinUhlenbeckEuc n t f)) x i := by

  -- Transfer to coordinate model
  let g : (Fin n → ℝ) → ℝ := fun y => f (WithLp.toLp 2 y)
  let xc := x.ofLp

  have hg : ∀ y, 0 ≤ g y ∧ g y ≤ 1 := fun y => hf_range (WithLp.toLp 2 y)
  have hg_smooth : ContDiff ℝ 4 g := hf_smooth.comp PiLp.contDiff_toLp

  obtain ⟨C1, m1, hC1, hm1, hg_grad⟩ := hf_grad_growth
  have hg_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ j y, ‖gradient' g y j‖ ≤ C * (1 + ‖y‖^m) :=
    ⟨C1, m1, hC1, hm1, fun j y => hg_grad j (WithLp.toLp 2 y)⟩

  obtain ⟨C2, m2, hC2, hm2, hg_hess⟩ := hf_hess_growth
  have hg_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ j k y, ‖gradient' (gradient' g · j) y k‖ ≤ C * (1 + ‖y‖^m) :=
    ⟨C2, m2, hC2, hm2, fun j k y => hg_hess j k (WithLp.toLp 2 y)⟩

  obtain ⟨C3, m3, hC3, hm3, hg_third⟩ := hf_third_growth
  have hg_third_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ j k l y, ‖gradient' (gradient' (gradient' g · j) · k) y l‖ ≤ C * (1 + ‖y‖^m) :=
    ⟨C3, m3, hC3, hm3, fun j k l y => hg_third j k l (WithLp.toLp 2 y)⟩

  -- The gradient formula `∂ᵢ(P_s g) = e^{-s} P_s(∂ᵢg)`, with `ρ s = e^{-s}` and `g_i = ∂ᵢg`

  set ρ := fun s => Real.exp (-s) with hρ_def
  set g_i := fun y => gradient' g y i with hg_i_def

  -- `g_i` is `C³` because `g` is `C⁴`
  have hg_i_smooth : ContDiff ℝ 3 g_i := by
    have h14 : (1 : WithTop ℕ∞) + 3 ≤ 4 := by norm_num
    have h_fderiv_c3 : ContDiff ℝ 3 (fderiv ℝ g) := hg_smooth.fderiv_right h14
    have hg_c2' : ContDiff ℝ 2 g := hg_smooth.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4)
    have h_g_i_eq : g_i = fun y => fderiv ℝ g y (Pi.single i 1) := by
      ext y
      simp only [g_i]
      exact gradient'_apply_eq_fderiv_pi_single' g hg_c2' y i
    rw [h_g_i_eq]
    exact h_fderiv_c3.clm_apply contDiff_const

  -- `g_i` is not bounded by 1 but grows polynomially, so the polynomial-growth O-U lemmas apply


  -- The gradient formula `∂ᵢ(P_s g)(xc) = e^{-s} P_s(g_i)(xc)` for `s > 0`
  have hg_c2 : ContDiff ℝ 2 g := hg_smooth.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4)
  have h_grad_formula : ∀ s, 0 < s → gradient' (ornsteinUhlenbeck' n s g) xc i =
      ρ s * ornsteinUhlenbeck' n s g_i xc := fun s hs => by
    have := gradient_ornsteinUhlenbeck' g s xc hg hs hg_c2 hg_grad_growth i
    simp only [hρ_def, hg_i_def]
    rw [this]
    -- The noise parameters agree: `exp(-s)² = exp(-2s)`
    congr 2
    simp only
    ext z
    congr 1
    ext j
    congr 1
    have h_exp_sq : Real.exp (-s) ^ 2 = Real.exp (-2 * s) := by
      rw [sq, ← Real.exp_add]; ring_nf
    rw [h_exp_sq]

  -- The LHS is the derivative of eGrad (P_s f) x i = gradient' (P_s g) xc i
  have h_lhs_eq : (fun s => eGrad (ornsteinUhlenbeckEuc n s f) x i) =
      fun s => gradient' (ornsteinUhlenbeck' n s g) xc i := by
    ext s; simp only [eGrad, ornsteinUhlenbeckEuc, g, xc]


  -- `ρ' = -ρ`
  have hρ_deriv : HasDerivAt ρ (-ρ t) t := by
    simp only [hρ_def]
    have : HasDerivAt (fun s => Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
      Real.hasDerivAt_exp (-t) |>.comp t (hasDerivAt_neg t)
    simp at this; exact this


  -- Polynomial growth of `g_i` and of its derivatives up to order three
  have hg_i_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ y, ‖g_i y‖ ≤ C * (1 + ‖y‖^m) :=
    ⟨C1, m1, hC1, hm1, fun y => hg_grad i (WithLp.toLp 2 y)⟩

  have hg_i_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ j y, ‖gradient' g_i y j‖ ≤ C * (1 + ‖y‖^m) := by
    refine ⟨C2, m2, hC2, hm2, fun j y => ?_⟩
    simp only [g_i]
    exact hg_hess i j (WithLp.toLp 2 y)

  have hg_i_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ j k y, ‖gradient' (gradient' g_i · j) y k‖ ≤ C * (1 + ‖y‖^m) := by
    refine ⟨C3, m3, hC3, hm3, fun j k y => ?_⟩
    simp only [g_i]
    exact hg_third i j k (WithLp.toLp 2 y)

  obtain ⟨C4, m4, hC4, hm4, hg_fourth⟩ := hf_fourth_growth
  have hg_i_third_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ j k l y, ‖gradient' (gradient' (gradient' g_i · j) · k) y l‖ ≤ C * (1 + ‖y‖^m) := by
    refine ⟨C4, m4, hC4, hm4, fun j k l y => ?_⟩
    simp only [g_i]
    exact hg_fourth i j k l (WithLp.toLp 2 y)

  -- Left side, by the gradient formula and `hasDerivAt_rho_mul_ou`:
  -- LHS = deriv (fun s => eGrad (P_s f) x i) t
  --     = deriv (fun s => ρ(s) * P_s(g_i)(xc)) t  (by gradient' formula)
  --     = ρ(t) * (L_h - h(xc))  where h = P_t(g_i) and L_h is the generator

  set h := ornsteinUhlenbeck' n t g_i with hh_def
  set L_h := -∑ j, xc j * gradient' h xc j + ∑ j, gradient' (gradient' h · j) xc j with hL_h_def

  have h_hasDerivAt_product : HasDerivAt (fun s => ρ s * ornsteinUhlenbeck' n s g_i xc)
      (ρ t * (L_h - h xc)) t :=
    hasDerivAt_rho_mul_ou g_i t xc ht hg_i_smooth hg_i_growth hg_i_grad_growth
      hg_i_hess_growth hg_i_third_growth

  have h_lhs_eq_product : ∀ᶠ s in nhds t, eGrad (ornsteinUhlenbeckEuc n s f) x i =
      ρ s * ornsteinUhlenbeck' n s g_i xc := by
    filter_upwards [eventually_gt_nhds ht] with s hs
    simp only [eGrad, ornsteinUhlenbeckEuc, g, xc, g_i]
    exact h_grad_formula s hs

  have h_lhs : deriv (fun s => eGrad (ornsteinUhlenbeckEuc n s f) x i) t =
      ρ t * (L_h - h xc) := by
    have h_eventuallyEq : (fun s => eGrad (ornsteinUhlenbeckEuc n s f) x i) =ᶠ[nhds t]
        (fun s => ρ s * ornsteinUhlenbeck' n s g_i xc) := h_lhs_eq_product
    rw [h_eventuallyEq.deriv_eq]
    exact h_hasDerivAt_product.deriv

  -- Right side:
  -- RHS = eGrad (ouGeneratorEuc (P_t f)) x i
  -- By the commutation identity ∂ᵢ(Lg) = L(∂ᵢg) - ∂ᵢg:
  -- RHS = L(∂ᵢ(P_t f)) x - ∂ᵢ(P_t f) x
  --     = L(ρ(t) * P_t(g_i)) x - ρ(t) * P_t(g_i) x
  --     = ρ(t) * L(P_t(g_i)) x - ρ(t) * P_t(g_i) x    (L is linear in constants)
  --     = ρ(t) * (L_h - h x)

  have h_grad_at_t : eGrad (ornsteinUhlenbeckEuc n t f) x i = ρ t * h xc := by
    simp only [eGrad, ornsteinUhlenbeckEuc, g, xc, h, hg_i_def]
    exact h_grad_formula t ht

  rw [h_lhs]


  -- Pass to the coordinate model: `u = P_t f` corresponds to `P_t_g = P_t g`

  set u := ornsteinUhlenbeckEuc n t f with hu_def
  set P_t_g := ornsteinUhlenbeck' n t g with hP_t_g_def

  have h_eGrad_ouGen : eGrad (ouGeneratorEuc u) x i = gradient' (ouGenerator P_t_g) xc i := by
    simp only [eGrad, ouGeneratorEuc, hu_def, ornsteinUhlenbeckEuc, hP_t_g_def, g, xc]

  rw [h_eGrad_ouGen]

  -- Commutation identity `gradient_ouGenerator_comm`, which needs `P_t g` to be `C³`
  have hP_t_g_smooth : ContDiff ℝ 3 P_t_g := by
    simp only [hP_t_g_def]
    -- Each gradient component of `P_t g` is `C²`, hence `P_t g` is `C³`:
    -- 1. gradient' g · j is C^3 for each j (since g is C^4)
    -- 2. P_t(gradient' g · j) is C^2 by ornsteinUhlenbeck'_contDiff
    -- 3. gradient' (P_t g) x j = ρ * P_t(gradient' g · j) x by gradient' formula
    -- 4. Product with constant ρ is still C^2, so P_t g is C^3.

    have hg_c3 : ContDiff ℝ 3 g := hg_smooth.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 4)
    have hg_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ y, ‖g y‖ ≤ C * (1 + ‖y‖^m) := by
      use 1, 0
      constructor; linarith
      constructor; linarith
      intro y
      have hgy := hg y
      rw [Real.norm_eq_abs, abs_of_nonneg hgy.1]
      calc g y ≤ 1 := hgy.2
        _ ≤ 1 + 1 := by linarith
        _ = 1 * (1 + ‖y‖^(0 : ℝ)) := by simp [Real.rpow_zero]
    have hPtg_c2 : ContDiff ℝ 2 (ornsteinUhlenbeck' n t g) :=
      ornsteinUhlenbeck'_contDiff g t hg_c3 hg_growth hg_grad_growth hg_hess_growth

    have h_grad_comp_c2 : ∀ j : Fin n, ContDiff ℝ 2 (fun y => gradient' (ornsteinUhlenbeck' n t g) y j) := by
      intro j
      have hgj_smooth : ContDiff ℝ 3 (fun y => gradient' g y j) := by
        have h14 : (1 : WithTop ℕ∞) + 3 ≤ 4 := by norm_num
        have h_fderiv_c3 : ContDiff ℝ 3 (fderiv ℝ g) := hg_smooth.fderiv_right h14
        have h_eq : (fun y => gradient' g y j) = fun y => fderiv ℝ g y (Pi.single j 1) := by
          ext y
          have hg_c2 : ContDiff ℝ 2 g := hg_smooth.of_le (by norm_num)
          exact gradient'_apply_eq_fderiv_pi_single' g hg_c2 y j
        rw [h_eq]
        exact h_fderiv_c3.clm_apply contDiff_const
      have hgj_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ y, ‖gradient' g y j‖ ≤ C * (1 + ‖y‖^m) := by
        obtain ⟨C, m, hC, hm, hbd⟩ := hg_grad_growth
        exact ⟨C, m, hC, hm, fun y => hbd j y⟩
      have hgj_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
          ∀ k y, ‖gradient' (fun z => gradient' g z j) y k‖ ≤ C * (1 + ‖y‖^m) := by
        obtain ⟨C, m, hC, hm, hbd⟩ := hg_hess_growth
        exact ⟨C, m, hC, hm, fun k y => hbd j k y⟩
      have hgj_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
          ∀ k l y, ‖gradient' (fun z => gradient' (fun w => gradient' g w j) z k) y l‖ ≤ C * (1 + ‖y‖^m) := by
        obtain ⟨C, m, hC, hm, hbd⟩ := hg_third_growth
        exact ⟨C, m, hC, hm, fun k l y => hbd j k l y⟩
      have hPtgj_c2 : ContDiff ℝ 2 (ornsteinUhlenbeck' n t (fun y => gradient' g y j)) :=
        ornsteinUhlenbeck'_contDiff (fun y => gradient' g y j) t hgj_smooth hgj_growth hgj_grad_growth hgj_hess_growth
      have hgj_c2 : ContDiff ℝ 2 (fun y => gradient' g y j) := hgj_smooth.of_le (by norm_num)
      have h_grad_eq : (fun y => gradient' (ornsteinUhlenbeck' n t g) y j) =
          fun y => ρ t * ornsteinUhlenbeck' n t (fun z => gradient' g z j) y := by
        ext y
        have hg_c2' : ContDiff ℝ 2 g := hg_smooth.of_le (by norm_num)
        have h_grad := gradient_ornsteinUhlenbeck' g t y hg ht hg_c2' hg_grad_growth j
        rw [h_grad]
        simp only [hρ_def, ornsteinUhlenbeck', gaussianNoiseOp]
        -- The noise parameters agree: `exp(-2t) = ((exp t)⁻¹)²`
        congr 2
        ext z
        congr 1
        rw [sq, ← Real.exp_add]
        ring_nf
      rw [h_grad_eq]
      exact contDiff_const.mul hPtgj_c2

    have h23 : (2 : WithTop ℕ∞) + 1 = 3 := by norm_num
    rw [← h23, contDiff_succ_iff_fderiv]
    constructor
    · -- differentiability
      exact hPtg_c2.differentiable (by decide : (2 : WithTop ℕ∞) ≠ 0)
    constructor
    · -- the analyticity clause is vacuous at order `2`
      intro h_eq
      exact (WithTop.natCast_ne_top 2 h_eq).elim
    · -- `fderiv (P_t g)` is `C²`
      have hPtg_c1 : ContDiff ℝ 1 (ornsteinUhlenbeck' n t g) := hPtg_c2.of_le (by norm_num)
      -- Write fderiv (P_t g) x = ∑ j, gradient' (P_t g) x j • proj j; each coefficient
      -- x ↦ gradient' (P_t g) x j is C^2, so the CLM-valued function x ↦ fderiv (P_t g) x is C^2.
      have h_fderiv_eq : ∀ x, fderiv ℝ (ornsteinUhlenbeck' n t g) x =
          ∑ j : Fin n, (gradient' (ornsteinUhlenbeck' n t g) x j) • (ContinuousLinearMap.proj j) := by
        intro x
        ext v
        have hPtg_diff : DifferentiableAt ℝ (ornsteinUhlenbeck' n t g) x :=
          hPtg_c2.differentiable (by decide : (2 : WithTop ℕ∞) ≠ 0) |>.differentiableAt
        rw [← inner_gradient'_eq_fderiv (ornsteinUhlenbeck' n t g) hPtg_c1 x v]
        simp only [_root_.sum_apply, smul_apply,
          ContinuousLinearMap.proj_apply, smul_eq_mul]
      have h_eq_fn : fderiv ℝ (ornsteinUhlenbeck' n t g) =
          fun x => ∑ j : Fin n, (gradient' (ornsteinUhlenbeck' n t g) x j) • (ContinuousLinearMap.proj j) := by
        funext x; exact h_fderiv_eq x
      rw [h_eq_fn]
      apply ContDiff.sum
      intro j _
      apply ContDiff.smul (h_grad_comp_c2 j) contDiff_const

  have h_comm := gradient_ouGenerator_comm P_t_g xc i hP_t_g_smooth

  rw [h_comm]

  have h_grad_P_t_g_at_xc : gradient' P_t_g xc i = ρ t * h xc := by
    simp only [hP_t_g_def, hh_def]
    exact h_grad_formula t ht

  have h_grad_P_t_g_fun : (fun y => gradient' P_t_g y i) = (fun y => ρ t * h y) := by
    ext y
    simp only [hP_t_g_def, hh_def]
    have hg_c2 : ContDiff ℝ 2 g := hg_smooth.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4)
    have := gradient_ornsteinUhlenbeck' g t y hg ht hg_c2 hg_grad_growth i
    simp only [hg_i_def] at this ⊢
    rw [this]
    congr 2
    simp only
    ext z
    congr 1
    ext j
    congr 1
    -- `√(1 - exp(-t)²) = √(1 - exp(-2t))`
    have h_exp_sq : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by
      rw [sq, ← Real.exp_add]; ring_nf
    rw [h_exp_sq]

  -- Linearity: `L(ρ t · h) = ρ t · L h`
  have hh_smooth : ContDiff ℝ 2 h := by
    simp only [hh_def]
    apply ornsteinUhlenbeck'_contDiff
    · exact hg_i_smooth
    · exact hg_i_growth
    · exact hg_i_grad_growth
    · exact hg_i_hess_growth

  have h_ouGen_smul : ouGenerator (fun y => ρ t * h y) xc = ρ t * ouGenerator h xc :=
    BakryLedouxFSubsolution.ouGenerator_const_smul (ρ t) h xc hh_smooth

  have h_ouGen_h_eq_L_h : ouGenerator h xc = L_h := by
    simp only [ouGenerator, hL_h_def]
    -- ouGenerator h xc = ∑ j, (∂_jj h xc - xc j * ∂_j h xc)
    -- L_h = -∑ j, xc j * ∂_j h xc + ∑ j, ∂_jj h xc
    rw [Finset.sum_sub_distrib]
    have hkey : ∀ j : Fin n, iteratedFDeriv ℝ 2 h xc ![Pi.single j 1, Pi.single j 1] =
        gradient' (fun y => gradient' h y j) xc j := by
      intro j
      let e_j : Fin n → ℝ := Pi.single j 1
      have h_grad_c1 : ContDiff ℝ 1 (fun y => gradient' h y j) :=
        contDiff_one_gradient_component j hh_smooth
      have h_outer := gradient'_components_agree (fun y => gradient' h y j) h_grad_c1 xc j
      have h_inner : ∀ y, gradient' h y j = fderiv ℝ h y e_j :=
        fun y => gradient'_eq_fderiv_single h hh_smooth y j
      have h_iter : iteratedFDeriv ℝ 2 h xc ![e_j, e_j] =
          fderiv ℝ (fderiv ℝ h) xc e_j e_j := by
        rw [iteratedFDeriv_two_apply]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [h_iter, h_outer]
      have h_func_eq : (fun y => gradient' h y j) = (fun y => fderiv ℝ h y e_j) :=
        funext h_inner
      rw [h_func_eq]
      have h_fderiv_diff : Differentiable ℝ (fderiv ℝ h) :=
        (hh_smooth.fderiv_right (m := 1) le_rfl).differentiable (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
      have h_const_diff : DifferentiableAt ℝ (fun _ : Fin n → ℝ => e_j) xc :=
        differentiableAt_const _
      rw [fderiv_clm_apply (h_fderiv_diff xc) h_const_diff]
      -- Since fderiv of constant = 0, first term vanishes
      -- flip F a b = F b a, so (fderiv (fderiv h) xc).flip e_j e_j = (fderiv (fderiv h) xc) e_j e_j
      have h_fderiv_const : fderiv ℝ (fun _ : Fin n → ℝ => e_j) xc = 0 := by
        have := fderiv_const (𝕜 := ℝ) (E := Fin n → ℝ) e_j
        exact congr_fun this xc
      simp only [e_j, h_fderiv_const, ContinuousLinearMap.comp_zero, zero_add,
        ContinuousLinearMap.flip_apply]
    simp_rw [hkey]
    ring

  rw [h_grad_P_t_g_fun, h_ouGen_smul, h_ouGen_h_eq_L_h, h_grad_P_t_g_at_xc]
  ring

/-- For `t > 0`, `s ↦ ∂ᵢ(P_s f)(x)` has derivative `∂ᵢ(L P_t f)(x)` at `t`, for `C⁴` functions `f`
with values in `[0, 1]` whose derivatives up to order four grow at most polynomially. The value
comes from `eGrad_ornsteinUhlenbeckEuc_deriv_eq_eGrad_ouGenerator`, differentiability from
`eGrad_ornsteinUhlenbeckEuc_differentiableAt`. -/
lemma eGrad_ornsteinUhlenbeckEuc_hasDerivAt {n : ℕ} (f : GaussianSpaceEuc n → ℝ)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hf_smooth : ContDiff ℝ 4 f)
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖eGrad f y i‖ ≤ C * (1 + ‖y.ofLp‖^m))
    (hf_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j y, ‖eGrad (fun z => eGrad f z i) y j‖ ≤ C * (1 + ‖y.ofLp‖^m))
    (hf_third_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j k y, ‖eGrad (fun z => eGrad (fun w => eGrad f w i) z j) y k‖ ≤ C * (1 + ‖y.ofLp‖^m))
    (hf_fourth_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j k l y, ‖eGrad (fun z => eGrad (fun w => eGrad (fun v => eGrad f v i) w j) z k) y l‖ ≤
        C * (1 + ‖y.ofLp‖^m))
    (t : ℝ) (ht : 0 < t) (x : GaussianSpaceEuc n) (i : Fin n) :
    HasDerivAt (fun s => eGrad (ornsteinUhlenbeckEuc n s f) x i)
      (eGrad (ouGeneratorEuc (ornsteinUhlenbeckEuc n t f)) x i) t := by
  have h_deriv_eq := eGrad_ornsteinUhlenbeckEuc_deriv_eq_eGrad_ouGenerator f hf_range hf_smooth
    hf_grad_growth hf_hess_growth hf_third_growth hf_fourth_growth t ht x i
  have h_diff : DifferentiableAt ℝ (fun s => eGrad (ornsteinUhlenbeckEuc n s f) x i) t :=
    eGrad_ornsteinUhlenbeckEuc_differentiableAt f hf_range hf_smooth
      hf_grad_growth hf_hess_growth t ht x i
  have h_hasDerivAt := hasDerivAt_deriv_iff.mpr h_diff
  rw [h_deriv_eq] at h_hasDerivAt
  exact h_hasDerivAt

/-- For `t > 0`, `s ↦ ∑ᵢ (∂ᵢ P_s f(x))²` has derivative `2 ∑ᵢ ∂ᵢu(x) · ∂ᵢ(Lu)(x)` at `t`, where
`u = P_t f`, under the hypotheses of `eGrad_ornsteinUhlenbeckEuc_hasDerivAt`. -/
lemma eGradNormSq_ornsteinUhlenbeckEuc_hasDerivAt {n : ℕ} (f : GaussianSpaceEuc n → ℝ)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hf_smooth : ContDiff ℝ 4 f)
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖eGrad f y i‖ ≤ C * (1 + ‖y.ofLp‖^m))
    (hf_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j y, ‖eGrad (fun z => eGrad f z i) y j‖ ≤ C * (1 + ‖y.ofLp‖^m))
    (hf_third_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j k y, ‖eGrad (fun z => eGrad (fun w => eGrad f w i) z j) y k‖ ≤ C * (1 + ‖y.ofLp‖^m))
    (hf_fourth_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j k l y, ‖eGrad (fun z => eGrad (fun w => eGrad (fun v => eGrad f v i) w j) z k) y l‖ ≤
        C * (1 + ‖y.ofLp‖^m))
    (t : ℝ) (ht : 0 < t) (x : GaussianSpaceEuc n) :
    let u := ornsteinUhlenbeckEuc n t f
    HasDerivAt (fun s => ∑ i : Fin n, (eGrad (ornsteinUhlenbeckEuc n s f) x i)^2)
      (2 * ∑ i : Fin n, eGrad u x i * eGrad (ouGeneratorEuc u) x i) t := by
  intro u
  have h_eGrad_deriv : ∀ i : Fin n, HasDerivAt (fun s => eGrad (ornsteinUhlenbeckEuc n s f) x i)
      (eGrad (ouGeneratorEuc u) x i) t := fun i =>
    eGrad_ornsteinUhlenbeckEuc_hasDerivAt f hf_range hf_smooth hf_grad_growth hf_hess_growth
      hf_third_growth hf_fourth_growth t ht x i
  -- Derivative of (∂ᵢu_s)² is 2 * (∂ᵢu) * d/dt(∂ᵢu_s) by chain rule
  have h_sq_deriv : ∀ i : Fin n, HasDerivAt (fun s => (eGrad (ornsteinUhlenbeckEuc n s f) x i)^2)
      (2 * eGrad u x i * eGrad (ouGeneratorEuc u) x i) t := fun i => by
    let g_i : ℝ → ℝ := fun s => eGrad (ornsteinUhlenbeckEuc n s f) x i
    have h_mul : HasDerivAt (fun s => g_i s * g_i s)
        ((eGrad (ouGeneratorEuc u) x i) * eGrad u x i +
         eGrad u x i * (eGrad (ouGeneratorEuc u) x i)) t :=
      (h_eGrad_deriv i).mul (h_eGrad_deriv i)
    have h_eq : (fun s => g_i s * g_i s) = (fun s => (eGrad (ornsteinUhlenbeckEuc n s f) x i)^2) := by
      ext s; simp only [g_i, sq]
    rw [← h_eq]
    simp only [g_i, u] at h_mul ⊢
    convert h_mul using 1
    ring
  have h_sum_deriv : HasDerivAt (fun s => ∑ i : Fin n, (eGrad (ornsteinUhlenbeckEuc n s f) x i)^2)
      (∑ i : Fin n, 2 * eGrad u x i * eGrad (ouGeneratorEuc u) x i) t := by
    have := HasDerivAt.sum (u := Finset.univ) (fun i _ => h_sq_deriv i)
    exact this.congr_of_eventuallyEq (by
      filter_upwards with s
      symm
      rw [Finset.sum_apply])
  convert h_sum_deriv using 1
  rw [Finset.mul_sum]
  congr 1; ext i; ring

/-- For `t > 0`, `s ↦ P_s f(x)` has derivative `L(P_t f)(x)` at `t`, for `C³` functions `f` with
values in `[0, 1]` whose derivatives up to order three grow at most polynomially. -/
lemma ornsteinUhlenbeckEuc_hasDerivAt {n : ℕ} (f : GaussianSpaceEuc n → ℝ)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hf_smooth : ContDiff ℝ 3 f)
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖eGrad f y i‖ ≤ C * (1 + ‖y.ofLp‖^m))
    (hf_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j y, ‖eGrad (fun z => eGrad f z i) y j‖ ≤ C * (1 + ‖y.ofLp‖^m))
    (hf_third_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j k y, ‖eGrad (fun z => eGrad (fun w => eGrad f w i) z j) y k‖ ≤ C * (1 + ‖y.ofLp‖^m))
    (t : ℝ) (ht : 0 < t) (x : GaussianSpaceEuc n) :
    HasDerivAt (fun s => ornsteinUhlenbeckEuc n s f x)
      (ouGeneratorEuc (ornsteinUhlenbeckEuc n t f) x) t := by
  let g : (Fin n → ℝ) → ℝ := fun y => f (WithLp.toLp 2 y)
  have hg : ∀ y, 0 ≤ g y ∧ g y ≤ 1 := fun y => hf_range (WithLp.toLp 2 y)
  have hg_smooth : ContDiff ℝ 3 g := hf_smooth.comp PiLp.contDiff_toLp
  have hg_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' g y i‖ ≤ C * (1 + ‖y‖^m) := by
    obtain ⟨C1, m1, hC1, hm1, hg_grad⟩ := hf_grad_growth
    exact ⟨C1, m1, hC1, hm1, fun i y => hg_grad i (WithLp.toLp 2 y)⟩
  have h_hasDerivAt_integral := ornsteinUhlenbeck'_hasDerivAt_t g t x.ofLp hg ht hg_smooth hg_grad_growth
  have h_diff : DifferentiableAt ℝ (fun s => ornsteinUhlenbeck' n s g x.ofLp) t :=
    h_hasDerivAt_integral.differentiableAt
  have h_hasDerivAt_deriv : HasDerivAt (fun s => ornsteinUhlenbeck' n s g x.ofLp)
      (deriv (fun s => ornsteinUhlenbeck' n s g x.ofLp) t) t :=
    hasDerivAt_deriv_iff.mpr h_diff
  have h_deriv_eq := ornsteinUhlenbeckEuc_deriv_eq_generator f hf_range hf_smooth
    hf_grad_growth hf_hess_growth hf_third_growth t ht x
  simp only [ornsteinUhlenbeckEuc] at h_deriv_eq ⊢
  convert h_hasDerivAt_deriv using 1
  exact h_deriv_eq.symm

/-- Pointwise time derivative of the Bobkov integrand. Let `f` be `C⁵` with values in `(0, 1)` and
derivatives up to order four of polynomial growth, `t > 0`, and `u = P_t f`. Then
`G(s) = √(I(P_s f(x))² + |∇P_s f(x)|²)`, with `I` the Gaussian isoperimetric profile, has
derivative `bobkovVelocity f t x / √(I(u x)² + |∇u(x)|²)` at `t` (the statement writes the
division as multiplication by `weight`).

Proof: the derivatives of `P_s f(x)` (`ornsteinUhlenbeckEuc_deriv_eq_generator`), of `I(P_s f(x))`
(chain rule with `gaussianIsoProfile_hasDerivAt`) and of `|∇P_s f(x)|²`
(`eGrad_ornsteinUhlenbeckEuc_deriv_eq_eGrad_ouGenerator`) combine through the chain rule for the
square root, whose argument is positive because `I(u x) > 0`. -/
lemma bobkovIntegrand_hasDerivAt {n : ℕ} (f : GaussianSpaceEuc n → ℝ)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hf_interior : ∀ x, 0 < f x ∧ f x < 1)
    (hf_smooth : ContDiff ℝ 5 f)
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖eGrad f y i‖ ≤ C * (1 + ‖y.ofLp‖^m))
    (hf_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j y, ‖eGrad (fun z => eGrad f z i) y j‖ ≤ C * (1 + ‖y.ofLp‖^m))
    (hf_third_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j k y, ‖eGrad (fun z => eGrad (fun w => eGrad f w i) z j) y k‖ ≤ C * (1 + ‖y.ofLp‖^m))
    (hf_fourth_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j k l y, ‖eGrad (fun z => eGrad (fun w => eGrad (fun v => eGrad f v i) w j) z k) y l‖ ≤
        C * (1 + ‖y.ofLp‖^m))
    (t : ℝ) (ht : 0 < t) (x : GaussianSpaceEuc n) :
    let G : ℝ → ℝ := fun s =>
      Real.sqrt ((gaussianIsoProfile (ornsteinUhlenbeckEuc n s f x))^2 +
        (eGradNorm (ornsteinUhlenbeckEuc n s f) x)^2)
    let u := ornsteinUhlenbeckEuc n t f
    let weight :=
      let I := gaussianIsoProfile (u x)
      let gradNorm := eGradNorm u x
      if I^2 + gradNorm^2 > 0 then 1 / Real.sqrt (I^2 + gradNorm^2) else 0
    HasDerivAt G (bobkovVelocity f t x * weight) t := by
  intro G u weight

  -- Step 1: Interior bounds for u_t
  have hu_interior : 0 < u x ∧ u x < 1 := by
    simp only [u, ornsteinUhlenbeckEuc]
    set g : (Fin n → ℝ) → ℝ := fun y => f (WithLp.toLp 2 y) with hg_def
    have hg_pos : ∀ y, 0 < g y := fun y => (hf_interior (WithLp.toLp 2 y)).1
    have hg_lt : ∀ y, g y < 1 := fun y => (hf_interior (WithLp.toLp 2 y)).2
    have hg_nonneg : ∀ y, 0 ≤ g y := fun y => le_of_lt (hg_pos y)
    have hg_le : ∀ y, g y ≤ 1 := fun y => le_of_lt (hg_lt y)
    have hg_meas : Measurable g :=
      hf_smooth.continuous.measurable.comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.continuous.measurable
    exact ⟨ornsteinUhlenbeck'_pos hg_pos hg_le hg_meas,
           ornsteinUhlenbeck'_lt_one hg_lt hg_nonneg hg_meas⟩

  -- Step 2: Denominator is strictly positive
  have hu_mem : u x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hu_interior.1, hu_interior.2⟩
  have hI_pos : gaussianIsoProfile (u x) > 0 := gaussianIsoProfile_pos hu_mem
  have hdenom_pos : (gaussianIsoProfile (u x))^2 + (eGradNorm u x)^2 > 0 := by
    have hI_sq_pos : (gaussianIsoProfile (u x))^2 > 0 := sq_pos_of_pos hI_pos
    have hgrad_sq_nn : 0 ≤ (eGradNorm u x)^2 := sq_nonneg _
    linarith

  -- Step 3: Weight simplification
  have h_weight_eq : weight = 1 / Real.sqrt ((gaussianIsoProfile (u x))^2 + (eGradNorm u x)^2) := by
    simp [weight, hdenom_pos]

  -- Step 4: Construct the HasDerivAt for the inner function H(s) = I(u_s x)² + |∇u_s x|²
  let u_s : ℝ → ℝ := fun s => ornsteinUhlenbeckEuc n s f x
  let I_s : ℝ → ℝ := fun s => gaussianIsoProfile (u_s s)
  let gradNorm_sq_s : ℝ → ℝ := fun s => (eGradNorm (ornsteinUhlenbeckEuc n s f) x)^2
  let H : ℝ → ℝ := fun s => (I_s s)^2 + gradNorm_sq_s s

  -- Substep 4a: HasDerivAt for u_s at t
  have hu_deriv : HasDerivAt u_s (ouGeneratorEuc u x) t := by
    -- `ornsteinUhlenbeckEuc_deriv_eq_generator` gives the value of the derivative;
    -- differentiability comes from `ornsteinUhlenbeck'_hasDerivAt_t`
    have hf_smooth3 : ContDiff ℝ 3 f := hf_smooth.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 5)
    have h_deriv_eq := ornsteinUhlenbeckEuc_deriv_eq_generator f hf_range hf_smooth3
      hf_grad_growth hf_hess_growth hf_third_growth t ht x
    -- Transfer to coordinate model
    let g : (Fin n → ℝ) → ℝ := fun y => f (WithLp.toLp 2 y)
    have hg : ∀ y, 0 ≤ g y ∧ g y ≤ 1 := fun y => hf_range (WithLp.toLp 2 y)
    have hg_smooth : ContDiff ℝ 3 g := hf_smooth3.comp PiLp.contDiff_toLp
    obtain ⟨C1, m1, hC1, hm1, hg_grad⟩ := hf_grad_growth
    have hg_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' g y i‖ ≤ C * (1 + ‖y‖^m) :=
      ⟨C1, m1, hC1, hm1, fun i y => hg_grad i (WithLp.toLp 2 y)⟩
    have h_hasDerivAt_integral :=
      ornsteinUhlenbeck'_hasDerivAt_t g t x.ofLp hg ht hg_smooth hg_grad_growth
    have h_diff : DifferentiableAt ℝ (fun s => ornsteinUhlenbeck' n s g x.ofLp) t :=
      h_hasDerivAt_integral.differentiableAt
    have h_hasDerivAt_deriv : HasDerivAt (fun s => ornsteinUhlenbeck' n s g x.ofLp)
        (deriv (fun s => ornsteinUhlenbeck' n s g x.ofLp) t) t :=
      hasDerivAt_deriv_iff.mpr h_diff
    -- `ornsteinUhlenbeckEuc` is `ornsteinUhlenbeck'` in coordinates, by definition
    have h_eq_ou : ∀ s, u_s s = ornsteinUhlenbeck' n s g x.ofLp := fun s => rfl
    simp only [u_s] at h_eq_ou ⊢
    convert h_hasDerivAt_deriv using 1
    · funext s
      exact h_eq_ou s
    · exact h_deriv_eq.symm

  -- Substep 4b: HasDerivAt for I_s² at t
  -- Chain rule: d/dt I(u_t)² = 2 · I(u_t) · I'(u_t) · u'_t = 2 · I · (-v) · Lu
  have hI_deriv : HasDerivAt I_s (-stdNormalQuantile (u x) * ouGeneratorEuc u x) t := by
    have hI_at_u : HasDerivAt gaussianIsoProfile (-stdNormalQuantile (u x)) (u x) :=
      gaussianIsoProfile_hasDerivAt hu_mem
    exact hI_at_u.comp t hu_deriv

  have hIsq_deriv : HasDerivAt (fun s => (I_s s)^2)
      (2 * (gaussianIsoProfile (u x)) * (-stdNormalQuantile (u x) * ouGeneratorEuc u x)) t := by
    have h_mul : HasDerivAt (fun s => I_s s * I_s s)
        ((-stdNormalQuantile (u x) * ouGeneratorEuc u x) * I_s t +
         I_s t * (-stdNormalQuantile (u x) * ouGeneratorEuc u x)) t := hI_deriv.mul hI_deriv
    have h_eq : (fun s => I_s s * I_s s) = (fun s => (I_s s)^2) := by ext s; ring
    rw [← h_eq]
    simp only [I_s, u_s, u] at h_mul ⊢
    convert h_mul using 1
    ring

  -- Substep 4c: HasDerivAt for gradNorm_sq_s = ∑ᵢ (∂ᵢu_s)² at t
  -- This uses the commutation lemma eGrad_ornsteinUhlenbeckEuc_deriv_eq_eGrad_ouGenerator
  have hgradNorm_sq_deriv : HasDerivAt gradNorm_sq_s
      (2 * ∑ i : Fin n, eGrad u x i * eGrad (ouGeneratorEuc u) x i) t := by
    -- eGradNorm u x = √(∑ i, (eGrad u x i)^2), so eGradNorm^2 = ∑ i, (eGrad u x i)^2 when nonneg
    have h_gradNorm_eq : gradNorm_sq_s = fun s => ∑ i : Fin n, (eGrad (ornsteinUhlenbeckEuc n s f) x i)^2 := by
      ext s
      simp only [gradNorm_sq_s, eGradNorm, sq]
      have h_sum_nonneg : 0 ≤ ∑ i : Fin n, eGrad (ornsteinUhlenbeckEuc n s f) x i *
          eGrad (ornsteinUhlenbeckEuc n s f) x i := by
        apply Finset.sum_nonneg
        intro i _
        exact mul_self_nonneg _
      have h_sqrt_mul_self : Real.sqrt (∑ i : Fin n, eGrad (ornsteinUhlenbeckEuc n s f) x i *
          eGrad (ornsteinUhlenbeckEuc n s f) x i) *
          Real.sqrt (∑ i : Fin n, eGrad (ornsteinUhlenbeckEuc n s f) x i *
          eGrad (ornsteinUhlenbeckEuc n s f) x i) =
          ∑ i : Fin n, eGrad (ornsteinUhlenbeckEuc n s f) x i *
          eGrad (ornsteinUhlenbeckEuc n s f) x i :=
        Real.mul_self_sqrt h_sum_nonneg
      exact h_sqrt_mul_self
    rw [h_gradNorm_eq]

    -- Each `s ↦ ∂ᵢu_s(x)` has derivative `∂ᵢ(Lu)(x)`
    have hf_smooth4 : ContDiff ℝ 4 f := hf_smooth.of_le (by norm_num : (4 : WithTop ℕ∞) ≤ 5)
    have h_eGrad_deriv : ∀ i : Fin n, HasDerivAt (fun s => eGrad (ornsteinUhlenbeckEuc n s f) x i)
        (eGrad (ouGeneratorEuc u) x i) t := fun i => by
      have h_deriv_eq := eGrad_ornsteinUhlenbeckEuc_deriv_eq_eGrad_ouGenerator f hf_range hf_smooth4
        hf_grad_growth hf_hess_growth hf_third_growth hf_fourth_growth t ht x i

      have h_diff : DifferentiableAt ℝ (fun s => eGrad (ornsteinUhlenbeckEuc n s f) x i) t :=
        eGrad_ornsteinUhlenbeckEuc_differentiableAt f hf_range hf_smooth4
          hf_grad_growth hf_hess_growth t ht x i

      have h_hasDerivAt : HasDerivAt (fun s => eGrad (ornsteinUhlenbeckEuc n s f) x i)
          (deriv (fun s => eGrad (ornsteinUhlenbeckEuc n s f) x i) t) t :=
        hasDerivAt_deriv_iff.mpr h_diff

      rw [h_deriv_eq] at h_hasDerivAt
      exact h_hasDerivAt

    -- The derivative of `(∂ᵢu_s)²` is `2 · ∂ᵢu · d/dt(∂ᵢu_s)`
    have h_sq_deriv : ∀ i : Fin n, HasDerivAt (fun s => (eGrad (ornsteinUhlenbeckEuc n s f) x i)^2)
        (2 * eGrad u x i * eGrad (ouGeneratorEuc u) x i) t := fun i => by
      let g_i : ℝ → ℝ := fun s => eGrad (ornsteinUhlenbeckEuc n s f) x i
      have h_mul : HasDerivAt (fun s => g_i s * g_i s)
          ((eGrad (ouGeneratorEuc u) x i) * eGrad u x i +
           eGrad u x i * (eGrad (ouGeneratorEuc u) x i)) t :=
        (h_eGrad_deriv i).mul (h_eGrad_deriv i)
      have h_eq : (fun s => g_i s * g_i s) = (fun s => (eGrad (ornsteinUhlenbeckEuc n s f) x i)^2) := by
        ext s; simp only [g_i, sq]
      rw [← h_eq]
      simp only [g_i, u] at h_mul ⊢
      convert h_mul using 1
      ring

    have h_sum_deriv : HasDerivAt (fun s => ∑ i : Fin n, (eGrad (ornsteinUhlenbeckEuc n s f) x i)^2)
        (∑ i : Fin n, 2 * eGrad u x i * eGrad (ouGeneratorEuc u) x i) t := by
      have := HasDerivAt.sum (u := Finset.univ) (fun i _ => h_sq_deriv i)
      exact this.congr_of_eventuallyEq (by
        filter_upwards with s
        symm
        rw [Finset.sum_apply])

    convert h_sum_deriv using 1
    rw [Finset.mul_sum]
    congr 1
    ext i
    ring

  -- Substep 4d: HasDerivAt for H(s) = I² + |∇u|² at t
  have hH_deriv : HasDerivAt H
      (2 * gaussianIsoProfile (u x) * (-stdNormalQuantile (u x) * ouGeneratorEuc u x) +
       2 * ∑ i : Fin n, eGrad u x i * eGrad (ouGeneratorEuc u) x i) t := by
    have h_eq : H = fun s => (I_s s)^2 + gradNorm_sq_s s := rfl
    rw [h_eq]
    exact hIsq_deriv.add hgradNorm_sq_deriv

  -- Substep 4e: Apply sqrt chain rule
  -- G(s) = √H(s), so G'(t) = H'(t) / (2√H(t))
  have hdenom_ne : H t ≠ 0 := ne_of_gt hdenom_pos

  have hG_deriv : HasDerivAt G
      ((2 * gaussianIsoProfile (u x) * (-stdNormalQuantile (u x) * ouGeneratorEuc u x) +
        2 * ∑ i : Fin n, eGrad u x i * eGrad (ouGeneratorEuc u) x i) /
       (2 * Real.sqrt (H t))) t := by
    have hG_eq : G = fun s => Real.sqrt (H s) := by
      ext s
      simp only [G, H, I_s, u_s, gradNorm_sq_s, eGradNorm, sq]
    rw [hG_eq]
    exact hH_deriv.sqrt hdenom_ne

  -- Substep 4f: Simplify to match bobkovVelocity * weight
  -- The numerator: 2 * I * (-v) * Lu + 2 * Σᵢ (∂ᵢu)(∂ᵢLu)
  --              = 2 * (I * (-v) * Lu + Σᵢ (∂ᵢu)(∂ᵢLu))
  --              = 2 * bobkovVelocity f t x
  -- The denominator: 2 * √(I² + |∇u|²)
  -- So G'(t) = bobkovVelocity f t x / √(I² + |∇u|²) = bobkovVelocity f t x * weight

  -- `H t = I(u x)² + |∇u(x)|²`
  have hH_t_eq : H t = (gaussianIsoProfile (u x))^2 + (eGradNorm u x)^2 := by
    simp only [H, I_s, u_s, gradNorm_sq_s, u]

  have h_deriv_simp : (2 * gaussianIsoProfile (u x) * (-stdNormalQuantile (u x) * ouGeneratorEuc u x) +
        2 * ∑ i : Fin n, eGrad u x i * eGrad (ouGeneratorEuc u) x i) /
       (2 * Real.sqrt (H t)) =
      (gaussianIsoProfile (u x) * (-stdNormalQuantile (u x)) * ouGeneratorEuc u x +
        ∑ i : Fin n, eGrad u x i * eGrad (ouGeneratorEuc u) x i) /
       Real.sqrt ((gaussianIsoProfile (u x))^2 + (eGradNorm u x)^2) := by
    rw [hH_t_eq]
    have h_sqrt_pos : 0 < Real.sqrt ((gaussianIsoProfile (u x))^2 + (eGradNorm u x)^2) :=
      Real.sqrt_pos.mpr hdenom_pos
    have h_two_ne : (2 : ℝ) ≠ 0 := two_ne_zero
    have h_sqrt_ne : Real.sqrt ((gaussianIsoProfile (u x))^2 + (eGradNorm u x)^2) ≠ 0 :=
      ne_of_gt h_sqrt_pos
    field_simp [h_sqrt_ne, h_two_ne]

  -- By definition, `bobkovVelocity f t x = I(u x) (-Φ⁻¹(u x)) Lu(x) + ∑ᵢ ∂ᵢu(x) ∂ᵢ(Lu)(x)`
  have h_vel_eq : bobkovVelocity f t x =
      gaussianIsoProfile (u x) * (-stdNormalQuantile (u x)) * ouGeneratorEuc u x +
        ∑ i : Fin n, eGrad u x i * eGrad (ouGeneratorEuc u) x i := rfl

  rw [h_weight_eq, h_vel_eq]
  convert hG_deriv using 1
  rw [h_deriv_simp]
  have h_sqrt_ne : Real.sqrt ((gaussianIsoProfile (u x))^2 + (eGradNorm u x)^2) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hdenom_pos)
  field_simp [h_sqrt_ne]


end Gaussian
