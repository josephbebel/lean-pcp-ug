import Gaussian.Isoperimetry.Euclidean.Space
import Gaussian.Isoperimetry.Bobkov.FunctionalInequality
import Gaussian.Calculus.Gradient.Bridge
import Gaussian.OU.Differentiation.Block
import Gaussian.Calculus.IteratedFDeriv
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Bochner's identity and the curvature bound for the Ornstein–Uhlenbeck semigroup

Hessian, Laplacian and third partial derivatives in the Euclidean model, their relation to
iterated Fréchet derivatives, and Bochner's identity `Γ₂(f) = |Hess f|² + Γ(f)`
(`carreduChamp2Euc_eq_hessNormSq_add_gamma`), whence the Bakry–Émery curvature condition
`CD(1, ∞)`: `Γ₂(f) ≥ Γ(f)`. The file also bounds the Hessian entries and third partials by
the norms of the iterated Fréchet derivatives and conversely (`eHess_le_iteratedFDeriv_norm`,
`iteratedFDeriv_2_le_n_mul_max_eHess`, `eThirdDeriv_le_iteratedFDeriv_norm`), and bounds the
Hessian of `Γf = |∇f|²` (`eHess_carreduChampSelf_bound`).
-/

open Finset

namespace Gaussian
open ForMathlib

open BigOperators Real _root_.MeasureTheory

variable {n r : ℕ}

open Classical

-- Typeclass search for `OrderTop (WithTop ℕ∞)` is unreliable here (it can require
-- a less transparent definitional equality check). We install it explicitly for this file.
noncomputable local instance : OrderTop (WithTop ℕ∞) := WithTop.instOrderTop

-- Order facts in `WithTop ℕ∞`, proved by reducing to `ℕ∞`: `decide` directly on `WithTop ℕ∞`
-- can fail under `propDecidable`.
lemma withTopNatInf_two_le_three : (2 : WithTop ℕ∞) ≤ 3 := by
  exact
    (WithTop.coe_le_coe (a := (3 : ℕ∞)) (b := (2 : ℕ∞))).2 (by decide)

lemma withTopNatInf_zero_lt_one : (0 : WithTop ℕ∞) < 1 := by
  exact
    (WithTop.coe_lt_coe (a := (1 : ℕ∞)) (b := (0 : ℕ∞))).2 (by norm_num)

lemma withTopNatInf_two_lt_three : (2 : WithTop ℕ∞) < 3 := by
  exact
    (WithTop.coe_lt_coe (a := (3 : ℕ∞)) (b := (2 : ℕ∞))).2 (by decide)

/-! #### Curvature bound (CD(1,∞) condition)

We prove the CD(1,∞) condition for Gaussian space: Γ₂(f) ≥ Γ(f).

It follows from Bochner's identity Γ₂(f) = |Hess f|²_F + |∇f|², where the squared Frobenius
norm |Hess f|²_F = Σᵢⱼ (∂²f/∂xᵢ∂xⱼ)² is nonnegative.

The proof is a direct computation:
1. Define the Hessian entries ∂²f/∂xᵢ∂xⱼ
2. Compute L(|∇f|²) using the product rule for the Laplacian
3. Compute ⟨∇f, ∇(Lf)⟩ using the gradient of Lf
4. Combine to get Γ₂(f) = |Hess f|² + |∇f|²
-/

/-- The `(i, j)` Hessian entry `∂ⱼ(∂ᵢf)(x)`: the derivative in the `j`-th coordinate of the
`i`-th partial derivative of `f`, computed in the coordinate model `Fin n → ℝ`. -/
noncomputable def eHess {n : ℕ} (f : GaussianSpaceEuc n → ℝ) (x : GaussianSpaceEuc n)
    (i j : Fin n) : ℝ :=
  let g : (Fin n → ℝ) → ℝ := fun y => f (WithLp.toLp 2 y)
  let coords := x.ofLp
  fderiv ℝ (fun t => gradient' g (Function.update coords j t) i) (coords j) 1

/-- Frobenius norm squared of the Hessian: |Hess f|²_F = Σᵢⱼ (∂²f/∂xᵢ∂xⱼ)². -/
noncomputable def eHessNormSq {n : ℕ} (f : GaussianSpaceEuc n → ℝ) (x : GaussianSpaceEuc n) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, (eHess f x i j)^2

/-- The Laplacian of f: Δf = Σᵢ ∂²f/∂xᵢ². -/
noncomputable def eLaplacian {n : ℕ} (f : GaussianSpaceEuc n → ℝ) (x : GaussianSpaceEuc n) : ℝ :=
  ∑ i : Fin n, eHess f x i i

/-- The gradient of `|∇f|²` is twice the Hessian applied to `∇f`: for a `C²` function `f`,
`∂ₖ(Σᵢ (∂ᵢf)²) = 2 Σᵢ (∂ᵢf)(∂ᵢₖf)`. -/
lemma eGrad_carreduChampSelf {n : ℕ} (f : GaussianSpaceEuc n → ℝ)
    (hf : ContDiff ℝ 2 f) (x : GaussianSpaceEuc n) (k : Fin n) :
    eGrad (carreduChampSelfEuc f) x k = 2 * ∑ i : Fin n, eGrad f x i * eHess f x i k := by
  -- By chain rule: ∂ₖ(Σᵢ (∂ᵢf)²) = Σᵢ 2(∂ᵢf)(∂ᵢₖf)
  simp only [carreduChampSelfEuc, carreduChampEuc, eGrad, eHess]
  let g : (Fin n → ℝ) → ℝ := fun y => f (WithLp.toLp 2 y)
  let coords := x.ofLp
  have hg : ContDiff ℝ 2 g := hf.comp PiLp.contDiff_toLp
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have h_grad_eq : ∀ y i, gradient' g y i = fderiv ℝ g y (Pi.single i 1) :=
    fun y i => gradient'_apply_eq_fderiv_pi_single g y (hg1.differentiable_one.differentiableAt) i
  conv_lhs => simp only [← show g = (fun y => f (WithLp.toLp 2 y)) from rfl]
  conv_rhs => simp only [← show g = (fun y => f (WithLp.toLp 2 y)) from rfl]
  simp only [h_grad_eq]
  simp only [gradient']
  have hfderiv_g : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  have h_grad_diff : ∀ i, Differentiable ℝ (fun y => (fderiv ℝ g y) (Pi.single i 1)) := fun i => by
    have h1 : Differentiable ℝ (fderiv ℝ g) := hfderiv_g.differentiable (by simp)
    exact h1.clm_apply (differentiable_const _)
  have h_comp_diff : ∀ i, Differentiable ℝ (fun t => (fderiv ℝ g (Function.update coords k t)) (Pi.single i 1)) := fun i => by
    have h1 : Differentiable ℝ (fun t => Function.update coords k t) := fun t =>
      (hasFDerivAt_update coords t).differentiableAt
    exact (h_grad_diff i).comp h1
  have h_sq_diff : ∀ i, Differentiable ℝ (fun t => ((fderiv ℝ g (Function.update coords k t)) (Pi.single i 1))^2) := fun i =>
    (h_comp_diff i).pow 2
  have h_sum_diff : Differentiable ℝ (fun t => ∑ i : Fin n, ((fderiv ℝ g (Function.update coords k t)) (Pi.single i 1))^2) :=
    Differentiable.fun_sum (fun i _ => h_sq_diff i)
  have h_fderiv_sum : fderiv ℝ (fun t => ∑ i : Fin n, ((fderiv ℝ g (Function.update coords k t)) (Pi.single i 1))^2) (coords k) =
      ∑ i : Fin n, fderiv ℝ (fun t => ((fderiv ℝ g (Function.update coords k t)) (Pi.single i 1))^2) (coords k) := by
    rw [fderiv_fun_sum (fun i _ => (h_sq_diff i).differentiableAt)]
  -- `d/dt (h t)² = 2 h(t) h'(t)`
  have h_fderiv_sq : ∀ i, fderiv ℝ (fun t => ((fderiv ℝ g (Function.update coords k t)) (Pi.single i 1))^2) (coords k) =
      (2 : ℝ) • ((fderiv ℝ g coords) (Pi.single i 1) • fderiv ℝ (fun t => (fderiv ℝ g (Function.update coords k t)) (Pi.single i 1)) (coords k)) := by
    intro i
    have h_at : DifferentiableAt ℝ (fun t => (fderiv ℝ g (Function.update coords k t)) (Pi.single i 1)) (coords k) :=
      (h_comp_diff i).differentiableAt
    rw [fderiv_fun_pow 2 h_at]
    simp only [pow_one, Nat.add_one_sub_one]
    have h_update_self : Function.update coords k (coords k) = coords := Function.update_eq_self k coords
    rw [h_update_self]
    rw [smul_smul]
    ring_nf
  simp_rw [Function.comp_def, ← sq]
  rw [h_fderiv_sum]
  simp only [h_fderiv_sq, _root_.sum_apply, smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]

/-- The third partial derivative `∂ₖ(∂ⱼ(∂ᵢf))(x)`: the derivative in the `k`-th coordinate of
the Hessian entry `eHess f · i j`, computed in the coordinate model `Fin n → ℝ`. -/
noncomputable def eThirdDeriv {n : ℕ} (f : GaussianSpaceEuc n → ℝ) (x : GaussianSpaceEuc n)
    (i j k : Fin n) : ℝ :=
  let g : (Fin n → ℝ) → ℝ := fun y => f (WithLp.toLp 2 y)
  let coords := x.ofLp
  -- The Hessian entry (i,j) as a function of y, differentiated in direction k
  fderiv ℝ (fun t => fderiv ℝ (fun s => gradient' g (Function.update (Function.update coords k t) j s) i)
    ((Function.update coords k t) j) 1) (coords k) 1

/-- For differentiable `g`, `gradient' g y i = fderiv ℝ g y eᵢ` with `eᵢ = Pi.single i 1`. -/
lemma gradient_apply_eq_fderiv {n : ℕ} (g : (Fin n → ℝ) → ℝ) (hg : Differentiable ℝ g)
    (y : Fin n → ℝ) (i : Fin n) :
    gradient' g y i = fderiv ℝ g y (Pi.single i 1) :=
  gradient_eq_fderiv i (hg y)

/-- For a `C²` function `g`, the nested gradient/update form of `∂ⱼ∂ᵢ g` is the second Fréchet
derivative on unit vectors:
`fderiv (fun t => gradient' g (update coords j t) i) (coords j) 1 = fderiv²g coords eⱼ eᵢ`,
where `eₘ = Pi.single m 1`. -/
lemma nested_gradient_eq_fderiv2 {n : ℕ} (g : (Fin n → ℝ) → ℝ) (hg : ContDiff ℝ 2 g)
    (coords : Fin n → ℝ) (i j : Fin n) :
    fderiv ℝ (fun t => gradient' g (Function.update coords j t) i) (coords j) 1 =
      fderiv ℝ (fderiv ℝ g) coords (Pi.single j 1) (Pi.single i 1) := by
  have hg_diff : Differentiable ℝ g := hg.differentiable (by decide)
  have h_fderiv_diff : Differentiable ℝ (fderiv ℝ g) := by
    have hcont : ContDiff ℝ 1 (fderiv ℝ g) :=
      hg.fderiv_right (m := 1) (by norm_cast)
    exact hcont.differentiable_one
  have h_grad_eq : ∀ y, gradient' g y i = fderiv ℝ g y (Pi.single i 1) :=
    fun y => gradient_eq_fderiv i (hg_diff y)
  simp_rw [h_grad_eq]
  -- Chain rule for `fderiv ℝ g ∘ update coords j`
  have h_update_diff : DifferentiableAt ℝ (fun t => Function.update coords j t) (coords j) :=
    (hasFDerivAt_update coords (coords j)).differentiableAt
  have h_fderiv_g_diff : DifferentiableAt ℝ (fderiv ℝ g) coords := h_fderiv_diff coords
  have h_update_eq : Function.update coords j (coords j) = coords := Function.update_eq_self j coords
  have h_comp_diff : DifferentiableAt ℝ (fun t => fderiv ℝ g (Function.update coords j t)) (coords j) := by
    rw [← h_update_eq] at h_fderiv_g_diff
    exact h_fderiv_g_diff.comp (coords j) h_update_diff
  have h_chain : fderiv ℝ (fun t => fderiv ℝ g (Function.update coords j t)) (coords j) =
      fderiv ℝ (fderiv ℝ g) coords ∘L fderiv ℝ (fun t => Function.update coords j t) (coords j) := by
    have h1 : HasFDerivAt (fun t => Function.update coords j t)
        (fderiv ℝ (fun t => Function.update coords j t) (coords j)) (coords j) :=
      h_update_diff.hasFDerivAt
    have h2 : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) coords) coords :=
      h_fderiv_g_diff.hasFDerivAt
    have h_comp : HasFDerivAt (fderiv ℝ g ∘ (fun t => Function.update coords j t))
        (fderiv ℝ (fderiv ℝ g) coords ∘L fderiv ℝ (fun t => Function.update coords j t) (coords j)) (coords j) := by
      apply HasFDerivAt.comp (coords j)
      · simp only [Function.update_eq_self]; exact h2
      · exact h1
    exact h_comp.fderiv
  -- The derivative of `update coords j` sends `1` to `eⱼ`
  have h_update_fderiv : fderiv ℝ (fun t => Function.update coords j t) (coords j) 1 = Pi.single j 1 := by
    rw [fderiv_update coords (coords j)]
    ext m; simp only [ContinuousLinearMap.pi_apply, Pi.single_apply]
    split_ifs with hm <;> simp only [ContinuousLinearMap.id_apply, zero_apply]
  -- `fderiv_clm_apply`: the direction `eᵢ` is constant, so only the `flip` term survives
  have h_fderiv_clm : fderiv ℝ (fun t => (fderiv ℝ g (Function.update coords j t)) (Pi.single i 1)) (coords j) =
      (fderiv ℝ g (Function.update coords j (coords j))).comp (fderiv ℝ (fun _ => Pi.single i 1) (coords j)) +
        (fderiv ℝ (fun t => fderiv ℝ g (Function.update coords j t)) (coords j)).flip (Pi.single i 1) := by
    exact fderiv_clm_apply h_comp_diff (differentiableAt_const _)
  rw [h_fderiv_clm]
  have h_const_fderiv : fderiv ℝ (fun _ : ℝ => (Pi.single i 1 : Fin n → ℝ)) (coords j) = 0 := by
    have : (fun _ : ℝ => (Pi.single i 1 : Fin n → ℝ)) = Function.const ℝ (Pi.single i 1) := rfl
    rw [this, fderiv_const]; rfl
  simp only [h_const_fderiv, ContinuousLinearMap.comp_zero, zero_add, h_update_eq,
    ContinuousLinearMap.flip_apply, h_chain, ContinuousLinearMap.coe_comp,
    Function.comp_apply, h_update_fderiv]

/-- For a `C³` function `f`, `eThirdDeriv f x i j k` equals the third iterated derivative
`iteratedFDeriv ℝ 3 g x.ofLp ![eₖ, eⱼ, eᵢ]`, where `g = f ∘ toLp` and `eₘ = Pi.single m 1`. -/
lemma eThirdDeriv_eq_iteratedFDeriv {n : ℕ} (f : GaussianSpaceEuc n → ℝ)
    (hf : ContDiff ℝ 3 f) (x : GaussianSpaceEuc n) (i j k : Fin n) :
    eThirdDeriv f x i j k =
      iteratedFDeriv ℝ 3 (fun y => f (WithLp.toLp 2 y)) x.ofLp
        ![Pi.single k 1, Pi.single j 1, Pi.single i 1] := by
  -- Express `iteratedFDeriv 3` as nested `fderiv` (`iteratedFDeriv_three_apply`)
  let g : (Fin n → ℝ) → ℝ := fun y => f (WithLp.toLp 2 y)
  let coords := x.ofLp
  have hg : ContDiff ℝ 3 g := hf.comp PiLp.contDiff_toLp
  have hg2 : ContDiff ℝ 2 g := hg.of_le (by simpa using withTopNatInf_two_le_three)
  have hg_diff : Differentiable ℝ g := hg2.differentiable (by decide)
  have h_fderiv_diff : ContDiff ℝ 2 (fderiv ℝ g) := hg.fderiv_right le_rfl
  rw [iteratedFDeriv_three_apply]
  simp only [eThirdDeriv]
  -- The inner part equals `fderiv²g (update coords k t) eⱼ eᵢ` by `nested_gradient_eq_fderiv2`
  have h_inner : ∀ t, fderiv ℝ (fun s => gradient' g (Function.update (Function.update coords k t) j s) i)
      ((Function.update coords k t) j) 1 =
      fderiv ℝ (fderiv ℝ g) (Function.update coords k t) (Pi.single j 1) (Pi.single i 1) := fun t => by
    exact nested_gradient_eq_fderiv2 g hg2 (Function.update coords k t) i j
  have h_fun_eq : (fun t => fderiv ℝ (fun s => gradient' g (Function.update (Function.update coords k t) j s) i)
      ((Function.update coords k t) j) 1) =
      (fun t => fderiv ℝ (fderiv ℝ g) (Function.update coords k t) (Pi.single j 1) (Pi.single i 1)) := by
    ext t; exact h_inner t
  rw [h_fun_eq]
  -- Outer derivative: `t ↦ D²g(update coords k t) eⱼ eᵢ` is evaluation at `(eⱼ, eᵢ)`
  -- composed with `D²g ∘ update coords k`; apply the chain rule.
  have h_fderiv2_diff : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ g)) := h_fderiv_diff.fderiv_right le_rfl
  have h_update_eq : Function.update coords k (coords k) = coords := Function.update_eq_self k coords
  have h_update_diff : DifferentiableAt ℝ (fun t => Function.update coords k t) (coords k) :=
    (hasFDerivAt_update coords (coords k)).differentiableAt
  have h_fderiv2_g_diff : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ g)) coords :=
    h_fderiv2_diff.differentiable (by simp) coords
  have h_comp_diff : DifferentiableAt ℝ (fun t => fderiv ℝ (fderiv ℝ g) (Function.update coords k t)) (coords k) := by
    have h_eq : (fun t => fderiv ℝ (fderiv ℝ g) (Function.update coords k t)) =
        fderiv ℝ (fderiv ℝ g) ∘ (fun t => Function.update coords k t) := rfl
    rw [h_eq]
    exact (h_fderiv2_diff.differentiable (by simp) _).comp (coords k) h_update_diff
  have h_chain : fderiv ℝ (fun t => fderiv ℝ (fderiv ℝ g) (Function.update coords k t)) (coords k) =
      fderiv ℝ (fderiv ℝ (fderiv ℝ g)) coords ∘L fderiv ℝ (fun t => Function.update coords k t) (coords k) := by
    have h_eq : (fun t => fderiv ℝ (fderiv ℝ g) (Function.update coords k t)) =
        fderiv ℝ (fderiv ℝ g) ∘ (fun t => Function.update coords k t) := rfl
    rw [h_eq, fderiv_comp _ (h_fderiv2_diff.differentiable (by simp) _) h_update_diff, h_update_eq]
  have h_update_fderiv : fderiv ℝ (fun t => Function.update coords k t) (coords k) 1 = Pi.single k 1 := by
    rw [fderiv_update coords (coords k)]
    ext m; simp only [ContinuousLinearMap.pi_apply, Pi.single_apply]
    split_ifs with hm <;> simp only [ContinuousLinearMap.id_apply, zero_apply]
  have h_clm_diff1 : DifferentiableAt ℝ (fun t => (fderiv ℝ (fderiv ℝ g) (Function.update coords k t)) (Pi.single j 1)) (coords k) :=
    h_comp_diff.clm_apply (differentiableAt_const _)
  have h_clm_diff2 : DifferentiableAt ℝ (fun t => ((fderiv ℝ (fderiv ℝ g) (Function.update coords k t)) (Pi.single j 1)) (Pi.single i 1)) (coords k) :=
    h_clm_diff1.clm_apply (differentiableAt_const _)
  -- `fderiv_clm_apply` for each of the two arguments
  have h_fderiv_clm1 : fderiv ℝ (fun t => (fderiv ℝ (fderiv ℝ g) (Function.update coords k t)) (Pi.single j 1)) (coords k) =
      (fderiv ℝ (fderiv ℝ g) (Function.update coords k (coords k))).comp (fderiv ℝ (fun _ => Pi.single j 1) (coords k)) +
        (fderiv ℝ (fun t => fderiv ℝ (fderiv ℝ g) (Function.update coords k t)) (coords k)).flip (Pi.single j 1) := by
    exact fderiv_clm_apply h_comp_diff (differentiableAt_const _)
  have h_const_fderiv1 : fderiv ℝ (fun _ : ℝ => (Pi.single j 1 : Fin n → ℝ)) (coords k) = 0 := by
    have : (fun _ : ℝ => (Pi.single j 1 : Fin n → ℝ)) = Function.const ℝ (Pi.single j 1) := rfl
    rw [this, fderiv_const]; rfl
  simp only [h_const_fderiv1, ContinuousLinearMap.comp_zero, zero_add, h_update_eq] at h_fderiv_clm1
  have h_fderiv_clm2 : fderiv ℝ (fun t => ((fderiv ℝ (fderiv ℝ g) (Function.update coords k t)) (Pi.single j 1)) (Pi.single i 1)) (coords k) =
      ((fderiv ℝ (fderiv ℝ g) coords) (Pi.single j 1)).comp (fderiv ℝ (fun _ => Pi.single i 1) (coords k)) +
        (fderiv ℝ (fun t => (fderiv ℝ (fderiv ℝ g) (Function.update coords k t)) (Pi.single j 1)) (coords k)).flip (Pi.single i 1) := by
    have h_clm := fderiv_clm_apply h_clm_diff1 (differentiableAt_const (x := coords k) (Pi.single i 1))
    conv at h_clm => rhs; lhs; lhs; rw [h_update_eq]
    exact h_clm
  have h_const_fderiv2 : fderiv ℝ (fun _ : ℝ => (Pi.single i 1 : Fin n → ℝ)) (coords k) = 0 := by
    have : (fun _ : ℝ => (Pi.single i 1 : Fin n → ℝ)) = Function.const ℝ (Pi.single i 1) := rfl
    rw [this, fderiv_const]; rfl
  simp only [h_const_fderiv2, ContinuousLinearMap.comp_zero, zero_add] at h_fderiv_clm2
  rw [h_fderiv_clm2, h_fderiv_clm1]
  simp only [ContinuousLinearMap.flip_apply, h_chain, ContinuousLinearMap.coe_comp, Function.comp_apply, h_update_fderiv]
  rfl

/-- For a `C²` function `f`, `eHess f x i j` equals `iteratedFDeriv ℝ 2 g x.ofLp ![eⱼ, eᵢ]`,
where `g = f ∘ toLp` and `eₘ = Pi.single m 1`. -/
lemma eHess_eq_iteratedFDeriv {n : ℕ} (f : GaussianSpaceEuc n → ℝ)
    (hf : ContDiff ℝ 2 f) (x : GaussianSpaceEuc n) (i j : Fin n) :
    eHess f x i j =
      iteratedFDeriv ℝ 2 (fun y => f (WithLp.toLp 2 y)) x.ofLp
        ![Pi.single j 1, Pi.single i 1] := by
  let g : (Fin n → ℝ) → ℝ := fun y => f (WithLp.toLp 2 y)
  let coords := x.ofLp
  have hg : ContDiff ℝ 2 g := hf.comp PiLp.contDiff_toLp
  have h1 :
      eHess f x i j =
        fderiv ℝ (fderiv ℝ g) coords (Pi.single j 1) (Pi.single i 1) := by
    simp only [eHess, g, coords]
    exact nested_gradient_eq_fderiv2 g hg coords i j
  have h2 :
      iteratedFDeriv ℝ 2 g coords ![Pi.single j 1, Pi.single i 1] =
        fderiv ℝ (fderiv ℝ g) coords (Pi.single j 1) (Pi.single i 1) := by
    simpa using
      (iteratedFDeriv_two_apply (f := g) (z := coords)
        (m := ![Pi.single j 1, Pi.single i 1]))
  simpa [g, coords] using h1.trans h2.symm

/-- The partial derivative `y ↦ eGrad f y k` is `C^m` when `f` is `C^(m+1)`. -/
lemma eGrad_contDiff {n : ℕ} {m : ℕ∞} (f : GaussianSpaceEuc n → ℝ)
    (hf : ContDiff ℝ (m + 1) f) (k : Fin n) :
    ContDiff ℝ m (fun y => eGrad f y k) := by
  -- eGrad f y k = fderiv ℝ g (y.ofLp) (Pi.single k 1) where g = f ∘ toLp
  let g : (Fin n → ℝ) → ℝ := fun z => f (WithLp.toLp 2 z)
  have hg : ContDiff ℝ (m + 1) g := hf.comp PiLp.contDiff_toLp
  have h_fderiv_g : ContDiff ℝ m (fderiv ℝ g) := hg.fderiv_right le_rfl
  have h_ofLp : ContDiff ℝ m (fun y : GaussianSpaceEuc n => y.ofLp) :=
    PiLp.contDiff_ofLp.of_le le_top
  have h_comp : ContDiff ℝ m (fun y : GaussianSpaceEuc n => fderiv ℝ g y.ofLp) :=
    h_fderiv_g.comp h_ofLp
  have h_target : ContDiff ℝ m (fun y : GaussianSpaceEuc n => (fderiv ℝ g y.ofLp) (Pi.single k 1)) :=
    h_comp.clm_apply contDiff_const
  convert h_target using 1
  ext y
  simp only [eGrad, g]
  let coords := y.ofLp
  have h_g_diff : DifferentiableAt ℝ g coords := by
    have h_ne : (↑m + 1 : WithTop ℕ∞) ≠ 0 := by
      have h1 : (1 : WithTop ℕ∞) ≤ ↑m + 1 := le_add_of_nonneg_left zero_le
      exact ne_of_gt (lt_of_lt_of_le (by simp) h1)
    exact hg.differentiable h_ne _
  exact gradient'_apply_eq_fderiv_pi_single g coords h_g_diff k

/-- The Hessian entry `y ↦ eHess f y i j` is `C^m` when `f` is `C^(m+2)`. -/
lemma eHess_contDiff {n : ℕ} {m : ℕ∞} (f : GaussianSpaceEuc n → ℝ)
    (hf : ContDiff ℝ (m + 2) f) (i j : Fin n) :
    ContDiff ℝ m (fun y => eHess f y i j) := by
  -- `iteratedFDeriv 2` of a `C^(m+2)` function is `C^m`
  let g : (Fin n → ℝ) → ℝ := fun z => f (WithLp.toLp 2 z)
  have hg : ContDiff ℝ (m + 2) g := hf.comp PiLp.contDiff_toLp
  have h_iter : ContDiff ℝ m (iteratedFDeriv ℝ 2 g) := hg.iteratedFDeriv_right le_rfl
  have h_ofLp : ContDiff ℝ m (fun y : GaussianSpaceEuc n => y.ofLp) :=
    PiLp.contDiff_ofLp.of_le le_top
  have h_comp : ContDiff ℝ m (fun y : GaussianSpaceEuc n => iteratedFDeriv ℝ 2 g y.ofLp) :=
    h_iter.comp h_ofLp
  have h_apply : ContDiff ℝ m (fun y : GaussianSpaceEuc n =>
      iteratedFDeriv ℝ 2 g y.ofLp ![Pi.single j 1, Pi.single i 1]) := by
    -- evaluation at fixed vectors is a bounded linear map
    have h_eval : IsBoundedLinearMap ℝ (fun L : (Fin n → ℝ) [×2]→L[ℝ] ℝ =>
        L ![Pi.single j 1, Pi.single i 1]) :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Fin n → ℝ) ℝ
        ![Pi.single j 1, Pi.single i 1] |>.isBoundedLinearMap
    exact h_eval.contDiff.comp h_comp
  convert h_apply using 1
  ext y
  simp only [eHess]
  let coords := y.ofLp
  -- `iteratedFDeriv ℝ 2 g coords ![eⱼ, eᵢ] = fderiv ℝ (fderiv ℝ g) coords eⱼ eᵢ`
  rw [iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have h_grad_eq : ∀ t, gradient' g (Function.update coords j t) i =
      fderiv ℝ g (Function.update coords j t) (Pi.single i 1) := fun t => by
    simp only [gradient']
    -- Chain rule: fderiv (g ∘ update coords' i) x 1 = fderiv g (update x) (fderiv update x 1)
    let coords' := Function.update coords j t
    have h_g_diff : DifferentiableAt ℝ g (Function.update coords' i (coords' i)) := by
      rw [Function.update_eq_self]
      have h_ne : (↑m + 2 : WithTop ℕ∞) ≠ 0 := by
        have h1 : (1 : WithTop ℕ∞) ≤ ↑m + 2 := one_le_two.trans (le_add_of_nonneg_left zero_le)
        exact ne_of_gt (lt_of_lt_of_le (by simp) h1)
      exact hg.differentiable h_ne _
    have h_upd_diff : DifferentiableAt ℝ (Function.update coords' i) (coords' i) :=
      (hasFDerivAt_update coords' (coords' i)).differentiableAt
    rw [fderiv_comp (coords' i) h_g_diff h_upd_diff, Function.update_eq_self,
        fderiv_update coords' (coords' i)]
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
    congr 1
    ext l
    simp only [ContinuousLinearMap.pi_apply, Pi.single_apply]
    split_ifs with h <;> rfl
  have h_fn_eq : (fun t => gradient' g (Function.update coords j t) i) =
      (fun t => fderiv ℝ g (Function.update coords j t) (Pi.single i 1)) := funext h_grad_eq
  rw [h_fn_eq]
  have h_g_C2 : ContDiff ℝ 2 g := hg.of_le (by
    have h0 : (0 : WithTop ℕ∞) ≤ m := zero_le
    have := add_le_add_left h0 (2 : WithTop ℕ∞)
    simp only [zero_add] at this
    exact this)
  have h_fderiv_diff : DifferentiableAt ℝ (fderiv ℝ g) coords := by
    have h_fderiv_C1 : ContDiff ℝ 1 (fderiv ℝ g) := h_g_C2.fderiv_right le_rfl
    exact h_fderiv_C1.differentiable (by simp) coords
  have h_upd_diff : DifferentiableAt ℝ (Function.update coords j) (coords j) :=
    (hasFDerivAt_update coords (coords j)).differentiableAt
  -- fderiv of (fderiv ℝ g ∘ update coords j) at (coords j)
  --   = fderiv ℝ (fderiv ℝ g) coords ∘ fderiv (update coords j) (coords j)
  --   = fderiv ℝ (fderiv ℝ g) coords ∘ ContinuousLinearMap.pi (Pi.single j (id ℝ))
  have h_comp_diff : DifferentiableAt ℝ (fderiv ℝ g ∘ Function.update coords j) (coords j) := by
    apply DifferentiableAt.comp
    · rw [Function.update_eq_self]; exact h_fderiv_diff
    · exact h_upd_diff
  change (fderiv ℝ (fun t => (fderiv ℝ g (Function.update coords j t)) (Pi.single i 1)) (coords j)) 1 =
      ((fderiv ℝ (fderiv ℝ g) coords) (Pi.single j 1)) (Pi.single i 1)
  -- The function is (eval at Pi.single i 1) ∘ (fderiv ℝ g) ∘ (update coords j)
  let eval_i : ((Fin n → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.id ℝ ((Fin n → ℝ) →L[ℝ] ℝ)).flip (Pi.single i 1)
  have h_eval_CLM : (fun L : (Fin n → ℝ) →L[ℝ] ℝ => L (Pi.single i 1)) = eval_i := rfl
  have h_eval_diff : DifferentiableAt ℝ (fun L : (Fin n → ℝ) →L[ℝ] ℝ => L (Pi.single i 1)) (fderiv ℝ g coords) := by
    rw [h_eval_CLM]; exact eval_i.differentiableAt
  have h_eval_fderiv : fderiv ℝ (fun L : (Fin n → ℝ) →L[ℝ] ℝ => L (Pi.single i 1)) (fderiv ℝ g coords) = eval_i := by
    rw [h_eval_CLM]; exact eval_i.fderiv
  have h_fn_comp : (fun t => (fderiv ℝ g (Function.update coords j t)) (Pi.single i 1)) =
      (fun L : (Fin n → ℝ) →L[ℝ] ℝ => L (Pi.single i 1)) ∘ (fderiv ℝ g ∘ Function.update coords j) := rfl
  have h_pt_eq : (fderiv ℝ g ∘ Function.update coords j) (coords j) = fderiv ℝ g coords := by
    simp only [Function.comp_apply, Function.update_eq_self]
  have h_eval_diff' : DifferentiableAt ℝ (fun L : (Fin n → ℝ) →L[ℝ] ℝ => L (Pi.single i 1))
      ((fderiv ℝ g ∘ Function.update coords j) (coords j)) := by
    rw [h_pt_eq]; exact h_eval_diff
  have h_chain : fderiv ℝ (fun t => (fderiv ℝ g (Function.update coords j t)) (Pi.single i 1)) (coords j) =
      eval_i ∘L (fderiv ℝ (fderiv ℝ g ∘ Function.update coords j) (coords j)) := by
    rw [h_fn_comp, fderiv_comp (coords j) h_eval_diff' h_comp_diff, h_pt_eq, h_eval_fderiv]
  rw [h_chain]
  rw [fderiv_comp (coords j) (by rw [Function.update_eq_self]; exact h_fderiv_diff) h_upd_diff,
      Function.update_eq_self, fderiv_update coords (coords j)]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
  simp only [eval_i, ContinuousLinearMap.flip_apply, ContinuousLinearMap.id_apply]
  have h_vec_eq : (ContinuousLinearMap.pi (Pi.single j (ContinuousLinearMap.id ℝ ℝ))) (1 : ℝ) =
      (Pi.single j (1 : ℝ) : Fin n → ℝ) := by
    ext l
    simp only [ContinuousLinearMap.pi_apply, Pi.single_apply]
    split_ifs with h
    · simp only [ContinuousLinearMap.id_apply]
    · simp only [zero_apply]
  rw [h_vec_eq]

/-- Symmetry of third partial derivatives of a `C³` function:
`eThirdDeriv f x i k k = eThirdDeriv f x k k i`.

The proof writes both sides as `iteratedFDeriv ℝ 3 g` on unit vectors and swaps arguments
twice: the last two by symmetry of the second derivative of `g`, the first two by symmetry of
the second derivative of `fderiv ℝ g`. -/
lemma third_deriv_symm_kik_ikk {n : ℕ} (f : GaussianSpaceEuc n → ℝ)
    (hf : ContDiff ℝ 3 f) (x : GaussianSpaceEuc n) (i k : Fin n) :
    eThirdDeriv f x i k k = eThirdDeriv f x k k i := by
  rw [eThirdDeriv_eq_iteratedFDeriv f hf x i k k]
  rw [eThirdDeriv_eq_iteratedFDeriv f hf x k k i]
  -- Use the symmetry of mixed partials in two steps:
  -- 1. Swap the last two arguments using symmetry of the second derivative of g.
  -- 2. Swap the first two arguments using symmetry of the second derivative of fderiv g.
  let g : (Fin n → ℝ) → ℝ := fun y => f (WithLp.toLp 2 y)
  let coords := x.ofLp
  let ek : Fin n → ℝ := Pi.single k 1
  let ei : Fin n → ℝ := Pi.single i 1
  have hg : ContDiff ℝ 3 g := hf.comp PiLp.contDiff_toLp
  have hg2 : ContDiff ℝ 2 g := hg.of_le (by simpa using withTopNatInf_two_le_three)
  have h_minSmooth : minSmoothness ℝ 2 ≤ 2 := by
    simp only [minSmoothness]; split_ifs <;> simp
  have h_symm_all : ∀ y, IsSymmSndFDerivAt ℝ g y :=
    fun y => hg2.contDiffAt.isSymmSndFDerivAt h_minSmooth
  have h_diff_iter : DifferentiableAt ℝ (iteratedFDeriv ℝ 2 g) coords := by
    have h_lt : (2 : WithTop ℕ∞) < 3 := by
      norm_cast
    exact (hg.differentiable_iteratedFDeriv h_lt).differentiableAt
  -- Swap the last two arguments: D³g(eₖ,eₖ,eᵢ) = D³g(eₖ,eᵢ,eₖ)
  have h_swap_last : iteratedFDeriv ℝ 3 g coords ![ek, ek, ei] =
      iteratedFDeriv ℝ 3 g coords ![ek, ei, ek] := by
    -- Use symmetry of second derivatives of g inside the outer derivative
    have h_eq :
        (fun y => (iteratedFDeriv ℝ 2 g y) ![ek, ei]) =
          (fun y => (iteratedFDeriv ℝ 2 g y) ![ei, ek]) := by
      funext y
      simpa using (IsSymmSndFDerivAt.iteratedFDeriv_cons (hf := h_symm_all y) (v := ek) (w := ei))
    have h_eq_deriv := congrArg (fun h => (fderiv ℝ h coords) ek) h_eq
    have h_left :
        (fderiv ℝ (fun y => (iteratedFDeriv ℝ 2 g y) ![ek, ei]) coords) ek =
          (fderiv ℝ (iteratedFDeriv ℝ 2 g) coords) ek ![ek, ei] := by
      simpa using
        (fderiv_continuousMultilinear_apply_const_apply (hc := h_diff_iter) (u := ![ek, ei]) (m := ek))
    have h_right :
        (fderiv ℝ (fun y => (iteratedFDeriv ℝ 2 g y) ![ei, ek]) coords) ek =
          (fderiv ℝ (iteratedFDeriv ℝ 2 g) coords) ek ![ei, ek] := by
      simpa using
        (fderiv_continuousMultilinear_apply_const_apply (hc := h_diff_iter) (u := ![ei, ek]) (m := ek))
    have h_tail1 : Fin.tail ![ek, ek, ei] = ![ek, ei] := by
      ext j; fin_cases j <;> rfl
    have h_tail2 : Fin.tail ![ek, ei, ek] = ![ei, ek] := by
      ext j; fin_cases j <;> rfl
    have h_iter1 :
        iteratedFDeriv ℝ 3 g coords ![ek, ek, ei] =
          (fderiv ℝ (iteratedFDeriv ℝ 2 g) coords) ek ![ek, ei] := by
      simp only [iteratedFDeriv_succ_apply_left, Fin.isValue, Matrix.cons_val_zero, Nat.reduceAdd, h_tail1,
        Nat.succ_eq_add_one]
    have h_iter2 :
        iteratedFDeriv ℝ 3 g coords ![ek, ei, ek] =
          (fderiv ℝ (iteratedFDeriv ℝ 2 g) coords) ek ![ei, ek] := by
      simp only [iteratedFDeriv_succ_apply_left, Fin.isValue, Matrix.cons_val_zero, Nat.reduceAdd, h_tail2,
        Nat.succ_eq_add_one]
    have h_eq' : (fderiv ℝ (iteratedFDeriv ℝ 2 g) coords) ek ![ek, ei] =
        (fderiv ℝ (iteratedFDeriv ℝ 2 g) coords) ek ![ei, ek] := by
      simpa [h_left, h_right] using h_eq_deriv
    simpa [h_iter1, h_iter2] using h_eq'
  -- Swap the first two arguments using symmetry of second derivatives of (fderiv g)
  have h_symm_fderiv : IsSymmSndFDerivAt ℝ (fun y => fderiv ℝ g y) coords := by
    have h_fderiv_C2 : ContDiff ℝ 2 (fun y => fderiv ℝ g y) := hg.fderiv_right le_rfl
    exact h_fderiv_C2.contDiffAt.isSymmSndFDerivAt h_minSmooth
  have h_swap_first : iteratedFDeriv ℝ 3 g coords ![ek, ei, ek] =
      iteratedFDeriv ℝ 3 g coords ![ei, ek, ek] := by
    have h_init1 : Fin.init ![ek, ei, ek] = ![ek, ei] := by
      ext j; fin_cases j <;> rfl
    have h_init2 : Fin.init ![ei, ek, ek] = ![ei, ek] := by
      ext j; fin_cases j <;> rfl
    have h_last : ![ek, ei, ek] (Fin.last 2) = ek := rfl
    have h_last' : ![ei, ek, ek] (Fin.last 2) = ek := rfl
    have h_swap_init :
        iteratedFDeriv ℝ 2 (fun y => fderiv ℝ g y) coords ![ek, ei] =
          iteratedFDeriv ℝ 2 (fun y => fderiv ℝ g y) coords ![ei, ek] := by
      simpa using
        (IsSymmSndFDerivAt.iteratedFDeriv_cons (hf := h_symm_fderiv) (v := ek) (w := ei))
    have h_apply :
        iteratedFDeriv ℝ 2 (fun y => fderiv ℝ g y) coords ![ek, ei] ek =
          iteratedFDeriv ℝ 2 (fun y => fderiv ℝ g y) coords ![ei, ek] ek := by
      simp only [h_swap_init]
    have h_iter1 :
        iteratedFDeriv ℝ 3 g coords ![ek, ei, ek] =
          iteratedFDeriv ℝ 2 (fun y => fderiv ℝ g y) coords (Fin.init ![ek, ei, ek]) (![ek, ei, ek] (Fin.last 2)) := by
      simp only [iteratedFDeriv_succ_apply_right, Nat.reduceAdd, iteratedFDeriv_zero_apply, Fin.last_zero, Fin.isValue,
        Fin.reduceLast, Matrix.cons_val, Nat.succ_eq_add_one]
    have h_iter2 :
        iteratedFDeriv ℝ 3 g coords ![ei, ek, ek] =
          iteratedFDeriv ℝ 2 (fun y => fderiv ℝ g y) coords (Fin.init ![ei, ek, ek]) (![ei, ek, ek] (Fin.last 2)) := by
      simp only [iteratedFDeriv_succ_apply_right, Nat.reduceAdd, iteratedFDeriv_zero_apply, Fin.last_zero, Fin.isValue,
        Fin.reduceLast, Matrix.cons_val, Nat.succ_eq_add_one]
    have h_apply' :
        iteratedFDeriv ℝ 2 (fun y => fderiv ℝ g y) coords (Fin.init ![ek, ei, ek]) ek =
          iteratedFDeriv ℝ 2 (fun y => fderiv ℝ g y) coords (Fin.init ![ei, ek, ek]) ek := by
      simpa [h_init1, h_init2] using h_apply
    simpa [h_init1, h_init2, h_last, h_last', h_iter1, h_iter2] using h_apply'
  exact h_swap_last.trans h_swap_first

/-- Summing third derivatives: `Σₖ ∂ₖ(∂ₖ(∂ᵢf)) = ∂ᵢ(Δf)` for a `C³` function `f`, i.e.
`∑ k, eThirdDeriv f x i k k = eGrad (eLaplacian f) x i`.

This follows from `third_deriv_symm_kik_ikk` and linearity of the derivative. -/
lemma sum_third_deriv_eq_eGrad_eLaplacian {n : ℕ} (f : GaussianSpaceEuc n → ℝ)
    (hf : ContDiff ℝ 3 f) (x : GaussianSpaceEuc n) (i : Fin n) :
    ∑ k : Fin n, eThirdDeriv f x i k k = eGrad (eLaplacian f) x i := by
  -- By symmetry of third partials (`third_deriv_symm_kik_ikk`): ∂ₖ∂ₖ∂ᵢf = ∂ᵢ∂ₖ∂ₖf
  -- So: Σₖ ∂ₖ(∂ᵢₖf) = Σₖ ∂ᵢ(∂ₖₖf) = ∂ᵢ(Σₖ ∂ₖₖf) = ∂ᵢ(Δf)
  simp only [eGrad, eLaplacian]
  have h_symm : ∀ k, eThirdDeriv f x i k k = eThirdDeriv f x k k i :=
    fun k => third_deriv_symm_kik_ikk f hf x i k
  simp_rw [h_symm]
  -- `eThirdDeriv f x k k i` is `∂ᵢ(eHess f · k k)` at `x`,
  -- and gradient' of sum = sum of gradients by linearity
  let g : (Fin n → ℝ) → ℝ := fun y => f (WithLp.toLp 2 y)
  let coords := x.ofLp
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by simpa using withTopNatInf_two_le_three)
  have hg : ContDiff ℝ 3 g := hf.comp PiLp.contDiff_toLp
  have h_iter_cont : ContDiff ℝ 1 (iteratedFDeriv ℝ 2 g) := by
    have hg' : ContDiff ℝ (1 + 2) g := by
      change ContDiff ℝ 3 g
      exact hg
    simpa using (hg'.iteratedFDeriv_right (m := 1) (i := 2))
  have h_iter_diff : DifferentiableAt ℝ (iteratedFDeriv ℝ 2 g) coords := by
    exact (h_iter_cont.differentiable (by simp)) coords
  let H : (Fin n → ℝ) → ℝ := fun y => ∑ k : Fin n, eHess f (WithLp.toLp 2 y) k k
  have hH_cont : ContDiff ℝ 1 H := by
    apply ContDiff.sum
    intro k _
    exact (eHess_contDiff f (m := 1) hf k k).comp PiLp.contDiff_toLp
  have h_grad_eq :
      gradient' H coords i = fderiv ℝ H coords (Pi.single i 1) := by
    simpa using (gradient'_apply_eq_fderiv_pi_single (n := n) H coords (hH_cont.differentiable_one.differentiableAt) i)
  have h_diff_k : ∀ k : Fin n, DifferentiableAt ℝ (fun y => eHess f (WithLp.toLp 2 y) k k) coords := by
    intro k
    have hk_cont : ContDiff ℝ 1 (fun y => eHess f (WithLp.toLp 2 y) k k) :=
      (eHess_contDiff f (m := 1) hf k k).comp PiLp.contDiff_toLp
    have hk_diff : Differentiable ℝ (fun y => eHess f (WithLp.toLp 2 y) k k) :=
      hk_cont.differentiable (by simp)
    exact hk_diff coords
  have h_fderiv_sum :
      fderiv ℝ H coords =
        ∑ k : Fin n, fderiv ℝ (fun y => eHess f (WithLp.toLp 2 y) k k) coords := by
    rw [fderiv_fun_sum (fun k _ => h_diff_k k)]
  have h_term :
      ∀ k : Fin n,
        fderiv ℝ (fun y => eHess f (WithLp.toLp 2 y) k k) coords (Pi.single i 1) =
          eThirdDeriv f x k k i := by
    intro k
    have h_eq :
        (fun y => eHess f (WithLp.toLp 2 y) k k) =
          (fun y => iteratedFDeriv ℝ 2 g y ![Pi.single k 1, Pi.single k 1]) := by
      funext y
      have h_e :=
        eHess_eq_iteratedFDeriv (f := f) (hf := hf2) (x := WithLp.toLp 2 y) (i := k) (j := k)
      simpa [g] using h_e
    have h_apply :
        fderiv ℝ (fun y => iteratedFDeriv ℝ 2 g y ![Pi.single k 1, Pi.single k 1]) coords
            (Pi.single i 1) =
          (fderiv ℝ (iteratedFDeriv ℝ 2 g) coords) (Pi.single i 1)
            ![Pi.single k 1, Pi.single k 1] := by
      simpa using
        (fderiv_continuousMultilinear_apply_const_apply (hc := h_iter_diff)
          (u := ![Pi.single k 1, Pi.single k 1]) (m := Pi.single i 1))
    have h_tail :
        Fin.tail ![(Pi.single i 1 : Fin n → ℝ), Pi.single k 1, Pi.single k 1] =
          ![Pi.single k 1, Pi.single k 1] := by
      ext j; fin_cases j <;> rfl
    have h_iter :
        (fderiv ℝ (iteratedFDeriv ℝ 2 g) coords) (Pi.single i 1)
            ![Pi.single k 1, Pi.single k 1] =
          iteratedFDeriv ℝ 3 g coords ![Pi.single i 1, Pi.single k 1, Pi.single k 1] := by
      simp only [iteratedFDeriv_succ_apply_left, Fin.isValue, Matrix.cons_val_zero, Nat.reduceAdd, h_tail,
        Nat.succ_eq_add_one]
    have h_third :
        eThirdDeriv f x k k i =
          iteratedFDeriv ℝ 3 g coords ![Pi.single i 1, Pi.single k 1, Pi.single k 1] := by
      simpa [g, coords] using (eThirdDeriv_eq_iteratedFDeriv f hf x k k i)
    simpa [h_eq] using (h_apply.trans h_iter).trans h_third.symm
  rw [h_grad_eq, h_fderiv_sum]
  simp_rw [_root_.sum_apply, h_term]

/-- The second derivative of |∇f|² decomposes into Hessian squares and third derivatives.

For smooth f: ∂ₖₖ(|∇f|²) = 2 Σᵢ [(∂ᵢₖf)² + (∂ᵢf)(∂ᵢₖₖf)] -/
lemma eHess_carreduChampSelf_diag {n : ℕ} (f : GaussianSpaceEuc n → ℝ)
    (hf : ContDiff ℝ 3 f) (x : GaussianSpaceEuc n) (k : Fin n) :
    eHess (carreduChampSelfEuc f) x k k =
      2 * ∑ i : Fin n, ((eHess f x i k)^2 + eGrad f x i * eThirdDeriv f x i k k) := by
  -- This is the second derivative of Σᵢ (∂ᵢf)² in direction k, twice
  -- 1. First derivative: `∂ₖ(Σᵢ (∂ᵢf)²) = 2 Σᵢ (∂ᵢf)(∂ᵢₖf)` (`eGrad_carreduChampSelf`).
  -- 2. Second derivative: `∂ₖ[2 Σᵢ (∂ᵢf)(∂ᵢₖf)] = 2 Σᵢ [(∂ᵢₖf)² + (∂ᵢf)(∂ᵢₖₖf)]`,
  -- by the product rule `∂ₖ(a·b) = (∂ₖa)·b + a·(∂ₖb)`
  -- where a = ∂ᵢf (giving ∂ₖa = ∂ᵢₖf = eHess f · i k)
  -- and b = ∂ᵢₖf (giving ∂ₖb = ∂ᵢₖₖf = eThirdDeriv f · i k k)
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by simpa using withTopNatInf_two_le_three)
  let coords := x.ofLp
  let y : ℝ → GaussianSpaceEuc n := fun t => WithLp.toLp 2 (Function.update coords k t)
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by simpa using withTopNatInf_two_le_three)
  have h_grad :
      ∀ t, gradient' (fun z : Fin n → ℝ => carreduChampSelfEuc f (WithLp.toLp 2 z))
              (Function.update coords k t) k =
        2 * ∑ i : Fin n, eGrad f (y t) i * eHess f (y t) i k := by
    intro t
    have h := eGrad_carreduChampSelf (f := f) (hf := hf2) (x := y t) (k := k)
    simpa [eGrad, y, coords] using h
  have h_eHess :
      eHess (carreduChampSelfEuc f) x k k =
        fderiv ℝ (fun t => 2 * ∑ i : Fin n, eGrad f (y t) i * eHess f (y t) i k)
          (coords k) 1 := by
    simp only [eHess, coords, h_grad, y]
  have hy_diff : DifferentiableAt ℝ y (coords k) := by
    have h1 : DifferentiableAt ℝ (fun t => Function.update coords k t) (coords k) :=
      (hasFDerivAt_update coords (coords k)).differentiableAt
    have h2 : DifferentiableAt ℝ (fun z : Fin n → ℝ => WithLp.toLp 2 z)
        (Function.update coords k (coords k)) := by
      -- `PiLp.contDiff_toLp` is polymorphic in the smoothness order; instantiate `n := 1`
      -- so we can use `ContDiff.differentiable_one` without leaving metavariables.
      have hcont :
          ContDiff ℝ 1 (fun z : Fin n → ℝ => WithLp.toLp (2 : ENNReal) z) := by
        simpa using
          (PiLp.contDiff_toLp (p := (2 : ENNReal)) (𝕜 := ℝ) (E := fun _ : Fin n => ℝ)
            (n := (1 : WithTop ℕ∞)))
      have hdiff : Differentiable ℝ (fun z : Fin n → ℝ => WithLp.toLp (2 : ENNReal) z) :=
        hcont.differentiable_one
      exact hdiff (Function.update coords k (coords k))
    exact h2.comp (coords k) h1
  have hA_diff : ∀ i : Fin n, DifferentiableAt ℝ (fun t => eGrad f (y t) i) (coords k) := by
    intro i
    have h_cont : ContDiff ℝ 1 (fun z : GaussianSpaceEuc n => eGrad f z i) :=
      eGrad_contDiff f (m := 1) (hf := hf2) i
    have h_diff : Differentiable ℝ (fun z : GaussianSpaceEuc n => eGrad f z i) :=
      h_cont.differentiable (by simp)
    exact (h_diff (y (coords k))).comp (coords k) hy_diff
  have hB_diff : ∀ i : Fin n, DifferentiableAt ℝ (fun t => eHess f (y t) i k) (coords k) := by
    intro i
    have h_cont : ContDiff ℝ 1 (fun z : GaussianSpaceEuc n => eHess f z i k) :=
      eHess_contDiff f (m := 1) hf i k
    have h_diff : Differentiable ℝ (fun z : GaussianSpaceEuc n => eHess f z i k) :=
      h_cont.differentiable (by simp)
    exact (h_diff (y (coords k))).comp (coords k) hy_diff
  have hA_deriv :
      ∀ i : Fin n,
        fderiv ℝ (fun t => eGrad f (y t) i) (coords k) 1 = eHess f x i k := by
    intro i
    simp only [eHess, eGrad, y, coords]
  have hB_deriv :
      ∀ i : Fin n,
        fderiv ℝ (fun t => eHess f (y t) i k) (coords k) 1 = eThirdDeriv f x i k k := by
    intro i
    simp only [eThirdDeriv, eHess, y, coords]
  have h_fderiv_sum :
      fderiv ℝ (fun t => ∑ i : Fin n, eGrad f (y t) i * eHess f (y t) i k) (coords k) =
        ∑ i : Fin n, fderiv ℝ (fun t => eGrad f (y t) i * eHess f (y t) i k) (coords k) := by
    have h_diff_each : ∀ i : Fin n, DifferentiableAt ℝ (fun t => eGrad f (y t) i * eHess f (y t) i k) (coords k) :=
      fun i => (hA_diff i).mul (hB_diff i)
    exact fderiv_fun_sum (fun i _ => h_diff_each i)
  have h_fderiv_mul :
      ∀ i : Fin n,
        fderiv ℝ (fun t => eGrad f (y t) i * eHess f (y t) i k) (coords k) =
          eGrad f (y (coords k)) i • fderiv ℝ (fun t => eHess f (y t) i k) (coords k) +
          eHess f (y (coords k)) i k • fderiv ℝ (fun t => eGrad f (y t) i) (coords k) := by
    intro i
    exact fderiv_fun_mul (hA_diff i) (hB_diff i)
  rw [h_eHess]
  have h_const : fderiv ℝ (fun t => 2 * ∑ i : Fin n, eGrad f (y t) i * eHess f (y t) i k)
        (coords k) =
      (2 : ℝ) • fderiv ℝ (fun t => ∑ i : Fin n, eGrad f (y t) i * eHess f (y t) i k)
        (coords k) := by
    change fderiv ℝ ((2 : ℝ) • fun t => ∑ i : Fin n, eGrad f (y t) i * eHess f (y t) i k)
        (coords k) =
      (2 : ℝ) • fderiv ℝ (fun t => ∑ i : Fin n, eGrad f (y t) i * eHess f (y t) i k)
        (coords k)
    exact fderiv_const_smul (x := coords k)
      (f := fun t => ∑ i : Fin n, eGrad f (y t) i * eHess f (y t) i k)
      (c := (2 : ℝ)) (h := (DifferentiableAt.fun_sum (fun i _ => (hA_diff i).mul (hB_diff i))))
  rw [h_const]
  simp only [smul_apply, smul_eq_mul]
  rw [h_fderiv_sum]
  simp only [_root_.sum_apply, h_fderiv_mul]
  have hy_eq : y (coords k) = x := by
    simp only [Function.update_eq_self, WithLp.toLp_ofLp, y, coords]
  simp only [hy_eq]
  simp only [add_apply, smul_apply, smul_eq_mul]
  simp only [hA_deriv, hB_deriv, pow_two]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring

/-- General formula for the Hessian of |∇f|².

For smooth f: ∂ⱼ∂ₖ(|∇f|²) = 2 Σᵢ [(∂ᵢⱼf)(∂ᵢₖf) + (∂ᵢf)(∂ᵢⱼₖf)]

This generalizes `eHess_carreduChampSelf_diag` to arbitrary indices j, k. -/
lemma eHess_carreduChampSelf {n : ℕ} (f : GaussianSpaceEuc n → ℝ)
    (hf : ContDiff ℝ 3 f) (x : GaussianSpaceEuc n) (j k : Fin n) :
    eHess (carreduChampSelfEuc f) x j k =
      2 * ∑ i : Fin n, (eHess f x i j * eHess f x i k + eGrad f x i * eThirdDeriv f x i j k) := by
  -- eHess Γ x j k = ∂ₖ(eGrad Γ · j) at x
  -- From eGrad_carreduChampSelf: eGrad Γ z j = 2 Σᵢ (eGrad f z i)(eHess f z i j)
  -- Taking derivative in direction k gives:
  -- eHess Γ x j k = ∂ₖ(2 Σᵢ (eGrad f · i)(eHess f · i j)) at x
  --               = 2 Σᵢ [∂ₖ(eGrad f · i) * (eHess f x i j) + (eGrad f x i) * ∂ₖ(eHess f · i j)]
  --               = 2 Σᵢ [(eHess f x i k)(eHess f x i j) + (eGrad f x i)(eThirdDeriv f x i j k)]
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by simpa using withTopNatInf_two_le_three)
  let coords := x.ofLp
  -- z updates coordinate k (since eHess differentiates in k direction)
  let z : ℝ → GaussianSpaceEuc n := fun t => WithLp.toLp 2 (Function.update coords k t)
  have h_grad : ∀ t, eGrad (carreduChampSelfEuc f) (z t) j =
      2 * ∑ i : Fin n, eGrad f (z t) i * eHess f (z t) i j := by
    intro t
    exact eGrad_carreduChampSelf f hf2 (z t) j
  have h_eHess : eHess (carreduChampSelfEuc f) x j k =
      fderiv ℝ (fun t => 2 * ∑ i : Fin n, eGrad f (z t) i * eHess f (z t) i j) (coords k) 1 := by
    have h_fn_eq : (fun t => eGrad (carreduChampSelfEuc f) (z t) j) =
        (fun t => 2 * ∑ i : Fin n, eGrad f (z t) i * eHess f (z t) i j) := by
      funext t
      exact h_grad t
    unfold eHess
    simp only [z, coords]
    congr 2
  have hz_diff : DifferentiableAt ℝ z (coords k) := by
    have h1 : DifferentiableAt ℝ (fun t => Function.update coords k t) (coords k) :=
      (hasFDerivAt_update coords (coords k)).differentiableAt
    have h2 : DifferentiableAt ℝ (fun v : Fin n → ℝ => WithLp.toLp 2 v)
        (Function.update coords k (coords k)) := by
      have hcont :
          ContDiff ℝ 1 (fun v : Fin n → ℝ => WithLp.toLp (2 : ENNReal) v) := by
        simpa using
          (PiLp.contDiff_toLp (p := (2 : ENNReal)) (𝕜 := ℝ) (E := fun _ : Fin n => ℝ)
            (n := (1 : WithTop ℕ∞)))
      have hdiff : Differentiable ℝ (fun v : Fin n → ℝ => WithLp.toLp (2 : ENNReal) v) :=
        hcont.differentiable_one
      exact hdiff (Function.update coords k (coords k))
    exact h2.comp (coords k) h1
  have hA_diff : ∀ i : Fin n, DifferentiableAt ℝ (fun t => eGrad f (z t) i) (coords k) := by
    intro i
    have h_cont : ContDiff ℝ 1 (fun v : GaussianSpaceEuc n => eGrad f v i) :=
      eGrad_contDiff f (m := 1) (hf := hf2) i
    exact (h_cont.differentiable (by simp) (z (coords k))).comp (coords k) hz_diff
  have hB_diff : ∀ i : Fin n, DifferentiableAt ℝ (fun t => eHess f (z t) i j) (coords k) := by
    intro i
    have h_cont : ContDiff ℝ 1 (fun v : GaussianSpaceEuc n => eHess f v i j) :=
      eHess_contDiff f (m := 1) hf i j
    exact (h_cont.differentiable (by simp) (z (coords k))).comp (coords k) hz_diff
  have hA_deriv : ∀ i : Fin n,
      fderiv ℝ (fun t => eGrad f (z t) i) (coords k) 1 = eHess f x i k := by
    intro i
    simp only [eHess, eGrad, z, coords]
  have hB_deriv : ∀ i : Fin n,
      fderiv ℝ (fun t => eHess f (z t) i j) (coords k) 1 = eThirdDeriv f x i j k := by
    intro i
    simp only [eThirdDeriv, eHess, z, coords]
  have h_fderiv_sum :
      fderiv ℝ (fun t => ∑ i : Fin n, eGrad f (z t) i * eHess f (z t) i j) (coords k) =
        ∑ i : Fin n, fderiv ℝ (fun t => eGrad f (z t) i * eHess f (z t) i j) (coords k) := by
    have h_diff_each : ∀ i : Fin n, DifferentiableAt ℝ
        (fun t => eGrad f (z t) i * eHess f (z t) i j) (coords k) :=
      fun i => (hA_diff i).mul (hB_diff i)
    exact fderiv_fun_sum (fun i _ => h_diff_each i)
  have h_fderiv_mul : ∀ i : Fin n,
      fderiv ℝ (fun t => eGrad f (z t) i * eHess f (z t) i j) (coords k) =
        eGrad f (z (coords k)) i • fderiv ℝ (fun t => eHess f (z t) i j) (coords k) +
        eHess f (z (coords k)) i j • fderiv ℝ (fun t => eGrad f (z t) i) (coords k) := by
    intro i
    exact fderiv_fun_mul (hA_diff i) (hB_diff i)
  rw [h_eHess]
  have h_const : fderiv ℝ (fun t => 2 * ∑ i : Fin n, eGrad f (z t) i * eHess f (z t) i j) (coords k) =
      (2 : ℝ) • fderiv ℝ (fun t => ∑ i : Fin n, eGrad f (z t) i * eHess f (z t) i j) (coords k) := by
    change fderiv ℝ ((2 : ℝ) • fun t => ∑ i : Fin n, eGrad f (z t) i * eHess f (z t) i j)
        (coords k) =
      (2 : ℝ) • fderiv ℝ (fun t => ∑ i : Fin n, eGrad f (z t) i * eHess f (z t) i j)
        (coords k)
    exact fderiv_const_smul (x := coords k)
      (f := fun t => ∑ i : Fin n, eGrad f (z t) i * eHess f (z t) i j)
      (c := (2 : ℝ)) (h := DifferentiableAt.fun_sum (fun i _ => (hA_diff i).mul (hB_diff i)))
  rw [h_const]
  simp only [smul_apply, smul_eq_mul]
  rw [h_fderiv_sum]
  simp only [_root_.sum_apply, h_fderiv_mul]
  have hz_eq : z (coords k) = x := by simp only [Function.update_eq_self, WithLp.toLp_ofLp, z, coords]
  simp only [hz_eq, add_apply, smul_apply, smul_eq_mul]
  simp only [hA_deriv, hB_deriv]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring

/-- Bound on |eHess f x i j| in terms of ‖iteratedFDeriv 2 f x‖.

The Hessian entry is the second derivative applied to unit vectors,
so its absolute value is bounded by the operator norm. -/
lemma eHess_le_iteratedFDeriv_norm {n : ℕ} (f : GaussianSpaceEuc n → ℝ)
    (hf : ContDiff ℝ 2 f) (x : GaussianSpaceEuc n) (i j : Fin n) :
    |eHess f x i j| ≤ ‖iteratedFDeriv ℝ 2 f x‖ := by
  let g : (Fin n → ℝ) → ℝ := fun y => f (WithLp.toLp 2 y)
  let L : (Fin n → ℝ) →L[ℝ] GaussianSpaceEuc n :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm
  have hg : ContDiff ℝ 2 g := hf.comp L.contDiff
  rw [eHess_eq_iteratedFDeriv f hf x i j]
  -- `g = f ∘ L`, so `D²g y v = D²f (L y) (L ∘ v)`
  have h_chain : iteratedFDeriv ℝ 2 g x.ofLp =
      (iteratedFDeriv ℝ 2 f (L x.ofLp)).compContinuousLinearMap fun _ => L := by
    exact L.iteratedFDeriv_comp_right hf x.ofLp (le_refl 2)
  have h_Lx : L x.ofLp = x := rfl
  rw [h_chain, h_Lx]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  -- The vectors `L eⱼ` and `L eᵢ` have norm 1 (`PiLp.norm_single`)
  have h_norm_j : ‖L (Pi.single j (1 : ℝ))‖ = 1 := by
    have : L (Pi.single j (1 : ℝ)) = WithLp.toLp 2 (Pi.single j (1 : ℝ)) := rfl
    rw [this]
    change ‖WithLp.toLp 2 (Pi.single j (1 : ℝ) : Fin n → ℝ)‖ = 1
    have h :
        ‖WithLp.toLp 2 (Pi.single j (1 : ℝ) : Fin n → ℝ)‖ = ‖(1 : ℝ)‖ :=
      PiLp.norm_single (p := (2 : ENNReal)) (β := fun _ : Fin n => ℝ) j (1 : ℝ)
    exact h.trans (by simp)
  have h_norm_i : ‖L (Pi.single i (1 : ℝ))‖ = 1 := by
    have : L (Pi.single i (1 : ℝ)) = WithLp.toLp 2 (Pi.single i (1 : ℝ)) := rfl
    rw [this]
    change ‖WithLp.toLp 2 (Pi.single i (1 : ℝ) : Fin n → ℝ)‖ = 1
    have h :
        ‖WithLp.toLp 2 (Pi.single i (1 : ℝ) : Fin n → ℝ)‖ = ‖(1 : ℝ)‖ :=
      PiLp.norm_single (p := (2 : ENNReal)) (β := fun _ : Fin n => ℝ) i (1 : ℝ)
    exact h.trans (by simp)
  let v' : Fin 2 → GaussianSpaceEuc n := fun k => L (![Pi.single j (1 : ℝ), Pi.single i (1 : ℝ)] k)
  have h_v'_norm : ‖v'‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
    intro k
    fin_cases k
    · simp only [v']
      exact le_of_eq h_norm_j
    · simp only [v', Fin.mk_one, Matrix.cons_val_one]
      exact le_of_eq h_norm_i
  have hv'_eq : (fun i_1 => L (![Pi.single j (1 : ℝ), Pi.single i (1 : ℝ)] i_1)) = v' := rfl
  rw [hv'_eq]
  calc |iteratedFDeriv ℝ 2 f x v'|
      = ‖iteratedFDeriv ℝ 2 f x v'‖ := Real.norm_eq_abs _
    _ ≤ ‖iteratedFDeriv ℝ 2 f x‖ * ‖v'‖ ^ 2 :=
        (iteratedFDeriv ℝ 2 f x).le_opNorm_mul_pow_of_le (le_refl ‖v'‖)
    _ ≤ ‖iteratedFDeriv ℝ 2 f x‖ * 1 ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        apply pow_le_pow_left₀ (norm_nonneg _) h_v'_norm
    _ = ‖iteratedFDeriv ℝ 2 f x‖ := by ring

/-- The second derivative of a C² function on GaussianSpaceEuc can be expressed
as a bilinear form using the Hessian entries.

For any C² function f and vectors v, w:
  fderiv (fderiv f) x v w = Σⱼₖ eHess f x j k * vⱼ * wₖ

This follows from:
1. Bilinearity of fderiv (fderiv f) x
2. Vector decomposition v = Σⱼ vⱼ eⱼ
3. The relation eHess f x j k = fderiv (fderiv g) x.ofLp eₖ eⱼ via eHess_eq_iteratedFDeriv
4. Schwarz's theorem for symmetry of mixed partials -/
lemma fderiv_fderiv_eq_sum_eHess {n : ℕ} (f : GaussianSpaceEuc n → ℝ)
    (hf : ContDiff ℝ 2 f) (x : GaussianSpaceEuc n) (v w : GaussianSpaceEuc n) :
    fderiv ℝ (fderiv ℝ f) x v w =
      ∑ j : Fin n, ∑ k : Fin n, eHess f x j k * v.ofLp j * w.ofLp k := by
  let g : (Fin n → ℝ) → ℝ := fun y => f (WithLp.toLp 2 y)
  have hg : ContDiff ℝ 2 g := hf.comp PiLp.contDiff_toLp
  -- `D²f x v w = D²g x.ofLp v.ofLp w.ofLp`, since `f = g ∘ ofLp` with `ofLp` linear
  have h_equiv : fderiv ℝ (fderiv ℝ f) x v w = fderiv ℝ (fderiv ℝ g) x.ofLp v.ofLp w.ofLp := by
    have h_lhs : fderiv ℝ (fderiv ℝ f) x v w = iteratedFDeriv ℝ 2 f x ![v, w] := by
      rw [iteratedFDeriv_two_apply]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have h_rhs : fderiv ℝ (fderiv ℝ g) x.ofLp v.ofLp w.ofLp =
        iteratedFDeriv ℝ 2 g x.ofLp ![v.ofLp, w.ofLp] := by
      rw [iteratedFDeriv_two_apply]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [h_lhs, h_rhs]
    let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm
    have hL : ∀ y : Fin n → ℝ, L y = WithLp.toLp 2 y := fun _ => rfl
    have hLinv : ∀ z : GaussianSpaceEuc n, L.symm z = z.ofLp := fun _ => rfl
    have h_chain : iteratedFDeriv ℝ 2 g x.ofLp =
        (iteratedFDeriv ℝ 2 f x).compContinuousLinearMap (fun _ => L) := by
      have h := ContinuousLinearMap.iteratedFDeriv_comp_right L.toContinuousLinearMap hf x.ofLp (le_refl 2)
      convert h using 2
      · rfl
      · simp [L]
    rw [h_chain]
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
    apply congrArg (fun u => (iteratedFDeriv ℝ 2 f x) u)
    funext i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      rfl
    · simp only [Fin.mk_one, Matrix.cons_val_one]
      rfl
  rw [h_equiv]
  -- Expand `v.ofLp` and `w.ofLp` in the standard basis and use bilinearity
  have h_decomp_v : v.ofLp = ∑ j : Fin n, v.ofLp j • (Pi.single j (1 : ℝ) : Fin n → ℝ) := by
    ext i; simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have h_decomp_w : w.ofLp = ∑ k : Fin n, w.ofLp k • (Pi.single k (1 : ℝ) : Fin n → ℝ) := by
    ext i; simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have h_bilin_v : fderiv ℝ (fderiv ℝ g) x.ofLp (∑ j : Fin n, v.ofLp j • (Pi.single j 1 : Fin n → ℝ)) =
      ∑ j : Fin n, v.ofLp j • fderiv ℝ (fderiv ℝ g) x.ofLp (Pi.single j 1) := by
    rw [map_sum]; congr 1; ext j; rw [ContinuousLinearMap.map_smul]
  have h_bilin_w : ∀ L' : (Fin n → ℝ) →L[ℝ] ℝ,
      L' (∑ k : Fin n, w.ofLp k • (Pi.single k 1 : Fin n → ℝ)) =
      ∑ k : Fin n, w.ofLp k * L' (Pi.single k 1) := by
    intro L'
    rw [map_sum]; congr 1; ext k
    rw [ContinuousLinearMap.map_smul, smul_eq_mul]
  rw [h_decomp_v, h_bilin_v]
  simp only [_root_.sum_apply, smul_apply]
  rw [h_decomp_w]
  simp_rw [h_bilin_w]
  -- `D²g x.ofLp eⱼ eₖ = eHess f x j k`
  have h_unit : ∀ j k : Fin n,
      fderiv ℝ (fderiv ℝ g) x.ofLp (Pi.single j 1) (Pi.single k 1) = eHess f x j k := by
    intro j k
    -- Schwarz's theorem: `fderiv² g eⱼ eₖ = fderiv² g eₖ eⱼ`
    have h_symm : fderiv ℝ (fderiv ℝ g) x.ofLp (Pi.single j 1) (Pi.single k 1) =
        fderiv ℝ (fderiv ℝ g) x.ofLp (Pi.single k 1) (Pi.single j 1) := by
        have hg' : ∀ y, HasFDerivAt g (fderiv ℝ g y) y := fun y =>
          (hg.differentiable (by decide)).differentiableAt.hasFDerivAt
        have hg'' : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) x.ofLp) x.ofLp := by
          have hle : (1 : WithTop ℕ∞) + 1 ≤ 2 := by
            norm_cast
          have hg_fderiv : ContDiff ℝ 1 (fderiv ℝ g) :=
            hg.fderiv_right (m := 1) hle
          exact (hg_fderiv.differentiable_one).differentiableAt.hasFDerivAt
        exact second_derivative_symmetric hg' hg'' (Pi.single j 1) (Pi.single k 1)
    rw [h_symm]
    rw [eHess_eq_iteratedFDeriv f hf x j k]
    rw [iteratedFDeriv_two_apply]
    simp only [g, Matrix.cons_val_zero, Matrix.cons_val_one]
  simp_rw [h_unit]
  simp only [smul_eq_mul]
  congr 1
  ext j
  rw [Finset.mul_sum]
  congr 1
  ext k
  have h_sum_v : (∑ i : Fin n, v.ofLp i • (Pi.single i 1 : Fin n → ℝ)) j = v.ofLp j := by
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_boole]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi; simp only [hi.symm, ite_false]
    · simp
  have h_sum_w : (∑ i : Fin n, w.ofLp i • (Pi.single i 1 : Fin n → ℝ)) k = w.ofLp k := by
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_boole]
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hi; simp only [hi.symm, ite_false]
    · simp
  rw [h_sum_v, h_sum_w]
  ring

/-- Cauchy-Schwarz bound: ∑ᵢ |vᵢ| ≤ √n * ‖v‖ for v in EuclideanSpace ℝ (Fin n).

This follows from Cauchy-Schwarz: (∑ᵢ 1 · |vᵢ|)² ≤ (∑ᵢ 1²)(∑ᵢ vᵢ²) = n ‖v‖².
Alias for `ForMathlib.CauchySchwarzHelpers.sum_abs_le_sqrt_n_mul_norm`. -/
lemma sum_abs_ofLp_le_sqrt_n_mul_norm {n : ℕ} (v : GaussianSpaceEuc n) :
    ∑ i : Fin n, |v.ofLp i| ≤ Real.sqrt n * ‖v‖ :=
  CauchySchwarzHelpers.sum_abs_le_sqrt_n_mul_norm v

/-- If every Hessian entry satisfies `|eHess f x i j| ≤ C`, then `‖iteratedFDeriv ℝ 2 f x‖ ≤ n C`.

For unit vectors `v, w` the bilinear form is `Σᵢⱼ vᵢ wⱼ Hess(f)ᵢⱼ`, and
`|Σᵢⱼ vᵢ wⱼ aᵢⱼ| ≤ (Σᵢ|vᵢ|)(Σⱼ|wⱼ|) max|aᵢⱼ| ≤ n max|aᵢⱼ|`. -/
lemma iteratedFDeriv_2_le_n_mul_max_eHess {n : ℕ} (f : GaussianSpaceEuc n → ℝ)
    (hf : ContDiff ℝ 2 f) (x : GaussianSpaceEuc n) (C : ℝ) (hC : 0 ≤ C)
    (h_bound : ∀ i j, |eHess f x i j| ≤ C) :
    ‖iteratedFDeriv ℝ 2 f x‖ ≤ n * C := by
  rw [ContinuousMultilinearMap.opNorm_le_iff (by positivity : 0 ≤ n * C)]
  intro m
  let v := m 0
  let w := m 1
  rw [iteratedFDeriv_two_apply]
  have h_eq := fderiv_fderiv_eq_sum_eHess f hf x v w
  rw [h_eq]
  calc |∑ j : Fin n, ∑ k : Fin n, eHess f x j k * v.ofLp j * w.ofLp k|
      ≤ ∑ j : Fin n, ∑ k : Fin n, |eHess f x j k * v.ofLp j * w.ofLp k| := by
        apply (Finset.abs_sum_le_sum_abs _ _).trans
        apply Finset.sum_le_sum; intro j _; exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin n, ∑ k : Fin n, |eHess f x j k| * |v.ofLp j| * |w.ofLp k| := by
        congr 1; ext j; congr 1; ext k; rw [abs_mul, abs_mul]
    _ ≤ ∑ j : Fin n, ∑ k : Fin n, C * |v.ofLp j| * |w.ofLp k| := by
        apply Finset.sum_le_sum; intro j _; apply Finset.sum_le_sum; intro k _
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        apply mul_le_mul_of_nonneg_right (h_bound j k) (abs_nonneg _)
    _ = C * (∑ j : Fin n, |v.ofLp j|) * (∑ k : Fin n, |w.ofLp k|) := by
        -- ∑ j, ∑ k, C * |v j| * |w k| = C * (∑ j, |v j|) * (∑ k, |w k|)
        have h1 : ∀ j : Fin n, ∑ k : Fin n, C * |v.ofLp j| * |w.ofLp k| =
            C * |v.ofLp j| * ∑ k : Fin n, |w.ofLp k| := fun j => by
          rw [← Finset.mul_sum]
        simp_rw [h1]
        rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ C * (Real.sqrt n * ‖v‖) * (Real.sqrt n * ‖w‖) := by
        gcongr
        · exact sum_abs_ofLp_le_sqrt_n_mul_norm v
        · exact sum_abs_ofLp_le_sqrt_n_mul_norm w
    _ = n * C * ‖v‖ * ‖w‖ := by
        have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
        calc C * (Real.sqrt n * ‖v‖) * (Real.sqrt n * ‖w‖)
            = C * (Real.sqrt n * Real.sqrt n) * ‖v‖ * ‖w‖ := by ring
          _ = C * n * ‖v‖ * ‖w‖ := by rw [hsq]
          _ = n * C * ‖v‖ * ‖w‖ := by ring
    _ = n * C * (∏ i : Fin 2, ‖m i‖) := by
        simp only [Fin.prod_univ_two]; ring

/-- Bound on |eThirdDeriv f x i j k| in terms of ‖iteratedFDeriv 3 f x‖.

The third derivative entry is the third derivative applied to unit vectors,
so its absolute value is bounded by the operator norm. -/
lemma eThirdDeriv_le_iteratedFDeriv_norm {n : ℕ} (f : GaussianSpaceEuc n → ℝ)
    (hf : ContDiff ℝ 3 f) (x : GaussianSpaceEuc n) (i j k : Fin n) :
    |eThirdDeriv f x i j k| ≤ ‖iteratedFDeriv ℝ 3 f x‖ := by
  let g : (Fin n → ℝ) → ℝ := fun y => f (WithLp.toLp 2 y)
  let L : (Fin n → ℝ) →L[ℝ] GaussianSpaceEuc n :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm
  have hg : ContDiff ℝ 3 g := hf.comp L.contDiff
  rw [eThirdDeriv_eq_iteratedFDeriv f hf x i j k]
  -- `g = f ∘ L`: chain rule for `iteratedFDeriv`
  have h_chain : iteratedFDeriv ℝ 3 g x.ofLp =
      (iteratedFDeriv ℝ 3 f (L x.ofLp)).compContinuousLinearMap fun _ => L := by
    exact L.iteratedFDeriv_comp_right hf x.ofLp (le_refl 3)
  have h_Lx : L x.ofLp = x := rfl
  rw [h_chain, h_Lx]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  let v' : Fin 3 → GaussianSpaceEuc n := fun m =>
    L (![Pi.single k (1 : ℝ), Pi.single j (1 : ℝ), Pi.single i (1 : ℝ)] m)
  -- Each `L eₘ` has norm 1
  have h_norm_k : ‖L (Pi.single k (1 : ℝ))‖ = 1 := by
    have : L (Pi.single k (1 : ℝ)) = WithLp.toLp 2 (Pi.single k (1 : ℝ)) := rfl
    rw [this]
    change ‖WithLp.toLp 2 (Pi.single k (1 : ℝ) : Fin n → ℝ)‖ = 1
    have h :
        ‖WithLp.toLp 2 (Pi.single k (1 : ℝ) : Fin n → ℝ)‖ = ‖(1 : ℝ)‖ :=
      PiLp.norm_single (p := (2 : ENNReal)) (β := fun _ : Fin n => ℝ) k (1 : ℝ)
    exact h.trans (by simp)
  have h_norm_j : ‖L (Pi.single j (1 : ℝ))‖ = 1 := by
    have : L (Pi.single j (1 : ℝ)) = WithLp.toLp 2 (Pi.single j (1 : ℝ)) := rfl
    rw [this]
    change ‖WithLp.toLp 2 (Pi.single j (1 : ℝ) : Fin n → ℝ)‖ = 1
    have h :
        ‖WithLp.toLp 2 (Pi.single j (1 : ℝ) : Fin n → ℝ)‖ = ‖(1 : ℝ)‖ :=
      PiLp.norm_single (p := (2 : ENNReal)) (β := fun _ : Fin n => ℝ) j (1 : ℝ)
    exact h.trans (by simp)
  have h_norm_i : ‖L (Pi.single i (1 : ℝ))‖ = 1 := by
    have : L (Pi.single i (1 : ℝ)) = WithLp.toLp 2 (Pi.single i (1 : ℝ)) := rfl
    rw [this]
    change ‖WithLp.toLp 2 (Pi.single i (1 : ℝ) : Fin n → ℝ)‖ = 1
    have h :
        ‖WithLp.toLp 2 (Pi.single i (1 : ℝ) : Fin n → ℝ)‖ = ‖(1 : ℝ)‖ :=
      PiLp.norm_single (p := (2 : ENNReal)) (β := fun _ : Fin n => ℝ) i (1 : ℝ)
    exact h.trans (by simp)
  have h_v'_norm : ‖v'‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
    intro m
    fin_cases m
    · simp only [v']; exact le_of_eq h_norm_k
    · simp only [v', Fin.mk_one, Matrix.cons_val_one]; exact le_of_eq h_norm_j
    · simp only [v']; exact le_of_eq h_norm_i
  have hv'_eq : (fun m => L (![Pi.single k (1 : ℝ), Pi.single j (1 : ℝ), Pi.single i (1 : ℝ)] m)) = v' := rfl
  rw [hv'_eq]
  calc |iteratedFDeriv ℝ 3 f x v'|
      = ‖iteratedFDeriv ℝ 3 f x v'‖ := Real.norm_eq_abs _
    _ ≤ ‖iteratedFDeriv ℝ 3 f x‖ * ‖v'‖ ^ 3 :=
        (iteratedFDeriv ℝ 3 f x).le_opNorm_mul_pow_of_le (le_refl ‖v'‖)
    _ ≤ ‖iteratedFDeriv ℝ 3 f x‖ * 1 ^ 3 := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        apply pow_le_pow_left₀ (norm_nonneg _) h_v'_norm
    _ = ‖iteratedFDeriv ℝ 3 f x‖ := by ring


/-- Each coordinate of the Euclidean gradient' is bounded by the fderiv operator norm.

This follows from `eGrad f x i = ∂ᵢf(x)` being a directional derivative in the i-th direction,
and the operator norm bound `|L(eᵢ)| ≤ ‖L‖ * ‖eᵢ‖`. -/
lemma eGrad_le_fderiv_norm {n : ℕ} (f : GaussianSpaceEuc n → ℝ) (x : GaussianSpaceEuc n)
    (i : Fin n) (hf : DifferentiableAt ℝ f x) :
    |eGrad f x i| ≤ ‖fderiv ℝ f x‖ := by
  -- `eGrad f x i = (fderiv f x) (toLp eᵢ)` and `‖toLp eᵢ‖ = 1`
  simp only [eGrad]
  let g := fun y : Fin n → ℝ => f (WithLp.toLp 2 y)
  let equiv := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)
  have h_g_diff : DifferentiableAt ℝ g x.ofLp := by
    apply DifferentiableAt.comp
    · exact hf
    · exact equiv.symm.differentiableAt
  have h_grad_eq : gradient' g x.ofLp i = fderiv ℝ g x.ofLp (Pi.single i 1) :=
    gradient_eq_fderiv i h_g_diff
  have h_toLp_single_norm : ‖WithLp.toLp 2 (Pi.single i (1 : ℝ) : Fin n → ℝ)‖ = 1 := by
    have h :
        ‖WithLp.toLp 2 (Pi.single i (1 : ℝ) : Fin n → ℝ)‖ = ‖(1 : ℝ)‖ :=
      PiLp.norm_single (p := (2 : ENNReal)) (β := fun _ : Fin n => ℝ) i (1 : ℝ)
    exact h.trans (by simp)
  have h_abs_eq_norm : |gradient' g x.ofLp i| = ‖gradient' g x.ofLp i‖ :=
    (Real.norm_eq_abs _).symm
  rw [h_abs_eq_norm, h_grad_eq]
  have h_g_eq_comp : g = f ∘ (equiv.symm : (Fin n → ℝ) → GaussianSpaceEuc n) := rfl
  have h_chain := fderiv_comp x.ofLp hf equiv.symm.differentiableAt
  have h_fderiv_equiv : fderiv ℝ (equiv.symm : (Fin n → ℝ) → GaussianSpaceEuc n) x.ofLp =
      (equiv.symm : _ →L[ℝ] _) := equiv.symm.fderiv
  rw [h_g_eq_comp]
  simp only [Function.comp_def] at h_chain ⊢
  rw [h_chain, h_fderiv_equiv]
  simp only [ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe, Function.comp_apply]
  calc ‖(fderiv ℝ f (equiv.symm x.ofLp)) (equiv.symm (Pi.single i (1 : ℝ)))‖
      ≤ ‖fderiv ℝ f (equiv.symm x.ofLp)‖ * ‖equiv.symm (Pi.single i (1 : ℝ))‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = ‖fderiv ℝ f (equiv.symm x.ofLp)‖ * ‖WithLp.toLp 2 (Pi.single i (1 : ℝ) : Fin n → ℝ)‖ := rfl
    _ = ‖fderiv ℝ f (equiv.symm x.ofLp)‖ * 1 := by rw [h_toLp_single_norm]
    _ = ‖fderiv ℝ f (equiv.symm x.ofLp)‖ := mul_one _
    _ = ‖fderiv ℝ f x‖ := by rfl

/-- The fderiv of a function on `GaussianSpaceEuc n` equals the sum of partial derivatives.

For `f : GaussianSpaceEuc n → ℝ`, we have `fderiv ℝ f x v = ∑ k, (∂ₖf)(x) * vₖ`. -/
lemma fderiv_eq_sum_eGrad {n : ℕ} (f : GaussianSpaceEuc n → ℝ)
    (x : GaussianSpaceEuc n) (hf : DifferentiableAt ℝ f x) (v : GaussianSpaceEuc n) :
    fderiv ℝ f x v = ∑ k : Fin n, eGrad f x k * v.ofLp k := by
  -- eGrad f x k = gradient' (f ∘ toLp) x.ofLp k = fderiv ℝ (f ∘ toLp) x.ofLp (Pi.single k 1)
  let g := fun y : Fin n → ℝ => f (WithLp.toLp 2 y)
  let equiv := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)
  have h_g_diff : DifferentiableAt ℝ g x.ofLp := by
    apply DifferentiableAt.comp _ hf equiv.symm.differentiableAt
  have h_g_eq_comp : g = f ∘ (equiv.symm : (Fin n → ℝ) → GaussianSpaceEuc n) := rfl
  have h_chain := fderiv_comp x.ofLp hf equiv.symm.differentiableAt
  have h_fderiv_equiv : fderiv ℝ (equiv.symm : (Fin n → ℝ) → GaussianSpaceEuc n) x.ofLp =
      (equiv.symm : _ →L[ℝ] _) := equiv.symm.fderiv
  -- Expand the linear map in the standard basis: `A v = ∑ k, A eₖ * v k`
  have h_fderiv_sum : fderiv ℝ g x.ofLp v.ofLp = ∑ k : Fin n, fderiv ℝ g x.ofLp (Pi.single k 1) * v.ofLp k := by
    have h_v_decomp : v.ofLp = ∑ k : Fin n, v.ofLp k • (Pi.single k (1 : ℝ) : Fin n → ℝ) := by
      ext j
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj
        simp only [ite_eq_right (Ne.symm hkj), mul_zero]
      · intro h
        simp at h
    conv_lhs => rw [h_v_decomp]
    rw [_root_.map_sum]
    congr 1
    ext k
    rw [(fderiv ℝ g x.ofLp).map_smul, smul_eq_mul, mul_comm]
  have h_fderiv_f_eq : fderiv ℝ f x v = fderiv ℝ g x.ofLp v.ofLp := by
    simp only [Function.comp_def] at h_chain
    rw [h_g_eq_comp]
    simp only [Function.comp_def]
    rw [h_chain, h_fderiv_equiv]
    simp only [ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe, Function.comp_apply]
    rfl
  have h_eGrad_eq : ∀ k, eGrad f x k = fderiv ℝ g x.ofLp (Pi.single k 1) := fun k => by
    simp only [eGrad]
    exact gradient_eq_fderiv k h_g_diff
  rw [h_fderiv_f_eq, h_fderiv_sum]
  congr 1
  ext k
  rw [h_eGrad_eq]

/-- The norm of `iteratedFDeriv 𝕜 1 f x` equals the operator norm of `fderiv 𝕜 f x`. -/
lemma norm_iteratedFDeriv_one {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (x : E) :
    ‖iteratedFDeriv ℝ 1 f x‖ = ‖fderiv ℝ f x‖ := by
  rw [← norm_iteratedFDeriv_fderiv (f := f) (n := 0), norm_iteratedFDeriv_zero]

/-- Each entry of the Hessian of `Γf = |∇f|²` satisfies
`|∂ⱼ∂ₖ Γf(x)| ≤ 2n (‖D²f(x)‖² + ‖Df(x)‖ ‖D³f(x)‖)` for a `C³` function `f`. -/
lemma eHess_carreduChampSelf_bound {n : ℕ} (f : GaussianSpaceEuc n → ℝ)
    (hf : ContDiff ℝ 3 f) (x : GaussianSpaceEuc n) (j k : Fin n) :
    |eHess (carreduChampSelfEuc f) x j k| ≤
      2 * n * (‖iteratedFDeriv ℝ 2 f x‖^2 + ‖fderiv ℝ f x‖ * ‖iteratedFDeriv ℝ 3 f x‖) := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by simpa using withTopNatInf_two_le_three)
  have hf_diff : DifferentiableAt ℝ f x := (hf.differentiable (by decide)).differentiableAt
  rw [eHess_carreduChampSelf f hf x j k]
  rw [abs_mul, abs_of_pos (by norm_num : (2 : ℝ) > 0)]
  calc 2 * |∑ i : Fin n, (eHess f x i j * eHess f x i k + eGrad f x i * eThirdDeriv f x i j k)|
      ≤ 2 * ∑ i : Fin n, |eHess f x i j * eHess f x i k + eGrad f x i * eThirdDeriv f x i j k| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
    _ ≤ 2 * ∑ i : Fin n, (|eHess f x i j * eHess f x i k| + |eGrad f x i * eThirdDeriv f x i j k|) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Finset.sum_le_sum; intro i _
        exact abs_add_le _ _
    _ = 2 * ∑ i : Fin n, (|eHess f x i j| * |eHess f x i k| + |eGrad f x i| * |eThirdDeriv f x i j k|) := by
        congr 1; apply Finset.sum_congr rfl; intro i _
        rw [abs_mul, abs_mul]
    _ ≤ 2 * ∑ i : Fin n, (‖iteratedFDeriv ℝ 2 f x‖^2 + ‖fderiv ℝ f x‖ * ‖iteratedFDeriv ℝ 3 f x‖) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Finset.sum_le_sum; intro i _
        apply add_le_add
        · calc |eHess f x i j| * |eHess f x i k|
              ≤ ‖iteratedFDeriv ℝ 2 f x‖ * ‖iteratedFDeriv ℝ 2 f x‖ := by
                apply mul_le_mul (eHess_le_iteratedFDeriv_norm f hf2 x i j)
                  (eHess_le_iteratedFDeriv_norm f hf2 x i k) (abs_nonneg _) (norm_nonneg _)
            _ = ‖iteratedFDeriv ℝ 2 f x‖^2 := by ring
        · apply mul_le_mul (eGrad_le_fderiv_norm f x i hf_diff)
            (eThirdDeriv_le_iteratedFDeriv_norm f hf x i j k) (abs_nonneg _) (norm_nonneg _)
    _ = 2 * n * (‖iteratedFDeriv ℝ 2 f x‖^2 + ‖fderiv ℝ f x‖ * ‖iteratedFDeriv ℝ 3 f x‖) := by
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        ring

/-- The Laplacian of `|∇f|²` for a `C³` function `f`:
`Δ(|∇f|²) = 2|Hess f|² + 2⟨∇f, ∇(Δf)⟩`. -/
lemma eLaplacian_carreduChampSelf {n : ℕ} (f : GaussianSpaceEuc n → ℝ)
    (hf : ContDiff ℝ 3 f) (x : GaussianSpaceEuc n) :
    eLaplacian (carreduChampSelfEuc f) x =
      2 * eHessNormSq f x + 2 * ∑ i : Fin n, eGrad f x i * eGrad (eLaplacian f) x i := by
  -- By product rule: ∂ₖₖ(Σᵢ (∂ᵢf)²) = Σᵢ 2((∂ᵢₖf)² + (∂ᵢf)(∂ᵢₖₖf))
  -- Summing over k: Δ(|∇f|²) = 2Σᵢₖ(∂ᵢₖf)² + 2Σᵢ(∂ᵢf)(Σₖ∂ᵢₖₖf) = 2|Hess f|² + 2⟨∇f, ∇(Δf)⟩
  simp only [eLaplacian, eHessNormSq]
  have h_diag : ∀ k : Fin n, eHess (carreduChampSelfEuc f) x k k =
      2 * ∑ i : Fin n, ((eHess f x i k)^2 + eGrad f x i * eThirdDeriv f x i k k) :=
    fun k => eHess_carreduChampSelf_diag f hf x k
  simp_rw [h_diag]
  have h_third : ∀ i : Fin n, ∑ k : Fin n, eThirdDeriv f x i k k = eGrad (eLaplacian f) x i :=
    fun i => sum_third_deriv_eq_eGrad_eLaplacian f hf x i
  have h1 : ∀ k : Fin n, 2 * ∑ i : Fin n, (eHess f x i k ^ 2 + eGrad f x i * eThirdDeriv f x i k k) =
      ∑ i : Fin n, (2 * eHess f x i k ^ 2 + 2 * eGrad f x i * eThirdDeriv f x i k k) := fun k => by
    rw [Finset.mul_sum]; congr 1; ext i; ring
  simp_rw [h1]
  have h2 : ∀ k : Fin n, ∑ i : Fin n, (2 * eHess f x i k ^ 2 + 2 * eGrad f x i * eThirdDeriv f x i k k) =
      ∑ i : Fin n, 2 * eHess f x i k ^ 2 + ∑ i : Fin n, 2 * eGrad f x i * eThirdDeriv f x i k k := fun k => by
    exact Finset.sum_add_distrib
  simp_rw [h2, Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  conv_lhs =>
    arg 2
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  have h3 : ∑ i : Fin n, ∑ k : Fin n, 2 * eHess f x i k ^ 2 = 2 * ∑ i : Fin n, ∑ j : Fin n, eHess f x i j ^ 2 := by
    rw [Finset.mul_sum]; congr 1; ext i; rw [Finset.mul_sum]
  rw [h3]
  have h4 : ∑ i : Fin n, ∑ k : Fin n, 2 * eGrad f x i * eThirdDeriv f x i k k =
      2 * ∑ i : Fin n, eGrad f x i * eGrad (eLaplacian f) x i := by
    rw [Finset.mul_sum]; congr 1; ext i
    rw [← Finset.mul_sum, h_third i]; ring
  rw [h4]

/-- The gradient of the drift term `⟨x, ∇f⟩` for a `C²` function `f`:
`∂ₖ(Σⱼ xⱼ · ∂ⱼf) = ∂ₖf + Σⱼ xⱼ · ∂ⱼ∂ₖf`, i.e. `∇⟨x, ∇f⟩ = ∇f + Hess(f) · x`. -/
lemma eGrad_drift {n : ℕ} (f : GaussianSpaceEuc n → ℝ)
    (hf : ContDiff ℝ 2 f) (x : GaussianSpaceEuc n) (k : Fin n) :
    eGrad (fun y => ∑ j : Fin n, y.ofLp j * eGrad f y j) x k =
      eGrad f x k + ∑ j : Fin n, x.ofLp j * eHess f x j k := by
  -- By Leibniz rule: ∂ₖ(Σⱼ xⱼ · ∂ⱼf) = δₖⱼ · ∂ⱼf + Σⱼ xⱼ · ∂ⱼₖf = ∂ₖf + Σⱼ xⱼ · ∂ⱼₖf
  simp only [eGrad, eHess]
  let g : (Fin n → ℝ) → ℝ := fun y => f (WithLp.toLp 2 y)
  let coords := x.ofLp
  have hg : ContDiff ℝ 2 g := hf.comp PiLp.contDiff_toLp
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have h_grad_eq : ∀ y i, gradient' g y i = fderiv ℝ g y (Pi.single i 1) :=
    fun y i => gradient'_apply_eq_fderiv_pi_single g y (hg1.differentiable_one.differentiableAt) i
  conv_lhs => simp only [← show g = (fun y => f (WithLp.toLp 2 y)) from rfl]
  conv_rhs => simp only [← show g = (fun y => f (WithLp.toLp 2 y)) from rfl]
  simp only [h_grad_eq]
  simp only [gradient']
  have hfderiv_g : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  have h_grad_diff : ∀ j, Differentiable ℝ (fun y => (fderiv ℝ g y) (Pi.single j 1)) := fun j => by
    have h1 : Differentiable ℝ (fderiv ℝ g) := hfderiv_g.differentiable (by simp)
    exact h1.clm_apply (differentiable_const _)
  let term : Fin n → (Fin n → ℝ) → ℝ := fun j y => y j * (fderiv ℝ g y) (Pi.single j 1)
  have h_term_diff : ∀ j, Differentiable ℝ (term j) := fun j => by
    have hy_diff : Differentiable ℝ (fun y : Fin n → ℝ => y j) := differentiable_apply j
    have hgrad_j_diff : Differentiable ℝ (fun y => (fderiv ℝ g y) (Pi.single j 1)) := h_grad_diff j
    exact hy_diff.mul hgrad_j_diff
  have h_sum_diff : Differentiable ℝ (fun y => ∑ j : Fin n, term j y) :=
    Differentiable.fun_sum (fun j _ => h_term_diff j)
  have h_fderiv_sum : ∀ y, fderiv ℝ (fun y => ∑ j : Fin n, term j y) y =
      ∑ j : Fin n, fderiv ℝ (term j) y := fun y => by
    rw [fderiv_fun_sum (fun j _ => (h_term_diff j).differentiableAt)]
  -- Product rule for each term
  have h_fderiv_term : ∀ j y, fderiv ℝ (term j) y =
      y j • fderiv ℝ (fun z => (fderiv ℝ g z) (Pi.single j 1)) y +
      (fderiv ℝ g y) (Pi.single j 1) • fderiv ℝ (fun z : Fin n → ℝ => z j) y := fun j y => by
    have hy_diff : DifferentiableAt ℝ (fun z : Fin n → ℝ => z j) y := (differentiable_apply j).differentiableAt
    have hgrad_j_diff : DifferentiableAt ℝ (fun z => (fderiv ℝ g z) (Pi.single j 1)) y :=
      (h_grad_diff j).differentiableAt
    exact fderiv_mul hy_diff hgrad_j_diff
  have h_fderiv_proj : ∀ j y, fderiv ℝ (fun z : Fin n → ℝ => z j) y = ContinuousLinearMap.proj j := fun j y => by
    exact (hasFDerivAt_apply j y).fderiv
  have h_proj_single : ∀ j, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j (Pi.single k (1 : ℝ)) = if j = k then 1 else 0 := fun j => by
    simp only [ContinuousLinearMap.proj_apply, Pi.single_apply]
  have h_update_self : Function.update coords k (coords k) = coords := Function.update_eq_self k coords
  have h_sum_split : ∀ (F : Fin n → ℝ), ∑ j : Fin n, F j = F k + ∑ j ∈ Finset.filter (· ≠ k) Finset.univ, F j := fun F => by
    rw [← Finset.add_sum_erase Finset.univ F (Finset.mem_univ k)]
    congr 1
    apply Finset.sum_congr
    · ext j; simp only [Finset.mem_erase, ne_eq, Finset.mem_univ, and_comm, true_and, Finset.mem_filter]
    · intros; rfl
  simp only [Function.comp_def]
  have hfderiv_g : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  have h_grad_diff : ∀ j, Differentiable ℝ (fun y => (fderiv ℝ g y) (Pi.single j 1)) := fun j => by
    have h1 : Differentiable ℝ (fderiv ℝ g) := hfderiv_g.differentiable (by simp)
    exact h1.clm_apply (differentiable_const _)
  have h_update_diff : DifferentiableAt ℝ (fun t => Function.update coords k t) (coords k) :=
    (hasFDerivAt_update coords (coords k)).differentiableAt
  have h_term_diff : ∀ j, DifferentiableAt ℝ
      (fun t => (Function.update coords k t) j * (fderiv ℝ g (Function.update coords k t)) (Pi.single j 1))
      (coords k) := fun j => by
    have h_grad_comp_j : DifferentiableAt ℝ (fun t => (fderiv ℝ g (Function.update coords k t)) (Pi.single j 1)) (coords k) :=
      DifferentiableAt.comp _ (h_grad_diff j).differentiableAt h_update_diff
    by_cases hjk : j = k
    · -- j = k: term is t * (fderiv g (update k t))(e_k)
      subst hjk
      simp only [Function.update_self]
      exact differentiableAt_id.mul h_grad_comp_j
    · -- j ≠ k: term is (coords j) * (fderiv g (update k t))(e_j), a constant times a composition
      have h_eq : ∀ t, (Function.update coords k t) j = coords j := fun t => Function.update_of_ne hjk t coords
      simp_rw [h_eq]
      exact (differentiableAt_const _).mul h_grad_comp_j
  have h_sum_diff : DifferentiableAt ℝ (fun t => ∑ j : Fin n, (Function.update coords k t) j *
      (fderiv ℝ g (Function.update coords k t)) (Pi.single j 1)) (coords k) :=
    DifferentiableAt.fun_sum (fun j _ => h_term_diff j)
  have h_fderiv_eq : fderiv ℝ (fun t => ∑ j : Fin n, (Function.update coords k t) j *
      (fderiv ℝ g (Function.update coords k t)) (Pi.single j 1)) (coords k) =
      ∑ j : Fin n, fderiv ℝ (fun t => (Function.update coords k t) j *
        (fderiv ℝ g (Function.update coords k t)) (Pi.single j 1)) (coords k) :=
    fderiv_fun_sum (fun j _ => h_term_diff j)
  rw [h_fderiv_eq]
  simp only [_root_.sum_apply]
  have h_prod_rule : ∀ j, (fderiv ℝ (fun t => (Function.update coords k t) j *
      (fderiv ℝ g (Function.update coords k t)) (Pi.single j 1)) (coords k)) 1 =
      (if j = k then 1 else 0) * (fderiv ℝ g coords) (Pi.single j 1) +
      coords j * (fderiv ℝ (fun t => (fderiv ℝ g (Function.update coords k t)) (Pi.single j 1)) (coords k)) 1 := fun j => by
    have h_update_diff : DifferentiableAt ℝ (fun t => Function.update coords k t) (coords k) :=
      (hasFDerivAt_update coords (coords k)).differentiableAt
    have h_grad_comp : DifferentiableAt ℝ (fun t => (fderiv ℝ g (Function.update coords k t)) (Pi.single j 1)) (coords k) :=
      DifferentiableAt.comp _ (h_grad_diff j).differentiableAt h_update_diff
    by_cases hjk : j = k
    · -- j = k case: term is t * (fderiv g (update k t))(e_k)
      cases hjk
      simp only
      simp_rw [Function.update_self]
      have hd1 : DifferentiableAt ℝ (fun t => t) (coords k) := differentiableAt_id
      have h_eq : (fun t => t * (fderiv ℝ g (Function.update coords k t)) (Pi.single k 1)) =
          (fun t => t) * (fun t => (fderiv ℝ g (Function.update coords k t)) (Pi.single k 1)) := rfl
      rw [h_eq, fderiv_mul hd1 h_grad_comp]
      simp only [add_apply, smul_apply, smul_eq_mul]
      simp only [fderiv_eq_smul_deriv, smul_eq_mul, one_mul, Function.update_eq_self, fderiv_fun_id,
        ContinuousLinearMap.coe_id', id_eq, mul_one, ↓reduceIte]
      ring
    · -- j ≠ k case
      rw [ite_eq_right hjk]
      have h_const : ∀ t, (Function.update coords k t) j = coords j := fun t => Function.update_of_ne hjk t coords
      simp_rw [h_const]
      have hd1 : DifferentiableAt ℝ (fun _ : ℝ => coords j) (coords k) := differentiableAt_const (coords j)
      have h_eq : (fun t => coords j * (fderiv ℝ g (Function.update coords k t)) (Pi.single j 1)) =
          (fun _ => coords j) * (fun t => (fderiv ℝ g (Function.update coords k t)) (Pi.single j 1)) := rfl
      rw [h_eq, fderiv_mul hd1 h_grad_comp]
      simp only [add_apply, smul_apply, smul_eq_mul]
      simp only [fderiv_eq_smul_deriv, smul_eq_mul, one_mul, Function.update_eq_self, fderiv_fun_const, Pi.zero_apply,
        zero_apply, mul_zero, add_zero, zero_mul, zero_add]
  simp_rw [h_prod_rule]
  -- `Σⱼ (δⱼₖ ∂ⱼg + coordsⱼ ∂ⱼₖg) = ∂ₖg + Σⱼ coordsⱼ ∂ⱼₖg`
  rw [Finset.sum_add_distrib]
  simp only [ite_mul, one_mul, zero_mul]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rfl

/-- The Ornstein–Uhlenbeck generator is the Laplacian minus the drift: `Lf = Δf - ⟨x, ∇f⟩` for a
`C²` function `f`, with `Δ = eLaplacian` and `∇ = eGrad`. -/
lemma ouGeneratorEuc_eq_eLaplacian_sub_drift {n : ℕ} (f : GaussianSpaceEuc n → ℝ)
    (hf : ContDiff ℝ 2 f) (x : GaussianSpaceEuc n) :
    ouGeneratorEuc f x = eLaplacian f x - ∑ j : Fin n, x.ofLp j * eGrad f x j := by
  let g : (Fin n → ℝ) → ℝ := fun y => f (WithLp.toLp 2 y)
  let coords := x.ofLp
  have hg : ContDiff ℝ 2 g := hf.comp PiLp.contDiff_toLp
  simp only [ouGeneratorEuc]
  -- `ouGenerator g coords = ∑ i, (D²g coords ![eᵢ, eᵢ] - coords i * gradient' g coords i)`
  simp only [ouGenerator]
  rw [Finset.sum_sub_distrib]
  -- The drift terms are identical since eGrad f x j = gradient' g coords j
  have h_drift : ∀ j : Fin n, x.ofLp j * eGrad f x j = coords j * gradient' g coords j := by
    intro j; rfl
  simp_rw [h_drift]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  unfold eHess
  have hg_diff : Differentiable ℝ g := hg.differentiable (by decide)
  have h_diff_fderiv : Differentiable ℝ (fderiv ℝ g) := by
    intro y
    have hcont : ContDiffAt ℝ 1 (fderiv ℝ g) y :=
      (hg.contDiffAt.fderiv_right (m := 1) (by norm_cast))
    exact hcont.differentiableAt (by simp)
  show fderiv ℝ (fderiv ℝ g) coords (Pi.single i 1) (Pi.single i 1) =
       fderiv ℝ (fun t => gradient' g (Function.update coords i t) i) (coords i) 1
  symm
  have h_grad_eq : ∀ t, gradient' g (Function.update coords i t) i =
      fderiv ℝ g (Function.update coords i t) (Pi.single i 1) := by
    intro t; exact gradient_eq_fderiv i (hg_diff _)
  simp only [h_grad_eq]
  have h_update_i_diff : DifferentiableAt ℝ (fun t => Function.update coords i t) (coords i) :=
    (hasFDerivAt_update coords (coords i)).differentiableAt
  have h_update_i_1 : fderiv ℝ (fun t => Function.update coords i t) (coords i) 1 = Pi.single i 1 := by
    rw [fderiv_update coords (coords i)]
    ext k; simp only [ContinuousLinearMap.pi_apply, Pi.single_apply]
    split_ifs with hk
    · simp only [ContinuousLinearMap.id_apply]
    · simp only [zero_apply]
  have h1 : HasFDerivAt (fun t => Function.update coords i t)
      (fderiv ℝ (fun t => Function.update coords i t) (coords i)) (coords i) :=
    h_update_i_diff.hasFDerivAt
  have h2 : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) coords) coords :=
    (h_diff_fderiv coords).hasFDerivAt
  have h_comp_fderiv : HasFDerivAt (fderiv ℝ g ∘ (fun t => Function.update coords i t))
      (fderiv ℝ (fderiv ℝ g) coords ∘L fderiv ℝ (fun t => Function.update coords i t) (coords i)) (coords i) := by
    apply HasFDerivAt.comp (coords i)
    · simp only [Function.update_eq_self]; exact h2
    · exact h1
  have h_id : HasFDerivAt (id : ((Fin n → ℝ) →L[ℝ] ℝ) → ((Fin n → ℝ) →L[ℝ] ℝ))
      (ContinuousLinearMap.id ℝ ((Fin n → ℝ) →L[ℝ] ℝ)) (fderiv ℝ g coords) :=
    (ContinuousLinearMap.id ℝ _).hasFDerivAt
  let ei : Fin n → ℝ := Pi.single i (1 : ℝ)
  have h_const : HasFDerivAt (fun _ : ((Fin n → ℝ) →L[ℝ] ℝ) => ei)
      (0 : ((Fin n → ℝ) →L[ℝ] ℝ) →L[ℝ] (Fin n → ℝ)) (fderiv ℝ g coords) :=
    hasFDerivAt_const ei (fderiv ℝ g coords)
  have h_eval : HasFDerivAt (fun L : (Fin n → ℝ) →L[ℝ] ℝ => L ei)
      ((fderiv ℝ g coords).comp 0 + (ContinuousLinearMap.id ℝ _).flip ei)
      (fderiv ℝ g coords) :=
    HasFDerivAt.clm_apply h_id h_const
  have h_eval' : HasFDerivAt (fun L : (Fin n → ℝ) →L[ℝ] ℝ => L ei)
      ((ContinuousLinearMap.id ℝ ((Fin n → ℝ) →L[ℝ] ℝ)).flip ei)
      (fderiv ℝ g coords) := by
    simpa using h_eval
  have h_full : HasFDerivAt (fun t => fderiv ℝ g (Function.update coords i t) ei)
      (((ContinuousLinearMap.id ℝ ((Fin n → ℝ) →L[ℝ] ℝ)).flip ei) ∘L
       (fderiv ℝ (fderiv ℝ g) coords ∘L fderiv ℝ (fun t => Function.update coords i t) (coords i))) (coords i) := by
    have h_comp_fderiv2 : HasFDerivAt ((fun L : (Fin n → ℝ) →L[ℝ] ℝ => L ei) ∘
        (fderiv ℝ g ∘ (fun t => Function.update coords i t)))
        (((ContinuousLinearMap.id ℝ ((Fin n → ℝ) →L[ℝ] ℝ)).flip ei) ∘L
         (fderiv ℝ (fderiv ℝ g) coords ∘L fderiv ℝ (fun t => Function.update coords i t) (coords i))) (coords i) := by
      apply HasFDerivAt.comp (coords i) _ h_comp_fderiv
      simp only [Function.comp_apply, Function.update_eq_self]
      exact h_eval'
    exact h_comp_fderiv2
  rw [h_full.fderiv]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.id_apply]
  rw [h_update_i_1]

/-- The gradient' distributes over subtraction.

For differentiable f₁, f₂: ∇(f₁ - f₂) = ∇f₁ - ∇f₂. -/
lemma eGrad_sub {n : ℕ} (f₁ f₂ : GaussianSpaceEuc n → ℝ)
    (hf₁ : ContDiff ℝ 1 f₁) (hf₂ : ContDiff ℝ 1 f₂)
    (x : GaussianSpaceEuc n) (k : Fin n) :
    eGrad (f₁ - f₂) x k = eGrad f₁ x k - eGrad f₂ x k := by
  simp only [eGrad]
  let coords := x.ofLp
  let g₁ : (Fin n → ℝ) → ℝ := fun y => f₁ (WithLp.toLp 2 y)
  let g₂ : (Fin n → ℝ) → ℝ := fun y => f₂ (WithLp.toLp 2 y)
  let g_sub : (Fin n → ℝ) → ℝ := fun y => (f₁ - f₂) (WithLp.toLp 2 y)
  have hg₁ : ContDiff ℝ 1 g₁ := hf₁.comp PiLp.contDiff_toLp
  have hg₂ : ContDiff ℝ 1 g₂ := hf₂.comp PiLp.contDiff_toLp
  have hg_sub : ContDiff ℝ 1 g_sub := (hf₁.sub hf₂).comp PiLp.contDiff_toLp
  have hg₁_diff : DifferentiableAt ℝ g₁ coords := hg₁.differentiable_one.differentiableAt
  have hg₂_diff : DifferentiableAt ℝ g₂ coords := hg₂.differentiable_one.differentiableAt
  have hg_sub_diff : DifferentiableAt ℝ g_sub coords := hg_sub.differentiable_one.differentiableAt
  rw [gradient'_apply_eq_fderiv_pi_single g_sub coords hg_sub_diff k]
  rw [gradient'_apply_eq_fderiv_pi_single g₁ coords hg₁_diff k]
  rw [gradient'_apply_eq_fderiv_pi_single g₂ coords hg₂_diff k]
  have h_eq : g_sub = g₁ - g₂ := by
    ext y; simp only [Pi.sub_apply, g_sub, g₁, g₂]
  rw [h_eq, fderiv_sub hg₁_diff hg₂_diff]
  simp only [sub_apply]

/-- The Laplacian `y ↦ eLaplacian f y` is `C^m` when `f` is `C^(m+2)`. -/
lemma eLaplacian_contDiff {n : ℕ} {m : ℕ∞} (f : GaussianSpaceEuc n → ℝ)
    (hf : ContDiff ℝ (m + 2) f) :
    ContDiff ℝ m (fun y => eLaplacian f y) := by
  simp only [eLaplacian]
  apply ContDiff.sum
  intro i _
  exact eHess_contDiff f hf i i

/-- Symmetry of the Hessian: ∂²f/∂xᵢ∂xⱼ = ∂²f/∂xⱼ∂xᵢ for C² functions.

This is Schwarz's theorem for equality of mixed partial derivatives. The proof uses the
symmetry of the second Fréchet derivative (`IsSymmSndFDerivAt`) and identifies `eHess` with
the second Fréchet derivative on unit vectors via the chain rule. -/
lemma eHess_symmetric {n : ℕ} (f : GaussianSpaceEuc n → ℝ)
    (hf : ContDiff ℝ 2 f) (x : GaussianSpaceEuc n) (i j : Fin n) :
    eHess f x i j = eHess f x j i := by
  let g : (Fin n → ℝ) → ℝ := fun y => f (WithLp.toLp 2 y)
  let coords := x.ofLp
  have hg : ContDiff ℝ 2 g := hf.comp PiLp.contDiff_toLp
  have hg_diff : Differentiable ℝ g := hg.differentiable (by decide)
  have h_symm : IsSymmSndFDerivAt ℝ g coords :=
    ContDiffAt.isSymmSndFDerivAt hg.contDiffAt (by simp only [minSmoothness_of_isRCLikeNormedField]; rfl)
  -- `eHess f x i j` is the mixed partial `∂ⱼ∂ᵢf`, symmetric in `i, j` by Schwarz's theorem
  have h_diff_fderiv : Differentiable ℝ (fderiv ℝ g) := by
    intro y
    have hcont : ContDiffAt ℝ 1 (fderiv ℝ g) y :=
      (hg.contDiffAt.fderiv_right (m := 1) (by norm_cast))
    exact hcont.differentiableAt (by simp)
  have h_update_i_diff : DifferentiableAt ℝ (fun t => Function.update coords i t) (coords i) :=
    (hasFDerivAt_update coords (coords i)).differentiableAt
  have h_update_j_diff : DifferentiableAt ℝ (fun t => Function.update coords j t) (coords j) :=
    (hasFDerivAt_update coords (coords j)).differentiableAt
  have h_update_i_1 : fderiv ℝ (fun t => Function.update coords i t) (coords i) 1 = Pi.single i 1 := by
    rw [fderiv_update coords (coords i)]
    ext k; simp only [ContinuousLinearMap.pi_apply, Pi.single_apply]
    split_ifs with hk
    · simp only [ContinuousLinearMap.id_apply]
    · simp only [zero_apply]
  have h_update_j_1 : fderiv ℝ (fun t => Function.update coords j t) (coords j) 1 = Pi.single j 1 := by
    rw [fderiv_update coords (coords j)]
    ext k; simp only [ContinuousLinearMap.pi_apply, Pi.single_apply]
    split_ifs with hk
    · simp only [ContinuousLinearMap.id_apply]
    · simp only [zero_apply]
  -- eHess f x a b = fderiv ℝ (fun t => gradient' g (update coords b t) a) (coords b) 1
  -- So this equals fderiv ℝ (fderiv ℝ g) coords (Pi.single b 1) (Pi.single a 1)
  have h_eHess_eq : ∀ (a b : Fin n),
      eHess f x a b = fderiv ℝ (fderiv ℝ g) coords (Pi.single b 1) (Pi.single a 1) := by
    intro a b
    unfold eHess
    have h_inner_diff : Differentiable ℝ (fun t => gradient' g (Function.update coords b t) a) := by
      intro t
      have h_eq : (fun s => gradient' g (Function.update coords b s) a) =
                  (fun s => fderiv ℝ g (Function.update coords b s) (Pi.single a 1)) := by
        ext s; exact gradient_eq_fderiv a (hg_diff _)
      rw [h_eq]
      have h1 : DifferentiableAt ℝ (fun s => Function.update coords b s) t :=
        (hasFDerivAt_update coords t).differentiableAt
      have h2 : DifferentiableAt ℝ (fderiv ℝ g) (Function.update coords b t) := h_diff_fderiv _
      exact (h2.comp t h1).clm_apply (differentiableAt_const _)
    show fderiv ℝ (fun t => gradient' g (Function.update coords b t) a) (coords b) 1 =
         fderiv ℝ (fderiv ℝ g) coords (Pi.single b 1) (Pi.single a 1)
    have h_grad_eq : ∀ t, gradient' g (Function.update coords b t) a =
        fderiv ℝ g (Function.update coords b t) (Pi.single a 1) := by
      intro t; exact gradient_eq_fderiv a (hg_diff _)
    simp only [h_grad_eq]
    have h_update_b_diff : DifferentiableAt ℝ (fun t => Function.update coords b t) (coords b) :=
      (hasFDerivAt_update coords (coords b)).differentiableAt
    have h_update_b_1 : fderiv ℝ (fun t => Function.update coords b t) (coords b) 1 = Pi.single b 1 := by
      rw [fderiv_update coords (coords b)]
      ext k; simp only [ContinuousLinearMap.pi_apply, Pi.single_apply]
      split_ifs with hk
      · simp only [ContinuousLinearMap.id_apply]
      · simp only [zero_apply]
    have h1 : HasFDerivAt (fun t => Function.update coords b t)
        (fderiv ℝ (fun t => Function.update coords b t) (coords b)) (coords b) :=
      h_update_b_diff.hasFDerivAt
    have h2 : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) coords) coords :=
      (h_diff_fderiv coords).hasFDerivAt
    have h_comp_fderiv : HasFDerivAt (fderiv ℝ g ∘ (fun t => Function.update coords b t))
        (fderiv ℝ (fderiv ℝ g) coords ∘L fderiv ℝ (fun t => Function.update coords b t) (coords b)) (coords b) := by
      apply HasFDerivAt.comp (coords b)
      · simp only [Function.update_eq_self]; exact h2
      · exact h1
    let v_a : Fin n → ℝ := Pi.single a 1
    have h_id : HasFDerivAt (id : ((Fin n → ℝ) →L[ℝ] ℝ) → ((Fin n → ℝ) →L[ℝ] ℝ))
        (ContinuousLinearMap.id ℝ ((Fin n → ℝ) →L[ℝ] ℝ)) (fderiv ℝ g coords) :=
      (ContinuousLinearMap.id ℝ _).hasFDerivAt
    have h_const : HasFDerivAt (fun _ : ((Fin n → ℝ) →L[ℝ] ℝ) => v_a)
        (0 : ((Fin n → ℝ) →L[ℝ] ℝ) →L[ℝ] (Fin n → ℝ)) (fderiv ℝ g coords) :=
      hasFDerivAt_const v_a (fderiv ℝ g coords)
    have h_eval : HasFDerivAt (fun L : (Fin n → ℝ) →L[ℝ] ℝ => L v_a)
        ((fderiv ℝ g coords).comp 0 + (ContinuousLinearMap.id ℝ _).flip v_a)
        (fderiv ℝ g coords) :=
      HasFDerivAt.clm_apply h_id h_const
    have h_eval' : HasFDerivAt (fun L : (Fin n → ℝ) →L[ℝ] ℝ => L v_a)
        ((ContinuousLinearMap.id ℝ ((Fin n → ℝ) →L[ℝ] ℝ)).flip v_a)
        (fderiv ℝ g coords) := by
      simpa using h_eval
    have h_full : HasFDerivAt (fun t => fderiv ℝ g (Function.update coords b t) v_a)
        (((ContinuousLinearMap.id ℝ ((Fin n → ℝ) →L[ℝ] ℝ)).flip v_a) ∘L
         (fderiv ℝ (fderiv ℝ g) coords ∘L fderiv ℝ (fun t => Function.update coords b t) (coords b))) (coords b) := by
      have h_comp_fderiv2 : HasFDerivAt ((fun L : (Fin n → ℝ) →L[ℝ] ℝ => L v_a) ∘
          (fderiv ℝ g ∘ (fun t => Function.update coords b t)))
          (((ContinuousLinearMap.id ℝ ((Fin n → ℝ) →L[ℝ] ℝ)).flip v_a) ∘L
           (fderiv ℝ (fderiv ℝ g) coords ∘L fderiv ℝ (fun t => Function.update coords b t) (coords b))) (coords b) := by
        apply HasFDerivAt.comp (coords b) _ h_comp_fderiv
        simp only [Function.comp_apply, Function.update_eq_self]
        exact h_eval'
      exact h_comp_fderiv2
    rw [h_full.fderiv]
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.id_apply]
    rw [h_update_b_1]
  rw [h_eHess_eq i j, h_eHess_eq j i]
  exact h_symm (Pi.single j 1) (Pi.single i 1)

/-- Bochner's identity for the Ornstein–Uhlenbeck generator: Γ₂(f) = |Hess f|²_F + Γ(f) for a
`C³` function `f`.

For the Ornstein–Uhlenbeck generator L = Δ - x·∇ on Gaussian space:

  Γ₂(f) = ½(L(|∇f|²) - 2⟨∇f, ∇(Lf)⟩) = |Hess f|² + |∇f|²

The proof combines:
- `eLaplacian_carreduChampSelf`: Δ(|∇f|²) = 2|Hess f|² + 2⟨∇f, ∇(Δf)⟩
- `eGrad_carreduChampSelf`: ∇(|∇f|²) = 2 Hess(f)·∇f
- `eGrad_drift`: ∇(⟨x, ∇f⟩) = ∇f + Hess(f)·x

The cross-terms ⟨∇f, ∇(Δf)⟩ and ⟨∇f, Hess(f)·x⟩ cancel between L(|∇f|²) and 2Γ(f, Lf).
-/
lemma carreduChamp2Euc_eq_hessNormSq_add_gamma {n : ℕ} (f : GaussianSpaceEuc n → ℝ)
    (hf : ContDiff ℝ 3 f) (x : GaussianSpaceEuc n) :
    carreduChamp2Euc f x = eHessNormSq f x + carreduChampSelfEuc f x := by
  -- Unfold Γ₂(f) = ½(L(Γ(f)) - 2Γ(f, Lf))
  simp only [carreduChamp2Euc]
  let Γf : GaussianSpaceEuc n → ℝ := fun y => carreduChampSelfEuc f y
  let Lf : GaussianSpaceEuc n → ℝ := fun y => ouGeneratorEuc f y
  -- Expand the Laplacian and drift terms using the helper identities, then cancel cross terms.
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  -- L(Γf) = Δ(Γf) - ⟨x, ∇(Γf)⟩
  -- Δ(Γf) = 2|Hess f|² + 2⟨∇f, ∇(Δf)⟩ by eLaplacian_carreduChampSelf
  have h_laplacian_gamma : eLaplacian Γf x =
      2 * eHessNormSq f x + 2 * ∑ i : Fin n, eGrad f x i * eGrad (eLaplacian f) x i := by
    exact eLaplacian_carreduChampSelf f hf x
  -- ∇(Γf)ₖ = 2 ∑ᵢ (∂ᵢf)(∂ᵢₖf) by eGrad_carreduChampSelf
  have h_grad_gamma : ∀ k : Fin n, eGrad Γf x k = 2 * ∑ i : Fin n, eGrad f x i * eHess f x i k :=
    fun k => eGrad_carreduChampSelf f hf2 x k
  -- ⟨x, ∇(Γf)⟩ = 2 ∑ₖ xₖ ∑ᵢ (∂ᵢf)(∂ᵢₖf) = 2 ∑ᵢ (∂ᵢf) ∑ₖ xₖ(∂ᵢₖf)
  have h_drift_gamma : ∑ k : Fin n, x.ofLp k * eGrad Γf x k =
      2 * ∑ i : Fin n, eGrad f x i * ∑ k : Fin n, x.ofLp k * eHess f x i k := by
    simp_rw [h_grad_gamma]
    have h_comm : ∀ k, x.ofLp k * (2 * ∑ i : Fin n, eGrad f x i * eHess f x i k) =
                  2 * (x.ofLp k * ∑ i : Fin n, eGrad f x i * eHess f x i k) := fun k => by ring
    simp_rw [h_comm]
    rw [← Finset.mul_sum]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro k _; ring
  -- ∇(Lf)ₖ = ∇(Δf)ₖ - (∂ₖf + ∑ⱼ xⱼ(∂ⱼₖf)) by eGrad_drift
  have h_grad_Lf : ∀ k : Fin n, eGrad Lf x k =
      eGrad (eLaplacian f) x k - eGrad f x k - ∑ j : Fin n, x.ofLp j * eHess f x j k := by
    intro k
    -- Lf = Δf - ⟨x, ∇f⟩ by ouGeneratorEuc_eq_eLaplacian_sub_drift
    -- ∇(Lf) = ∇(Δf) - ∇(⟨x, ∇f⟩) by eGrad_sub
    -- ∇(⟨x, ∇f⟩)ₖ = ∂ₖf + ∑ⱼ xⱼ(∂ⱼₖf) by eGrad_drift
    have h_drift : eGrad (fun y => ∑ j : Fin n, y.ofLp j * eGrad f y j) x k =
        eGrad f x k + ∑ j : Fin n, x.ofLp j * eHess f x j k :=
      eGrad_drift f hf2 x k
    have h_Lf_eq : ∀ y, Lf y = eLaplacian f y - ∑ j : Fin n, y.ofLp j * eGrad f y j :=
      fun y => ouGeneratorEuc_eq_eLaplacian_sub_drift f hf2 y
    have h_Lf_fn_eq : Lf = fun y => eLaplacian f y - ∑ j : Fin n, y.ofLp j * eGrad f y j := by
      ext y
      exact h_Lf_eq y
    rw [h_Lf_fn_eq]
    let lapl : GaussianSpaceEuc n → ℝ := fun y => eLaplacian f y
    let drift : GaussianSpaceEuc n → ℝ := fun y => ∑ j : Fin n, y.ofLp j * eGrad f y j
    have h_lapl_C1 : ContDiff ℝ 1 lapl := by
      have hf3 : ContDiff ℝ (1 + 2) f := hf
      exact eLaplacian_contDiff f hf3
    have h_drift_C1 : ContDiff ℝ 1 drift := by
      simp only [drift]
      apply ContDiff.sum
      intro j _
      apply ContDiff.mul
      · -- the coordinate `y.ofLp j` is smooth
        have h1 : ContDiff ℝ 1 (fun y : GaussianSpaceEuc n => y.ofLp) :=
          PiLp.contDiff_ofLp.of_le le_top
        have h2 : ContDiff ℝ 1 (fun coords : Fin n → ℝ => coords j) :=
          (contDiff_apply ℝ (fun _ => ℝ) j).of_le le_top
        exact h2.comp h1
      · -- `eGrad f · j` is `C¹`
        have hf2' : ContDiff ℝ (1 + 1) f := by norm_cast
        exact eGrad_contDiff f hf2' j
    have h_sub : eGrad (lapl - drift) x k = eGrad lapl x k - eGrad drift x k :=
      eGrad_sub lapl drift h_lapl_C1 h_drift_C1 x k
    have h_fn_eq : (fun y => eLaplacian f y - ∑ j : Fin n, y.ofLp j * eGrad f y j) =
        lapl - drift := rfl
    rw [h_fn_eq, h_sub]
    simp only [lapl, drift]
    rw [h_drift]
    ring
  -- Γ(f, Lf) = ⟨∇f, ∇(Lf)⟩
  have h_gamma_f_Lf : carreduChampEuc f Lf x =
      ∑ i : Fin n, eGrad f x i * eGrad (eLaplacian f) x i -
      carreduChampSelfEuc f x -
      ∑ i : Fin n, eGrad f x i * ∑ j : Fin n, x.ofLp j * eHess f x j i := by
    simp only [carreduChampEuc, carreduChampSelfEuc]
    simp_rw [h_grad_Lf]
    simp only [mul_sub, Finset.sum_sub_distrib]
  -- The cancellation `L(Γf) - 2Γ(f, Lf) = 2|Hess f|² + 2|∇f|²`:
  -- L(Γf) = eLaplacian Γf - ⟨x, ∇Γf⟩
  --       = (2|Hess f|² + 2⟨∇f, ∇Δf⟩) - 2⟨∇f, Hess·x⟩
  -- 2Γ(f, Lf) = 2(⟨∇f, ∇Δf⟩ - |∇f|² - ⟨∇f, Hess·x⟩)
  -- L(Γf) - 2Γ(f, Lf) = 2|Hess f|² + 2|∇f|²  (cross-terms cancel)
  have h_L_gamma : ouGeneratorEuc Γf x =
      eLaplacian Γf x - ∑ k : Fin n, x.ofLp k * eGrad Γf x k := by
    have hGf : ContDiff ℝ 2 Γf := by
      simp only [Γf, carreduChampSelfEuc, carreduChampEuc]
      apply ContDiff.sum
      intro i _
      have hf_eq : ContDiff ℝ (2 + 1) f := by norm_cast
      apply ContDiff.mul
      · exact eGrad_contDiff f hf_eq i
      · exact eGrad_contDiff f hf_eq i
    exact ouGeneratorEuc_eq_eLaplacian_sub_drift Γf hGf x
  rw [h_L_gamma, h_laplacian_gamma, h_drift_gamma, h_gamma_f_Lf]
  simp only [carreduChampSelfEuc, carreduChampEuc]
  -- The cross-terms cancel using Hessian symmetry: eHess f x i j = eHess f x j i
  have h_cross_terms : ∑ i : Fin n, eGrad f x i * ∑ j : Fin n, x.ofLp j * eHess f x i j =
                       ∑ i : Fin n, eGrad f x i * ∑ j : Fin n, x.ofLp j * eHess f x j i := by
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [eHess_symmetric f hf2 x i j]
  rw [h_cross_terms]
  ring_nf

/-- **Curvature bound**: on Gaussian space, `Γ₂(f) ≥ Γ(f)` pointwise for every `C³` function `f`.

This is the Bakry–Émery condition CD(1, ∞) for the Ornstein–Uhlenbeck semigroup on ℝⁿ
(Ricci curvature bounded below by 1). It follows from Bochner's identity:
`Γ₂(f) = |Hess f|² + |∇f|² ≥ |∇f|² = Γ(f)`. -/
lemma carreduChamp2Euc_ge_carreduChampSelfEuc {n : ℕ} (f : GaussianSpaceEuc n → ℝ)
    (hf : ContDiff ℝ 3 f) (x : GaussianSpaceEuc n) :
    carreduChamp2Euc f x ≥ carreduChampSelfEuc f x := by
  -- Bochner's identity: Γ₂(f) = |Hess f|² + Γ(f)
  rw [carreduChamp2Euc_eq_hessNormSq_add_gamma f hf x]
  have h_nonneg : eHessNormSq f x ≥ 0 := by
    simp only [eHessNormSq]
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    exact sq_nonneg _
  linarith

end Gaussian
