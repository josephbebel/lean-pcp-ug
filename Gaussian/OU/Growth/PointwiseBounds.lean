import Gaussian.Borell.BivariateIBP.Measurability
import Gaussian.OU.PointwiseComparison

/-!
# Extra lemmas for pointwise comparison (ContDiff 3 variants)

This file contains IBP lemmas requiring `ContDiff ℝ 3` smoothness. The main pointwise-comparison
route uses `ContDiff ℝ 2`; these stronger-smoothness variants remain available for arguments that
need one additional derivative.

## Main results

* `gradient_comp_affine` - Chain rule for gradient of `g ∘ ouPath`
* `gaussianIBP_affine_grad` - Gaussian IBP for affine-gradient composition (ContDiff 3 version)
-/

noncomputable section

open _root_.MeasureTheory ProbabilityTheory BigOperators _root_.Finset

namespace Gaussian

variable {n : ℕ}

/-- Chain rule for the gradient of `g ∘ ouPath`: the `i`-th partial of `z ↦ g(ouPath s x z)`
equals `ouSigma s * gradient' g (ouPath s x z) i`. -/
lemma gradient_comp_affine
    (s : ℝ) (x z : Fin n → ℝ)
    (g : (Fin n → ℝ) → ℝ)
    (hg : ContDiff ℝ 2 g)
    (i : Fin n) :
    gradient' (fun w : Fin n → ℝ => g (ouPath (n := n) s x w)) z i =
      ouSigma s * gradient' g (ouPath (n := n) s x z) i := by
  -- Chain rule at the level of Fréchet derivatives, then rewrite using `gradient_eq_fderiv`.
  have hgD : Differentiable ℝ g := hg.differentiable (by simp)
  have hg' : DifferentiableAt ℝ g (ouPath (n := n) s x z) := hgD _
  have hpath : HasFDerivAt (fun w : Fin n → ℝ => ouPath (n := n) s x w)
      (ouSigma s • (1 : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))) z :=
    hasFDerivAt_ouPath (n := n) s x z
  have hcomp :
      HasFDerivAt (fun w : Fin n → ℝ => g (ouPath (n := n) s x w))
        ((fderiv ℝ g (ouPath (n := n) s x z)).comp
          (ouSigma s • (1 : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)))) z := by
    exact hg'.hasFDerivAt.comp z hpath
  have hdiff :
      DifferentiableAt ℝ (fun w : Fin n → ℝ => g (ouPath (n := n) s x w)) z :=
    hcomp.differentiableAt
  -- Convert both gradients to `fderiv` on basis vectors.
  have hgrad_comp :
      gradient' (fun w : Fin n → ℝ => g (ouPath (n := n) s x w)) z i =
        fderiv ℝ (fun w : Fin n → ℝ => g (ouPath (n := n) s x w)) z (Pi.single i 1) :=
    gradient_eq_fderiv i hdiff
  have hgrad_g :
      gradient' g (ouPath (n := n) s x z) i =
        fderiv ℝ g (ouPath (n := n) s x z) (Pi.single i 1) :=
    gradient_eq_fderiv i hg'
  -- Compute `fderiv` of the composition and evaluate on `Pi.single i 1`.
  have hfderiv :
      fderiv ℝ (fun w : Fin n → ℝ => g (ouPath (n := n) s x w)) z =
        (fderiv ℝ g (ouPath (n := n) s x z)).comp
          (ouSigma s • (1 : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))) := by
    simpa using hcomp.fderiv
  -- Evaluate the composed derivative on `Pi.single i 1`.
  simp only [hgrad_comp, hfderiv, hgrad_g, ContinuousLinearMap.comp_apply,
    smul_apply, one_apply_eq_self, ContinuousLinearMap.map_smul,
    smul_eq_mul]

/-- Gaussian IBP for affine-gradient composition (ContDiff 3 version).

For a `ContDiff ℝ 3` function `g` with polynomial growth bounds on `g`, `∇g`, and the Hessian,
the integral `∫ z_i * ∂_i g(ouPath s x z) dγ(z)` equals
`ouSigma s * ∫ ∂_i (∂_i g)(ouPath s x z) dγ(z)`.

This is the stronger smoothness variant; see `gaussianIBP_affine_grad_of_contDiff2` for
the `ContDiff ℝ 2` version used in the main development. -/
lemma gaussianIBP_affine_grad
    (s : ℝ) (x : Fin n → ℝ)
    (g : (Fin n → ℝ) → ℝ)
    (hs : 0 ≤ s)
    (hg : ContDiff ℝ 3 g)
    (_hg_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ y, ‖g y‖ ≤ C * (1 + ‖y‖^m))
    (hg_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' g y i‖ ≤ C * (1 + ‖y‖^m))
    (hg_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j y, ‖gradient' (fun z => gradient' g z i) y j‖ ≤ C * (1 + ‖y‖^m))
    (i : Fin n) :
    let γn : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    ∫ z, z i * gradient' g (ouPath (n := n) s x z) i ∂γn =
      (ouSigma s) * ∫ z, gradient' (fun y => gradient' g y i) (ouPath (n := n) s x z) i ∂γn := by
  classical
  intro γn
  -- Apply multivariate Gaussian IBP to the scalar function `h(z) = ∂ᵢ g(ouPath s x z)`.
  let h : (Fin n → ℝ) → ℝ := fun z => gradient' g (ouPath (n := n) s x z) i

  have hg1 : Differentiable ℝ (fun y : Fin n → ℝ => gradient' g y i) :=
    differentiable_gradient' g (hg.of_le (by norm_num)) i
  have hh_diff : Differentiable ℝ h := hg1.comp (differentiable_ouPath s x)

  -- Polynomial growth of `h` (from polynomial growth of `∇g` and the OU norm bound).
  obtain ⟨C₁, m₁, hC₁_pos, hm₁_nn, hgrad_bound⟩ := hg_grad_growth
  have hh_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ z, ‖h z‖ ≤ C * (1 + ‖z‖ ^ m) :=
    polynomial_growth_gradient_comp_ouPath s x i g hs C₁ m₁ hC₁_pos hm₁_nn hgrad_bound

  -- Polynomial growth of the derivative `‖fderiv h‖` (from polynomial growth of the Hessian of `g`).
  obtain ⟨C₂, m₂, hC₂_pos, hm₂_nn, hhess_bound⟩ := hg_hess_growth
  have hgi_c2 : ContDiff ℝ 2 (fun y : Fin n → ℝ => gradient' g y i) :=
    Gaussian.contDiff_gradient_component i hg
  have hgrad_h :
      ∀ z j, ‖gradient' h z j‖ ≤ |ouSigma s| * (C₂ * (1 + ‖ouPath (n := n) s x z‖ ^ m₂)) := by
    intro z j
    have hchain :
        gradient' h z j =
          ouSigma s * gradient' (fun y => gradient' g y i) (ouPath (n := n) s x z) j := by
      simpa [h] using (gradient_comp_affine (n := n) (s := s) (x := x) (z := z)
        (g := fun y : Fin n → ℝ => gradient' g y i) hgi_c2 j)
    have hbound : ‖gradient' (fun y => gradient' g y i) (ouPath (n := n) s x z) j‖ ≤
        C₂ * (1 + ‖ouPath (n := n) s x z‖ ^ m₂) := by
      simpa using hhess_bound i j (ouPath (n := n) s x z)
    simp only [hchain, norm_mul, Real.norm_eq_abs]
    gcongr
    simpa [Real.norm_eq_abs] using hbound
  have hh_fderiv_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ z, ‖fderiv ℝ h z‖ ≤ C * (1 + ‖z‖ ^ m) :=
    polynomial_growth_fderiv_gradient_comp_ouPath s x h hs hh_diff C₂ m₂ hC₂_pos hm₂_nn hgrad_h

  -- Apply Gaussian IBP.
  have hibp := gaussianIBP_poly (n := n) (g := h) i hh_diff hh_growth hh_fderiv_growth
  -- Rewrite the derivative term using the chain rule lemma.
  have hgrad_eval := gradient_gradient_comp_ouPath s x i g hgi_c2
  -- Finish.
  simpa [h, hgrad_eval, mul_assoc, MeasureTheory.integral_const_mul] using hibp

end Gaussian
