import Gaussian.BakryLedoux.Growth.ThirdDerivOU
import Gaussian.Isoperimetry.Euclidean.Space
import Gaussian.Isoperimetry.Euclidean.OU
import Gaussian.Isoperimetry.Bobkov.FunctionalInequality
import Gaussian.BakryLedoux.CoefficientPointwise
import Gaussian.BakryLedoux.CoefficientIntegrated
import Gaussian.BakryLedoux.CoefficientRegularity
import Gaussian.BakryLedoux.Curvature
import Gaussian.BakryLedoux.Growth.Transfer

/-!
# Polynomial growth of third derivatives of the Ornstein–Uhlenbeck semigroup

The Euclidean-model version (`eThirdDeriv_ornsteinUhlenbeckEuc_polynomial_growth`) of the
coordinate-model third-derivative growth bound.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory Asymptotics

/-- Polynomial growth of the third partial derivatives of the Ornstein–Uhlenbeck semigroup,
Euclidean model: if `f` takes values in `[0, 1]`, is `C⁵`, `f` and its partial derivatives of
orders 1–4 have polynomial growth, and those of order 3 are bounded by `C(1 + ‖y.ofLp‖^m)`, then for
`t > 0` there is `C' > 0` with `|∂ₖ∂ⱼ∂ᵢ P_t f(x)| ≤ C'(1 + ‖x.ofLp‖^m)`. -/
lemma eThirdDeriv_ornsteinUhlenbeckEuc_polynomial_growth {n : ℕ} (f : GaussianSpaceEuc n → ℝ)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hf_smooth : ContDiff ℝ 5 f)
    (t : ℝ) (ht : 0 < t)
    (hf_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ y, ‖f y‖ ≤ C * (1 + ‖y.ofLp‖^m))
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖eGrad f y i‖ ≤ C * (1 + ‖y.ofLp‖^m))
    (hf_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j y, ‖eGrad (fun z => eGrad f z i) y j‖ ≤ C * (1 + ‖y.ofLp‖^m))
    (hf_third_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j k y, ‖eGrad (fun z => eGrad (fun w => eGrad f w i) z j) y k‖ ≤ C * (1 + ‖y.ofLp‖^m))
    (hf_fourth_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j k l y, ‖eGrad (fun z => eGrad (fun w => eGrad (fun v => eGrad f v i) w j) z k) y l‖ ≤ C * (1 + ‖y.ofLp‖^m))
    (C m : ℝ) (hC : 0 < C) (hm : 0 ≤ m)
    (hf_third : ∀ i j k y, ‖eGrad (fun z => eGrad (fun w => eGrad f w i) z j) y k‖ ≤ C * (1 + ‖y.ofLp‖^m)) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ i j k x,
      |eThirdDeriv (ornsteinUhlenbeckEuc n t f) x i j k| ≤ C' * (1 + ‖x.ofLp‖^m) := by

  let g : (Fin n → ℝ) → ℝ := fun y => f (WithLp.toLp 2 y)
  have hg_bounded : ∀ y, 0 ≤ g y ∧ g y ≤ 1 := fun y => hf_range (WithLp.toLp 2 y)
  have hg_smooth : ContDiff ℝ 4 g := (hf_smooth.of_le (by norm_num : (4 : WithTop ℕ∞) ≤ 5)).comp
    PiLp.contDiff_toLp

  -- Transfer the growth hypotheses from `eGrad` to `gradient'` on `Fin n → ℝ`.
  obtain ⟨C_grad, m_grad, hC_grad, hm_grad, hf_grad⟩ := hf_grad_growth
  have hg_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' g y i‖ ≤ C * (1 + ‖y‖^m) := by
    refine ⟨C_grad, m_grad, hC_grad, hm_grad, ?_⟩
    simpa [g] using
      (grad_growth_eGrad_to_gradient'_comp_toLp (n := n) (f := f) (C := C_grad) (m := m_grad) hf_grad)

  obtain ⟨C_hess, m_hess, hC_hess, hm_hess, hf_hess⟩ := hf_hess_growth
  have hg_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j y, ‖gradient' (fun x => gradient' g x i) y j‖ ≤ C * (1 + ‖y‖^m) := by
    refine ⟨C_hess, m_hess, hC_hess, hm_hess, ?_⟩
    simpa [g] using
      (hess_growth_eGrad_to_gradient'_comp_toLp (n := n) (f := f) (C := C_hess) (m := m_hess) hf_hess)

  have hg_third : ∀ i j k y, ‖gradient' (fun z => gradient' (fun w => gradient' g w i) z j) y k‖ ≤
      C * (1 + ‖y‖^m) := by
    simpa [g] using
      (third_growth_eGrad_to_gradient'_comp_toLp (n := n) (f := f) (C := C) (m := m) hf_third)

  -- The bound in the coordinate model `Fin n → ℝ`.
  obtain ⟨C_ou, hC_ou_pos, h_ou_third_bound⟩ :=
    thirdDeriv_ornsteinUhlenbeck'_polynomial_growth t ht g hg_bounded hg_smooth
      hg_grad_growth hg_hess_growth C m hC hm hg_third

  refine ⟨C_ou, hC_ou_pos, fun i j k x => ?_⟩

  have hu_c3 : ContDiff ℝ 3 (ornsteinUhlenbeckEuc n t f) :=
    (ornsteinUhlenbeckEuc_contDiff_higher f hf_smooth hf_growth
      ⟨C_grad, m_grad, hC_grad, hm_grad, hf_grad⟩
      ⟨C_hess, m_hess, hC_hess, hm_hess, hf_hess⟩
      hf_third_growth hf_fourth_growth t).of_le (by norm_num)

  -- `eGrad` of `ornsteinUhlenbeckEuc` is `gradient'` of `ornsteinUhlenbeck'` in coordinates.
  have h_third_grad_eq : eGrad (fun z => eGrad (fun w => eGrad (ornsteinUhlenbeckEuc n t f) w i) z j) x k =
      gradient' (fun z => gradient' (fun w => gradient' (ornsteinUhlenbeck' n t g) w i) z j) x.ofLp k := by
    simp only [eGrad, ornsteinUhlenbeckEuc, g]


  -- `eThirdDeriv` is the nested `eGrad`: both equal `iteratedFDeriv` at basis vectors.
  have h_eThird_eq_eGrad : eThirdDeriv (ornsteinUhlenbeckEuc n t f) x i j k =
      eGrad (fun z => eGrad (fun w => eGrad (ornsteinUhlenbeckEuc n t f) w i) z j) x k := by
    rw [eThirdDeriv_eq_iteratedFDeriv (ornsteinUhlenbeckEuc n t f) hu_c3 x i j k]
    simp only [eGrad]
    let g' : (Fin n → ℝ) → ℝ := fun y => ornsteinUhlenbeckEuc n t f (WithLp.toLp 2 y)
    have hg'_c3 : ContDiff ℝ 3 g' := hu_c3.comp PiLp.contDiff_toLp
    rw [iteratedFDeriv_three_apply]
    have h_grad_eq : ∀ (φ : (Fin n → ℝ) → ℝ) (hφ : Differentiable ℝ φ) (y : Fin n → ℝ) (m : Fin n),
        gradient' φ y m = fderiv ℝ φ y (Pi.single m 1) := fun φ hφ y m => gradient_eq_fderiv m (hφ y)
    have hg'_diff : Differentiable ℝ g' := hg'_c3.differentiable (by decide)
    have hg'_c2 : ContDiff ℝ 2 g' := hg'_c3.of_le (by norm_num)
    have hg'_c1 : ContDiff ℝ 1 g' := hg'_c3.of_le (by norm_num)
    have h1 : ∀ y, gradient' g' y i = fderiv ℝ g' y (Pi.single i 1) := fun y =>
      h_grad_eq g' hg'_diff y i
    have h_inner : (fun w => gradient' g' w i) = (fun w => fderiv ℝ g' w (Pi.single i 1)) := by
      ext w; exact h1 w
    have h_fderiv_g'_c2 : ContDiff ℝ 2 (fderiv ℝ g') := hg'_c3.fderiv_right le_rfl
    have h_inner_diff : Differentiable ℝ (fun w => fderiv ℝ g' w (Pi.single i 1)) :=
      (h_fderiv_g'_c2.clm_apply contDiff_const).differentiable two_ne_zero
    have h2 : ∀ z, gradient' (fun w => gradient' g' w i) z j =
        fderiv ℝ (fun w => fderiv ℝ g' w (Pi.single i 1)) z (Pi.single j 1) := fun z => by
      rw [h_inner]
      exact h_grad_eq _ h_inner_diff z j
    have h_middle : (fun z => gradient' (fun w => gradient' g' w i) z j) =
        (fun z => fderiv ℝ (fun w => fderiv ℝ g' w (Pi.single i 1)) z (Pi.single j 1)) := by
      ext z; exact h2 z
    have h_fderiv2_c1 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ g')) := h_fderiv_g'_c2.fderiv_right le_rfl
    have h_outer_diff : Differentiable ℝ (fun z =>
        fderiv ℝ (fun w => fderiv ℝ g' w (Pi.single i 1)) z (Pi.single j 1)) := by
      have h_eq : (fun z => fderiv ℝ (fun w => fderiv ℝ g' w (Pi.single i 1)) z (Pi.single j 1)) =
          (fun z => fderiv ℝ (fderiv ℝ g') z (Pi.single i 1) (Pi.single j 1)) := by
        ext z
        congr 1
        ext v
        have hc : DifferentiableAt ℝ (fderiv ℝ g') z :=
          (h_fderiv_g'_c2.differentiable two_ne_zero).differentiableAt
        have hu : DifferentiableAt ℝ (fun (_ : Fin n → ℝ) => (Pi.single i 1 : Fin n → ℝ)) z :=
          differentiableAt_const _
        have h_chain := fderiv_clm_apply hc hu
        have h_const_zero : fderiv ℝ (fun (_ : Fin n → ℝ) => (Pi.single i 1 : Fin n → ℝ)) z = 0 := by
          rw [show (fun (_ : Fin n → ℝ) => (Pi.single i 1 : Fin n → ℝ)) =
              Function.const _ (Pi.single i 1) from rfl, fderiv_const]; rfl
        simp only [h_chain, h_const_zero, ContinuousLinearMap.comp_zero, zero_add,
          ContinuousLinearMap.flip_apply]
        -- symmetry of the second derivative of a `C²` function
        have hsymm := (hg'_c2.contDiffAt (x := z)).isSymmSndFDerivAt (by simp : minSmoothness ℝ 2 ≤ 2)
        exact hsymm v (Pi.single i 1)
      rw [h_eq]
      exact ((h_fderiv2_c1.clm_apply contDiff_const).clm_apply contDiff_const).differentiable one_ne_zero
    have h3 : gradient' (fun z => gradient' (fun w => gradient' g' w i) z j) x.ofLp k =
        fderiv ℝ (fun z => fderiv ℝ (fun w => fderiv ℝ g' w (Pi.single i 1)) z (Pi.single j 1)) x.ofLp (Pi.single k 1) := by
      rw [h_middle]
      exact h_grad_eq _ h_outer_diff x.ofLp k
    rw [h3]

    -- derivative of a CLM-valued function evaluated in a constant direction
    have h_fderiv_inner : ∀ z v, fderiv ℝ (fun w => fderiv ℝ g' w (Pi.single i 1)) z v =
        (fderiv ℝ (fderiv ℝ g') z v) (Pi.single i 1) := fun z v => by
      have hc : DifferentiableAt ℝ (fderiv ℝ g') z :=
        (h_fderiv_g'_c2.differentiable two_ne_zero).differentiableAt
      have hu : DifferentiableAt ℝ (fun (_ : Fin n → ℝ) => (Pi.single i 1 : Fin n → ℝ)) z :=
        differentiableAt_const _
      have h := fderiv_clm_apply hc hu
      have h_const_zero : fderiv ℝ (fun (_ : Fin n → ℝ) => (Pi.single i 1 : Fin n → ℝ)) z = 0 := by
        rw [show (fun (_ : Fin n → ℝ) => (Pi.single i 1 : Fin n → ℝ)) =
            Function.const _ (Pi.single i 1) from rfl, fderiv_const]; rfl
      simp only [h, h_const_zero, ContinuousLinearMap.comp_zero, zero_add,
        ContinuousLinearMap.flip_apply]

    have h_inner_eq : (fun z => fderiv ℝ (fun w => fderiv ℝ g' w (Pi.single i 1)) z (Pi.single j 1)) =
        (fun z => (fderiv ℝ (fderiv ℝ g') z (Pi.single j 1)) (Pi.single i 1)) := by
      ext z; exact h_fderiv_inner z (Pi.single j 1)

    have h_outer : fderiv ℝ (fun z => (fderiv ℝ (fderiv ℝ g') z (Pi.single j 1)) (Pi.single i 1)) x.ofLp
        (Pi.single k 1) =
        (((fderiv ℝ (fderiv ℝ (fderiv ℝ g')) x.ofLp) (Pi.single k 1)) (Pi.single j 1)) (Pi.single i 1) := by
      have hc1 : DifferentiableAt ℝ (fun z => fderiv ℝ (fderiv ℝ g') z (Pi.single j 1)) x.ofLp := by
        exact (h_fderiv2_c1.clm_apply contDiff_const).differentiable one_ne_zero x.ofLp
      have hu1 : DifferentiableAt ℝ (fun (_ : Fin n → ℝ) => (Pi.single i 1 : Fin n → ℝ)) x.ofLp :=
        differentiableAt_const _
      have h1 := fderiv_clm_apply hc1 hu1
      have h_const_zero1 : fderiv ℝ (fun (_ : Fin n → ℝ) => (Pi.single i 1 : Fin n → ℝ)) x.ofLp = 0 := by
        rw [show (fun (_ : Fin n → ℝ) => (Pi.single i 1 : Fin n → ℝ)) =
            Function.const _ (Pi.single i 1) from rfl, fderiv_const]; rfl
      simp only [h1, h_const_zero1, ContinuousLinearMap.comp_zero, zero_add,
        ContinuousLinearMap.flip_apply]
      have hc2 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ g')) x.ofLp :=
        (h_fderiv2_c1.differentiable one_ne_zero).differentiableAt
      have hu2 : DifferentiableAt ℝ (fun (_ : Fin n → ℝ) => (Pi.single j 1 : Fin n → ℝ)) x.ofLp :=
        differentiableAt_const _
      have h2 := fderiv_clm_apply hc2 hu2
      have h_const_zero2 : fderiv ℝ (fun (_ : Fin n → ℝ) => (Pi.single j 1 : Fin n → ℝ)) x.ofLp = 0 := by
        rw [show (fun (_ : Fin n → ℝ) => (Pi.single j 1 : Fin n → ℝ)) =
            Function.const _ (Pi.single j 1) from rfl, fderiv_const]; rfl
      simp only [h2, h_const_zero2, ContinuousLinearMap.comp_zero, zero_add,
        ContinuousLinearMap.flip_apply]

    conv_rhs =>
      rw [show fderiv ℝ (fun z => fderiv ℝ (fun w => fderiv ℝ g' w (Pi.single i 1)) z (Pi.single j 1))
          x.ofLp (Pi.single k 1) =
          fderiv ℝ (fun z => (fderiv ℝ (fderiv ℝ g') z (Pi.single j 1)) (Pi.single i 1)) x.ofLp
          (Pi.single k 1) from by rw [← h_inner_eq]]
    rw [h_outer]

  calc |eThirdDeriv (ornsteinUhlenbeckEuc n t f) x i j k|
      = |eGrad (fun z => eGrad (fun w => eGrad (ornsteinUhlenbeckEuc n t f) w i) z j) x k| := by
          rw [h_eThird_eq_eGrad]
    _ = |gradient' (fun z => gradient' (fun w => gradient' (ornsteinUhlenbeck' n t g) w i) z j) x.ofLp k| := by
          rw [h_third_grad_eq]
    _ = ‖gradient' (fun z => gradient' (fun w => gradient' (ornsteinUhlenbeck' n t g) w i) z j) x.ofLp k‖ := by
          rw [Real.norm_eq_abs]
    _ ≤ C_ou * (1 + ‖x.ofLp‖^m) := h_ou_third_bound i j k x.ofLp

end Gaussian
