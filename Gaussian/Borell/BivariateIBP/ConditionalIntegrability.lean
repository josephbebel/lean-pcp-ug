import Gaussian.Borell.BivariateIBP.ArithmeticHelpers
import Gaussian.Borell.BivariateIBP.CompositionGrowth
import Gaussian.Borell.BivariateIBP.GradientGrowth
import Gaussian.Borell.BivariateIBP.GradientAffine
import Gaussian.OU.PolynomialGrowth.TimesGaussian
import Gaussian.OU.Differentiation.Block

/-!
# Integrability for the correlated-pair integration by parts

With `G(x, z) = F(x, ρx + σz)`, the integrands `x_i · G(x, z)` and `∂G/∂x_i(x, z)` are
integrable for `γₙ ⊗ γₙ` when `F` and its partial gradients have polynomial growth. These are
the Fubini hypotheses of `gaussianIBP_conditional_bivariate`.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

open Classical

variable {n : ℕ}

/-- With `G(x, z) = F(x, ρx + σz)`, the function `(x, z) ↦ x_i · G(x, z)` is integrable for
`γₙ ⊗ γₙ` when `F` is continuous (here: jointly differentiable) and
`‖F x y‖ ≤ C_F (1 + ‖x‖^{m_F} + ‖y‖^{m_F})`. This is the left-hand integrand of
`gaussianIBP_conditional_bivariate`. -/
lemma conditional_IBP_LHS_integrable {F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ} {ρ σ : ℝ}
    (hF_joint : Differentiable ℝ (fun p : (Fin n → ℝ) × (Fin n → ℝ) => F p.1 p.2))
    {C_F m_F : ℝ} (hC_F_pos : 0 < C_F) (hm_F_nn : 0 ≤ m_F)
    (hF_bound : ∀ x y, ‖F x y‖ ≤ C_F * (1 + ‖x‖^m_F + ‖y‖^m_F))
    (i : Fin n) :
    let G := fun x z => F x (fun j => ρ * x j + σ * z j)
    let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    Integrable (fun xz : (Fin n → ℝ) × (Fin n → ℝ) => xz.1 i * G xz.1 xz.2) (γn.prod γn) := by
  intro G γn
  let m1 : ℝ := m_F + 1
  have hm1_nn : 0 ≤ m1 := by linarith [hm_F_nn]
  let K0 : ℝ := |ρ| + |σ| + 1
  have hK0_nn : 0 ≤ K0 := K0_nonneg ρ σ
  let C0 : ℝ := 2 * C_F * (1 + (2 : ℝ) ^ m_F * K0 ^ m_F)
  have h_int_x : Integrable (fun x : Fin n → ℝ => C0 * (1 + ‖x‖ ^ m1)) γn :=
    polynomial_times_gaussian_integrable C0 m1 hm1_nn
  have h_int_z : Integrable (fun z : Fin n → ℝ => 1 + ‖z‖ ^ m_F) γn := by
    simpa [one_mul] using
      (polynomial_times_gaussian_integrable (n := n) (C := 1) (m := m_F) hm_F_nn)
  have h_dom_int : Integrable (fun xz =>
      (C0 * (1 + ‖xz.1‖ ^ m1)) * (1 + ‖xz.2‖ ^ m_F)) (γn.prod γn) :=
    h_int_x.mul_prod h_int_z
  have h_meas : AEStronglyMeasurable
      (fun xz : (Fin n → ℝ) × (Fin n → ℝ) => xz.1 i * G xz.1 xz.2) (γn.prod γn) := by
    have hG_meas : Measurable (fun xz : (Fin n → ℝ) × (Fin n → ℝ) => G xz.1 xz.2) := by
      have h_map : Measurable (fun xz : (Fin n → ℝ) × (Fin n → ℝ) =>
          (xz.1, fun j => ρ * xz.1 j + σ * xz.2 j)) := by
        apply Measurable.prodMk
        · exact measurable_fst
        · apply Measurable.of_eval
          intro j
          have h1 : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => ρ * p.1 j) :=
            measurable_const.mul (measurable_pi_apply j |>.comp measurable_fst)
          have h2 : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => σ * p.2 j) :=
            measurable_const.mul (measurable_pi_apply j |>.comp measurable_snd)
          exact h1.add h2
      exact hF_joint.continuous.measurable.comp h_map
    have hxi_meas : Measurable (fun xz : (Fin n → ℝ) × (Fin n → ℝ) => xz.1 i) :=
      (measurable_pi_apply i).comp measurable_fst
    exact (hxi_meas.mul hG_meas).aestronglyMeasurable
  have h_bound : ∀ xz : (Fin n → ℝ) × (Fin n → ℝ),
      ‖xz.1 i * G xz.1 xz.2‖ ≤ (C0 * (1 + ‖xz.1‖ ^ m1)) * (1 + ‖xz.2‖ ^ m_F) := by
    intro xz
    rcases xz with ⟨x, z⟩
    let y : Fin n → ℝ := fun j => ρ * x j + σ * z j
    have hF_bound' : ‖G x z‖ ≤ C_F * (1 + ‖x‖ ^ m_F + ‖y‖ ^ m_F) := by
      simpa [G, y] using hF_bound x y
    have h_y_norm : ‖y‖ ≤ |ρ| * ‖x‖ + |σ| * ‖z‖ := by simp only [y]; exact y_pointwise_norm_bound ρ σ x z
    have h_y_le : ‖y‖ ≤ (|ρ| + |σ| * ‖z‖ + 1) * (‖x‖ + 1) := by
      have h1 : |ρ| * ‖x‖ + |σ| * ‖z‖ ≤ (|ρ| + |σ| * ‖z‖ + 1) * (‖x‖ + 1) := K_mul_bound ρ σ x z
      exact le_trans h_y_norm h1
    have h_y_pow : ‖y‖ ^ m_F ≤ (|ρ| + |σ| * ‖z‖ + 1) ^ m_F * (‖x‖ + 1) ^ m_F := by
      have h' : ‖y‖ ^ m_F ≤ ((|ρ| + |σ| * ‖z‖ + 1) * (‖x‖ + 1)) ^ m_F := by
        apply Real.rpow_le_rpow (norm_nonneg _) h_y_le hm_F_nn
      have h'' : ((|ρ| + |σ| * ‖z‖ + 1) * (‖x‖ + 1)) ^ m_F =
          (|ρ| + |σ| * ‖z‖ + 1) ^ m_F * (‖x‖ + 1) ^ m_F := by
        rw [Real.mul_rpow (by positivity) (by positivity)]
      exact h'.trans_eq h''
    have h_add_one : (‖x‖ + 1) ^ m_F ≤ (2 : ℝ) ^ m_F * (1 + ‖x‖ ^ m_F) :=
      add_one_rpow_bound m_F hm_F_nn x
    have h_y_pow' : ‖y‖ ^ m_F ≤
        (|ρ| + |σ| * ‖z‖ + 1) ^ m_F * (2 : ℝ) ^ m_F * (1 + ‖x‖ ^ m_F) := by
      have hnonneg : 0 ≤ (|ρ| + |σ| * ‖z‖ + 1) ^ m_F :=
        Real.rpow_nonneg (by positivity) m_F
      calc ‖y‖ ^ m_F
          ≤ (|ρ| + |σ| * ‖z‖ + 1) ^ m_F * (‖x‖ + 1) ^ m_F := h_y_pow
        _ ≤ (|ρ| + |σ| * ‖z‖ + 1) ^ m_F * ((2 : ℝ) ^ m_F * (1 + ‖x‖ ^ m_F)) := by
            apply mul_le_mul_of_nonneg_left h_add_one hnonneg
        _ = (|ρ| + |σ| * ‖z‖ + 1) ^ m_F * (2 : ℝ) ^ m_F * (1 + ‖x‖ ^ m_F) := by ring
    have hG_bound : ‖G x z‖ ≤
        C_F * (1 + (|ρ| + |σ| * ‖z‖ + 1) ^ m_F * (2 : ℝ) ^ m_F) * (1 + ‖x‖ ^ m_F) := by
      have h_algebra :
          1 + ‖x‖ ^ m_F + (|ρ| + |σ| * ‖z‖ + 1) ^ m_F * (2 : ℝ) ^ m_F * (1 + ‖x‖ ^ m_F) =
          (1 + (|ρ| + |σ| * ‖z‖ + 1) ^ m_F * (2 : ℝ) ^ m_F) * (1 + ‖x‖ ^ m_F) := by ring
      calc ‖G x z‖
          ≤ C_F * (1 + ‖x‖ ^ m_F + ‖y‖ ^ m_F) := hF_bound'
        _ ≤ C_F * (1 + ‖x‖ ^ m_F +
            (|ρ| + |σ| * ‖z‖ + 1) ^ m_F * (2 : ℝ) ^ m_F * (1 + ‖x‖ ^ m_F)) := by
              apply mul_le_mul_of_nonneg_left _ (le_of_lt hC_F_pos)
              linarith
        _ = C_F * ((1 + (|ρ| + |σ| * ‖z‖ + 1) ^ m_F * (2 : ℝ) ^ m_F) * (1 + ‖x‖ ^ m_F)) := by
              rw [h_algebra]
        _ = C_F * (1 + (|ρ| + |σ| * ‖z‖ + 1) ^ m_F * (2 : ℝ) ^ m_F) * (1 + ‖x‖ ^ m_F) := by
              ring
    have h_x_bound : ‖x‖ * (1 + ‖x‖ ^ m_F) ≤ 2 * (1 + ‖x‖ ^ m1) :=
      x_mul_one_add_rpow_bound m_F hm_F_nn x
    have hK_bound' :
        1 + (|ρ| + |σ| * ‖z‖ + 1) ^ m_F * (2 : ℝ) ^ m_F ≤
          (1 + (2 : ℝ) ^ m_F * K0 ^ m_F) * (1 + ‖z‖ ^ m_F) :=
      one_add_K_rpow_bound ρ σ m_F hm_F_nn z
    have hxi_le : ‖x i‖ ≤ ‖x‖ := norm_le_pi_norm x i
    have hG_nn : 0 ≤ ‖G x z‖ := norm_nonneg _
    have hRHS_nn : 0 ≤ C_F * (1 + (|ρ| + |σ| * ‖z‖ + 1) ^ m_F * (2 : ℝ) ^ m_F) * (1 + ‖x‖ ^ m_F) := by
      have hA' : 0 ≤ (|ρ| + |σ| * ‖z‖ + 1) ^ m_F := rpow_K_nonneg ρ σ m_F z
      positivity
    calc ‖x i * G x z‖
        = ‖x i‖ * ‖G x z‖ := by simp [norm_mul]
      _ ≤ ‖x‖ * ‖G x z‖ := mul_le_mul_of_nonneg_right hxi_le hG_nn
      _ ≤ ‖x‖ * (C_F * (1 + (|ρ| + |σ| * ‖z‖ + 1) ^ m_F * (2 : ℝ) ^ m_F) * (1 + ‖x‖ ^ m_F)) :=
            mul_le_mul_of_nonneg_left hG_bound (norm_nonneg x)
      _ ≤ (2 * C_F) * (1 + (|ρ| + |σ| * ‖z‖ + 1) ^ m_F * (2 : ℝ) ^ m_F) *
          (1 + ‖x‖ ^ m1) := by
            have hC : 0 ≤ C_F := le_of_lt hC_F_pos
            have hA : 0 ≤ 1 + (|ρ| + |σ| * ‖z‖ + 1) ^ m_F * (2 : ℝ) ^ m_F := by
              have := rpow_K_nonneg ρ σ m_F z; positivity
            have hxb := h_x_bound
            calc ‖x‖ * (C_F * (1 + (|ρ| + |σ| * ‖z‖ + 1) ^ m_F * 2 ^ m_F) * (1 + ‖x‖ ^ m_F))
                = C_F * (1 + (|ρ| + |σ| * ‖z‖ + 1) ^ m_F * 2 ^ m_F) * (‖x‖ * (1 + ‖x‖ ^ m_F)) := by ring
              _ ≤ C_F * (1 + (|ρ| + |σ| * ‖z‖ + 1) ^ m_F * 2 ^ m_F) * (2 * (1 + ‖x‖ ^ m1)) :=
                  mul_le_mul_of_nonneg_left hxb (by positivity)
              _ = 2 * C_F * (1 + (|ρ| + |σ| * ‖z‖ + 1) ^ m_F * 2 ^ m_F) * (1 + ‖x‖ ^ m1) := by ring
      _ ≤ (2 * C_F) * ((1 + (2 : ℝ) ^ m_F * K0 ^ m_F) * (1 + ‖z‖ ^ m_F)) * (1 + ‖x‖ ^ m1) := by
            gcongr
      _ = (C0 * (1 + ‖x‖ ^ m1)) * (1 + ‖z‖ ^ m_F) := by
            simp [C0, mul_assoc, mul_left_comm, mul_comm]
  exact Integrable.mono' h_dom_int h_meas (ae_of_all _ h_bound)

/-- With `G(x, z) = F(x, ρx + σz)` and `|ρ| < 1`, the function `(x, z) ↦ ∂G/∂x_i(x, z)` is
integrable for `γₙ ⊗ γₙ` when `F` is differentiable and, for every `j`,
`|∂F/∂x_j(x, y)| + |∂F/∂y_j(x, y)| ≤ C (1 + ‖x‖^m + ‖y‖^m)`. This is the right-hand integrand of
`gaussianIBP_conditional_bivariate` before the chain rule is applied. -/
lemma conditional_IBP_RHS_integrable {F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ} {ρ σ : ℝ}
    (hρ : |ρ| < 1)
    (hF_diff_x : ∀ y, Differentiable ℝ (fun x => F x y))
    (hF_diff_y : ∀ x, Differentiable ℝ (fun y => F x y))
    (hF_joint : Differentiable ℝ (fun p : (Fin n → ℝ) × (Fin n → ℝ) => F p.1 p.2))
    {C_grad m_grad : ℝ} (hC_grad_pos : 0 < C_grad) (hm_grad_nn : 0 ≤ m_grad)
    (hF_grad_bound : ∀ x y j, ‖gradient' (fun x' => F x' y) x j‖ +
        ‖gradient' (fun y' => F x y') y j‖ ≤ C_grad * (1 + ‖x‖^m_grad + ‖y‖^m_grad))
    (i : Fin n) :
    let G := fun x z => F x (fun j => ρ * x j + σ * z j)
    let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    Integrable (fun xz : (Fin n → ℝ) × (Fin n → ℝ) =>
      gradient' (fun x' => G x' xz.2) xz.1 i) (γn.prod γn) := by
  intro G γn
  let K0 : ℝ := |ρ| + |σ| + 1
  have hK0_nn : 0 ≤ K0 := K0_nonneg ρ σ
  let C0 : ℝ := (1 + |ρ|) * C_grad * (1 + (2 : ℝ) ^ m_grad * K0 ^ m_grad)
  have h_int_x : Integrable (fun x : Fin n → ℝ => C0 * (1 + ‖x‖ ^ m_grad)) γn :=
    polynomial_times_gaussian_integrable C0 m_grad hm_grad_nn
  have h_int_z : Integrable (fun z : Fin n → ℝ => 1 + ‖z‖ ^ m_grad) γn := by
    simpa [one_mul] using
      (polynomial_times_gaussian_integrable (n := n) (C := 1) (m := m_grad) hm_grad_nn)
  have h_dom_int : Integrable (fun xz => (C0 * (1 + ‖xz.1‖ ^ m_grad)) * (1 + ‖xz.2‖ ^ m_grad)) (γn.prod γn) :=
    h_int_x.mul_prod h_int_z
  have h_meas : AEStronglyMeasurable
      (fun xz : (Fin n → ℝ) × (Fin n → ℝ) =>
        gradient' (fun x' => G x' xz.2) xz.1 i) (γn.prod γn) := by
    let f : (Fin n → ℝ) → (Fin n → ℝ) → ℝ := fun z x => G x z
    have hG_cont : Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) => G p.1 p.2) := by
      have h_map_cont : Continuous (fun xz : (Fin n → ℝ) × (Fin n → ℝ) =>
          (xz.1, fun j => ρ * xz.1 j + σ * xz.2 j)) := by
        apply Continuous.prodMk
        · exact continuous_fst
        · apply continuous_pi
          intro j
          have h1 : Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) => ρ * p.1 j) :=
            continuous_const.mul ((continuous_apply j).comp continuous_fst)
          have h2 : Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) => σ * p.2 j) :=
            continuous_const.mul ((continuous_apply j).comp continuous_snd)
          exact h1.add h2
      exact hF_joint.continuous.comp h_map_cont
    have h_f_cont : Continuous f.uncurry := by
      change Continuous ((fun p : (Fin n → ℝ) × (Fin n → ℝ) => G p.1 p.2) ∘ Prod.swap)
      exact hG_cont.comp continuous_swap
    have h_meas_fderiv :
        Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
          fderiv ℝ (fun x => G x p.1) p.2 (Pi.single i 1)) := by
      simpa [f] using
        (measurable_fderiv_apply_const_with_param (𝕜 := ℝ) (f := f) h_f_cont (Pi.single i 1))
    have h_meas_fderiv' :
        Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
          fderiv ℝ (fun x => G x p.2) p.1 (Pi.single i 1)) := by
      change Measurable ((fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
        fderiv ℝ (fun x => G x p.1) p.2 (Pi.single i 1)) ∘ Prod.swap)
      exact h_meas_fderiv.comp measurable_swap
    have hG_diff : ∀ z, Differentiable ℝ (fun x => G x z) := fun z =>
      G_differentiable (ρ := ρ) (σ := σ) hF_joint z
    have h_grad_eq :
        (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
          gradient' (fun x' => G x' p.2) p.1 i) =
        (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
          fderiv ℝ (fun x' => G x' p.2) p.1 (Pi.single i 1)) := by
      ext p
      exact gradient_eq_fderiv i (hG_diff p.2).differentiableAt
    simpa [h_grad_eq] using h_meas_fderiv'.aestronglyMeasurable
  have h_bound : ∀ xz : (Fin n → ℝ) × (Fin n → ℝ),
      ‖gradient' (fun x' => G x' xz.2) xz.1 i‖ ≤
        (C0 * (1 + ‖xz.1‖ ^ m_grad)) * (1 + ‖xz.2‖ ^ m_grad) := by
    intro xz
    rcases xz with ⟨x, z⟩
    let y : Fin n → ℝ := fun j => ρ * x j + σ * z j
    have hF_grad := hF_grad_bound x y i
    have h_y_norm : ‖y‖ ≤ |ρ| * ‖x‖ + |σ| * ‖z‖ := by simp only [y]; exact y_pointwise_norm_bound ρ σ x z
    have h_y_le : ‖y‖ ≤ (|ρ| + |σ| * ‖z‖ + 1) * (‖x‖ + 1) := by
      have h1 : |ρ| * ‖x‖ + |σ| * ‖z‖ ≤ (|ρ| + |σ| * ‖z‖ + 1) * (‖x‖ + 1) := K_mul_bound ρ σ x z
      exact le_trans h_y_norm h1
    have h_y_pow : ‖y‖ ^ m_grad ≤ (|ρ| + |σ| * ‖z‖ + 1) ^ m_grad * (‖x‖ + 1) ^ m_grad := by
      have h' : ‖y‖ ^ m_grad ≤ ((|ρ| + |σ| * ‖z‖ + 1) * (‖x‖ + 1)) ^ m_grad := by
        apply Real.rpow_le_rpow (norm_nonneg _) h_y_le hm_grad_nn
      have h'' : ((|ρ| + |σ| * ‖z‖ + 1) * (‖x‖ + 1)) ^ m_grad =
          (|ρ| + |σ| * ‖z‖ + 1) ^ m_grad * (‖x‖ + 1) ^ m_grad := by
        rw [Real.mul_rpow (by positivity) (by positivity)]
      exact h'.trans_eq h''
    have h_add_one : (‖x‖ + 1) ^ m_grad ≤ (2 : ℝ) ^ m_grad * (1 + ‖x‖ ^ m_grad) :=
      add_one_rpow_bound m_grad hm_grad_nn x
    have h_y_pow' : ‖y‖ ^ m_grad ≤
        (|ρ| + |σ| * ‖z‖ + 1) ^ m_grad * (2 : ℝ) ^ m_grad * (1 + ‖x‖ ^ m_grad) := by
      have hnonneg : 0 ≤ (|ρ| + |σ| * ‖z‖ + 1) ^ m_grad :=
        Real.rpow_nonneg (by positivity) m_grad
      calc ‖y‖ ^ m_grad
          ≤ (|ρ| + |σ| * ‖z‖ + 1) ^ m_grad * (‖x‖ + 1) ^ m_grad := h_y_pow
        _ ≤ (|ρ| + |σ| * ‖z‖ + 1) ^ m_grad * ((2 : ℝ) ^ m_grad * (1 + ‖x‖ ^ m_grad)) := by
            apply mul_le_mul_of_nonneg_left h_add_one hnonneg
        _ = (|ρ| + |σ| * ‖z‖ + 1) ^ m_grad * (2 : ℝ) ^ m_grad * (1 + ‖x‖ ^ m_grad) := by ring
    have h_grad_identity := gradient_affine_composition F ρ σ x z i hF_diff_x hF_diff_y hF_joint
    have h_grad_bound : ‖gradient' (fun x' => G x' z) x i‖ ≤
        (1 + |ρ|) * C_grad * (1 + (|ρ| + |σ| * ‖z‖ + 1) ^ m_grad * (2 : ℝ) ^ m_grad) *
          (1 + ‖x‖ ^ m_grad) := by
      have h_tri : ‖gradient' (fun x' => G x' z) x i‖ ≤
          ‖gradient' (fun x' => F x' y) x i‖ + |ρ| * ‖gradient' (fun y' => F x y') y i‖ := by
        have h_eq := h_grad_identity
        rw [h_eq]
        have h1 :
            ‖gradient' (fun x' => F x' y) x i + ρ * gradient' (fun y' => F x y') y i‖ ≤
            ‖gradient' (fun x' => F x' y) x i‖ + ‖ρ * gradient' (fun y' => F x y') y i‖ :=
              norm_add_le _ _
        have h2 : ‖ρ * gradient' (fun y' => F x y') y i‖ = |ρ| * ‖gradient' (fun y' => F x y') y i‖ := by
          simp [norm_mul, Real.norm_eq_abs]
        linarith [h1, h2]
      have hF_bound' : ‖gradient' (fun x' => F x' y) x i‖ + ‖gradient' (fun y' => F x y') y i‖ ≤
          C_grad * (1 + ‖x‖ ^ m_grad + ‖y‖ ^ m_grad) := hF_grad
      have h_nonneg : 0 ≤ (1 + |ρ|) * C_grad :=
        mul_nonneg (one_add_abs_nonneg ρ) (le_of_lt hC_grad_pos)
      have h_algebra :
          1 + ‖x‖ ^ m_grad + (|ρ| + |σ| * ‖z‖ + 1) ^ m_grad * (2 : ℝ) ^ m_grad * (1 + ‖x‖ ^ m_grad) =
          (1 + (|ρ| + |σ| * ‖z‖ + 1) ^ m_grad * (2 : ℝ) ^ m_grad) * (1 + ‖x‖ ^ m_grad) := by ring
      calc ‖gradient' (fun x' => G x' z) x i‖
          ≤ (1 + |ρ|) * C_grad * (1 + ‖x‖ ^ m_grad + ‖y‖ ^ m_grad) := by
              have ha : 0 ≤ ‖gradient' (fun x' => F x' y) x i‖ := norm_nonneg _
              have hb : 0 ≤ ‖gradient' (fun y' => F x y') y i‖ := norm_nonneg _
              have hρ1 : |ρ| ≤ 1 := le_of_lt hρ
              have hab : ‖gradient' (fun x' => F x' y) x i‖ + |ρ| * ‖gradient' (fun y' => F x y') y i‖ ≤
                  ‖gradient' (fun x' => F x' y) x i‖ + ‖gradient' (fun y' => F x y') y i‖ := by
                have : |ρ| * ‖gradient' (fun y' => F x y') y i‖ ≤ 1 * ‖gradient' (fun y' => F x y') y i‖ := by
                  by_cases hρ' : |ρ| ≤ 1
                  · exact mul_le_mul_of_nonneg_right hρ' hb
                  · push Not at hρ'
                    nlinarith [abs_nonneg ρ, hb]
                linarith
              have h1 : 0 ≤ 1 + |ρ| := by linarith [abs_nonneg ρ]
              have hCg : 0 ≤ C_grad := le_of_lt hC_grad_pos
              have hp : 0 ≤ 1 + ‖x‖ ^ m_grad + ‖y‖ ^ m_grad := by positivity
              have hC : 0 ≤ C_grad * (1 + ‖x‖ ^ m_grad + ‖y‖ ^ m_grad) := by positivity
              have h_step1 : ‖gradient' (fun x' => G x' z) x i‖ ≤
                  ‖gradient' (fun x' => F x' y) x i‖ + ‖gradient' (fun y' => F x y') y i‖ := by
                linarith [h_tri, hab]
              have h_step2 : ‖gradient' (fun x' => G x' z) x i‖ ≤
                  C_grad * (1 + ‖x‖ ^ m_grad + ‖y‖ ^ m_grad) := by linarith [h_step1, hF_bound']
              have h_step3 : C_grad * (1 + ‖x‖ ^ m_grad + ‖y‖ ^ m_grad) ≤
                  (1 + |ρ|) * C_grad * (1 + ‖x‖ ^ m_grad + ‖y‖ ^ m_grad) := by
                have h1ρ : 1 ≤ 1 + |ρ| := le_add_of_nonneg_right (abs_nonneg ρ)
                calc C_grad * (1 + ‖x‖ ^ m_grad + ‖y‖ ^ m_grad)
                    = 1 * (C_grad * (1 + ‖x‖ ^ m_grad + ‖y‖ ^ m_grad)) := by ring
                  _ ≤ (1 + |ρ|) * (C_grad * (1 + ‖x‖ ^ m_grad + ‖y‖ ^ m_grad)) :=
                      mul_le_mul_of_nonneg_right h1ρ hC
                  _ = (1 + |ρ|) * C_grad * (1 + ‖x‖ ^ m_grad + ‖y‖ ^ m_grad) := by ring
              linarith [h_step2, h_step3]
        _ ≤ (1 + |ρ|) * C_grad *
            (1 + ‖x‖ ^ m_grad + (|ρ| + |σ| * ‖z‖ + 1) ^ m_grad * (2 : ℝ) ^ m_grad * (1 + ‖x‖ ^ m_grad)) := by
              apply mul_le_mul_of_nonneg_left _ h_nonneg
              linarith
        _ = (1 + |ρ|) * C_grad *
            ((1 + (|ρ| + |σ| * ‖z‖ + 1) ^ m_grad * (2 : ℝ) ^ m_grad) * (1 + ‖x‖ ^ m_grad)) := by
              rw [h_algebra]
        _ = (1 + |ρ|) * C_grad * (1 + (|ρ| + |σ| * ‖z‖ + 1) ^ m_grad * (2 : ℝ) ^ m_grad) *
            (1 + ‖x‖ ^ m_grad) := by ring
    have hK_bound' :
        1 + (|ρ| + |σ| * ‖z‖ + 1) ^ m_grad * (2 : ℝ) ^ m_grad ≤
          (1 + (2 : ℝ) ^ m_grad * K0 ^ m_grad) * (1 + ‖z‖ ^ m_grad) :=
      one_add_K_rpow_bound ρ σ m_grad hm_grad_nn z
    have hC0nn : 0 ≤ C0 := by
      simp only [C0]
      have h1 := one_add_abs_nonneg ρ
      have h2 := le_of_lt hC_grad_pos
      have h3 := one_add_mul_rpow_nonneg ρ σ m_grad
      exact mul_nonneg (mul_nonneg h1 h2) h3
    have hxb : 0 ≤ 1 + ‖x‖ ^ m_grad := by positivity
    calc ‖gradient' (fun x' => G x' z) x i‖
        ≤ (1 + |ρ|) * C_grad * (1 + (|ρ| + |σ| * ‖z‖ + 1) ^ m_grad * (2 : ℝ) ^ m_grad) *
            (1 + ‖x‖ ^ m_grad) := h_grad_bound
      _ ≤ C0 * (1 + ‖z‖ ^ m_grad) * (1 + ‖x‖ ^ m_grad) := by
            have hC0_expand : C0 = (1 + |ρ|) * C_grad * (1 + (2 : ℝ) ^ m_grad * K0 ^ m_grad) := rfl
            calc (1 + |ρ|) * C_grad * (1 + (|ρ| + |σ| * ‖z‖ + 1) ^ m_grad * 2 ^ m_grad) *
                (1 + ‖x‖ ^ m_grad)
                ≤ (1 + |ρ|) * C_grad * ((1 + 2 ^ m_grad * K0 ^ m_grad) * (1 + ‖z‖ ^ m_grad)) *
                  (1 + ‖x‖ ^ m_grad) := by gcongr
              _ = C0 * (1 + ‖z‖ ^ m_grad) * (1 + ‖x‖ ^ m_grad) := by rw [hC0_expand]; ring
      _ = (C0 * (1 + ‖x‖ ^ m_grad)) * (1 + ‖z‖ ^ m_grad) := by ring
  exact Integrable.mono' h_dom_int h_meas (ae_of_all _ h_bound)

end Gaussian
