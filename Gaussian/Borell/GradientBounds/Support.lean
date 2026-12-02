import Gaussian.Borell.GradientBounds.Arithmetic
import Gaussian.Calculus.Arithmetic

/-!
# Support lemmas for the gradient bounds

Continuity of the conditional-CDF arguments `(w_t(y) - ρ v_t(x))/σ` and
`(v_t(x) - ρ w_t(y))/σ` and of the explicit gradient formulas for `F_i` and `G_i`,
differentiability of the gradient of `P_t f` when `P_t f` is `C²`, and polynomial growth of
`[0, 1]`-valued functions. These are used by the other modules of
`Gaussian.Borell.GradientBounds`.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory BakryLedouxHelpers

variable {n : ℕ}

lemma rho_abs_lt_one_of_mem_Ioo {ρ : ℝ} (hρ : 0 < ρ ∧ ρ < 1) : |ρ| < 1 := by
  rw [abs_lt]
  exact ⟨by linarith [hρ.1], hρ.2⟩

lemma swappedArgFG_continuous
    (f g : (Fin n → ℝ) → ℝ) (t ρ σ : ℝ)
    (hv_cont : Continuous (v_t t f))
    (hw_cont : Continuous (v_t t g)) :
    Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      (v_t t g p.2 - ρ * v_t t f p.1) / σ) := by
  apply Continuous.div_const
  apply Continuous.sub
  · exact hw_cont.comp continuous_snd
  · exact (continuous_const.mul (hv_cont.comp continuous_fst))

lemma swappedArgGF_continuous
    (f g : (Fin n → ℝ) → ℝ) (t ρ σ : ℝ)
    (hv_cont : Continuous (v_t t f))
    (hw_cont : Continuous (v_t t g)) :
    Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      (v_t t f p.1 - ρ * v_t t g p.2) / σ) := by
  apply Continuous.div_const
  apply Continuous.sub
  · exact hv_cont.comp continuous_fst
  · exact (continuous_const.mul (hw_cont.comp continuous_snd))

lemma ornsteinUhlenbeck'_gradient_differentiable {n : ℕ}
    (f : (Fin n → ℝ) → ℝ) (t : ℝ)
    (hPt_c2 : ContDiff ℝ 2 (ornsteinUhlenbeck' n t f)) :
    ∀ x k, DifferentiableAt ℝ (fun x' => gradient' (ornsteinUhlenbeck' n t f) x' k) x := by
  intro x k
  have h_grad_c1 : ContDiff ℝ 1 (fun y => gradient' (ornsteinUhlenbeck' n t f) y k) :=
    contDiff_one_gradient_component k hPt_c2
  exact h_grad_c1.differentiable (by norm_num) x

lemma unit_interval_growth
    (f : (Fin n → ℝ) → ℝ)
    (h : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ y, ‖f y‖ ≤ C * (1 + ‖y‖ ^ m) := by
  use 1, 0
  refine ⟨one_pos, le_rfl, ?_⟩
  intro y
  simp only [Real.rpow_zero, one_mul]
  rw [Real.norm_eq_abs, abs_of_nonneg (h y).1]
  linarith [(h y).2]

lemma continuous_F_x_formula
    {t ρ σ : ℝ}
    (f g : (Fin n → ℝ) → ℝ)
    (i j : Fin n)
    (hv_cont : Continuous (v_t t f))
    (hw_cont : Continuous (v_t t g))
    (hv_grad_cont : Continuous (fun x => gradient' (v_t t f) x j))
    (hPt_grad_cont : Continuous (fun x => gradient' (ornsteinUhlenbeck' n t f) x i))
    (hPt_hess_cont :
      Continuous (fun x => gradient' (fun y => gradient' (ornsteinUhlenbeck' n t f) y i) x j)) :
    Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      stdNormalPDF ((v_t t g p.2 - ρ * v_t t f p.1) / σ) * (-ρ / σ) *
        gradient' (v_t t f) p.1 j *
        gradient' (ornsteinUhlenbeck' n t f) p.1 i +
      stdNormalCDF ((v_t t g p.2 - ρ * v_t t f p.1) / σ) *
        gradient' (fun y => gradient' (ornsteinUhlenbeck' n t f) y i) p.1 j) := by
  have h_arg_cont :
      Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
        (v_t t g p.2 - ρ * v_t t f p.1) / σ) :=
    swappedArgFG_continuous f g t ρ σ hv_cont hw_cont
  apply Continuous.add
  · apply Continuous.mul
    apply Continuous.mul
    apply Continuous.mul
    · exact stdNormalPDF_continuous.comp h_arg_cont
    · exact continuous_const
    · exact hv_grad_cont.comp continuous_fst
    · exact hPt_grad_cont.comp continuous_fst
  · apply Continuous.mul
    · exact stdNormalCDF_continuous.comp h_arg_cont
    · exact hPt_hess_cont.comp continuous_fst

lemma continuous_F_y_formula
    {t ρ σ : ℝ}
    (f g : (Fin n → ℝ) → ℝ)
    (i j : Fin n)
    (hv_cont : Continuous (v_t t f))
    (hw_cont : Continuous (v_t t g))
    (hw_grad_cont : Continuous (fun y => gradient' (v_t t g) y j))
    (hPt_grad_cont : Continuous (fun x => gradient' (ornsteinUhlenbeck' n t f) x i)) :
    Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      stdNormalPDF ((v_t t g p.2 - ρ * v_t t f p.1) / σ) * (1 / σ) *
        gradient' (v_t t g) p.2 j *
        gradient' (ornsteinUhlenbeck' n t f) p.1 i) := by
  have h_arg_cont :
      Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
        (v_t t g p.2 - ρ * v_t t f p.1) / σ) :=
    swappedArgFG_continuous f g t ρ σ hv_cont hw_cont
  apply Continuous.mul
  apply Continuous.mul
  apply Continuous.mul
  · exact stdNormalPDF_continuous.comp h_arg_cont
  · exact continuous_const
  · exact hw_grad_cont.comp continuous_snd
  · exact hPt_grad_cont.comp continuous_fst

lemma continuous_G_x_formula
    {t ρ σ : ℝ}
    (f g : (Fin n → ℝ) → ℝ)
    (i j : Fin n)
    (hv_cont : Continuous (v_t t f))
    (hw_cont : Continuous (v_t t g))
    (hv_grad_cont : Continuous (fun x => gradient' (v_t t f) x j))
    (hPtg_grad_cont : Continuous (fun y => gradient' (ornsteinUhlenbeck' n t g) y i)) :
    Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      stdNormalPDF ((v_t t f p.1 - ρ * v_t t g p.2) / σ) * (1 / σ) *
        gradient' (v_t t f) p.1 j *
        gradient' (ornsteinUhlenbeck' n t g) p.2 i) := by
  have h_arg_cont :
      Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
        (v_t t f p.1 - ρ * v_t t g p.2) / σ) :=
    swappedArgGF_continuous f g t ρ σ hv_cont hw_cont
  apply Continuous.mul
  apply Continuous.mul
  apply Continuous.mul
  · exact stdNormalPDF_continuous.comp h_arg_cont
  · exact continuous_const
  · exact hv_grad_cont.comp continuous_fst
  · exact hPtg_grad_cont.comp continuous_snd

lemma continuous_G_y_formula
    {t ρ σ : ℝ}
    (f g : (Fin n → ℝ) → ℝ)
    (i j : Fin n)
    (hv_cont : Continuous (v_t t f))
    (hw_cont : Continuous (v_t t g))
    (hw_grad_cont : Continuous (fun y => gradient' (v_t t g) y j))
    (hPtg_grad_cont : Continuous (fun y => gradient' (ornsteinUhlenbeck' n t g) y i))
    (hPtg_hess_cont :
      Continuous (fun y => gradient' (fun z => gradient' (ornsteinUhlenbeck' n t g) z i) y j)) :
    Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      stdNormalPDF ((v_t t f p.1 - ρ * v_t t g p.2) / σ) * (-ρ / σ) *
        gradient' (v_t t g) p.2 j *
        gradient' (ornsteinUhlenbeck' n t g) p.2 i +
      stdNormalCDF ((v_t t f p.1 - ρ * v_t t g p.2) / σ) *
        gradient' (fun z => gradient' (ornsteinUhlenbeck' n t g) z i) p.2 j) := by
  have h_arg_cont :
      Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
        (v_t t f p.1 - ρ * v_t t g p.2) / σ) :=
    swappedArgGF_continuous f g t ρ σ hv_cont hw_cont
  apply Continuous.add
  · apply Continuous.mul
    apply Continuous.mul
    apply Continuous.mul
    · exact stdNormalPDF_continuous.comp h_arg_cont
    · exact continuous_const
    · exact hw_grad_cont.comp continuous_snd
    · exact hPtg_grad_cont.comp continuous_snd
  · apply Continuous.mul
    · exact stdNormalCDF_continuous.comp h_arg_cont
    · exact hPtg_hess_cont.comp continuous_snd

end Gaussian
