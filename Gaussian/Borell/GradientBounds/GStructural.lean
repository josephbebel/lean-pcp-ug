import Gaussian.Borell.GradientBounds.DifferentialRules
import Gaussian.Borell.GradientBounds.Support

/-!
# Structural bounds for the partial gradients of `G_i`

For `G_i(x, y) = Φ((v_t(x) - ρ w_t(y))/σ) · ∂ᵢ(P_t g)(y)`, where `v_t = Φ⁻¹ ∘ P_t f`,
`w_t = Φ⁻¹ ∘ P_t g`, `P_t` is the Ornstein–Uhlenbeck semigroup and `σ = √(1 - ρ²)`, the product
and chain rules bound each partial derivative by products of partial derivatives of `v_t`, `w_t`
and `P_t g`. These mirror the bounds for `F_i` in `Gaussian.Borell.GradientBounds.FStructural`.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory BakryLedouxHelpers

variable {n r : ℕ}

open Classical


open Classical

/-- **`x`-gradient of `G_i`.** For `0 < ρ < 1`, `t > 0` and `f` a `C²` function with values in
`(0, 1)` and polynomially bounded gradient,
`|∂G_i/∂x_j (x, y)| ≤ (1/σ) |∂_j v_t(x)| |∂_i(P_t g)(y)|`.

Since `∂_i(P_t g)(y)` does not depend on `x`, only the factor `Φ(·)` is differentiated, and
`Φ' ≤ 1`. -/
lemma G_i_x_gradient_structural_bound {n : ℕ} (f g : (Fin n → ℝ) → ℝ) (t ρ : ℝ)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hf_interior : ∀ x, 0 < f x ∧ f x < 1)
    (ht : 0 < t)
    (hf_smooth : ContDiff ℝ 2 f)
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖^m))
    (x y : Fin n → ℝ) (i j : Fin n) :
    let σ := Real.sqrt (1 - ρ^2)
    let G_i_xy := fun x' => stdNormalCDF ((v_t t f x' - ρ * v_t t g y) / σ) *
                           gradient' (ornsteinUhlenbeck' n t g) y i
    ‖gradient' G_i_xy x j‖ ≤
      (1/σ) * ‖gradient' (v_t t f) x j‖ * ‖gradient' (ornsteinUhlenbeck' n t g) y i‖ := by
  intro σ G_i_xy
  have hρ_abs : |ρ| < 1 := rho_abs_lt_one_of_mem_Ioo hρ
  have hσ_pos : 0 < σ := by
    simpa only [σ] using sigma_pos_of_mem_Ioo ρ hρ

  -- Differentiability of v_t t f
  have hv_diff : DifferentiableAt ℝ (v_t t f) x :=
    v_t_differentiableAt_of_interior f t x hf hf_interior ht hf_smooth hf_grad_growth

  let w_val := v_t t g y
  let grad_const := gradient' (ornsteinUhlenbeck' n t g) y i
  let Φ_part := fun x' => stdNormalCDF ((v_t t f x' - ρ * w_val) / σ)

  -- Differentiability of Φ_part
  have hΦ_diff : DifferentiableAt ℝ Φ_part x := by
    simp only [Φ_part]
    have h_sub_diff : DifferentiableAt ℝ (fun x' => v_t t f x' - ρ * w_val) x :=
      hv_diff.sub (differentiableAt_const _)
    have h_inner_diff : DifferentiableAt ℝ (fun x' => (v_t t f x' - ρ * w_val) / σ) x := by
      have h_as_mul : (fun x' => (v_t t f x' - ρ * w_val) / σ) =
          fun x' => σ⁻¹ * (v_t t f x' - ρ * w_val) := by ext x'; ring
      rw [h_as_mul]
      exact h_sub_diff.const_mul σ⁻¹
    exact (stdNormalCDF_hasDerivAt _).differentiableAt.comp x h_inner_diff

  -- Gradient formula for Φ_part: ∂Φ/∂x = φ(arg) * (1/σ) * ∂v/∂x
  have h_Φ_grad : gradient' Φ_part x = fun k =>
      (1 / σ) * stdNormalPDF ((v_t t f x - ρ * w_val) / σ) * gradient' (v_t t f) x k := by
    simp only [Φ_part, w_val]
    -- Use gradient_conditionalCDF_x_formula' (v(x) - ρw case)
    exact gradient_conditionalCDF_x_formula' f t x y ρ w_val hρ_abs hf hf_interior ht hf_smooth hf_grad_growth

  -- G_i_xy = Φ_part * const, so gradient' = gradient(Φ_part) * const
  have hG_eq : G_i_xy = fun x' => Φ_part x' * grad_const := rfl

  have h_grad_rule : gradient' G_i_xy x j = gradient' Φ_part x j * grad_const := by
    have h_prod_diff : DifferentiableAt ℝ (fun x' => Φ_part x' * grad_const) x :=
      hΦ_diff.mul (differentiableAt_const grad_const)
    have hGi_diff : DifferentiableAt ℝ G_i_xy x := by
      have hGi_eq : G_i_xy = fun x' => Φ_part x' * grad_const := hG_eq
      rw [hGi_eq]
      exact h_prod_diff
    have h_fderiv := fderiv_mul hΦ_diff (differentiableAt_const grad_const)
    have h_mul_eq : (fun x' => Φ_part x' * grad_const) = Φ_part * (fun _ => grad_const) := rfl
    have h_const_fderiv : fderiv ℝ (fun _ => grad_const) x = 0 := fderiv_const_apply _
    have hΦ_grad_eq : (fderiv ℝ Φ_part x) (Pi.single j 1) = gradient' Φ_part x j :=
      (gradient_eq_fderiv j hΦ_diff).symm
    have hGi_grad_eq : gradient' G_i_xy x j = (fderiv ℝ G_i_xy x) (Pi.single j 1) :=
      gradient_eq_fderiv j hGi_diff
    rw [hGi_grad_eq, hG_eq, h_mul_eq, h_fderiv, h_const_fderiv]
    simp only [add_apply, smul_apply,
               zero_apply, smul_eq_mul, mul_zero]
    rw [hΦ_grad_eq]
    ring

  rw [h_grad_rule]

  calc ‖gradient' Φ_part x j * grad_const‖
      = |gradient' Φ_part x j| * |grad_const| := by rw [Real.norm_eq_abs, abs_mul]
    _ = |(1 / σ) * stdNormalPDF ((v_t t f x - ρ * w_val) / σ) * gradient' (v_t t f) x j| *
        |gradient' (ornsteinUhlenbeck' n t g) y i| := by
        simp only [h_Φ_grad, grad_const]
    _ ≤ (1 / σ) * 1 * |gradient' (v_t t f) x j| * |gradient' (ornsteinUhlenbeck' n t g) y i| := by
        gcongr
        · rw [abs_mul, abs_mul]
          gcongr
          · rw [abs_div, abs_one, abs_of_pos hσ_pos]
          · rw [abs_of_nonneg (stdNormalPDF_nonneg _)]
            exact stdNormalPDF_le_one _
    _ = (1/σ) * ‖gradient' (v_t t f) x j‖ * ‖gradient' (ornsteinUhlenbeck' n t g) y i‖ := by
        simp only [Real.norm_eq_abs]
        ring

/-- **`y`-gradient of `G_i`.** For `0 < ρ < 1`, `t > 0`, `g` a `C²` function with values in
`(0, 1)` and polynomially bounded gradient, and the partial derivatives of `P_t g` differentiable,
`|∂G_i/∂y_j (x, y)| ≤ (1/σ) |∂_j w_t(y)| |∂_i(P_t g)(y)| + |∂_j ∂_i (P_t g)(y)|`.

Both factors depend on `y`, so the product rule gives two terms. This is the analogue of
`F_i_x_gradient_structural_bound`. -/
lemma G_i_y_gradient_structural_bound {n : ℕ} (f g : (Fin n → ℝ) → ℝ) (t ρ : ℝ)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hg_interior : ∀ x, 0 < g x ∧ g x < 1)
    (ht : 0 < t)
    (hg_smooth : ContDiff ℝ 2 g)
    (hg_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' g y i‖ ≤ C * (1 + ‖y‖^m))
    (hPtg_diff : ∀ y k, DifferentiableAt ℝ (fun y' => gradient' (ornsteinUhlenbeck' n t g) y' k) y)
    (x y : Fin n → ℝ) (i j : Fin n) :
    let σ := Real.sqrt (1 - ρ^2)
    let G_i_xy := fun y' => stdNormalCDF ((v_t t f x - ρ * v_t t g y') / σ) *
                           gradient' (ornsteinUhlenbeck' n t g) y' i
    ‖gradient' G_i_xy y j‖ ≤
      (1/σ) * ‖gradient' (v_t t g) y j‖ * ‖gradient' (ornsteinUhlenbeck' n t g) y i‖ +
      ‖gradient' (fun y' => gradient' (ornsteinUhlenbeck' n t g) y' i) y j‖ := by
  intro σ G_i_xy
  have hρ_abs : |ρ| < 1 := rho_abs_lt_one_of_mem_Ioo hρ
  have hσ_pos : 0 < σ := by
    simpa only [σ] using sigma_pos_of_mem_Ioo ρ hρ

  -- Differentiability of v_t t g
  have hw_diff : DifferentiableAt ℝ (v_t t g) y :=
    v_t_differentiableAt_of_interior g t y hg hg_interior ht hg_smooth hg_grad_growth

  let v_val := v_t t f x
  let Φ_part := fun y' => stdNormalCDF ((v_val - ρ * v_t t g y') / σ)
  let grad_part := fun y' => gradient' (ornsteinUhlenbeck' n t g) y' i

  -- Differentiability of Φ_part
  have hΦ_diff : DifferentiableAt ℝ Φ_part y := by
    simp only [Φ_part]
    have h_sub_diff : DifferentiableAt ℝ (fun y' => v_val - ρ * v_t t g y') y :=
      (differentiableAt_const v_val).sub (hw_diff.const_mul ρ)
    have h_inner_diff : DifferentiableAt ℝ (fun y' => (v_val - ρ * v_t t g y') / σ) y := by
      have h_as_mul : (fun y' => (v_val - ρ * v_t t g y') / σ) =
          fun y' => σ⁻¹ * (v_val - ρ * v_t t g y') := by ext y'; ring
      rw [h_as_mul]
      exact h_sub_diff.const_mul σ⁻¹
    exact (stdNormalCDF_hasDerivAt _).differentiableAt.comp y h_inner_diff

  -- Gradient formula for Φ_part: ∂Φ/∂y = φ(arg) * (-ρ/σ) * ∂w/∂y
  have h_Φ_grad : gradient' Φ_part y = fun k =>
      -(ρ / σ) * stdNormalPDF ((v_val - ρ * v_t t g y) / σ) * gradient' (v_t t g) y k := by
    simp only [Φ_part, v_val]
    -- Use gradient_conditionalCDF_y_formula' (v - ρw(y) case)
    exact gradient_conditionalCDF_y_formula' g t x y ρ v_val hρ_abs hg hg_interior ht hg_smooth hg_grad_growth

  -- Differentiability of grad_part
  have hgrad_diff : DifferentiableAt ℝ grad_part y := hPtg_diff y i

  -- Product rule: gradient(Φ * grad) = gradient(Φ) * grad + Φ * gradient(grad)
  have h_prod_rule : gradient' G_i_xy y j =
      gradient' Φ_part y j * grad_part y + Φ_part y * gradient' grad_part y j := by
    have h_prod_diff : DifferentiableAt ℝ (fun y' => Φ_part y' * grad_part y') y :=
      hΦ_diff.mul hgrad_diff
    have hGi_diff : DifferentiableAt ℝ G_i_xy y := by
      have hGi_eq : G_i_xy = fun y' => Φ_part y' * grad_part y' := rfl
      rw [hGi_eq]
      exact h_prod_diff
    have h_fderiv := fderiv_mul hΦ_diff hgrad_diff
    have h_mul_eq : (fun y' => Φ_part y' * grad_part y') = Φ_part * grad_part := rfl
    have hΦ_grad_eq : (fderiv ℝ Φ_part y) (Pi.single j 1) = gradient' Φ_part y j :=
      (gradient_eq_fderiv j hΦ_diff).symm
    have hgrad_grad_eq : (fderiv ℝ grad_part y) (Pi.single j 1) = gradient' grad_part y j :=
      (gradient_eq_fderiv j hgrad_diff).symm
    have hGi_grad_eq : gradient' G_i_xy y j = (fderiv ℝ G_i_xy y) (Pi.single j 1) :=
      gradient_eq_fderiv j hGi_diff
    -- `G_i_xy = Φ_part * grad_part` by definition
    have hGi_eq_prod : G_i_xy = fun y' => Φ_part y' * grad_part y' := rfl
    rw [hGi_grad_eq, hGi_eq_prod, h_mul_eq, h_fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    rw [hΦ_grad_eq, hgrad_grad_eq]
    simp only [Φ_part, grad_part, v_val]
    ring

  rw [h_prod_rule]

  -- Bound using triangle inequality
  calc ‖gradient' Φ_part y j * grad_part y + Φ_part y * gradient' grad_part y j‖
      ≤ ‖gradient' Φ_part y j * grad_part y‖ + ‖Φ_part y * gradient' grad_part y j‖ := norm_add_le _ _
    _ = |gradient' Φ_part y j| * ‖grad_part y‖ + |Φ_part y| * ‖gradient' grad_part y j‖ := by
        simp only [Real.norm_eq_abs, abs_mul, grad_part]
    _ = |-(ρ / σ) * stdNormalPDF ((v_val - ρ * v_t t g y) / σ) * gradient' (v_t t g) y j| *
          ‖gradient' (ornsteinUhlenbeck' n t g) y i‖ +
        |stdNormalCDF ((v_val - ρ * v_t t g y) / σ)| *
          ‖gradient' (fun y' => gradient' (ornsteinUhlenbeck' n t g) y' i) y j‖ := by
        simp only [h_Φ_grad, Φ_part, grad_part]
    _ ≤ (|ρ| / σ) * 1 * |gradient' (v_t t g) y j| *
          ‖gradient' (ornsteinUhlenbeck' n t g) y i‖ +
        1 * ‖gradient' (fun y' => gradient' (ornsteinUhlenbeck' n t g) y' i) y j‖ := by
        gcongr
        · have hφ_bound : |stdNormalPDF ((v_val - ρ * v_t t g y) / σ)| ≤ 1 := by
            rw [abs_of_nonneg (stdNormalPDF_nonneg _)]
            exact stdNormalPDF_le_one _
          calc |-(ρ / σ) * stdNormalPDF ((v_val - ρ * v_t t g y) / σ) * gradient' (v_t t g) y j|
              = |-(ρ / σ)| * |stdNormalPDF ((v_val - ρ * v_t t g y) / σ)| * |gradient' (v_t t g) y j| := by
                  rw [abs_mul, abs_mul]
            _ = |ρ / σ| * |stdNormalPDF ((v_val - ρ * v_t t g y) / σ)| * |gradient' (v_t t g) y j| := by
                  rw [abs_neg]
            _ ≤ (|ρ| / σ) * 1 * |gradient' (v_t t g) y j| := by
                  rw [abs_div, abs_of_pos hσ_pos]
                  gcongr
        · rw [abs_of_nonneg (stdNormalCDF_nonneg _)]
          exact stdNormalCDF_le_one _
    _ ≤ (1 / σ) * ‖gradient' (v_t t g) y j‖ * ‖gradient' (ornsteinUhlenbeck' n t g) y i‖ +
        ‖gradient' (fun y' => gradient' (ornsteinUhlenbeck' n t g) y' i) y j‖ := by
        simp only [Real.norm_eq_abs, one_mul]
        have hρ_lt_1 : |ρ| < 1 := hρ_abs
        have hρσ : |ρ| / σ ≤ 1 / σ := by
          apply div_le_div_of_nonneg_right (le_of_lt hρ_lt_1) (le_of_lt hσ_pos)
        have hnn1 : 0 ≤ |gradient' (v_t t g) y j| := abs_nonneg _
        have hnn2 : 0 ≤ |gradient' (ornsteinUhlenbeck' n t g) y i| := abs_nonneg _
        have h1 : (|ρ| / σ) * 1 * |gradient' (v_t t g) y j| * |gradient' (ornsteinUhlenbeck' n t g) y i| ≤
            (1 / σ) * |gradient' (v_t t g) y j| * |gradient' (ornsteinUhlenbeck' n t g) y i| := by
          calc (|ρ| / σ) * 1 * |gradient' (v_t t g) y j| * |gradient' (ornsteinUhlenbeck' n t g) y i|
              = (|ρ| / σ) * |gradient' (v_t t g) y j| * |gradient' (ornsteinUhlenbeck' n t g) y i| := by ring
            _ ≤ (1 / σ) * |gradient' (v_t t g) y j| * |gradient' (ornsteinUhlenbeck' n t g) y i| := by
                apply mul_le_mul_of_nonneg_right _ hnn2
                apply mul_le_mul_of_nonneg_right hρσ hnn1
        linarith

end Gaussian
