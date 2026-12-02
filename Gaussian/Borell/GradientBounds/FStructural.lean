import Gaussian.Borell.GradientBounds.Arithmetic
import Gaussian.Borell.GradientBounds.DifferentialRules
import Gaussian.Borell.GradientBounds.Support

/-!
# Structural bounds for the partial gradients of `F_i`

For `F_i(x, y) = Φ((w_t(y) - ρ v_t(x))/σ) · ∂ᵢ(P_t f)(x)`, with `v_t = v_t t f`,
`w_t = v_t t g` and `σ = √(1 - ρ²)`, the product and chain rules bound
each partial gradient by products of gradients of `v_t`, `w_t` and `P_t f`, using `|φ| ≤ 1`,
`|Φ| ≤ 1` and `|ρ| < 1`.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory BakryLedouxHelpers

variable {n r : ℕ}

open Classical

variable {n r : ℕ}

open Classical

/-- **Structural bound on the x-gradient of `F_i`.**

For `F_i(x, y) = Φ((w(y) - ρv(x))/σ) · ∂ᵢ(P_t f)(x)` with `0 < ρ < 1`, the x-gradient satisfies
  |∂F_i/∂x_j| ≤ (1/σ) |∂v/∂x_j| |∂ᵢ(P_t f)| + |∂ⱼ∂ᵢ(P_t f)|,
by the product and chain rules and `|φ| ≤ 1`, `|Φ| ≤ 1`, `|ρ| < 1`. -/
lemma F_i_x_gradient_structural_bound {n : ℕ} (f g : (Fin n → ℝ) → ℝ) (t ρ : ℝ)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hf_interior : ∀ x, 0 < f x ∧ f x < 1)
    (ht : 0 < t)
    (hf_smooth : ContDiff ℝ 2 f)
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖^m))
    (hPt_diff : ∀ x k, DifferentiableAt ℝ (fun x' => gradient' (ornsteinUhlenbeck' n t f) x' k) x)
    (x y : Fin n → ℝ) (i j : Fin n) :
    let σ := Real.sqrt (1 - ρ^2)
    let F_i_xy := fun x' => stdNormalCDF ((v_t t g y - ρ * v_t t f x') / σ) *
                           gradient' (ornsteinUhlenbeck' n t f) x' i
    ‖gradient' F_i_xy x j‖ ≤
      (1/σ) * ‖gradient' (v_t t f) x j‖ * ‖gradient' (ornsteinUhlenbeck' n t f) x i‖ +
      ‖gradient' (fun x' => gradient' (ornsteinUhlenbeck' n t f) x' i) x j‖ := by
  intro σ F_i_xy
  have hρ_abs : |ρ| < 1 := rho_abs_lt_one_of_mem_Ioo hρ
  have hσ_pos : 0 < σ := by
    simpa only [σ] using sigma_pos_of_mem_Ioo ρ hρ

  -- Differentiability of v_t
  have hv_diff : DifferentiableAt ℝ (v_t t f) x :=
    v_t_differentiableAt_of_interior f t x hf hf_interior ht hf_smooth hf_grad_growth

  let w_val := v_t t g y
  let Φ_part := fun x' => stdNormalCDF ((w_val - ρ * v_t t f x') / σ)
  let grad_part := fun x' => gradient' (ornsteinUhlenbeck' n t f) x' i

  -- Differentiability of Φ_part
  have hΦ_diff : DifferentiableAt ℝ Φ_part x := by
    simp only [Φ_part]
    have h_sub_diff : DifferentiableAt ℝ (fun x' => w_val - ρ * v_t t f x') x :=
      (differentiableAt_const w_val).sub (hv_diff.const_mul ρ)
    have h_inner_diff : DifferentiableAt ℝ (fun x' => (w_val - ρ * v_t t f x') / σ) x := by
      have h_as_mul : (fun x' => (w_val - ρ * v_t t f x') / σ) =
          fun x' => σ⁻¹ * (w_val - ρ * v_t t f x') := by ext x'; ring
      rw [h_as_mul]
      exact h_sub_diff.const_mul σ⁻¹
    exact (stdNormalCDF_hasDerivAt _).differentiableAt.comp x h_inner_diff

  -- Gradient formula for Φ_part
  have h_Φ_grad : gradient' Φ_part x = fun k =>
      -(ρ / σ) * stdNormalPDF ((w_val - ρ * v_t t f x) / σ) * gradient' (v_t t f) x k := by
    simp only [Φ_part, w_val]
    exact gradient_conditionalCDF_x_formula f t x y ρ w_val hρ_abs hf hf_interior ht hf_smooth hf_grad_growth

  have hF_eq : F_i_xy = fun x' => Φ_part x' * grad_part x' := rfl

  -- Differentiability of grad_part
  have hgrad_diff : DifferentiableAt ℝ grad_part x := hPt_diff x i

  -- Product rule: gradient(Φ * grad) = gradient(Φ) * grad + Φ * gradient(grad)
  have h_prod_rule : gradient' F_i_xy x j =
      gradient' Φ_part x j * grad_part x + Φ_part x * gradient' grad_part x j := by
    have h_prod_diff : DifferentiableAt ℝ (fun x' => Φ_part x' * grad_part x') x :=
      hΦ_diff.mul hgrad_diff
    have hFi_diff : DifferentiableAt ℝ F_i_xy x := by
      have hFi_eq : F_i_xy = fun x' => Φ_part x' * grad_part x' := hF_eq
      rw [hFi_eq]
      exact h_prod_diff
    have h_fderiv := fderiv_mul hΦ_diff hgrad_diff
    have h_mul_eq : (fun x' => Φ_part x' * grad_part x') = Φ_part * grad_part := rfl
    have hΦ_grad_eq : (fderiv ℝ Φ_part x) (Pi.single j 1) = gradient' Φ_part x j :=
      (gradient_eq_fderiv j hΦ_diff).symm
    have hgrad_grad_eq : (fderiv ℝ grad_part x) (Pi.single j 1) = gradient' grad_part x j :=
      (gradient_eq_fderiv j hgrad_diff).symm
    have hFi_grad_eq : gradient' F_i_xy x j = (fderiv ℝ F_i_xy x) (Pi.single j 1) :=
      gradient_eq_fderiv j hFi_diff
    rw [hFi_grad_eq, hF_eq, h_mul_eq, h_fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    rw [hΦ_grad_eq, hgrad_grad_eq]
    ring

  rw [h_prod_rule]

  -- Triangle inequality, then `|φ| ≤ 1`, `|Φ| ≤ 1`, `|ρ| < 1`
  calc ‖gradient' Φ_part x j * grad_part x + Φ_part x * gradient' grad_part x j‖
      ≤ ‖gradient' Φ_part x j * grad_part x‖ + ‖Φ_part x * gradient' grad_part x j‖ := norm_add_le _ _
    _ = |gradient' Φ_part x j| * ‖grad_part x‖ + |Φ_part x| * ‖gradient' grad_part x j‖ := by
        simp only [Real.norm_eq_abs, abs_mul, grad_part]
    _ = |-(ρ / σ) * stdNormalPDF ((w_val - ρ * v_t t f x) / σ) * gradient' (v_t t f) x j| *
          ‖gradient' (ornsteinUhlenbeck' n t f) x i‖ +
        |stdNormalCDF ((w_val - ρ * v_t t f x) / σ)| *
          ‖gradient' (fun x' => gradient' (ornsteinUhlenbeck' n t f) x' i) x j‖ := by
        simp only [h_Φ_grad, Φ_part, grad_part]
    _ ≤ (|ρ| / σ) * 1 * |gradient' (v_t t f) x j| *
          ‖gradient' (ornsteinUhlenbeck' n t f) x i‖ +
        1 * ‖gradient' (fun x' => gradient' (ornsteinUhlenbeck' n t f) x' i) x j‖ := by
        gcongr
        · -- |-(ρ/σ) * φ * grad_v| ≤ (|ρ|/σ) * 1 * |grad_v|
          have hφ_bound : |stdNormalPDF ((w_val - ρ * v_t t f x) / σ)| ≤ 1 := by
            rw [abs_of_nonneg (stdNormalPDF_nonneg _)]
            exact stdNormalPDF_le_one _
          calc |-(ρ / σ) * stdNormalPDF ((w_val - ρ * v_t t f x) / σ) * gradient' (v_t t f) x j|
              = |-(ρ / σ)| * |stdNormalPDF ((w_val - ρ * v_t t f x) / σ)| * |gradient' (v_t t f) x j| := by
                  rw [abs_mul, abs_mul]
            _ = |ρ / σ| * |stdNormalPDF ((w_val - ρ * v_t t f x) / σ)| * |gradient' (v_t t f) x j| := by
                  rw [abs_neg]
            _ ≤ (|ρ| / σ) * 1 * |gradient' (v_t t f) x j| := by
                  rw [abs_div, abs_of_pos hσ_pos]
                  gcongr
        · -- |Φ| ≤ 1
          rw [abs_of_nonneg (stdNormalCDF_nonneg _)]
          exact stdNormalCDF_le_one _
    _ ≤ (1 / σ) * ‖gradient' (v_t t f) x j‖ * ‖gradient' (ornsteinUhlenbeck' n t f) x i‖ +
        ‖gradient' (fun x' => gradient' (ornsteinUhlenbeck' n t f) x' i) x j‖ := by
        simp only [Real.norm_eq_abs, one_mul]
        have hρ_lt_1 : |ρ| < 1 := hρ_abs
        have hρσ : |ρ| / σ ≤ 1 / σ := by
          apply div_le_div_of_nonneg_right (le_of_lt hρ_lt_1) (le_of_lt hσ_pos)
        have hnn1 : 0 ≤ |gradient' (v_t t f) x j| := abs_nonneg _
        have hnn2 : 0 ≤ |gradient' (ornsteinUhlenbeck' n t f) x i| := abs_nonneg _
        have h1 : (|ρ| / σ) * 1 * |gradient' (v_t t f) x j| * |gradient' (ornsteinUhlenbeck' n t f) x i| ≤
            (1 / σ) * |gradient' (v_t t f) x j| * |gradient' (ornsteinUhlenbeck' n t f) x i| := by
          calc (|ρ| / σ) * 1 * |gradient' (v_t t f) x j| * |gradient' (ornsteinUhlenbeck' n t f) x i|
              = (|ρ| / σ) * |gradient' (v_t t f) x j| * |gradient' (ornsteinUhlenbeck' n t f) x i| := by ring
            _ ≤ (1 / σ) * |gradient' (v_t t f) x j| * |gradient' (ornsteinUhlenbeck' n t f) x i| := by
                apply mul_le_mul_of_nonneg_right _ hnn2
                apply mul_le_mul_of_nonneg_right hρσ hnn1
        linarith

/-- **Structural bound on the y-gradient of `F_i`.**

For `F_i(x, y) = Φ((w(y) - ρv(x))/σ) · ∂ᵢ(P_t f)(x)` with `0 < ρ < 1`, the y-gradient satisfies
  |∂F_i/∂y_j| ≤ (1/σ) |∂w/∂y_j| |∂ᵢ(P_t f)(x)|.
Since `∂ᵢ(P_t f)(x)` does not depend on `y`, only the `Φ` factor contributes. -/
lemma F_i_y_gradient_structural_bound {n : ℕ} (f g : (Fin n → ℝ) → ℝ) (t ρ : ℝ)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hg_interior : ∀ x, 0 < g x ∧ g x < 1)
    (ht : 0 < t)
    (hg_smooth : ContDiff ℝ 2 g)
    (hg_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' g y i‖ ≤ C * (1 + ‖y‖^m))
    (x y : Fin n → ℝ) (i j : Fin n) :
    let σ := Real.sqrt (1 - ρ^2)
    let F_i_xy := fun y' => stdNormalCDF ((v_t t g y' - ρ * v_t t f x) / σ) *
                           gradient' (ornsteinUhlenbeck' n t f) x i
    ‖gradient' F_i_xy y j‖ ≤
      (1/σ) * ‖gradient' (v_t t g) y j‖ * ‖gradient' (ornsteinUhlenbeck' n t f) x i‖ := by
  intro σ F_i_xy
  have hρ_abs : |ρ| < 1 := rho_abs_lt_one_of_mem_Ioo hρ
  have hσ_pos : 0 < σ := by
    simpa only [σ] using sigma_pos_of_mem_Ioo ρ hρ

  -- Differentiability of v_t t g
  have hw_diff : DifferentiableAt ℝ (v_t t g) y :=
    v_t_differentiableAt_of_interior g t y hg hg_interior ht hg_smooth hg_grad_growth

  let v_val := v_t t f x
  let grad_const := gradient' (ornsteinUhlenbeck' n t f) x i
  let Φ_part := fun y' => stdNormalCDF ((v_t t g y' - ρ * v_val) / σ)

  -- Differentiability of Φ_part
  have hΦ_diff : DifferentiableAt ℝ Φ_part y := by
    simp only [Φ_part]
    have h_sub_diff : DifferentiableAt ℝ (fun y' => v_t t g y' - ρ * v_val) y :=
      hw_diff.sub (differentiableAt_const _)
    have h_inner_diff : DifferentiableAt ℝ (fun y' => (v_t t g y' - ρ * v_val) / σ) y := by
      have h_as_mul : (fun y' => (v_t t g y' - ρ * v_val) / σ) =
          fun y' => σ⁻¹ * (v_t t g y' - ρ * v_val) := by ext y'; ring
      rw [h_as_mul]
      exact h_sub_diff.const_mul σ⁻¹
    exact (stdNormalCDF_hasDerivAt _).differentiableAt.comp y h_inner_diff

  -- Gradient formula for Φ_part
  have h_Φ_grad : gradient' Φ_part y = fun k =>
      (1 / σ) * stdNormalPDF ((v_t t g y - ρ * v_val) / σ) * gradient' (v_t t g) y k := by
    simp only [Φ_part, v_val]
    exact gradient_conditionalCDF_y_formula g t x y ρ v_val hρ_abs hg hg_interior ht hg_smooth hg_grad_growth

  -- F_i_xy = Φ_part * const, so gradient' = gradient(Φ_part) * const
  have hF_eq : F_i_xy = fun y' => Φ_part y' * grad_const := rfl

  have h_grad_rule : gradient' F_i_xy y j = gradient' Φ_part y j * grad_const := by
    have h_prod_diff : DifferentiableAt ℝ (fun y' => Φ_part y' * grad_const) y :=
      hΦ_diff.mul (differentiableAt_const grad_const)
    have hFi_diff : DifferentiableAt ℝ F_i_xy y := by
      have hFi_eq : F_i_xy = fun y' => Φ_part y' * grad_const := hF_eq
      rw [hFi_eq]
      exact h_prod_diff
    have h_fderiv := fderiv_mul hΦ_diff (differentiableAt_const grad_const)
    have h_mul_eq : (fun y' => Φ_part y' * grad_const) = Φ_part * (fun _ => grad_const) := rfl
    have h_const_fderiv : fderiv ℝ (fun _ => grad_const) y = 0 := fderiv_const_apply _
    have hΦ_grad_eq : (fderiv ℝ Φ_part y) (Pi.single j 1) = gradient' Φ_part y j :=
      (gradient_eq_fderiv j hΦ_diff).symm
    have hFi_grad_eq : gradient' F_i_xy y j = (fderiv ℝ F_i_xy y) (Pi.single j 1) :=
      gradient_eq_fderiv j hFi_diff
    rw [hFi_grad_eq, hF_eq, h_mul_eq, h_fderiv, h_const_fderiv]
    simp only [add_apply, smul_apply,
               zero_apply, smul_eq_mul, mul_zero]
    rw [hΦ_grad_eq]
    ring

  rw [h_grad_rule]

  calc ‖gradient' Φ_part y j * grad_const‖
      = |gradient' Φ_part y j| * |grad_const| := by rw [Real.norm_eq_abs, abs_mul]
    _ = |(1 / σ) * stdNormalPDF ((v_t t g y - ρ * v_val) / σ) * gradient' (v_t t g) y j| *
        |gradient' (ornsteinUhlenbeck' n t f) x i| := by
        simp only [h_Φ_grad, grad_const]
    _ ≤ (1 / σ) * 1 * |gradient' (v_t t g) y j| * |gradient' (ornsteinUhlenbeck' n t f) x i| := by
        have hφ_bound : |stdNormalPDF ((v_t t g y - ρ * v_val) / σ)| ≤ 1 := by
          rw [abs_of_nonneg (stdNormalPDF_nonneg _)]
          exact stdNormalPDF_le_one _
        gcongr
        calc |(1 / σ) * stdNormalPDF ((v_t t g y - ρ * v_val) / σ) * gradient' (v_t t g) y j|
            = |1 / σ| * |stdNormalPDF ((v_t t g y - ρ * v_val) / σ)| * |gradient' (v_t t g) y j| := by
                rw [abs_mul, abs_mul]
          _ ≤ (1 / σ) * 1 * |gradient' (v_t t g) y j| := by
                rw [abs_div, abs_one, abs_of_pos hσ_pos]
                gcongr
    _ = (1/σ) * ‖gradient' (v_t t g) y j‖ * ‖gradient' (ornsteinUhlenbeck' n t f) x i‖ := by
        simp only [Real.norm_eq_abs]
        ring

end Gaussian
