import Gaussian.Borell.GradientBounds.FStructural
import Gaussian.Borell.GradientBounds.Support

/-!
# Polynomial growth of the gradient of `F_i`

For `F_i(x, y) = Φ((w_t(y) - ρ v_t(x))/σ) · ∂ᵢ(P_t f)(x)`, with `v_t = v_t t f`,
`w_t = v_t t g` and `σ = √(1 - ρ²)`, the sum of the norms of the
`x`- and `y`-partial gradients is bounded by `C (1 + ‖x‖^m + ‖y‖^m)`
(`F_i_gradient_poly_bound`). This is the growth hypothesis for the Gaussian integration by
parts of the first term of `dR_t/dt`.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory BakryLedouxHelpers

variable {n r : ℕ}

open Classical

/-- For `0 < ρ < 1`, `t > 0`, `C²` functions `f, g` with values in `(0, 1)` and polynomially growing
gradients, `P_t f` of class `C²` with polynomially growing gradient and Hessian, and `v_t f`,
`v_t g` with polynomially growing gradients: there exist `C > 0`, `m ≥ 0` such that for
`F_i(x, y) = Φ((v_t g(y) - ρ v_t f(x))/σ) · ∂ᵢ(P_t f)(x)`, `σ = √(1 - ρ²)`,
  ‖∂ₓⱼ F_i(x, y)‖ + ‖∂_{yⱼ} F_i(x, y)‖ ≤ C (1 + ‖x‖^m + ‖y‖^m)
for all `i, j, x, y`. -/
lemma F_i_gradient_poly_bound {n : ℕ} (f g : (Fin n → ℝ) → ℝ) (t ρ : ℝ)
    (hρ : 0 < ρ ∧ ρ < 1)
    -- Bounds and smoothness of `f` and `g`
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hf_interior : ∀ x, 0 < f x ∧ f x < 1)
    (hg_interior : ∀ x, 0 < g x ∧ g x < 1)
    (ht : 0 < t)
    (hf_smooth : ContDiff ℝ 2 f)
    (hg_smooth : ContDiff ℝ 2 g)
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖^m))
    (hg_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' g y i‖ ≤ C * (1 + ‖y‖^m))
    -- Smoothness of `P_t f` and polynomial bounds on its gradient and Hessian
    (hPt_c2 : ContDiff ℝ 2 (ornsteinUhlenbeck' n t f))
    (hPt_grad_bound : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x i, ‖gradient' (ornsteinUhlenbeck' n t f) x i‖ ≤ C * (1 + ‖x‖^m))
    (hPt_hess_bound : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x i j, ‖gradient' (fun y => gradient' (ornsteinUhlenbeck' n t f) y i) x j‖ ≤ C * (1 + ‖x‖^m))
    -- Polynomial bounds on the gradients of `v_t f` and `v_t g`
    (hv_grad_bound : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x i, ‖gradient' (v_t t f) x i‖ ≤ C * (1 + ‖x‖^m))
    (hw_grad_bound : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ y i, ‖gradient' (v_t t g) y i‖ ≤ C * (1 + ‖y‖^m)) :
    let σ := Real.sqrt (1 - ρ^2)
    let F_i := fun (i : Fin n) (x y : Fin n → ℝ) =>
      stdNormalCDF ((v_t t g y - ρ * v_t t f x) / σ) *
      gradient' (ornsteinUhlenbeck' n t f) x i
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i x y j, ‖gradient' (fun x' => F_i i x' y) x j‖ +
                 ‖gradient' (fun y' => F_i i x y') y j‖ ≤
                 C * (1 + ‖x‖ ^ m + ‖y‖ ^ m) := by
  intro σ F_i

  obtain ⟨C₁, m₁, hC₁, hm₁, hgrad_bound⟩ := hPt_grad_bound
  obtain ⟨C₂, m₂, hC₂, hm₂, hhess_bound⟩ := hPt_hess_bound
  obtain ⟨C₃, m₃, hC₃, hm₃, hv_bound⟩ := hv_grad_bound
  obtain ⟨C₄, m₄, hC₄, hm₄, hw_bound⟩ := hw_grad_bound

  -- σ > 0 since 0 < ρ < 1
  have hσ_pos : 0 < σ := by
    simpa only [σ] using sigma_pos_of_mem_Ioo ρ hρ

  have hρσ_bound : |ρ / σ| ≤ 1 / σ := by
    rw [abs_div, abs_of_pos hσ_pos]
    apply div_le_div_of_nonneg_right _ (le_of_lt hσ_pos)
    rw [abs_le]
    constructor <;> linarith [hρ.1, hρ.2]

  -- m = twice the largest exponent
  let m := 2 * max (max m₁ m₂) (max m₃ m₄)
  have hm_nn : 0 ≤ m := by
    simp only [m]
    apply mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
    apply le_max_of_le_left
    apply le_max_of_le_left hm₁

  -- (1 + a^k)(1 + b^k) ≤ 4 (1 + a^{2k} + b^{2k})
  have hprod_bound : ∀ a b k : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ k →
      (1 + a^k) * (1 + b^k) ≤ 4 * (1 + a^(2*k) + b^(2*k)) := fun a b k ha hb hk =>
    polyGrowthProductSameExponentBound a b k ha hb hk

  -- The constant of `F_i_gradient_norm_bound`

  let C := 64 * (C₁ * C₃ / σ + C₂ + C₁ * C₄ / σ + 1)
  have hC_pos : 0 < C := by
    simp only [C]
    apply mul_pos (by norm_num : (0 : ℝ) < 64)
    have h1 : 0 < C₁ * C₃ / σ := div_pos (mul_pos hC₁ hC₃) hσ_pos
    have h2 : 0 < C₁ * C₄ / σ := div_pos (mul_pos hC₁ hC₄) hσ_pos
    linarith

  use C, m, hC_pos, hm_nn
  intro i x y j


  have hcdf_bound : ∀ z, |stdNormalCDF z| ≤ 1 := fun z => by
    rw [abs_le]; exact ⟨by linarith [stdNormalCDF_nonneg z], stdNormalCDF_le_one z⟩
  have hpdf_bound : ∀ z, |stdNormalPDF z| ≤ 1 := fun z => by
    rw [abs_le]; exact ⟨by linarith [stdNormalPDF_nonneg z], stdNormalPDF_le_one z⟩

  -- Each exponent is at most m/2
  have hm₁_le : m₁ ≤ m / 2 := by
    simp only [m]; linarith [le_max_left (max m₁ m₂) (max m₃ m₄), le_max_left m₁ m₂]
  have hm₂_le : m₂ ≤ m / 2 := by
    simp only [m]; linarith [le_max_left (max m₁ m₂) (max m₃ m₄), le_max_right m₁ m₂]
  have hm₃_le : m₃ ≤ m / 2 := by
    simp only [m]; linarith [le_max_right (max m₁ m₂) (max m₃ m₄), le_max_left m₃ m₄]
  have hm₄_le : m₄ ≤ m / 2 := by
    simp only [m]; linarith [le_max_right (max m₁ m₂) (max m₃ m₄), le_max_right m₃ m₄]

  -- (1 + a^k) ≤ 2 (1 + a^(m/2)) for k ≤ m/2
  have hmono : ∀ (a k : ℝ), 0 ≤ a → 0 ≤ k → k ≤ m/2 → (1 + a^k) ≤ 2 * (1 + a^(m/2)) :=
    fun a k ha hk hkm => poly_growth_exponent_mono_half a k m ha hk hkm hm_nn

  -- Each factor is bounded by `2Cₖ (1 + ‖·‖^(m/2))`
  have hgrad_x : ‖gradient' (ornsteinUhlenbeck' n t f) x i‖ ≤ 2 * C₁ * (1 + ‖x‖^(m/2)) := by
    calc ‖gradient' (ornsteinUhlenbeck' n t f) x i‖ ≤ C₁ * (1 + ‖x‖^m₁) := hgrad_bound x i
      _ ≤ C₁ * (2 * (1 + ‖x‖^(m/2))) := by
          apply mul_le_mul_of_nonneg_left _ (le_of_lt hC₁)
          exact hmono ‖x‖ m₁ (norm_nonneg _) hm₁ hm₁_le
      _ = 2 * C₁ * (1 + ‖x‖^(m/2)) := by ring

  have hhess_x : ‖gradient' (fun y => gradient' (ornsteinUhlenbeck' n t f) y i) x j‖ ≤ 2 * C₂ * (1 + ‖x‖^(m/2)) := by
    calc _ ≤ C₂ * (1 + ‖x‖^m₂) := hhess_bound x i j
      _ ≤ C₂ * (2 * (1 + ‖x‖^(m/2))) := by
          apply mul_le_mul_of_nonneg_left _ (le_of_lt hC₂)
          exact hmono ‖x‖ m₂ (norm_nonneg _) hm₂ hm₂_le
      _ = 2 * C₂ * (1 + ‖x‖^(m/2)) := by ring

  have hv_x : ‖gradient' (v_t t f) x j‖ ≤ 2 * C₃ * (1 + ‖x‖^(m/2)) := by
    calc _ ≤ C₃ * (1 + ‖x‖^m₃) := hv_bound x j
      _ ≤ C₃ * (2 * (1 + ‖x‖^(m/2))) := by
          apply mul_le_mul_of_nonneg_left _ (le_of_lt hC₃)
          exact hmono ‖x‖ m₃ (norm_nonneg _) hm₃ hm₃_le
      _ = 2 * C₃ * (1 + ‖x‖^(m/2)) := by ring

  have hw_y : ‖gradient' (v_t t g) y j‖ ≤ 2 * C₄ * (1 + ‖y‖^(m/2)) := by
    calc _ ≤ C₄ * (1 + ‖y‖^m₄) := hw_bound y j
      _ ≤ C₄ * (2 * (1 + ‖y‖^(m/2))) := by
          apply mul_le_mul_of_nonneg_left _ (le_of_lt hC₄)
          exact hmono ‖y‖ m₄ (norm_nonneg _) hm₄ hm₄_le
      _ = 2 * C₄ * (1 + ‖y‖^(m/2)) := by ring

  -- (1 + a^(m/2))(1 + b^(m/2)) ≤ 4 (1 + a^m + b^m)
  have hprod_m2 : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      (1 + a^(m/2)) * (1 + b^(m/2)) ≤ 4 * (1 + a^m + b^m) := by
    intro a b ha hb
    have h := hprod_bound a b (m/2) ha hb (by linarith : 0 ≤ m/2)
    have hm2 : (2 * (m / 2) : ℝ) = m := by ring
    simpa [hm2] using h

  have hx_pos : 0 ≤ ‖x‖ := norm_nonneg _
  have hy_pos : 0 ≤ ‖y‖ := norm_nonneg _
  have hxm_nn : 0 ≤ ‖x‖^m := Real.rpow_nonneg hx_pos m
  have hym_nn : 0 ≤ ‖y‖^m := Real.rpow_nonneg hy_pos m


  have hprod_xx := hprod_m2 ‖x‖ ‖x‖ hx_pos hx_pos
  have hprod_xy := hprod_m2 ‖x‖ ‖y‖ hx_pos hy_pos

  have hsq_x : (1 + ‖x‖^(m/2))^2 ≤ 4 * (1 + 2 * ‖x‖^m) := by
    have h := hprod_xx
    calc (1 + ‖x‖^(m/2))^2 = (1 + ‖x‖^(m/2)) * (1 + ‖x‖^(m/2)) := sq _
      _ ≤ 4 * (1 + ‖x‖^m + ‖x‖^m) := h
      _ = 4 * (1 + 2 * ‖x‖^m) := by ring

  have hx_m2_bound : 1 + ‖x‖^(m/2) ≤ 2 * (1 + ‖x‖^m) := by
    have h1 : 0 ≤ ‖x‖^(m/2) := Real.rpow_nonneg hx_pos (m/2)
    have h2 : ‖x‖^(m/2) ≤ 1 + ‖x‖^m := by
      by_cases hx1 : ‖x‖ ≤ 1
      · have : ‖x‖^(m/2) ≤ 1 := Real.rpow_le_one hx_pos hx1 (by linarith : 0 ≤ m/2)
        linarith [hxm_nn]
      · push Not at hx1
        have hm2_le_m : m/2 ≤ m := by linarith
        have : ‖x‖^(m/2) ≤ ‖x‖^m := Real.rpow_le_rpow_of_exponent_le (le_of_lt hx1) hm2_le_m
        linarith
    linarith

  -- The product/chain-rule bounds `F_i_x_gradient_structural_bound` and
  -- `F_i_y_gradient_structural_bound`, combined by `F_i_gradient_norm_bound`.
  have hbase : 1 + ‖x‖^m + ‖y‖^m ≥ 1 := by linarith [hxm_nn, hym_nn]
  have hC_mult : C * (1 + ‖x‖^m + ‖y‖^m) ≥ C := by
    have : C * (1 + ‖x‖^m + ‖y‖^m) ≥ C * 1 := mul_le_mul_of_nonneg_left hbase (le_of_lt hC_pos)
    linarith

  have hρ_abs : |ρ| < 1 := rho_abs_lt_one_of_mem_Ioo hρ

  have hf_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ y, ‖f y‖ ≤ C * (1 + ‖y‖^m) :=
    unit_interval_growth f hf
  have hg_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ y, ‖g y‖ ≤ C * (1 + ‖y‖^m) :=
    unit_interval_growth g hg

  have hPt_diff : ∀ x' k, DifferentiableAt ℝ (fun x'' => gradient' (ornsteinUhlenbeck' n t f) x'' k) x' :=
    ornsteinUhlenbeck'_gradient_differentiable f t hPt_c2

  have hF_x_bound : ‖gradient' (fun x' => F_i i x' y) x j‖ ≤
      (1/σ) * ‖gradient' (v_t t f) x j‖ * ‖gradient' (ornsteinUhlenbeck' n t f) x i‖ +
      ‖gradient' (fun y => gradient' (ornsteinUhlenbeck' n t f) y i) x j‖ :=
    F_i_x_gradient_structural_bound f g t ρ hρ hf hf_interior ht
      hf_smooth hf_grad_growth hPt_diff x y i j

  have hF_y_bound : ‖gradient' (fun y' => F_i i x y') y j‖ ≤
      (1/σ) * ‖gradient' (v_t t g) y j‖ * ‖gradient' (ornsteinUhlenbeck' n t f) x i‖ :=
    F_i_y_gradient_structural_bound f g t ρ hρ hg hg_interior ht
      hg_smooth hg_grad_growth x y i j

  calc ‖gradient' (fun x' => F_i i x' y) x j‖ + ‖gradient' (fun y' => F_i i x y') y j‖
      ≤ C * (1 + ‖x‖^m + ‖y‖^m) := by
        exact F_i_gradient_norm_bound f g t F_i σ hσ_pos
          C₁ C₂ C₃ C₄ m hC₁ hC₂ hC₃ hC₄ x y i j
          hgrad_x hhess_x hv_x hw_y hprod_xy hsq_x hx_m2_bound
          hF_x_bound hF_y_bound

end Gaussian
