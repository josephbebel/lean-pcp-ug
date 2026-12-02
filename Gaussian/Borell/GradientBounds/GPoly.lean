import Gaussian.Borell.GradientBounds.GStructural

/-!
# Polynomial growth of the gradient of `G_i`

In Mossel–Neeman's semigroup proof of Borell's theorem (*Robust optimality of Gaussian noise
stability*), `v_t = Φ⁻¹ ∘ P_t f` and `w_t = Φ⁻¹ ∘ P_t g` (both written `v_t` in Lean), where
`P_t` is the Ornstein–Uhlenbeck semigroup. For
`G_i(x, y) = Φ((v_t(x) - ρ w_t(y))/σ) · ∂ᵢ(P_t g)(y)` with `σ = √(1 - ρ²)`, the sum of the
norms of the `x`- and `y`-partial derivatives is bounded by `C (1 + ‖x‖^m + ‖y‖^m)`
(`G_i_gradient_poly_bound`). This mirrors `F_i_gradient_poly_bound` with the roles of `x` and
`y` exchanged, and is the growth hypothesis for the Gaussian integration by parts of the second
term of `dR_t/dt`.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory BakryLedouxHelpers

variable {n r : ℕ}

open Classical

/-- For `0 < ρ < 1`, `t > 0`, `C²` functions `f, g` with values in `(0, 1)` and polynomially
bounded gradients, and polynomial bounds on the gradient and Hessian of `P_t g` and on the
gradients of `v_t f` and `v_t g`: there are `C > 0` and `m ≥ 0` with
`|∂G_i/∂x_j (x, y)| + |∂G_i/∂y_j (x, y)| ≤ C (1 + ‖x‖^m + ‖y‖^m)` for all `i, j, x, y`. -/
lemma G_i_gradient_poly_bound {n : ℕ} (f g : (Fin n → ℝ) → ℝ) (t ρ : ℝ)
    (hρ : 0 < ρ ∧ ρ < 1)
    -- Function bounds and smoothness for gradient' formulas
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hf_interior : ∀ x, 0 < f x ∧ f x < 1)
    (hg_interior : ∀ x, 0 < g x ∧ g x < 1)
    (ht : 0 < t)
    (hf_smooth : ContDiff ℝ 2 f)
    (hg_smooth : ContDiff ℝ 2 g)
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖^m))
    (hg_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' g y i‖ ≤ C * (1 + ‖y‖^m))
    -- Smoothness of `P_t g` and polynomial bounds on its gradient and Hessian
    (hPtg_c2 : ContDiff ℝ 2 (ornsteinUhlenbeck' n t g))
    (hPtg_grad_bound : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ y i, ‖gradient' (ornsteinUhlenbeck' n t g) y i‖ ≤ C * (1 + ‖y‖^m))
    (hPtg_hess_bound : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ y i j, ‖gradient' (fun z => gradient' (ornsteinUhlenbeck' n t g) z i) y j‖ ≤ C * (1 + ‖y‖^m))
    -- Gradient bounds for `v_t f` and `w_t = v_t g`
    (hv_grad_bound : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x i, ‖gradient' (v_t t f) x i‖ ≤ C * (1 + ‖x‖^m))
    (hw_grad_bound : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ y i, ‖gradient' (v_t t g) y i‖ ≤ C * (1 + ‖y‖^m)) :
    let σ := Real.sqrt (1 - ρ^2)
    let G_i := fun (i : Fin n) (x y : Fin n → ℝ) =>
      stdNormalCDF ((v_t t f x - ρ * v_t t g y) / σ) *
      gradient' (ornsteinUhlenbeck' n t g) y i
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i x y j, ‖gradient' (fun x' => G_i i x' y) x j‖ +
                 ‖gradient' (fun y' => G_i i x y') y j‖ ≤
                 C * (1 + ‖x‖ ^ m + ‖y‖ ^ m) := by
  intro σ G_i

  obtain ⟨C₁, m₁, hC₁, hm₁, hgrad_bound⟩ := hPtg_grad_bound
  obtain ⟨C₂, m₂, hC₂, hm₂, hhess_bound⟩ := hPtg_hess_bound
  obtain ⟨C₃, m₃, hC₃, hm₃, hv_bound⟩ := hv_grad_bound
  obtain ⟨C₄, m₄, hC₄, hm₄, hw_bound⟩ := hw_grad_bound

  -- σ > 0 since 0 < ρ < 1
  have hσ_pos : 0 < σ := by
    simpa only [σ] using sigma_pos_of_mem_Ioo ρ hρ

  -- |ρ/σ| ≤ 1/σ
  have hρσ_bound : |ρ / σ| ≤ 1 / σ := by
    rw [abs_div, abs_of_pos hσ_pos]
    apply div_le_div_of_nonneg_right _ (le_of_lt hσ_pos)
    rw [abs_le]
    constructor <;> linarith [hρ.1, hρ.2]

  -- Take m = max of all exponents, doubled for products
  let m := 2 * max (max m₁ m₂) (max m₃ m₄)
  have hm_nn : 0 ≤ m := by
    simp only [m]
    apply mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
    apply le_max_of_le_left
    apply le_max_of_le_left hm₁

  -- The combined constant
  let C := 64 * (C₁ * C₄ / σ + C₂ + C₁ * C₃ / σ + 1)
  have hC_pos : 0 < C := by
    simp only [C]
    apply mul_pos (by norm_num : (0 : ℝ) < 64)
    have h1 : 0 < C₁ * C₄ / σ := div_pos (mul_pos hC₁ hC₄) hσ_pos
    have h2 : 0 < C₁ * C₃ / σ := div_pos (mul_pos hC₁ hC₃) hσ_pos
    linarith

  use C, m, hC_pos, hm_nn
  intro i x y j

  have hx_pos : 0 ≤ ‖x‖ := norm_nonneg _
  have hy_pos : 0 ≤ ‖y‖ := norm_nonneg _
  have hxm_nn : 0 ≤ ‖x‖^m := Real.rpow_nonneg hx_pos m
  have hym_nn : 0 ≤ ‖y‖^m := Real.rpow_nonneg hy_pos m

  -- The exponents in the hypotheses are ≤ m/2, since m = 2 max(m₁, m₂, m₃, m₄)
  have hm₁_le : m₁ ≤ m / 2 := by
    simp only [m]; linarith [le_max_left (max m₁ m₂) (max m₃ m₄), le_max_left m₁ m₂]
  have hm₂_le : m₂ ≤ m / 2 := by
    simp only [m]; linarith [le_max_left (max m₁ m₂) (max m₃ m₄), le_max_right m₁ m₂]
  have hm₃_le : m₃ ≤ m / 2 := by
    simp only [m]; linarith [le_max_right (max m₁ m₂) (max m₃ m₄), le_max_left m₃ m₄]
  have hm₄_le : m₄ ≤ m / 2 := by
    simp only [m]; linarith [le_max_right (max m₁ m₂) (max m₃ m₄), le_max_right m₃ m₄]

  -- (1 + a^k) ≤ 2 (1 + a^(m/2)) when k ≤ m/2 (`poly_growth_exponent_mono_half`)
  have hmono : ∀ (a k : ℝ), 0 ≤ a → 0 ≤ k → k ≤ m/2 → (1 + a^k) ≤ 2 * (1 + a^(m/2)) :=
    fun a k ha hk hkm => poly_growth_exponent_mono_half a k m ha hk hkm hm_nn

  -- Each gradient' bound becomes a bound in terms of 2 * (1 + ‖·‖^(m/2))
  have hgrad_y : ‖gradient' (ornsteinUhlenbeck' n t g) y i‖ ≤ 2 * C₁ * (1 + ‖y‖^(m/2)) := by
    calc ‖gradient' (ornsteinUhlenbeck' n t g) y i‖ ≤ C₁ * (1 + ‖y‖^m₁) := hgrad_bound y i
      _ ≤ C₁ * (2 * (1 + ‖y‖^(m/2))) := by
          apply mul_le_mul_of_nonneg_left _ (le_of_lt hC₁)
          exact hmono ‖y‖ m₁ hy_pos hm₁ hm₁_le
      _ = 2 * C₁ * (1 + ‖y‖^(m/2)) := by ring

  have hhess_y : ‖gradient' (fun z => gradient' (ornsteinUhlenbeck' n t g) z i) y j‖ ≤ 2 * C₂ * (1 + ‖y‖^(m/2)) := by
    calc _ ≤ C₂ * (1 + ‖y‖^m₂) := hhess_bound y i j
      _ ≤ C₂ * (2 * (1 + ‖y‖^(m/2))) := by
          apply mul_le_mul_of_nonneg_left _ (le_of_lt hC₂)
          exact hmono ‖y‖ m₂ hy_pos hm₂ hm₂_le
      _ = 2 * C₂ * (1 + ‖y‖^(m/2)) := by ring

  have hv_x : ‖gradient' (v_t t f) x j‖ ≤ 2 * C₃ * (1 + ‖x‖^(m/2)) := by
    calc _ ≤ C₃ * (1 + ‖x‖^m₃) := hv_bound x j
      _ ≤ C₃ * (2 * (1 + ‖x‖^(m/2))) := by
          apply mul_le_mul_of_nonneg_left _ (le_of_lt hC₃)
          exact hmono ‖x‖ m₃ hx_pos hm₃ hm₃_le
      _ = 2 * C₃ * (1 + ‖x‖^(m/2)) := by ring

  have hw_y : ‖gradient' (v_t t g) y j‖ ≤ 2 * C₄ * (1 + ‖y‖^(m/2)) := by
    calc _ ≤ C₄ * (1 + ‖y‖^m₄) := hw_bound y j
      _ ≤ C₄ * (2 * (1 + ‖y‖^(m/2))) := by
          apply mul_le_mul_of_nonneg_left _ (le_of_lt hC₄)
          exact hmono ‖y‖ m₄ hy_pos hm₄ hm₄_le
      _ = 2 * C₄ * (1 + ‖y‖^(m/2)) := by ring

  -- (1 + a^k)(1 + b^k) ≤ 4 (1 + a^(2k) + b^(2k)) (`polyGrowthProductSameExponentBound`)
  have hprod_bound : ∀ a b k : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ k →
      (1 + a^k) * (1 + b^k) ≤ 4 * (1 + a^(2*k) + b^(2*k)) := fun a b k ha hb hk =>
    polyGrowthProductSameExponentBound a b k ha hb hk

  have hprod_m2 : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      (1 + a^(m/2)) * (1 + b^(m/2)) ≤ 4 * (1 + a^m + b^m) := by
    intro a b ha hb
    have h := hprod_bound a b (m/2) ha hb (by linarith : 0 ≤ m/2)
    have hm2 : (2 * (m / 2) : ℝ) = m := by ring
    simpa [hm2] using h

  have hprod_xy := hprod_m2 ‖x‖ ‖y‖ hx_pos hy_pos

  -- Bound on (1 + ‖y‖^(m/2))²
  have hsq_y : (1 + ‖y‖^(m/2))^2 ≤ 4 * (1 + 2 * ‖y‖^m) := by
    have hprod_yy := hprod_m2 ‖y‖ ‖y‖ hy_pos hy_pos
    calc (1 + ‖y‖^(m/2))^2 = (1 + ‖y‖^(m/2)) * (1 + ‖y‖^(m/2)) := sq _
      _ ≤ 4 * (1 + ‖y‖^m + ‖y‖^m) := hprod_yy
      _ = 4 * (1 + 2 * ‖y‖^m) := by ring

  -- Bound on (1 + ‖y‖^(m/2))
  have hy_m2_bound : 1 + ‖y‖^(m/2) ≤ 2 * (1 + ‖y‖^m) := by
    have h1 : 0 ≤ ‖y‖^(m/2) := Real.rpow_nonneg hy_pos (m/2)
    have h2 : ‖y‖^(m/2) ≤ 1 + ‖y‖^m := by
      by_cases hy1 : ‖y‖ ≤ 1
      · have : ‖y‖^(m/2) ≤ 1 := Real.rpow_le_one hy_pos hy1 (by linarith : 0 ≤ m/2)
        linarith [hym_nn]
      · push Not at hy1
        have hm2_le_m : m/2 ≤ m := by linarith
        have : ‖y‖^(m/2) ≤ ‖y‖^m := Real.rpow_le_rpow_of_exponent_le (le_of_lt hy1) hm2_le_m
        linarith
    linarith


  -- Outline of the final estimate:
  -- x-gradient: ≤ (1/σ) * 2C₃(1+‖x‖^(m/2)) * 2C₁(1+‖y‖^(m/2))
  --           = (4C₁C₃/σ)(1+‖x‖^(m/2))(1+‖y‖^(m/2)) ≤ (16C₁C₃/σ)(1+‖x‖^m+‖y‖^m)
  -- y-gradient: ≤ (1/σ) * 2C₄(1+‖y‖^(m/2)) * 2C₁(1+‖y‖^(m/2)) + 2C₂(1+‖y‖^(m/2))
  --           = (4C₁C₄/σ)(1+‖y‖^(m/2))² + 2C₂(1+‖y‖^(m/2))
  --           ≤ (16C₁C₄/σ)(1+2‖y‖^m) + 4C₂(1+‖y‖^m)
  -- Sum ≤ 64(C₁C₄/σ + C₂ + C₁C₃/σ + 1)(1 + ‖x‖^m + ‖y‖^m) = C(1 + ‖x‖^m + ‖y‖^m)

  have hbase : 1 + ‖x‖^m + ‖y‖^m ≥ 1 := by linarith [hxm_nn, hym_nn]
  have hC_mult : C * (1 + ‖x‖^m + ‖y‖^m) ≥ C := by
    have : C * (1 + ‖x‖^m + ‖y‖^m) ≥ C * 1 := mul_le_mul_of_nonneg_left hbase (le_of_lt hC_pos)
    linarith

  -- x-gradient' bound: (4C₁C₃/σ)(1+‖x‖^(m/2))(1+‖y‖^(m/2)) ≤ (16C₁C₃/σ)(1+‖x‖^m+‖y‖^m)
  have hG_x_raw : (4 * C₁ * C₃ / σ) * (1 + ‖x‖^(m/2)) * (1 + ‖y‖^(m/2)) ≤
      (16 * C₁ * C₃ / σ) * (1 + ‖x‖^m + ‖y‖^m) := by
    calc (4 * C₁ * C₃ / σ) * (1 + ‖x‖^(m/2)) * (1 + ‖y‖^(m/2))
        = (4 * C₁ * C₃ / σ) * ((1 + ‖x‖^(m/2)) * (1 + ‖y‖^(m/2))) := by ring
      _ ≤ (4 * C₁ * C₃ / σ) * (4 * (1 + ‖x‖^m + ‖y‖^m)) := by
          apply mul_le_mul_of_nonneg_left hprod_xy
          positivity
      _ = (16 * C₁ * C₃ / σ) * (1 + ‖x‖^m + ‖y‖^m) := by ring

  -- y-gradient' bound
  have hG_y_raw : (4 * C₁ * C₄ / σ) * (1 + ‖y‖^(m/2))^2 + 2 * C₂ * (1 + ‖y‖^(m/2)) ≤
      (16 * C₁ * C₄ / σ) * (1 + 2 * ‖y‖^m) + 4 * C₂ * (1 + ‖y‖^m) := by
    have h1 : (4 * C₁ * C₄ / σ) * (1 + ‖y‖^(m/2))^2 ≤ (4 * C₁ * C₄ / σ) * (4 * (1 + 2 * ‖y‖^m)) := by
      apply mul_le_mul_of_nonneg_left hsq_y
      positivity
    have h2 : 2 * C₂ * (1 + ‖y‖^(m/2)) ≤ 2 * C₂ * (2 * (1 + ‖y‖^m)) := by
      apply mul_le_mul_of_nonneg_left hy_m2_bound
      positivity
    calc (4 * C₁ * C₄ / σ) * (1 + ‖y‖^(m/2))^2 + 2 * C₂ * (1 + ‖y‖^(m/2))
        ≤ (4 * C₁ * C₄ / σ) * (4 * (1 + 2 * ‖y‖^m)) + 2 * C₂ * (2 * (1 + ‖y‖^m)) := by linarith
      _ = (16 * C₁ * C₄ / σ) * (1 + 2 * ‖y‖^m) + 4 * C₂ * (1 + ‖y‖^m) := by ring

  -- `C` in terms of `A = C₁C₃/σ` and `B = C₁C₄/σ`
  let A := C₁ * C₃ / σ
  let B := C₁ * C₄ / σ
  have hA_pos : 0 < A := div_pos (mul_pos hC₁ hC₃) hσ_pos
  have hB_pos : 0 < B := div_pos (mul_pos hC₁ hC₄) hσ_pos
  have hA_nn : 0 ≤ A := le_of_lt hA_pos
  have hB_nn : 0 ≤ B := le_of_lt hB_pos
  have hC₂_nn : 0 ≤ C₂ := le_of_lt hC₂

  have hC_eq : C = 64 * B + 64 * C₂ + 64 * A + 64 := by simp only [A, B, C]; ring


  -- |∂G_i/∂x_j| ≤ (1/σ)|∂v/∂x_j||grad_i(P_t g)| ≤ (1/σ) * 2C₃(1+‖x‖^(m/2)) * 2C₁(1+‖y‖^(m/2))
  have hG_x_norm : ‖gradient' (fun x' => G_i i x' y) x j‖ ≤
      (4 * C₁ * C₃ / σ) * (1 + ‖x‖^(m/2)) * (1 + ‖y‖^(m/2)) := by
    have hρ_abs : |ρ| < 1 := rho_abs_lt_one_of_mem_Ioo hρ
    have h_struct : ‖gradient' (fun x' => G_i i x' y) x j‖ ≤
        (1/σ) * ‖gradient' (v_t t f) x j‖ * ‖gradient' (ornsteinUhlenbeck' n t g) y i‖ := by
      -- `G_i_x_gradient_structural_bound`
      have h_bound := G_i_x_gradient_structural_bound f g t ρ hρ hf hf_interior ht
        (hf_smooth.of_le (by norm_num)) hf_grad_growth x y i j
      simp only [G_i] at h_bound ⊢
      convert h_bound using 2
    calc ‖gradient' (fun x' => G_i i x' y) x j‖
        ≤ (1/σ) * ‖gradient' (v_t t f) x j‖ * ‖gradient' (ornsteinUhlenbeck' n t g) y i‖ := h_struct
      _ ≤ (1/σ) * (2 * C₃ * (1 + ‖x‖^(m/2))) * (2 * C₁ * (1 + ‖y‖^(m/2))) := by
          gcongr
      _ = (4 * C₁ * C₃ / σ) * (1 + ‖x‖^(m/2)) * (1 + ‖y‖^(m/2)) := by ring

  -- y-gradient' bound: |∂G_i/∂y_j| ≤ (ρ/σ)|∂w/∂y_j||grad_i(P_t g)| + |Hess_ij(P_t g)|
  have hG_y_norm : ‖gradient' (fun y' => G_i i x y') y j‖ ≤
      (4 * C₁ * C₄ / σ) * (1 + ‖y‖^(m/2))^2 + 2 * C₂ * (1 + ‖y‖^(m/2)) := by
    -- The partial derivatives of `P_t g` are differentiable, since `P_t g` is `C²`
    have hPtg_diff : ∀ y' k, DifferentiableAt ℝ (fun z => gradient' (ornsteinUhlenbeck' n t g) z k) y' := by
      intro y' k
      have h_c2 := hPtg_c2
      -- The k-th component is a composition of C¹ functions
      have h_diff_grad : Differentiable ℝ (fun z => gradient' (ornsteinUhlenbeck' n t g) z k) := by
        have h_fderiv_c1 := h_c2.fderiv_right (m := 1) le_rfl
        have h_fderiv_diff : Differentiable ℝ (fderiv ℝ (ornsteinUhlenbeck' n t g)) :=
          h_fderiv_c1.differentiable (by norm_num)
        -- This is a composition of: z ↦ fderiv f z (differentiable) and L ↦ L eₖ (continuous linear)
        intro z
        have hz_diff := h_fderiv_diff z
        -- The evaluation map L ↦ L (Pi.single k 1) is a CLM, so differentiable
        have h_eval_clm : IsBoundedLinearMap ℝ (fun L : (Fin n → ℝ) →L[ℝ] ℝ => L (Pi.single k 1)) :=
          (ContinuousLinearMap.apply ℝ ℝ (Pi.single k 1 : Fin n → ℝ)).isBoundedLinearMap
        have h_eval_diff : DifferentiableAt ℝ (fun L : (Fin n → ℝ) →L[ℝ] ℝ => L (Pi.single k 1))
            (fderiv ℝ (ornsteinUhlenbeck' n t g) z) :=
          h_eval_clm.differentiableAt
        -- gradient' f z k = (fderiv f z) (Pi.single k 1)
        have h_grad_eq : (fun z' => gradient' (ornsteinUhlenbeck' n t g) z' k) =
            (fun L : (Fin n → ℝ) →L[ℝ] ℝ => L (Pi.single k 1)) ∘ (fderiv ℝ (ornsteinUhlenbeck' n t g)) := by
          ext z'
          simp only [Function.comp_apply]
          exact gradient_eq_fderiv k (h_c2.differentiable (by decide) z')
        rw [h_grad_eq]
        exact h_eval_diff.comp z hz_diff
      exact h_diff_grad y'
    have h_bound := G_i_y_gradient_structural_bound f g t ρ hρ hg hg_interior ht
      (hg_smooth.of_le (by norm_num)) hg_grad_growth hPtg_diff x y i j
    -- Structural bound gives: ≤ (1/σ)|∂w/∂y||grad| + |Hess|
    have h_struct : ‖gradient' (fun y' => G_i i x y') y j‖ ≤
        (1/σ) * ‖gradient' (v_t t g) y j‖ * ‖gradient' (ornsteinUhlenbeck' n t g) y i‖ +
        ‖gradient' (fun y' => gradient' (ornsteinUhlenbeck' n t g) y' i) y j‖ := by
      simp only [G_i] at h_bound ⊢
      convert h_bound using 2
    calc ‖gradient' (fun y' => G_i i x y') y j‖
        ≤ (1/σ) * ‖gradient' (v_t t g) y j‖ * ‖gradient' (ornsteinUhlenbeck' n t g) y i‖ +
          ‖gradient' (fun y' => gradient' (ornsteinUhlenbeck' n t g) y' i) y j‖ := h_struct
      _ ≤ (1/σ) * (2 * C₄ * (1 + ‖y‖^(m/2))) * (2 * C₁ * (1 + ‖y‖^(m/2))) +
          2 * C₂ * (1 + ‖y‖^(m/2)) := by gcongr
      _ = (4 * C₁ * C₄ / σ) * (1 + ‖y‖^(m/2))^2 + 2 * C₂ * (1 + ‖y‖^(m/2)) := by ring

  -- Final calc: sum of gradient' norms ≤ C * (1 + ‖x‖^m + ‖y‖^m)
  calc ‖gradient' (fun x' => G_i i x' y) x j‖ + ‖gradient' (fun y' => G_i i x y') y j‖
      ≤ (4 * C₁ * C₃ / σ) * (1 + ‖x‖^(m/2)) * (1 + ‖y‖^(m/2)) +
        ((4 * C₁ * C₄ / σ) * (1 + ‖y‖^(m/2))^2 + 2 * C₂ * (1 + ‖y‖^(m/2))) := by
        linarith [hG_x_norm, hG_y_norm]
    _ ≤ (16 * C₁ * C₃ / σ) * (1 + ‖x‖^m + ‖y‖^m) +
        ((16 * C₁ * C₄ / σ) * (1 + 2 * ‖y‖^m) + 4 * C₂ * (1 + ‖y‖^m)) := by
        linarith [hG_x_raw, hG_y_raw]
    _ = (16 * A) * (1 + ‖x‖^m + ‖y‖^m) + (16 * B) * (1 + 2 * ‖y‖^m) + 4 * C₂ * (1 + ‖y‖^m) := by
        simp only [A, B]; ring
    _ ≤ C * (1 + ‖x‖^m + ‖y‖^m) := by
        have h_sum_bound : (16 * A) * (1 + ‖x‖^m + ‖y‖^m) +
            (16 * B) * (1 + 2 * ‖y‖^m) + 4 * C₂ * (1 + ‖y‖^m) ≤ C * (1 + ‖x‖^m + ‖y‖^m) := by
          calc (16 * A) * (1 + ‖x‖^m + ‖y‖^m) + (16 * B) * (1 + 2 * ‖y‖^m) + 4 * C₂ * (1 + ‖y‖^m)
              = 16 * A + 16 * A * ‖x‖^m + 16 * A * ‖y‖^m +
                16 * B + 32 * B * ‖y‖^m + 4 * C₂ + 4 * C₂ * ‖y‖^m := by ring
            _ = (16 * A + 16 * B + 4 * C₂) + 16 * A * ‖x‖^m + (16 * A + 32 * B + 4 * C₂) * ‖y‖^m := by ring
            _ ≤ (64 * B + 64 * C₂ + 64 * A + 64) + (64 * B + 64 * C₂ + 64 * A + 64) * ‖x‖^m +
                (64 * B + 64 * C₂ + 64 * A + 64) * ‖y‖^m := by
                have h1 : 16 * A + 16 * B + 4 * C₂ ≤ 64 * B + 64 * C₂ + 64 * A + 64 := by linarith
                have h2 : 16 * A ≤ 64 * B + 64 * C₂ + 64 * A + 64 := by linarith
                have h3 : 16 * A + 32 * B + 4 * C₂ ≤ 64 * B + 64 * C₂ + 64 * A + 64 := by linarith
                have hxm_mul : 16 * A * ‖x‖^m ≤ (64 * B + 64 * C₂ + 64 * A + 64) * ‖x‖^m := by
                  apply mul_le_mul_of_nonneg_right h2 hxm_nn
                have hym_mul : (16 * A + 32 * B + 4 * C₂) * ‖y‖^m ≤ (64 * B + 64 * C₂ + 64 * A + 64) * ‖y‖^m := by
                  apply mul_le_mul_of_nonneg_right h3 hym_nn
                linarith
            _ = C * (1 + ‖x‖^m + ‖y‖^m) := by rw [hC_eq]; ring
        exact h_sum_bound

end Gaussian
