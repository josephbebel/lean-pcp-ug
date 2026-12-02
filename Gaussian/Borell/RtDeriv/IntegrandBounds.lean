import Gaussian.Borell.RtDeriv.OUGradientBounds

/-!
# Polynomial bounds on the gradient integrands of `dR_t/dt`

Let `v_t = Φ⁻¹ ∘ P_t f` and `w_t = Φ⁻¹ ∘ P_t g`, where `P_t` is the Ornstein–Uhlenbeck semigroup.
Under the uniform-interior hypotheses `ε ≤ f, g ≤ 1 - ε`, the product
`|∂ᵢv_t(x)| (|∂ᵢv_t(x)| + |∂ᵢw_t(y)|)` (`gradient_v_t_integrand_bound`) and the square
`(|∂ᵢv_t(x)| + |∂ᵢw_t(y)|)²` (`gradient_v_t_sum_square_bound`) are bounded by `C (1 + S^m)`, where
`S = ∑ⱼ (|xⱼ| + |yⱼ|)`. These bounds dominate the integrands in `borell_IBP_combine`.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory OUParameterHelpers

variable {n r : ℕ}

open Classical

/-- Polynomial bound on the gradient integrand of `borell_IBP_combine`: for `t > 0` and `C³`
functions `f`, `g` with values in `[ε, 1 - ε]` and polynomially growing gradients, there are
`C > 0` and `m ≥ 0` with `|∂ᵢv_t(x)| (|∂ᵢv_t(x)| + |∂ᵢw_t(y)|) ≤ C (1 + S^m)` for all `xy` and
`i`, where `v_t = Φ⁻¹ ∘ P_t f`, `w_t = Φ⁻¹ ∘ P_t g` and `S = ∑ⱼ (|xⱼ| + |yⱼ|)`. -/
lemma gradient_v_t_integrand_bound {n : ℕ} (f g : (Fin n → ℝ) → ℝ) (t ρ : ℝ)
    (hρ : 0 < ρ ∧ ρ < 1)
    (εf : ℝ) (hεf : 0 < εf) (hεf_half : εf ≤ 1/2)
    (hf_uniform_interior : ∀ x, εf ≤ f x ∧ f x ≤ 1 - εf)
    (εg : ℝ) (hεg : 0 < εg) (hεg_half : εg ≤ 1/2)
    (hg_uniform_interior : ∀ x, εg ≤ g x ∧ g x ≤ 1 - εg)
    (hf_smooth : ContDiff ℝ 3 f)
    (hg_smooth : ContDiff ℝ 3 g)
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖^m))
    (hg_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' g y i‖ ≤ C * (1 + ‖y‖^m))
    (ht : 0 < t) :
    let x_coords : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).1
    let y_coords : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).2
    let grad_v := fun xy => gradient' (v_t t f) (x_coords xy)
    let grad_w := fun xy => gradient' (v_t t g) (y_coords xy)
    let S := fun xy : Fin n → ℝ × ℝ => ∑ j : Fin n, (‖(xy j).1‖ + ‖(xy j).2‖)
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ xy i, ‖grad_v xy i‖ * (‖grad_v xy i‖ + ‖grad_w xy i‖) ≤ C * (1 + (S xy)^m) := by
  intro x_coords y_coords grad_v grad_w S
  obtain ⟨Cf, mf, hCf_pos, hmf_nn, hf_grad_bound⟩ := hf_grad_growth
  obtain ⟨Cg, mg, hCg_pos, hmg_nn, hg_grad_bound⟩ := hg_grad_growth

  -- polynomial bounds on `∇v_t` and `∇w_t` (`gradient_v_t_polynomial_bound`)
  have h23 : (2 : WithTop ℕ∞) ≤ 3 := by norm_num
  have hf_c2 : ContDiff ℝ 2 f := hf_smooth.of_le h23
  have hg_c2 : ContDiff ℝ 2 g := hg_smooth.of_le h23
  obtain ⟨C'_f, hC'_f_pos, hC'_f_bound⟩ := gradient_v_t_polynomial_bound t ht f εf hεf hεf_half
    hf_uniform_interior hf_c2 Cf mf hCf_pos hmf_nn hf_grad_bound
  obtain ⟨C'_g, hC'_g_pos, hC'_g_bound⟩ := gradient_v_t_polynomial_bound t ht g εg hεg hεg_half
    hg_uniform_interior hg_c2 Cg mg hCg_pos hmg_nn hg_grad_bound

  let m := 2 * (max mf mg + 1)  
  let C := 16 * (C'_f + C'_g + 2)^2 + 1
  refine ⟨C, m, ?_, ?_, fun xy i => ?_⟩
  · have h1 : 0 < 16 * (C'_f + C'_g + 2)^2 := by positivity
    linarith
  · have h1 : 0 ≤ max mf mg := le_max_of_le_left hmf_nn
    linarith
  · have hS_nn : 0 ≤ S xy := sum_norm_nonneg xy
    have h1_pos : 1 + (S xy)^m > 0 := by
      apply add_pos_of_pos_of_nonneg one_pos
      exact Real.rpow_nonneg hS_nn m
    have hgv_nn : 0 ≤ ‖grad_v xy i‖ := norm_nonneg _
    have hgw_nn : 0 ≤ ‖grad_w xy i‖ := norm_nonneg _
    -- `a (a + b) ≤ (a + b)²` for `a, b ≥ 0`
    calc ‖grad_v xy i‖ * (‖grad_v xy i‖ + ‖grad_w xy i‖)
        ≤ (‖grad_v xy i‖ + ‖grad_w xy i‖)^2 := by nlinarith [hgv_nn, hgw_nn]
      _ ≤ C * (1 + (S xy)^m) := by
          have hC_pos : 0 < C := by simp only [C]; positivity
          have h_lhs_nn : 0 ≤ (‖grad_v xy i‖ + ‖grad_w xy i‖)^2 := sq_nonneg _
          have h_rhs_pos : 0 < C * (1 + (S xy)^m) := by
            apply mul_pos hC_pos
            apply add_pos_of_pos_of_nonneg one_pos
            exact Real.rpow_nonneg hS_nn m

          -- `‖x‖ ≤ S` and `‖y‖ ≤ S` (sup norm)
          have h_norm_x_le_S : ‖x_coords xy‖ ≤ S xy := by
            have h_pi : ‖x_coords xy‖ = ‖(x_coords xy : Fin n → ℝ)‖ := rfl
            have h_comp : ∀ j : Fin n, ‖(x_coords xy) j‖ ≤ S xy := fun j => by
              simp only [x_coords]
              calc ‖(xy j).1‖ ≤ ∑ k : Fin n, ‖(xy k).1‖ := by
                    apply Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
                _ ≤ ∑ k : Fin n, (‖(xy k).1‖ + ‖(xy k).2‖) := by
                    apply Finset.sum_le_sum; intro k _; linarith [norm_nonneg (xy k).2]
                _ = S xy := rfl
            apply pi_norm_le_iff_of_nonneg hS_nn |>.mpr h_comp

          have h_norm_y_le_S : ‖y_coords xy‖ ≤ S xy := by
            have h_comp : ∀ j : Fin n, ‖(y_coords xy) j‖ ≤ S xy := fun j => by
              simp only [y_coords]
              calc ‖(xy j).2‖ ≤ ∑ k : Fin n, ‖(xy k).2‖ := by
                    apply Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
                _ ≤ ∑ k : Fin n, (‖(xy k).1‖ + ‖(xy k).2‖) := by
                    apply Finset.sum_le_sum; intro k _; linarith [norm_nonneg (xy k).1]
                _ = S xy := rfl
            apply pi_norm_le_iff_of_nonneg hS_nn |>.mpr h_comp

          have h_one_le_rhs : 1 ≤ C * (1 + (S xy)^m) := by
            have h1 : 1 ≤ 1 + (S xy)^m := le_add_of_nonneg_right (Real.rpow_nonneg hS_nn m)
            have hC_ge_1 : 1 ≤ C := by simp only [C]; nlinarith [sq_nonneg (C'_f + C'_g + 2)]
            calc 1 ≤ C := hC_ge_1
              _ = C * 1 := by ring
              _ ≤ C * (1 + (S xy)^m) := by apply mul_le_mul_of_nonneg_left h1; linarith [hC_pos]

          have h_grad_v_bound : ‖grad_v xy i‖ ≤ C'_f * (1 + (S xy)^(mf + 1)) := by
            calc ‖grad_v xy i‖ = ‖gradient' (v_t t f) (x_coords xy) i‖ := rfl
              _ ≤ C'_f * (1 + ‖x_coords xy‖^(mf + 1)) := hC'_f_bound i (x_coords xy)
              _ ≤ C'_f * (1 + (S xy)^(mf + 1)) := by
                  apply mul_le_mul_of_nonneg_left _ (le_of_lt hC'_f_pos)
                  have h_pow : ‖x_coords xy‖^(mf + 1) ≤ (S xy)^(mf + 1) :=
                    Real.rpow_le_rpow (norm_nonneg _) h_norm_x_le_S (by linarith [hmf_nn])
                  linarith
          have h_grad_w_bound : ‖grad_w xy i‖ ≤ C'_g * (1 + (S xy)^(mg + 1)) := by
            calc ‖grad_w xy i‖ = ‖gradient' (v_t t g) (y_coords xy) i‖ := rfl
              _ ≤ C'_g * (1 + ‖y_coords xy‖^(mg + 1)) := hC'_g_bound i (y_coords xy)
              _ ≤ C'_g * (1 + (S xy)^(mg + 1)) := by
                  apply mul_le_mul_of_nonneg_left _ (le_of_lt hC'_g_pos)
                  have h_pow : ‖y_coords xy‖^(mg + 1) ≤ (S xy)^(mg + 1) :=
                    Real.rpow_le_rpow (norm_nonneg _) h_norm_y_le_S (by linarith [hmg_nn])
                  linarith
          -- `|∂ᵢv| + |∂ᵢw| ≤ C'_f (1 + S^(mf+1)) + C'_g (1 + S^(mg+1))`; the witnesses are
          -- `C = 16 (C'_f + C'_g + 2)² + 1` and `m = 2 (max mf mg + 1)`
          have h_sum_bound : ‖grad_v xy i‖ + ‖grad_w xy i‖ ≤
              C'_f * (1 + (S xy)^(mf + 1)) + C'_g * (1 + (S xy)^(mg + 1)) := by
            apply add_le_add h_grad_v_bound h_grad_w_bound
          have hmf_le : mf + 1 ≤ max mf mg + 1 := by linarith [le_max_left mf mg]
          have hmg_le : mg + 1 ≤ max mf mg + 1 := by linarith [le_max_right mf mg]
          have hS_mf : (S xy)^(mf + 1) ≤ (S xy)^(max mf mg + 1) ∨
                       (S xy)^(max mf mg + 1) ≤ (S xy)^(mf + 1) := by
            by_cases hS1 : 1 ≤ S xy
            · left; exact Real.rpow_le_rpow_of_exponent_le hS1 hmf_le
            · right; push Not at hS1
              by_cases hSz : S xy = 0
              · have he1 : mf + 1 ≠ 0 := by linarith [hmf_nn]
                have he2 : max mf mg + 1 ≠ 0 := by linarith [hmf_nn, hmg_nn, le_max_left mf mg]
                simp only [hSz, Real.zero_rpow he1, Real.zero_rpow he2, le_refl]
              · have hS_pos : 0 < S xy := lt_of_le_of_ne hS_nn (Ne.symm hSz)
                exact Real.rpow_le_rpow_of_exponent_ge hS_pos (le_of_lt hS1) hmf_le
          have hS_mg : (S xy)^(mg + 1) ≤ (S xy)^(max mf mg + 1) ∨
                       (S xy)^(max mf mg + 1) ≤ (S xy)^(mg + 1) := by
            by_cases hS1 : 1 ≤ S xy
            · left; exact Real.rpow_le_rpow_of_exponent_le hS1 hmg_le
            · right; push Not at hS1
              by_cases hSz : S xy = 0
              · have he1 : mg + 1 ≠ 0 := by linarith [hmg_nn]
                have he2 : max mf mg + 1 ≠ 0 := by linarith [hmf_nn, hmg_nn, le_max_left mf mg]
                simp only [hSz, Real.zero_rpow he1, Real.zero_rpow he2, le_refl]
              · have hS_pos : 0 < S xy := lt_of_le_of_ne hS_nn (Ne.symm hSz)
                exact Real.rpow_le_rpow_of_exponent_ge hS_pos (le_of_lt hS1) hmg_le
          have hC'_f_nn : 0 ≤ C'_f := le_of_lt hC'_f_pos
          have hC'_g_nn : 0 ≤ C'_g := le_of_lt hC'_g_pos
          have h_bound_rhs : (C'_f + C'_g + 2)^2 * (2 + (S xy)^(mf + 1) + (S xy)^(mg + 1))^2 ≤
                             C * (1 + (S xy)^m) := by
            exact polynomial_square_domination C'_f C'_g mf mg hC'_f_pos hC'_g_pos hmf_nn hmg_nn (S xy) hS_nn
          have h_lhs_bound : (‖grad_v xy i‖ + ‖grad_w xy i‖)^2 ≤
              (C'_f * (1 + (S xy)^(mf + 1)) + C'_g * (1 + (S xy)^(mg + 1)))^2 := by
            have h_lhs_nn : 0 ≤ ‖grad_v xy i‖ + ‖grad_w xy i‖ := by linarith [hgv_nn, hgw_nn]
            have h_rhs_nn : 0 ≤ C'_f * (1 + (S xy)^(mf + 1)) + C'_g * (1 + (S xy)^(mg + 1)) := by
              apply add_nonneg
              · apply mul_nonneg hC'_f_nn; positivity
              · apply mul_nonneg hC'_g_nn; positivity
            exact sq_le_sq' (by linarith) h_sum_bound
          -- `C'_f (1 + S^a) + C'_g (1 + S^b) ≤ (C'_f + C'_g + 2)(2 + S^a + S^b)`, then square and
          -- apply `polynomial_square_domination`
          have h_sum_to_prod : C'_f * (1 + (S xy)^(mf + 1)) + C'_g * (1 + (S xy)^(mg + 1)) ≤
              (C'_f + C'_g + 2) * (2 + (S xy)^(mf + 1) + (S xy)^(mg + 1)) := by
            have hSa : 0 ≤ (S xy)^(mf + 1) := Real.rpow_nonneg hS_nn _
            have hSb : 0 ≤ (S xy)^(mg + 1) := Real.rpow_nonneg hS_nn _
            nlinarith [hC'_f_nn, hC'_g_nn, hSa, hSb]
          have h_rhs_sq : (C'_f * (1 + (S xy)^(mf + 1)) + C'_g * (1 + (S xy)^(mg + 1)))^2 ≤
              (C'_f + C'_g + 2)^2 * (2 + (S xy)^(mf + 1) + (S xy)^(mg + 1))^2 := by
            have h1 : 0 ≤ C'_f * (1 + (S xy)^(mf + 1)) + C'_g * (1 + (S xy)^(mg + 1)) := by
              have hSa_pos : 0 ≤ 1 + (S xy)^(mf + 1) := by positivity
              have hSb_pos : 0 ≤ 1 + (S xy)^(mg + 1) := by positivity
              apply add_nonneg
              · apply mul_nonneg hC'_f_nn hSa_pos
              · apply mul_nonneg hC'_g_nn hSb_pos
            have h2 : 0 ≤ (C'_f + C'_g + 2) * (2 + (S xy)^(mf + 1) + (S xy)^(mg + 1)) := by
              apply mul_nonneg; linarith [hC'_f_nn, hC'_g_nn]; positivity
            calc (C'_f * (1 + (S xy)^(mf + 1)) + C'_g * (1 + (S xy)^(mg + 1)))^2
                = (C'_f * (1 + (S xy)^(mf + 1)) + C'_g * (1 + (S xy)^(mg + 1))) *
                  (C'_f * (1 + (S xy)^(mf + 1)) + C'_g * (1 + (S xy)^(mg + 1))) := sq _
              _ ≤ ((C'_f + C'_g + 2) * (2 + (S xy)^(mf + 1) + (S xy)^(mg + 1))) *
                  ((C'_f + C'_g + 2) * (2 + (S xy)^(mf + 1) + (S xy)^(mg + 1))) :=
                    mul_self_le_mul_self h1 h_sum_to_prod
              _ = (C'_f + C'_g + 2)^2 * (2 + (S xy)^(mf + 1) + (S xy)^(mg + 1))^2 := by ring
          calc (‖grad_v xy i‖ + ‖grad_w xy i‖)^2
              ≤ (C'_f * (1 + (S xy)^(mf + 1)) + C'_g * (1 + (S xy)^(mg + 1)))^2 := h_lhs_bound
            _ ≤ (C'_f + C'_g + 2)^2 * (2 + (S xy)^(mf + 1) + (S xy)^(mg + 1))^2 := h_rhs_sq
            _ ≤ C * (1 + (S xy)^m) := h_bound_rhs

/-- Polynomial bound on the squared sum of gradient norms: under the hypotheses of
`gradient_v_t_integrand_bound`, there are `C > 0` and `m ≥ 0` with
`(|∂ᵢv_t(x)| + |∂ᵢw_t(y)|)² ≤ C (1 + S^m)` for all `xy` and `i`, where `S = ∑ⱼ (|xⱼ| + |yⱼ|)`.
The proof combines `gradient_v_t_polynomial_bound` for `f` and `g` with
`polynomial_square_domination`. -/
lemma gradient_v_t_sum_square_bound {n : ℕ} (f g : (Fin n → ℝ) → ℝ) (t ρ : ℝ)
    (hρ : 0 < ρ ∧ ρ < 1)
    (εf : ℝ) (hεf : 0 < εf) (hεf_half : εf ≤ 1/2)
    (hf_uniform_interior : ∀ x, εf ≤ f x ∧ f x ≤ 1 - εf)
    (εg : ℝ) (hεg : 0 < εg) (hεg_half : εg ≤ 1/2)
    (hg_uniform_interior : ∀ x, εg ≤ g x ∧ g x ≤ 1 - εg)
    (hf_smooth : ContDiff ℝ 3 f)
    (hg_smooth : ContDiff ℝ 3 g)
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖^m))
    (hg_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' g y i‖ ≤ C * (1 + ‖y‖^m))
    (ht : 0 < t) :
    let x_coords : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).1
    let y_coords : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).2
    let grad_v := fun xy => gradient' (v_t t f) (x_coords xy)
    let grad_w := fun xy => gradient' (v_t t g) (y_coords xy)
    let S := fun xy : Fin n → ℝ × ℝ => ∑ j : Fin n, (‖(xy j).1‖ + ‖(xy j).2‖)
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ xy i, (‖grad_v xy i‖ + ‖grad_w xy i‖)^2 ≤ C * (1 + (S xy)^m) := by
  intro x_coords y_coords grad_v grad_w S
  obtain ⟨Cf, mf, hCf_pos, hmf_nn, hf_grad_bound⟩ := hf_grad_growth
  obtain ⟨Cg, mg, hCg_pos, hmg_nn, hg_grad_bound⟩ := hg_grad_growth

  -- polynomial bounds on `∇v_t` and `∇w_t` (`gradient_v_t_polynomial_bound`)
  have h23 : (2 : WithTop ℕ∞) ≤ 3 := by norm_num
  have hf_c2 : ContDiff ℝ 2 f := hf_smooth.of_le h23
  have hg_c2 : ContDiff ℝ 2 g := hg_smooth.of_le h23
  obtain ⟨C'_f, hC'_f_pos, hC'_f_bound⟩ := gradient_v_t_polynomial_bound t ht f εf hεf hεf_half
    hf_uniform_interior hf_c2 Cf mf hCf_pos hmf_nn hf_grad_bound
  obtain ⟨C'_g, hC'_g_pos, hC'_g_bound⟩ := gradient_v_t_polynomial_bound t ht g εg hεg hεg_half
    hg_uniform_interior hg_c2 Cg mg hCg_pos hmg_nn hg_grad_bound

  let m := 2 * (max mf mg + 1)
  let C := 16 * (C'_f + C'_g + 2)^2 + 1
  refine ⟨C, m, ?_, ?_, fun xy i => ?_⟩
  · have h1 : 0 < 16 * (C'_f + C'_g + 2)^2 := by positivity
    linarith
  · have h1 : 0 ≤ max mf mg := le_max_of_le_left hmf_nn
    linarith
  · have hS_nn : 0 ≤ S xy := sum_norm_nonneg xy
    have hgv_nn : 0 ≤ ‖grad_v xy i‖ := norm_nonneg _
    have hgw_nn : 0 ≤ ‖grad_w xy i‖ := norm_nonneg _

    -- `‖x‖ ≤ S` and `‖y‖ ≤ S`
    have h_norm_x_le_S : ‖x_coords xy‖ ≤ S xy := by
      have h_comp : ∀ j : Fin n, ‖(x_coords xy) j‖ ≤ S xy := fun j => by
        simp only [x_coords]
        calc ‖(xy j).1‖ ≤ ∑ k : Fin n, ‖(xy k).1‖ := by
              apply Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
          _ ≤ ∑ k : Fin n, (‖(xy k).1‖ + ‖(xy k).2‖) := by
              apply Finset.sum_le_sum; intro k _; linarith [norm_nonneg (xy k).2]
          _ = S xy := rfl
      apply pi_norm_le_iff_of_nonneg hS_nn |>.mpr h_comp

    have h_norm_y_le_S : ‖y_coords xy‖ ≤ S xy := by
      have h_comp : ∀ j : Fin n, ‖(y_coords xy) j‖ ≤ S xy := fun j => by
        simp only [y_coords]
        calc ‖(xy j).2‖ ≤ ∑ k : Fin n, ‖(xy k).2‖ := by
              apply Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
          _ ≤ ∑ k : Fin n, (‖(xy k).1‖ + ‖(xy k).2‖) := by
              apply Finset.sum_le_sum; intro k _; linarith [norm_nonneg (xy k).1]
          _ = S xy := rfl
      apply pi_norm_le_iff_of_nonneg hS_nn |>.mpr h_comp

    have h_gv_bound : ‖grad_v xy i‖ ≤ C'_f * (1 + (S xy)^(mf + 1)) := by
      have hx := hC'_f_bound i (x_coords xy)
      calc ‖grad_v xy i‖ = ‖gradient' (v_t t f) (x_coords xy) i‖ := rfl
        _ ≤ C'_f * (1 + ‖x_coords xy‖^(mf + 1)) := hx
        _ ≤ C'_f * (1 + (S xy)^(mf + 1)) := by
            apply mul_le_mul_of_nonneg_left _ (le_of_lt hC'_f_pos)
            apply add_le_add_right
            apply Real.rpow_le_rpow (norm_nonneg _) h_norm_x_le_S
            linarith

    have h_gw_bound : ‖grad_w xy i‖ ≤ C'_g * (1 + (S xy)^(mg + 1)) := by
      have hy := hC'_g_bound i (y_coords xy)
      calc ‖grad_w xy i‖ = ‖gradient' (v_t t g) (y_coords xy) i‖ := rfl
        _ ≤ C'_g * (1 + ‖y_coords xy‖^(mg + 1)) := hy
        _ ≤ C'_g * (1 + (S xy)^(mg + 1)) := by
            apply mul_le_mul_of_nonneg_left _ (le_of_lt hC'_g_pos)
            apply add_le_add_right
            apply Real.rpow_le_rpow (norm_nonneg _) h_norm_y_le_S
            linarith

    -- bound on `|∂ᵢv| + |∂ᵢw|`
    have h_sum_bound : ‖grad_v xy i‖ + ‖grad_w xy i‖ ≤
        C'_f * (1 + (S xy)^(mf + 1)) + C'_g * (1 + (S xy)^(mg + 1)) := by
      linarith [h_gv_bound, h_gw_bound]

    -- square it and apply `polynomial_square_domination`
    have hC'_f_nn : 0 ≤ C'_f := le_of_lt hC'_f_pos
    have hC'_g_nn : 0 ≤ C'_g := le_of_lt hC'_g_pos
    have h_bound_rhs : (C'_f + C'_g + 2)^2 * (2 + (S xy)^(mf + 1) + (S xy)^(mg + 1))^2 ≤
                       C * (1 + (S xy)^m) := by
      exact polynomial_square_domination C'_f C'_g mf mg hC'_f_pos hC'_g_pos hmf_nn hmg_nn (S xy) hS_nn

    have h_lhs_bound : (‖grad_v xy i‖ + ‖grad_w xy i‖)^2 ≤
        (C'_f * (1 + (S xy)^(mf + 1)) + C'_g * (1 + (S xy)^(mg + 1)))^2 := by
      have h_lhs_nn : 0 ≤ ‖grad_v xy i‖ + ‖grad_w xy i‖ := by linarith [hgv_nn, hgw_nn]
      have h_rhs_nn : 0 ≤ C'_f * (1 + (S xy)^(mf + 1)) + C'_g * (1 + (S xy)^(mg + 1)) := by
        apply add_nonneg
        · apply mul_nonneg hC'_f_nn; positivity
        · apply mul_nonneg hC'_g_nn; positivity
      exact sq_le_sq' (by linarith) h_sum_bound

    have h_sum_to_prod : C'_f * (1 + (S xy)^(mf + 1)) + C'_g * (1 + (S xy)^(mg + 1)) ≤
        (C'_f + C'_g + 2) * (2 + (S xy)^(mf + 1) + (S xy)^(mg + 1)) := by
      have hSa : 0 ≤ (S xy)^(mf + 1) := Real.rpow_nonneg hS_nn _
      have hSb : 0 ≤ (S xy)^(mg + 1) := Real.rpow_nonneg hS_nn _
      nlinarith [hC'_f_nn, hC'_g_nn, hSa, hSb]

    have h_rhs_sq : (C'_f * (1 + (S xy)^(mf + 1)) + C'_g * (1 + (S xy)^(mg + 1)))^2 ≤
        (C'_f + C'_g + 2)^2 * (2 + (S xy)^(mf + 1) + (S xy)^(mg + 1))^2 := by
      have h1 : 0 ≤ C'_f * (1 + (S xy)^(mf + 1)) + C'_g * (1 + (S xy)^(mg + 1)) := by
        have hSa_pos : 0 ≤ 1 + (S xy)^(mf + 1) := by positivity
        have hSb_pos : 0 ≤ 1 + (S xy)^(mg + 1) := by positivity
        apply add_nonneg
        · apply mul_nonneg hC'_f_nn hSa_pos
        · apply mul_nonneg hC'_g_nn hSb_pos
      have h2 : 0 ≤ (C'_f + C'_g + 2) * (2 + (S xy)^(mf + 1) + (S xy)^(mg + 1)) := by
        apply mul_nonneg; linarith [hC'_f_nn, hC'_g_nn]; positivity
      calc (C'_f * (1 + (S xy)^(mf + 1)) + C'_g * (1 + (S xy)^(mg + 1)))^2
          = (C'_f * (1 + (S xy)^(mf + 1)) + C'_g * (1 + (S xy)^(mg + 1))) *
            (C'_f * (1 + (S xy)^(mf + 1)) + C'_g * (1 + (S xy)^(mg + 1))) := sq _
        _ ≤ ((C'_f + C'_g + 2) * (2 + (S xy)^(mf + 1) + (S xy)^(mg + 1))) *
            ((C'_f + C'_g + 2) * (2 + (S xy)^(mf + 1) + (S xy)^(mg + 1))) :=
              mul_self_le_mul_self h1 h_sum_to_prod
        _ = (C'_f + C'_g + 2)^2 * (2 + (S xy)^(mf + 1) + (S xy)^(mg + 1))^2 := by ring

    calc (‖grad_v xy i‖ + ‖grad_w xy i‖)^2
        ≤ (C'_f * (1 + (S xy)^(mf + 1)) + C'_g * (1 + (S xy)^(mg + 1)))^2 := h_lhs_bound
      _ ≤ (C'_f + C'_g + 2)^2 * (2 + (S xy)^(mf + 1) + (S xy)^(mg + 1))^2 := h_rhs_sq
      _ ≤ C * (1 + (S xy)^m) := h_bound_rhs

end Gaussian
