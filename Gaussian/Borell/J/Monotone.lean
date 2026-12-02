import Gaussian.Borell.J.Basic
import Gaussian.Bivariate.MarginalBound

/-!
# Monotonicity of Borell's `J`

`x ↦ J(x, y; ρ)` is monotone for `0 < ρ < 1`.
-/

namespace Gaussian
/-- For `0 < ρ < 1` and every `y`, `x ↦ J(x, y; ρ)` is monotone.

On the boundary cases of the definition this is checked directly, using `0 ≤ J ≤ y` from the
marginal bound; in the interior it follows from monotonicity of `Φ⁻¹`
(`stdNormalQuantile_monotone_on`) and of the measure. -/
lemma borellJ_monotone_left (y ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1) :
    Monotone (fun x => borellJ x y ρ) := by
  intro x₁ x₂ hx
  simp only [borellJ]

  -- Case 1: x₁ ≤ 0 ∨ y ≤ 0
  by_cases h₁ : x₁ ≤ 0 ∨ y ≤ 0
  · -- J(x₁, y; ρ) = 0 ≤ J(x₂, y; ρ)
    simp only [ite_eq_left h₁]
    split_ifs with h₂ h₃ h₄ h₅
    · rfl
    · norm_num
    · -- J(x₂, y; ρ) = y ≥ 0
      push Not at h₂
      linarith [h₂.2]
    · -- J(x₂, y; ρ) = x₂ ≥ 0
      push Not at h₂
      linarith [h₂.1]
    · exact MeasureTheory.measureReal_nonneg

  -- Case 2: x₁ > 0 and y > 0
  · push Not at h₁
    obtain ⟨hx₁_pos, hy_pos⟩ := h₁
    have h₁_neg : ¬(x₁ ≤ 0 ∨ y ≤ 0) := by push Not; exact ⟨hx₁_pos, hy_pos⟩
    simp only [ite_eq_right h₁_neg]

    -- Case 2a: x₁ ≥ 1 ∧ y ≥ 1
    by_cases h₂ : x₁ ≥ 1 ∧ y ≥ 1
    · -- borellJ x₁ y ρ = 1
      simp only [ite_eq_left h₂]
      -- Since x₂ ≥ x₁ ≥ 1 and y ≥ 1, borellJ x₂ y ρ = 1
      have hx₂_ge : x₂ ≥ 1 := h₂.1.trans hx
      have h₂_x₂ : x₂ ≥ 1 ∧ y ≥ 1 := ⟨hx₂_ge, h₂.2⟩
      have h_neg_x₂ : ¬(x₂ ≤ 0 ∨ y ≤ 0) := by
        push Not; exact ⟨by linarith, by linarith⟩
      simp only [ite_eq_right h_neg_x₂, ite_eq_left h₂_x₂]
      rfl

    -- Case 2b: ¬(x₁ ≥ 1 ∧ y ≥ 1)
    · simp only [ite_eq_right h₂]
      rw [not_and_or] at h₂

      -- Case 2b-i: x₁ ≥ 1 (so y < 1)
      by_cases h₃ : x₁ ≥ 1
      · -- borellJ x₁ y ρ = y
        have hy_lt : y < 1 := by
          cases h₂ with
          | inl h => exact absurd h₃ h
          | inr h => exact not_le.mp h
        simp only [ite_eq_left h₃]

        -- y ≤ J(x₂, y; ρ)
        have hx₂_pos : 0 < x₂ := hx₁_pos.trans_le hx
        have h_neg_x₂ : ¬(x₂ ≤ 0 ∨ y ≤ 0) := by
          push Not; exact ⟨by linarith, hy_pos⟩
        simp only [ite_eq_right h_neg_x₂]

        have hx₂_ge : x₂ ≥ 1 := h₃.trans hx
        have h₂_x₂_neg : ¬(x₂ ≥ 1 ∧ y ≥ 1) := by
          push Not; intro _; exact hy_lt
        simp only [ite_eq_right h₂_x₂_neg, ite_eq_left hx₂_ge]
        rfl

      -- Case 2b-ii: x₁ < 1
      · push Not at h₃
        simp only [ite_eq_right (not_le.mpr h₃)]

        -- Case 2b-ii-α: y ≥ 1
        by_cases h₄ : y ≥ 1
        · -- borellJ x₁ y ρ = x₁
          simp only [ite_eq_left h₄]

          by_cases hx₂_ge : x₂ ≥ 1
          · -- If x₂ ≥ 1
            have h_neg_x₂ : ¬(x₂ ≤ 0 ∨ y ≤ 0) := by
              push Not; exact ⟨by linarith, by linarith⟩
            simp only [ite_eq_right h_neg_x₂]

            have h₂_x₂ : x₂ ≥ 1 ∧ y ≥ 1 := ⟨hx₂_ge, h₄⟩
            simp only [ite_eq_left h₂_x₂]
            linarith
          · -- If x₂ < 1
            push Not at hx₂_ge
            have hx₂_pos : 0 < x₂ := hx₁_pos.trans_le hx
            have h_neg_x₂ : ¬(x₂ ≤ 0 ∨ y ≤ 0) := by
              push Not; exact ⟨by linarith, by linarith⟩
            simp only [ite_eq_right h_neg_x₂]

            have h₂_x₂_neg : ¬(x₂ ≥ 1 ∧ y ≥ 1) := by
              push Not; intro _; linarith [hx₂_ge]
            simp only [ite_eq_right h₂_x₂_neg, ite_eq_right (not_le.mpr hx₂_ge)]
            exact hx

        -- Case 2b-ii-β: y < 1 (interior case)
        · push Not at h₄
          simp only [ite_eq_right (not_le.mpr h₄)]

          by_cases hx₂_ge : x₂ ≥ 1
          · -- x₁ interior, x₂ ≥ 1, y < 1: need measure ≤ y
            have hx₂_pos : 0 < x₂ := hx₁_pos.trans_le hx
            have h_neg_x₂ : ¬(x₂ ≤ 0 ∨ y ≤ 0) := by
              push Not; exact ⟨by linarith, hy_pos⟩
            simp only [ite_eq_right h_neg_x₂]

            have h₂_x₂_neg : ¬(x₂ ≥ 1 ∧ y ≥ 1) := by
              push Not; intro _; exact h₄
            simp only [ite_eq_right h₂_x₂_neg, ite_eq_left hx₂_ge]

            -- Use marginal bound
            have : (bivariateGaussian ρ).real (Set.Iic (stdNormalQuantile x₁) ×ˢ Set.Iic (stdNormalQuantile y))
                   ≤ stdNormalCDF (stdNormalQuantile y) :=
              bivariateGaussian_marginal_bound_y ρ (stdNormalQuantile x₁) (stdNormalQuantile y) hρ
            rw [stdNormalCDF_quantile_eq y ⟨hy_pos, h₄⟩] at this
            exact this

          · -- Both x₁, x₂ in interior: use measure monotonicity
            push Not at hx₂_ge
            have hx₂_pos : 0 < x₂ := hx₁_pos.trans_le hx
            have h_neg_x₂ : ¬(x₂ ≤ 0 ∨ y ≤ 0) := by
              push Not; exact ⟨by linarith, hy_pos⟩
            simp only [ite_eq_right h_neg_x₂]

            have h₂_x₂_neg : ¬(x₂ ≥ 1 ∧ y ≥ 1) := by
              push Not; intro _; exact h₄
            simp only [ite_eq_right h₂_x₂_neg, ite_eq_right (not_le.mpr hx₂_ge)]

            have hq : stdNormalQuantile x₁ ≤ stdNormalQuantile x₂ :=
              stdNormalQuantile_monotone_on x₁ x₂ hx₁_pos h₃ hx₂_pos hx₂_ge hx

            have h_subset : Set.Iic (stdNormalQuantile x₁) ×ˢ Set.Iic (stdNormalQuantile y) ⊆
                Set.Iic (stdNormalQuantile x₂) ×ˢ Set.Iic (stdNormalQuantile y) := by
              intro ⟨z₁, z₂⟩ ⟨hz₁, hz₂⟩
              exact ⟨hz₁.trans hq, hz₂⟩

            exact MeasureTheory.measureReal_mono h_subset (MeasureTheory.measure_ne_top _ _)
end Gaussian
