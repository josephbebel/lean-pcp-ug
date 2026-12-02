import Gaussian.Borell.J.Basic
import Gaussian.CDF.Quantile
import Gaussian.Bivariate.Symmetric

/-!
# Symmetry of Borell's `J`

`J(x, y; ρ) = J(y, x; ρ)`, from the symmetry of the bivariate Gaussian.
-/

namespace Gaussian
/-- `J(x, y; ρ) = J(y, x; ρ)` for `ρ² ≤ 1`. -/
lemma borellJ_symmetric (x y ρ : ℝ) (hρ : ρ^2 ≤ 1) : borellJ x y ρ = borellJ y x ρ := by
  unfold borellJ
  by_cases h1_xy : x ≤ 0 ∨ y ≤ 0
  · rw [ite_eq_left h1_xy]
    have h1_yx : y ≤ 0 ∨ x ≤ 0 := h1_xy.symm
    rw [ite_eq_left h1_yx]
  · have h1_yx : ¬(y ≤ 0 ∨ x ≤ 0) := by
      simp only [not_or] at h1_xy ⊢
      exact ⟨h1_xy.2, h1_xy.1⟩
    rw [ite_eq_right h1_xy, ite_eq_right h1_yx]
    by_cases h2_xy : x ≥ 1 ∧ y ≥ 1
    · rw [ite_eq_left h2_xy]
      have h2_yx : y ≥ 1 ∧ x ≥ 1 := ⟨h2_xy.2, h2_xy.1⟩
      rw [ite_eq_left h2_yx]
    · rw [ite_eq_right h2_xy]
      have h2_yx : ¬(y ≥ 1 ∧ x ≥ 1) := by
        rw [not_and_or] at h2_xy ⊢
        exact h2_xy.symm
      rw [ite_eq_right h2_yx]
      by_cases h3_xy : x ≥ 1
      · rw [ite_eq_left h3_xy]
        have hy_lt : y < 1 := by
          by_contra hn; push Not at hn
          exact h2_xy ⟨h3_xy, hn⟩
        rw [ite_eq_right (not_le.mpr hy_lt)]
        rw [ite_eq_left h3_xy]
      · rw [ite_eq_right h3_xy]
        by_cases h4_xy : y ≥ 1
        · rw [ite_eq_left h4_xy, ite_eq_left h4_xy]
        · rw [ite_eq_right h4_xy, ite_eq_right h4_xy]
          -- Interior case: both x and y are in (0,1)
          rw [ite_eq_right h3_xy]
          -- Symmetry of the bivariate Gaussian (`bivariateGaussian_symmetric`)
          exact bivariateGaussian_symmetric ρ hρ
            (Set.Iic (stdNormalQuantile x))
            (Set.Iic (stdNormalQuantile y))
            measurableSet_Iic
            measurableSet_Iic
end Gaussian
