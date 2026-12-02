import Gaussian.Bivariate.Marginal
import Gaussian.Bivariate.MarginalBound
import Gaussian.Borell.J.Basic

/-!
# Range of Borell's `J`

For `x, y ∈ [0, 1]` and `0 < ρ < 1`, `0 ≤ J(x, y; ρ) ≤ min(x, y)`.
-/

namespace Gaussian
/-- `0 ≤ J(x, y; ρ) ≤ min(x, y)` for `x, y ∈ [0,1]` and `0 < ρ < 1`. -/
lemma borellJ_range (x y ρ : ℝ) (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1)
    (hρ : 0 < ρ ∧ ρ < 1) : 0 ≤ borellJ x y ρ ∧ borellJ x y ρ ≤ min x y := by
  unfold borellJ
  constructor
  · -- Prove 0 ≤ borellJ x y ρ
    split_ifs with h1 h2 h3 h4
    · exact le_refl 0
    · exact zero_le_one
    · exact hy.1
    · exact hx.1
    · exact MeasureTheory.measureReal_nonneg
  · -- Prove borellJ x y ρ ≤ min x y
    split_ifs with h1 h2 h3 h4
    · -- Case: x ≤ 0 ∨ y ≤ 0, result is 0
      exact le_min hx.1 hy.1
    · -- Case: x ≥ 1 ∧ y ≥ 1, result is 1
      calc 1 ≤ min 1 1 := by simp
        _ ≤ min x y := min_le_min h2.1 h2.2
    · -- Case: x ≥ 1, result is y, need y ≤ min x y
      have : y ≤ x := by linarith [h3]
      exact le_min this (le_refl y)
    · -- Case: y ≥ 1, result is x, need x ≤ min x y
      have : x ≤ y := by linarith [h4]
      exact le_min (le_refl x) this
    · -- Interior case: the measure is at most each marginal probability
      have hx_pos : 0 < x := by
        by_contra hn; push Not at hn
        exact h1 (Or.inl hn)
      have hy_pos : 0 < y := by
        by_contra hn; push Not at hn
        exact h1 (Or.inr hn)
      have hx_lt : x < 1 := not_le.mp h3
      have hy_lt : y < 1 := not_le.mp h4
      have hbound_x : (bivariateGaussian ρ).real (Set.Iic (stdNormalQuantile x) ×ˢ Set.Iic (stdNormalQuantile y))
                     ≤ stdNormalCDF (stdNormalQuantile x) := by
        have h_subset : Set.Iic (stdNormalQuantile x) ×ˢ Set.Iic (stdNormalQuantile y) ⊆
                       Set.Iic (stdNormalQuantile x) ×ˢ Set.univ := by
          intro ⟨a, b⟩ ⟨ha, hb⟩
          exact ⟨ha, Set.mem_univ b⟩
        calc (bivariateGaussian ρ).real (Set.Iic (stdNormalQuantile x) ×ˢ Set.Iic (stdNormalQuantile y))
            ≤ (bivariateGaussian ρ).real (Set.Iic (stdNormalQuantile x) ×ˢ Set.univ) := by
              exact MeasureTheory.measureReal_mono h_subset (MeasureTheory.measure_ne_top _ _)
          _ = (bivariateGaussian ρ).real (Prod.fst ⁻¹' Set.Iic (stdNormalQuantile x)) := by
              rw [Set.prod_univ]
          _ = (bivariateGaussian ρ).fst.real (Set.Iic (stdNormalQuantile x)) := by
              rw [MeasureTheory.Measure.fst, MeasureTheory.map_measureReal_apply measurable_fst measurableSet_Iic]
          _ = (ProbabilityTheory.gaussianReal 0 1).real (Set.Iic (stdNormalQuantile x)) := by
              rw [bivariateGaussian_fst_marginal ρ]
          _ = stdNormalCDF (stdNormalQuantile x) := by
              unfold stdNormalCDF; rw [← ProbabilityTheory.cdf_eq_real]
      have hbound_y : (bivariateGaussian ρ).real (Set.Iic (stdNormalQuantile x) ×ˢ Set.Iic (stdNormalQuantile y))
                     ≤ stdNormalCDF (stdNormalQuantile y) :=
        bivariateGaussian_marginal_bound_y ρ (stdNormalQuantile x) (stdNormalQuantile y) hρ
      rw [stdNormalQuantile_spec x hx_pos hx_lt] at hbound_x
      rw [stdNormalQuantile_spec y hy_pos hy_lt] at hbound_y
      exact le_min hbound_x hbound_y
end Gaussian
