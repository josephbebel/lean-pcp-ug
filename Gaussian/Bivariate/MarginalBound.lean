import Gaussian.CDF.Basic
import Gaussian.Bivariate.Defs
import Gaussian.Bivariate.Marginal

/-!
# Marginal bound for the bivariate Gaussian CDF

The joint CDF `P[X ≤ a, Y ≤ b]` is at most the marginal CDF `Φ(b)`.
-/

namespace Gaussian
/-- For `0 < ρ < 1` and all `a, b`, `P[X ≤ a, Y ≤ b] ≤ Φ(b)` under `bivariateGaussian ρ`:
the rectangle lies in `univ ×ˢ Iic b`, whose probability is the marginal CDF `Φ(b)`. -/
lemma bivariateGaussian_marginal_bound_y (ρ a b : ℝ) (hρ : 0 < ρ ∧ ρ < 1) :
    (bivariateGaussian ρ).real (Set.Iic a ×ˢ Set.Iic b) ≤ stdNormalCDF b := by
  have h_subset : Set.Iic a ×ˢ Set.Iic b ⊆ Set.univ ×ˢ Set.Iic b := by
    intro ⟨x, y⟩ ⟨hx, hy⟩
    exact ⟨Set.mem_univ x, hy⟩
  calc (bivariateGaussian ρ).real (Set.Iic a ×ˢ Set.Iic b)
      ≤ (bivariateGaussian ρ).real (Set.univ ×ˢ Set.Iic b) := by
        refine MeasureTheory.measureReal_mono h_subset ?_
        exact MeasureTheory.measure_ne_top _ _
    _ = (bivariateGaussian ρ).real (Prod.snd ⁻¹' Set.Iic b) := by
        rw [Set.univ_prod]
    _ = (bivariateGaussian ρ).snd.real (Set.Iic b) := by
        rw [MeasureTheory.Measure.snd]
        rw [MeasureTheory.map_measureReal_apply measurable_snd measurableSet_Iic]
    _ = (ProbabilityTheory.gaussianReal 0 1).real (Set.Iic b) := by
        rw [bivariateGaussian_snd_marginal ρ (by
          rw [abs_of_pos hρ.1]
          exact hρ.2.le)]
    _ = stdNormalCDF b := by
        unfold stdNormalCDF
        rw [← ProbabilityTheory.cdf_eq_real]
end Gaussian
