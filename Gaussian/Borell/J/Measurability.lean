import Gaussian.Borell.J.Basic
import Gaussian.Bivariate.CDFContinuity
import Gaussian.CDF.Measurability

/-!
# Measurability of Borell's `J`

For `0 < ρ < 1`, `(x, y) ↦ J(x, y; ρ)` is measurable on `ℝ × ℝ` (`borellJ_measurable`).
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

/-- For `0 < ρ < 1`, `(x, y) ↦ borellJ x y ρ` is measurable on `ℝ × ℝ`. -/
lemma borellJ_measurable (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1) :
    Measurable (fun p : ℝ × ℝ => borellJ p.1 p.2 ρ) := by
  unfold borellJ
  apply Measurable.ite
  · exact (measurableSet_Iic.preimage measurable_fst).union
          (measurableSet_Iic.preimage measurable_snd)
  · exact measurable_const
  apply Measurable.ite
  · exact (measurableSet_Ici.preimage measurable_fst).inter
          (measurableSet_Ici.preimage measurable_snd)
  · exact measurable_const
  apply Measurable.ite
  · exact measurableSet_Ici.preimage measurable_fst
  · exact measurable_snd
  apply Measurable.ite
  · exact measurableSet_Ici.preimage measurable_snd
  · exact measurable_fst
  have hg : Measurable (fun p : ℝ × ℝ =>
      (stdNormalQuantile p.1, stdNormalQuantile p.2)) := by
    apply Measurable.prod
    · exact measurable_stdNormalQuantile.comp measurable_fst
    · exact measurable_stdNormalQuantile.comp measurable_snd
  have hf : Measurable (fun ab : ℝ × ℝ =>
      (bivariateGaussian ρ).real (Set.Iic ab.1 ×ˢ Set.Iic ab.2)) := by
    have hρ_abs : |ρ| < 1 := abs_lt.mpr ⟨by linarith [hρ.1], hρ.2⟩
    exact bivariateGaussianCDF_measurable ρ hρ_abs
  exact hf.comp hg

end Gaussian
