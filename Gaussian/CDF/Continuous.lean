import Gaussian.CDF.Basic
import Gaussian.Measure.Basic

/-!
# Continuity of the standard normal CDF

`stdNormalCDF` is continuous, because the standard Gaussian measure has no atoms.
-/

namespace Gaussian
/-- The standard normal CDF is continuous.

The CDF is a monotone, right-continuous Stieltjes function, so it is continuous at `a` exactly
when its left limit at `a` equals its value. The jump `Φ(a) - Φ(a⁻)` is the measure of `{a}`,
which is zero for the standard Gaussian (`gaussianReal_std_measure_singleton`). -/
lemma stdNormalCDF_continuous : Continuous stdNormalCDF := by
  -- The CDF is a StieltjesFunction
  let f : StieltjesFunction ℝ := ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
  -- Show leftLim f a = f a for all a (from NoAtoms)
  have h_leftLim_eq : ∀ a, Function.leftLim f a = f a := by
    intro a
    have h_measure_eq : f.measure = ProbabilityTheory.gaussianReal 0 1 :=
      ProbabilityTheory.measure_cdf (ProbabilityTheory.gaussianReal 0 1)
    have h_sing := StieltjesFunction.measure_singleton f a
    have h_zero : f.measure {a} = 0 := by rw [h_measure_eq]; exact gaussianReal_std_measure_singleton a
    rw [h_zero] at h_sing
    -- ofReal (f a - leftLim f a) = 0 and f a - leftLim f a ≥ 0 imply equality
    have h_ge : 0 ≤ f a - Function.leftLim f a := sub_nonneg.mpr (f.mono.leftLim_le (le_refl a))
    have h_le : f a - Function.leftLim f a ≤ 0 := by
      by_contra h_neg; push Not at h_neg
      exact (ENNReal.ofReal_pos.mpr h_neg).ne' h_sing.symm
    linarith
  -- For monotone functions, continuousAt iff leftLim = rightLim
  rw [continuous_iff_continuousAt]
  intro a
  -- Right-continuity of the Stieltjes function gives `rightLim f a = f a`
  have h_rightLim_eq : Function.rightLim f a = f a := by
    have h_rc := f.right_continuous' a
    have h_tendsto_strict : Filter.Tendsto f (nhdsWithin a (Set.Ioi a)) (nhds (f a)) :=
      h_rc.mono_left (nhdsWithin_mono a Set.Ioi_subset_Ici_self)
    exact rightLim_eq_of_tendsto h_tendsto_strict
  have h_cont_f : ContinuousAt f a := by
    rw [f.mono.continuousAt_iff_leftLim_eq_rightLim]
    rw [h_leftLim_eq a, h_rightLim_eq]
  exact h_cont_f
end Gaussian
