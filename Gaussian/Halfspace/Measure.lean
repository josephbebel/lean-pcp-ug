import Gaussian.Measure.Mean
import Gaussian.CDF.Basic
import Gaussian.CDF.Interval
import Gaussian.Halfspace.Indicator

/-!
# Gaussian measure of a coordinate halfspace

The Gaussian mean of the indicator of `{x | x₁ ≥ t}` is `1 - Φ(t)`.
-/

namespace Gaussian
/-- The Gaussian measure `γⁿ({x | x₁ ≥ t})` equals `1 - Φ(t)`, where `Φ` is the standard normal
CDF. The first coordinate is `N(0,1)`-distributed under `γⁿ`. -/
lemma gaussianMeasure_halfspace (n : ℕ) (hn : 0 < n) (t : ℝ) :
    _root_.gaussianMean n (gaussianHalfspaceIndicator n hn t) = 1 - stdNormalCDF t := by
  unfold _root_.gaussianMean gaussianHalfspaceIndicator
  -- Push forward to the first-coordinate marginal, which is `N(0,1)`.
  have h_meas : Measurable (fun x : Fin n → ℝ => x ⟨0, hn⟩) := measurable_pi_apply (⟨0, hn⟩ : Fin n)
  have h_indicator_meas : MeasureTheory.AEStronglyMeasurable (fun y : ℝ => if y ≥ t then (1 : ℝ) else 0)
      ((MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)).map
        (fun x => x ⟨0, hn⟩)) := by
    apply Measurable.aestronglyMeasurable
    exact Measurable.ite measurableSet_Ici measurable_const measurable_const
  rw [← MeasureTheory.integral_map h_meas.aemeasurable h_indicator_meas]
  -- The pushforward measure is gaussianReal 0 1
  have : ∀ i : Fin n, MeasureTheory.IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 1 : MeasureTheory.Measure ℝ) :=
    fun _ => ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 1
  have h_marginal : (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)).map
      (fun x => x ⟨0, hn⟩) = ProbabilityTheory.gaussianReal 0 1 := by
    rw [MeasureTheory.Measure.pi_map_eval]
    simp only [Finset.prod_eq_one (fun j _ => MeasureTheory.measure_univ), one_smul]
  rw [h_marginal]
  have h_indicator : (fun y : ℝ => if y ≥ t then (1 : ℝ) else 0) = (Set.Ici t).indicator 1 := by
    ext y
    simp only [Set.indicator, Set.mem_Ici, Pi.one_apply, ge_iff_le]
  rw [h_indicator, MeasureTheory.integral_indicator_one measurableSet_Ici]
  -- `N(0,1)` has no atoms, so `Ici t` and `Ioi t` have equal measure.
  have h_noatoms : MeasureTheory.NullSingletonClass (ProbabilityTheory.gaussianReal 0 1) :=
    ProbabilityTheory.nullSingletonClass_gaussianReal (one_ne_zero : (1 : NNReal) ≠ 0)
  have h_ae : Set.Ici t =ᵐ[ProbabilityTheory.gaussianReal 0 1] Set.Ioi t :=
    MeasureTheory.Ioi_ae_eq_Ici.symm
  rw [MeasureTheory.measureReal_congr h_ae]
  exact stdNormalCDF_Ioi t
end Gaussian
