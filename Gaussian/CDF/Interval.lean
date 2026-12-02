import Gaussian.CDF.Basic

/-!
# Gaussian measure of intervals

The standard Gaussian measure of `Ioc a b` is `Φ b - Φ a`, and of `Ioi t` is `1 - Φ t`.
-/

namespace Gaussian
/-- The Gaussian measure of a half-open interval Ioc equals the CDF difference.
This follows from measure additivity: μ(Iic b) = μ(Iic a) + μ(Ioc a b) when a ≤ b. -/
lemma stdNormalCDF_Ioc (a b : ℝ) (hab : a ≤ b) :
    (ProbabilityTheory.gaussianReal 0 1).real (Set.Ioc a b) =
    stdNormalCDF b - stdNormalCDF a := by
  have : MeasureTheory.IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 1) :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 1
  unfold stdNormalCDF
  rw [ProbabilityTheory.cdf_eq_real, ProbabilityTheory.cdf_eq_real]
  -- Use Iic a ∪ Ioc a b = Iic b and measure additivity
  have h_union : Set.Iic a ∪ Set.Ioc a b = Set.Iic b := Set.Iic_union_Ioc_eq_Iic hab
  have h_disjoint : Disjoint (Set.Iic a) (Set.Ioc a b) := by
    refine Set.disjoint_left.2 ?_
    intro x hxIic hxIoc
    exact (not_lt_of_ge hxIic hxIoc.1).elim
  have h_meas_Ioc : MeasurableSet (Set.Ioc a b) := measurableSet_Ioc
  have h_finite_a : (ProbabilityTheory.gaussianReal 0 1) (Set.Iic a) ≠ ⊤ :=
    MeasureTheory.measure_ne_top _ _
  calc (ProbabilityTheory.gaussianReal 0 1).real (Set.Ioc a b)
      = (ProbabilityTheory.gaussianReal 0 1).real (Set.Iic b) -
        (ProbabilityTheory.gaussianReal 0 1).real (Set.Iic a) := by
        rw [← h_union]
        rw [MeasureTheory.measureReal_union h_disjoint h_meas_Ioc h_finite_a]
        ring
    _ = _ := by ring

/-- The Gaussian measure of the upper tail Ioi t equals 1 - CDF(t). -/
lemma stdNormalCDF_Ioi (t : ℝ) :
    (ProbabilityTheory.gaussianReal 0 1).real (Set.Ioi t) = 1 - stdNormalCDF t := by
  have : MeasureTheory.IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 1) :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 1
  have h := MeasureTheory.measureReal_add_measureReal_compl
    (μ := ProbabilityTheory.gaussianReal 0 1) (s := Set.Iic t) measurableSet_Iic
  simp only [MeasureTheory.probReal_univ, Set.compl_Iic] at h
  unfold stdNormalCDF
  rw [ProbabilityTheory.cdf_eq_real]
  linarith
end Gaussian
