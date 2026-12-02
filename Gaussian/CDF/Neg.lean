import Gaussian.CDF.Basic

/-!
# Symmetry of the standard normal CDF

The reflection identity `Φ(-x) = 1 - Φ(x)`.
-/

namespace Gaussian
/-- Symmetry of the standard normal CDF: Φ(-x) = 1 - Φ(x).
This follows from the symmetry of the standard normal distribution about 0. -/
lemma stdNormalCDF_neg (x : ℝ) : stdNormalCDF (-x) = 1 - stdNormalCDF x := by
  unfold stdNormalCDF
  have : MeasureTheory.IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 1) :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 1
  have h_noatoms : MeasureTheory.NullSingletonClass (ProbabilityTheory.gaussianReal 0 1) :=
    ProbabilityTheory.nullSingletonClass_gaussianReal (one_ne_zero : (1 : NNReal) ≠ 0)
  -- CDF(-x) = μ(Iic (-x)) and 1 - CDF(x) = μ(Ioi x)
  rw [ProbabilityTheory.cdf_eq_real, ProbabilityTheory.cdf_eq_real]
  -- Step 1: μ.real(Iic (-x)) = μ.real(Ici x) by symmetry (negation map)
  have h_neg_map : (ProbabilityTheory.gaussianReal 0 1).map Neg.neg =
      ProbabilityTheory.gaussianReal 0 1 := by
    rw [ProbabilityTheory.gaussianReal_map_neg]
    simp only [neg_zero]
  have h_symm : (ProbabilityTheory.gaussianReal 0 1).real (Set.Iic (-x)) =
      (ProbabilityTheory.gaussianReal 0 1).real (Set.Ici x) := by
    rw [MeasureTheory.Measure.real, MeasureTheory.Measure.real]
    congr 1
    have h_preimage : Neg.neg ⁻¹' Set.Iic (-x) = Set.Ici x := by
      ext y
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Ici, neg_le_neg_iff]
    calc (ProbabilityTheory.gaussianReal 0 1) (Set.Iic (-x))
        = (ProbabilityTheory.gaussianReal 0 1).map Neg.neg (Set.Iic (-x)) := by rw [h_neg_map]
      _ = (ProbabilityTheory.gaussianReal 0 1) (Neg.neg ⁻¹' Set.Iic (-x)) := by
          rw [MeasureTheory.Measure.map_apply measurable_neg measurableSet_Iic]
      _ = (ProbabilityTheory.gaussianReal 0 1) (Set.Ici x) := by rw [h_preimage]
  -- Step 2: μ(Ici x) = μ(Ioi x) since NoAtoms
  have h_Ici_eq_Ioi : (ProbabilityTheory.gaussianReal 0 1).real (Set.Ici x) =
      (ProbabilityTheory.gaussianReal 0 1).real (Set.Ioi x) := by
    rw [MeasureTheory.Measure.real, MeasureTheory.Measure.real]
    congr 1
    -- Ioi_ae_eq_Ici gives Ioi x =ᵐ[μ] Ici x, so measures are equal
    exact (MeasureTheory.measure_congr MeasureTheory.Ioi_ae_eq_Ici.symm)
  -- Step 3: μ.real(Ioi x) = 1 - μ.real(Iic x) since Iic x and Ioi x partition ℝ
  have h_compl : (ProbabilityTheory.gaussianReal 0 1).real (Set.Ioi x) =
      1 - (ProbabilityTheory.gaussianReal 0 1).real (Set.Iic x) := by
    have : MeasureTheory.IsFiniteMeasure (ProbabilityTheory.gaussianReal 0 1) := inferInstance
    have h_total := MeasureTheory.measureReal_add_measureReal_compl
      (s := Set.Iic x) (μ := ProbabilityTheory.gaussianReal 0 1) (measurableSet_Iic (a := x))
    simp only [Set.compl_Iic] at h_total
    rw [MeasureTheory.probReal_univ] at h_total
    linarith
  rw [h_symm, h_Ici_eq_Ioi, h_compl]
end Gaussian
