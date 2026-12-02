import Gaussian.Isoperimetry.Euclidean.LinearFunctional
import Gaussian.CDF.Basic
import Gaussian.Measure.Basic
open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

variable {n : ℕ}

/-!
# Gaussian measure of half-spaces

For a unit vector `v` (`∑ vᵢ² = 1`), the standard Gaussian measure of the half-space
`{x : ⟨v,x⟩ ≤ t}`, and of the open half-space `{x : ⟨v,x⟩ < t}`, is `Φ(t)`. These formulas do
not involve the metric on `ℝⁿ`; only the normalization of `v` matters.
-/

/-- For a unit vector `v` (`∑ vᵢ² = 1`), the standard Gaussian measure of the half-space
`H = {x : ⟨v,x⟩ ≤ t}` is `Φ(t)`, where `Φ` is the standard normal CDF. The Euclidean thickening
of `H` is treated in `halfspace_thickening_measure_euclidean`. -/
lemma halfspace_measure {n : ℕ} (v : Fin n → ℝ) (hv : ∑ i, (v i)^2 = 1) (t : ℝ) :
    let μn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    let H := {x : Fin n → ℝ | ∑ i, v i * x i ≤ t}
    μn.real H = stdNormalCDF t := by
  intro μn H
  -- μ(H) = Φ(t): The inner product ⟨v,X⟩ ~ N(0,1) for X ~ N(0,Iₙ) and ‖v‖₂=1
  -- `H` is a preimage under the linear functional `⟨v, ·⟩`.
  have hH_eq : H = (linearFunctional v) ⁻¹' (Set.Iic t) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Iic, linearFunctional]
    rfl
  -- The pushforward of the Gaussian under `⟨v, ·⟩` is `N(0,1)`.
  have h_pushforward := gaussianPi_map_linearFunctional v hv
  calc μn.real H
      = μn.real ((linearFunctional v) ⁻¹' (Set.Iic t)) := by rw [hH_eq]
    _ = (MeasureTheory.Measure.map (linearFunctional v) μn).real (Set.Iic t) := by
        rw [MeasureTheory.map_measureReal_apply (linearFunctional_measurable v) measurableSet_Iic]
    _ = (ProbabilityTheory.gaussianReal 0 1).real (Set.Iic t) := by rw [h_pushforward]
    _ = stdNormalCDF t := by
        unfold stdNormalCDF
        rw [ProbabilityTheory.cdf_eq_real]

/-- For a unit vector `v` (`∑ vᵢ² = 1`), the standard Gaussian measure of the open half-space
`H = {x : ⟨v,x⟩ < t}` is `Φ(t)` (the same as for the closed half-space, since `N(0,1)` has no
atoms). -/
lemma open_halfspace_measure {n : ℕ} (v : Fin n → ℝ) (hv : ∑ i, (v i)^2 = 1) (t : ℝ) :
    let μn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    let H := {x : Fin n → ℝ | ∑ i, v i * x i < t}
    μn.real H = stdNormalCDF t := by
  intro μn H
  -- Rewrite as preimage of Iio
  have hH_eq : H = (linearFunctional v) ⁻¹' (Set.Iio t) := rfl
  have h_pushforward := gaussianPi_map_linearFunctional v hv
  calc μn.real H
      = μn.real ((linearFunctional v) ⁻¹' (Set.Iio t)) := by rw [hH_eq]
    _ = (MeasureTheory.Measure.map (linearFunctional v) μn).real (Set.Iio t) := by
        rw [MeasureTheory.map_measureReal_apply (linearFunctional_measurable v) measurableSet_Iio]
    _ = (ProbabilityTheory.gaussianReal 0 1).real (Set.Iio t) := by rw [h_pushforward]
    _ = (ProbabilityTheory.gaussianReal 0 1).real (Set.Iic t) := by
        -- No atoms: Iio and Iic have same measure
        simp only [MeasureTheory.Measure.real]
        congr 1
        have h_disj : Disjoint (Set.Iio t) {t} := Set.disjoint_singleton_right.mpr Set.self_notMem_Iio
        rw [← Set.Iio_union_right, MeasureTheory.measure_union h_disj (measurableSet_singleton _)]
        simp [gaussianReal_std_measure_singleton]
    _ = stdNormalCDF t := by
        unfold stdNormalCDF
        rw [ProbabilityTheory.cdf_eq_real]

end Gaussian
