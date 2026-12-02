import Gaussian.Bivariate.Defs
open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

variable {n r : ℕ}

/-!
# Boundary-null sets for atomless first marginals

When the first marginal of a measure on a product is atomless, product sets with a singleton
in the first component have measure zero. -/

/-- If the first marginal `μ.fst` of a finite measure `μ` on `ℝ × ℝ` has no atoms, then
`μ ({x} ×ˢ S) = 0` for every `x` and every set `S`. Used to show that boundary sets are null. -/
lemma atomless_fst_singleton_prod_measure_zero
    {μ : MeasureTheory.Measure (ℝ × ℝ)} [MeasureTheory.IsFiniteMeasure μ]
    (h_atomless : MeasureTheory.NullSingletonClass μ.fst) (x : ℝ) (S : Set ℝ):
    μ ({x} ×ˢ S) = 0 := by
  have h_subset : {x} ×ˢ S ⊆ {x} ×ˢ Set.univ := Set.prod_mono (le_refl _) (Set.subset_univ _)
  have h_le : μ ({x} ×ˢ S) ≤ μ ({x} ×ˢ Set.univ) := MeasureTheory.measure_mono h_subset
  have h_prod_univ : μ ({x} ×ˢ Set.univ) = μ (Prod.fst ⁻¹' {x}) := by
    simp only [Set.prod_univ]
  rw [h_prod_univ] at h_le
  have h_fst_zero : μ (Prod.fst ⁻¹' {x}) = μ.fst {x} := by
    rw [MeasureTheory.Measure.fst, MeasureTheory.Measure.map_apply measurable_fst
        (MeasurableSet.singleton x)]
  rw [h_fst_zero] at h_le
  have h_singleton_zero : μ.fst {x} = 0 := MeasureTheory.measure_singleton x
  exact le_antisymm (h_le.trans (le_of_eq h_singleton_zero)) zero_le

end Gaussian
