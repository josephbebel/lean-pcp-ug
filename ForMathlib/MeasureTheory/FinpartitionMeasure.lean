import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Partition.Finpartition

/-!
# Measure lemmas for `Finpartition` of sets

For a measurable `Finpartition` of a measurable set, the measures of the parts sum to the measure
of the set, and the integrals over the parts sum to the integral over the set.
-/

namespace ForMathlib

open scoped BigOperators
open _root_.MeasureTheory

namespace Finpartition

variable {α : Type*} [MeasurableSpace α]

/-- For a `Finpartition` of `s` into measurable parts, the measures of the parts sum to `μ s`. -/
theorem measure_sum_parts_eq (μ : Measure α) {s : Set α} (P : Finpartition s)
    (hPmeas : ∀ t ∈ P.parts, MeasurableSet t) :
    P.parts.sum (fun t => μ t) = μ s := by
  classical
  -- Use the disjoint-measure formula on the finite union of parts.
  have hdisj : (Set.PairwiseDisjoint (↑P.parts) fun t : Set α => t) := by
    intro a ha b hb hab
    exact P.disjoint ha hb hab
  have hsUnion : (⋃ t ∈ P.parts, t) = s := by
    -- `P.sup_parts : P.parts.sup id = s`, and `Finset.sup_set_eq_biUnion` rewrites the sup as a union.
    have hsup :
        P.parts.sup (fun t : Set α => t) = ⋃ t ∈ P.parts, t := by
      simp only [Finset.sup_set_eq_biUnion]
    simpa [hsup] using (congrArg id P.sup_parts)
  have hμ :
      μ (⋃ t ∈ P.parts, t) = P.parts.sum (fun t => μ t) := by
    simpa using
      (MeasureTheory.measure_biUnion_finset (μ := μ) (s := P.parts)
        (f := fun t : Set α => t) hdisj hPmeas)
  simpa [hsUnion] using hμ.symm

/-- For a `Finpartition` of `s` into measurable parts and `f` integrable on `s`, the integral of
`f` over `s` is the sum of its integrals over the parts. -/
theorem integral_sum_parts_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure α} {f : α → E} {s : Set α} (P : Finpartition s)
    (hPmeas : ∀ t ∈ P.parts, MeasurableSet t)
    (hf : IntegrableOn f s μ) :
    ∫ x in s, f x ∂μ = P.parts.sum (fun t => ∫ x in t, f x ∂μ) := by
  classical
  -- Use `integral_biUnion_finset` on the disjoint family of parts.
  have hsUnion : (⋃ t ∈ P.parts, t) = s := by
    have hsup :
        P.parts.sup (fun t : Set α => t) = ⋃ t ∈ P.parts, t := by
      simp only [Finset.sup_set_eq_biUnion]
    simpa [hsup] using (congrArg id P.sup_parts)
  have hdisj : Set.Pairwise (↑P.parts) (fun a b : Set α => Disjoint a b) := by
    intro a ha b hb hab
    exact P.disjoint ha hb hab
  have hf_parts : ∀ t ∈ P.parts, IntegrableOn f t μ := by
    intro t ht
    exact hf.mono_set (P.le ht)
  have :
      (∫ x in ⋃ t ∈ P.parts, t, f x ∂μ) =
        ∑ t ∈ P.parts, ∫ x in t, f x ∂μ := by
    exact MeasureTheory.integral_biUnion_finset (μ := μ) (f := f) (t := P.parts)
      (s := fun t : Set α => t) (hs := hPmeas) (h's := hdisj) (hf := hf_parts)
  simpa [hsUnion] using this

end Finpartition

end ForMathlib
