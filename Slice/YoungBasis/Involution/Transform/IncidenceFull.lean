import Slice.YoungBasis.Involution.Transform.Graph
import Slice.YoungBasis.QuadraticGraph.InOut
open Finset

namespace Slice

open BigOperators

/-!
# Incidence under `transformEdgeSet` at every vertex

For any vertex `x` and any labelled edge set `E` (no structure of `E` is assumed), and a
permutation `π` preserving `I`: `x` is the head of an edge of `transformEdgeSet I π E` if and only
if `E` has an edge not inside `I` with head `π⁻¹ x`, or an edge inside `I` with tail `π⁻¹ x`
(`inIncidentLabel_transformEdgeSet_iff`); symmetrically for tails
(`outIncidentLabel_transformEdgeSet_iff`). For `x ∉ I` the simpler statements are in
`Slice.YoungBasis.Involution.Transform.Incidence`.
-/

section TransformIncidenceFull

variable {n : ℕ} [DecidableEq (Fin n)]

open scoped Classical

/-- `x` is the head of an edge of `transformEdgeSet I π E` if and only if some edge of `E` either
is not inside `I` and has head `π⁻¹ x`, or is inside `I` and has tail `π⁻¹ x`. -/
lemma inIncidentLabel_transformEdgeSet_iff
    (I : Finset (Fin n)) (π : Equiv.Perm (Fin n))
    (hπI : ∀ x, x ∈ I ↔ π x ∈ I)
    (E : Finset (LabeledEdge n)) (x : Fin n) :
    inIncidentLabel (n := n) x (transformEdgeSet (n := n) I π E) ↔
      (∃ e ∈ E,
          (¬ (e.1.1 ∈ I ∧ e.1.2 ∈ I) ∧ e.1.2 = π⁻¹ x) ∨
            (e.1.1 ∈ I ∧ e.1.2 ∈ I ∧ e.1.1 = π⁻¹ x)) := by
  classical
  constructor
  · rintro ⟨e, heT, hx⟩
    rcases (mem_transformEdgeSet_iff (n := n) (I := I) (π := π) (E := E) (e := e)).1 heT with
      ⟨e', he', rfl⟩
    -- Split on whether the permuted edge is flipped.
    by_cases hflip : (π e'.1.1 ∈ I ∧ π e'.1.2 ∈ I)
    · -- Flipped: target is `π e'.1.1`.
      have hx' : π e'.1.1 = x := by
        simpa [transformEdge, flipInside, permuteLabeledEdge, flipLabeledEdge, hflip] using hx
      have hmemI : e'.1.1 ∈ I ∧ e'.1.2 ∈ I := by
        refine ⟨(hπI _).2 hflip.1, (hπI _).2 hflip.2⟩
      refine ⟨e', he', Or.inr ?_⟩
      refine ⟨hmemI.1, hmemI.2, ?_⟩
      have := congrArg (fun y => π⁻¹ y) hx'
      simpa using this
    · -- Not flipped: target is `π e'.1.2`.
      have hx' : π e'.1.2 = x := by
        simpa [transformEdge, flipInside, permuteLabeledEdge, hflip] using hx
      have hnotI : ¬ (e'.1.1 ∈ I ∧ e'.1.2 ∈ I) := by
        intro hI
        apply hflip
        exact ⟨(hπI _).1 hI.1, (hπI _).1 hI.2⟩
      refine ⟨e', he', Or.inl ?_⟩
      refine ⟨hnotI, ?_⟩
      have := congrArg (fun y => π⁻¹ y) hx'
      simpa using this
  · rintro ⟨e, he, hcase⟩
    refine ⟨transformEdge (n := n) I π e, ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨e, he, rfl⟩
    rcases hcase with ⟨hnotI, hx⟩ | ⟨hI1, hI2, hx⟩
    · -- Not flipped: target is `π e.1.2 = x`.
      have hflip : ¬ (π e.1.1 ∈ I ∧ π e.1.2 ∈ I) := by
        intro hflip
        apply hnotI
        exact ⟨(hπI _).2 hflip.1, (hπI _).2 hflip.2⟩
      have hx' : π e.1.2 = x := by
        have := congrArg (fun y => π y) hx
        simpa using this
      have hflip' : ¬ (π e.1.1 ∈ I ∧ x ∈ I) := by
        intro h
        apply hflip
        refine ⟨h.1, ?_⟩
        simpa [hx'] using h.2
      simp [transformEdge, flipInside, permuteLabeledEdge, hflip', hx']
    · -- Flipped: target is `π e.1.1 = x`.
      have hflip : (π e.1.1 ∈ I ∧ π e.1.2 ∈ I) := by
        exact ⟨(hπI _).1 hI1, (hπI _).1 hI2⟩
      have hx' : π e.1.1 = x := by
        have := congrArg (fun y => π y) hx
        simpa using this
      have hxI : x ∈ I := by
        simpa [hx'] using hflip.1
      have hflip' : x ∈ I ∧ π e.1.2 ∈ I := ⟨hxI, hflip.2⟩
      simp [transformEdge, flipInside, permuteLabeledEdge, flipLabeledEdge, hflip', hx']

/-- `x` is the tail of an edge of `transformEdgeSet I π E` if and only if some edge of `E` either
is not inside `I` and has tail `π⁻¹ x`, or is inside `I` and has head `π⁻¹ x`. -/
lemma outIncidentLabel_transformEdgeSet_iff
    (I : Finset (Fin n)) (π : Equiv.Perm (Fin n))
    (hπI : ∀ x, x ∈ I ↔ π x ∈ I)
    (E : Finset (LabeledEdge n)) (x : Fin n) :
    outIncidentLabel (n := n) x (transformEdgeSet (n := n) I π E) ↔
      (∃ e ∈ E,
          (¬ (e.1.1 ∈ I ∧ e.1.2 ∈ I) ∧ e.1.1 = π⁻¹ x) ∨
            (e.1.1 ∈ I ∧ e.1.2 ∈ I ∧ e.1.2 = π⁻¹ x)) := by
  classical
  constructor
  · rintro ⟨e, heT, hx⟩
    rcases (mem_transformEdgeSet_iff (n := n) (I := I) (π := π) (E := E) (e := e)).1 heT with
      ⟨e', he', rfl⟩
    by_cases hflip : (π e'.1.1 ∈ I ∧ π e'.1.2 ∈ I)
    · -- Flipped: source is `π e'.1.2`.
      have hx' : π e'.1.2 = x := by
        simpa [transformEdge, flipInside, permuteLabeledEdge, flipLabeledEdge, hflip] using hx
      have hmemI : e'.1.1 ∈ I ∧ e'.1.2 ∈ I := by
        refine ⟨(hπI _).2 hflip.1, (hπI _).2 hflip.2⟩
      refine ⟨e', he', Or.inr ?_⟩
      refine ⟨hmemI.1, hmemI.2, ?_⟩
      have := congrArg (fun y => π⁻¹ y) hx'
      simpa using this
    · -- Not flipped: source is `π e'.1.1`.
      have hx' : π e'.1.1 = x := by
        simpa [transformEdge, flipInside, permuteLabeledEdge, hflip] using hx
      have hnotI : ¬ (e'.1.1 ∈ I ∧ e'.1.2 ∈ I) := by
        intro hI
        apply hflip
        exact ⟨(hπI _).1 hI.1, (hπI _).1 hI.2⟩
      refine ⟨e', he', Or.inl ?_⟩
      refine ⟨hnotI, ?_⟩
      have := congrArg (fun y => π⁻¹ y) hx'
      simpa using this
  · rintro ⟨e, he, hcase⟩
    refine ⟨transformEdge (n := n) I π e, ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨e, he, rfl⟩
    rcases hcase with ⟨hnotI, hx⟩ | ⟨hI1, hI2, hx⟩
    · -- Not flipped: source is `π e.1.1 = x`.
      have hflip : ¬ (π e.1.1 ∈ I ∧ π e.1.2 ∈ I) := by
        intro hflip
        apply hnotI
        exact ⟨(hπI _).2 hflip.1, (hπI _).2 hflip.2⟩
      have hx' : π e.1.1 = x := by
        have := congrArg (fun y => π y) hx
        simpa using this
      have hflip' : ¬ (x ∈ I ∧ π e.1.2 ∈ I) := by
        intro h
        apply hflip
        refine ⟨?_, h.2⟩
        simpa [hx'] using h.1
      simp [transformEdge, flipInside, permuteLabeledEdge, hflip', hx']
    · -- Flipped: source is `π e.1.2 = x`.
      have hflip : (π e.1.1 ∈ I ∧ π e.1.2 ∈ I) := by
        exact ⟨(hπI _).1 hI1, (hπI _).1 hI2⟩
      have hx' : π e.1.2 = x := by
        have := congrArg (fun y => π y) hx
        simpa using this
      have hxI : x ∈ I := by
        simpa [hx'] using hflip.2
      have hflip' : π e.1.1 ∈ I ∧ x ∈ I := ⟨hflip.1, hxI⟩
      simp [transformEdge, flipInside, permuteLabeledEdge, flipLabeledEdge, hflip', hx']

end TransformIncidenceFull

end Slice
