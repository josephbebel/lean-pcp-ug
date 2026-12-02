import Slice.YoungBasis.Involution.Transform.Graph
import Slice.YoungBasis.QuadraticGraph.InOut
open Finset

namespace Slice

open BigOperators

/-!
# Incidence under `transformEdgeSet` outside the interval

For a vertex `x ∉ I`, the reversed edges of `transformEdgeSet I π E` have both endpoints in `I`,
so at `x` the transform acts as the plain relabelling by `π`: `x` is the head (resp. tail) of an
edge of `transformEdgeSet I π E` if and only if `π⁻¹ x` is the head (resp. tail) of an edge of
`E`. These facts are used to compare a transformed quadratic product with the original one.
-/

section TransformIncidence

variable {n : ℕ} [DecidableEq (Fin n)]

open scoped Classical

/-- For `x ∉ I`, `x` is the head of an edge of `transformEdgeSet I π E` if and only if `π⁻¹ x` is
the head of an edge of `E`. -/
lemma inIncidentLabel_transformEdgeSet_of_not_mem
    (I : Finset (Fin n)) (π : Equiv.Perm (Fin n))
    {E : Finset (LabeledEdge n)} {x : Fin n} (hx : x ∉ I) :
    inIncidentLabel (n := n) x (transformEdgeSet (n := n) I π E) ↔
      inIncidentLabel (n := n) (π⁻¹ x) E := by
  classical
  constructor
  · rintro ⟨e, he, hxT⟩
    rcases (mem_transformEdgeSet_iff (n := n) (I := I) (π := π) (E := E) (e := e)).1 he with
      ⟨e', he', rfl⟩
    -- If the edge were flipped, its target would lie in `I`, contradicting `hx`.
    have hnot : ¬ (π e'.1.1 ∈ I ∧ π e'.1.2 ∈ I) := by
      intro h
      -- In the flipped case the target is `π e'.1.1`.
      have htarget :
          (transformEdge (n := n) I π e').1.2 = π e'.1.1 := by
        simp [transformEdge, flipInside, permuteLabeledEdge, flipLabeledEdge, h]
      have : (transformEdge (n := n) I π e').1.2 ∈ I := by
        simpa [htarget] using h.1
      have : x ∈ I := by
        simpa [hxT] using this
      exact hx this
    -- So `transformEdge` is just `permuteLabeledEdge π` on this edge.
    refine ⟨e', he', ?_⟩
    have hnot' :
        ¬ ((permuteLabeledEdge (n := n) π e').1.1 ∈ I ∧
            (permuteLabeledEdge (n := n) π e').1.2 ∈ I) := by
      simpa [permuteLabeledEdge] using hnot
    have : (permuteLabeledEdge (n := n) π e').1.2 = x := by
      simpa [transformEdge, flipInside, hnot'] using hxT
    simpa [permuteLabeledEdge] using congrArg (fun y => π⁻¹ y) this
  · rintro ⟨e, he, hxT⟩
    refine ⟨transformEdge (n := n) I π e, ?_, ?_⟩
    · refine Finset.mem_image.mpr ?_
      exact ⟨e, he, rfl⟩
    -- Again, if the edge were flipped, then the target would lie in `I`.
    have hnot : ¬ (π e.1.1 ∈ I ∧ π e.1.2 ∈ I) := by
      intro h
      -- `h.2` says the permuted target `π e.1.2` lies in `I`, but `π e.1.2 = x`.
      have hxEq : π e.1.2 = x := by
        simpa using congrArg π hxT
      have hxI : x ∈ I := by
        simpa [hxEq] using h.2
      exact hx hxI
    -- So the target is the permuted target `π e.1.2 = x`.
    have hnot' :
        ¬ ((permuteLabeledEdge (n := n) π e).1.1 ∈ I ∧
            (permuteLabeledEdge (n := n) π e).1.2 ∈ I) := by
      simpa [permuteLabeledEdge] using hnot
    have : (permuteLabeledEdge (n := n) π e).1.2 = x := by
      simpa [permuteLabeledEdge] using congrArg π hxT
    simpa [transformEdge, flipInside, hnot'] using this

/-- For `x ∉ I`, `x` is the tail of an edge of `transformEdgeSet I π E` if and only if `π⁻¹ x` is
the tail of an edge of `E`. -/
lemma outIncidentLabel_transformEdgeSet_of_not_mem
    (I : Finset (Fin n)) (π : Equiv.Perm (Fin n))
    {E : Finset (LabeledEdge n)} {x : Fin n} (hx : x ∉ I) :
    outIncidentLabel (n := n) x (transformEdgeSet (n := n) I π E) ↔
      outIncidentLabel (n := n) (π⁻¹ x) E := by
  classical
  constructor
  · rintro ⟨e, he, hxS⟩
    rcases (mem_transformEdgeSet_iff (n := n) (I := I) (π := π) (E := E) (e := e)).1 he with
      ⟨e', he', rfl⟩
    have hnot : ¬ (π e'.1.1 ∈ I ∧ π e'.1.2 ∈ I) := by
      intro h
      -- In the flipped case the source is `π e'.1.2`.
      have hsource :
          (transformEdge (n := n) I π e').1.1 = π e'.1.2 := by
        simp [transformEdge, flipInside, permuteLabeledEdge, flipLabeledEdge, h]
      have : (transformEdge (n := n) I π e').1.1 ∈ I := by
        simpa [hsource] using h.2
      have : x ∈ I := by
        simpa [hxS] using this
      exact hx this
    refine ⟨e', he', ?_⟩
    have hnot' :
        ¬ ((permuteLabeledEdge (n := n) π e').1.1 ∈ I ∧
            (permuteLabeledEdge (n := n) π e').1.2 ∈ I) := by
      simpa [permuteLabeledEdge] using hnot
    have : (permuteLabeledEdge (n := n) π e').1.1 = x := by
      simpa [transformEdge, flipInside, hnot'] using hxS
    simpa [permuteLabeledEdge] using congrArg (fun y => π⁻¹ y) this
  · rintro ⟨e, he, hxS⟩
    refine ⟨transformEdge (n := n) I π e, ?_, ?_⟩
    · refine Finset.mem_image.mpr ?_
      exact ⟨e, he, rfl⟩
    have hnot : ¬ (π e.1.1 ∈ I ∧ π e.1.2 ∈ I) := by
      intro h
      -- `h.1` says the permuted source `π e.1.1` lies in `I`, but `π e.1.1 = x`.
      have hxEq : π e.1.1 = x := by
        simpa using congrArg π hxS
      have hxI : x ∈ I := by
        simpa [hxEq] using h.1
      exact hx hxI
    have hnot' :
        ¬ ((permuteLabeledEdge (n := n) π e).1.1 ∈ I ∧
            (permuteLabeledEdge (n := n) π e).1.2 ∈ I) := by
      simpa [permuteLabeledEdge] using hnot
    have : (permuteLabeledEdge (n := n) π e).1.1 = x := by
      simpa [permuteLabeledEdge] using congrArg π hxS
    simpa [transformEdge, flipInside, hnot'] using this

end TransformIncidence

end Slice
