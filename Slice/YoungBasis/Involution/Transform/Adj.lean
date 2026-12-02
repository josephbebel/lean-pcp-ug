import Slice.YoungBasis.Involution.Transform.Graph
import Slice.YoungBasis.QuadraticGraph.Adj
open Finset

namespace Slice

open BigOperators

/-!
# Adjacency under `transformEdgeSet`

`transformEdgeSet I π` relabels endpoints by `π` and reverses the orientation of the edges with
both endpoints in `I`. Adjacency `adjacentIn` ignores orientation and labels, so it is unchanged by
the reversal (`adjacentIn_flipInside_iff`) and transported by the relabelling
(`adjacentIn_permuteLabeledEdgeSet_iff`): `x` and `y` are adjacent after the transform if and only
if `π⁻¹ x` and `π⁻¹ y` are adjacent before it (`adjacentIn_transformEdgeSet_iff`).
-/

section TransformAdj

variable {n : ℕ} [DecidableEq (Fin n)]

open scoped Classical

/-- Reversing the edges inside `I` does not change adjacency. -/
lemma adjacentIn_flipInside_iff
    (I : Finset (Fin n)) (E : Finset (LabeledEdge n)) (x y : Fin n) :
    adjacentIn (n := n) x y (E.image (flipInside (n := n) I)) ↔
      adjacentIn (n := n) x y E := by
  classical
  constructor
  · rintro ⟨e, he, hxy⟩
    rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
    -- `flipInside` is either `id` or `flipLabeledEdge`, which just swaps endpoints.
    by_cases h : e'.1.1 ∈ I ∧ e'.1.2 ∈ I
    · -- flipped
      have hflip : flipInside (n := n) I e' = flipLabeledEdge (n := n) e' :=
        flipInside_eq_flip_of_mem (n := n) (I := I) (e := e') h
      -- Swap the adjacency orientation back.
      rcases hxy with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
      · -- (src=x, tgt=y) after flip means (src=y, tgt=x) before flip
        refine ⟨e', he', Or.inr ?_⟩
        simpa [hflip, flipLabeledEdge] using And.intro hx2 hx1
      · refine ⟨e', he', Or.inl ?_⟩
        simpa [hflip, flipLabeledEdge] using And.intro hx2 hx1
    · -- unchanged
      have hid : flipInside (n := n) I e' = e' := flipInside_eq_self_of_not (n := n) (I := I) (e := e') h
      exact ⟨e', he', by simpa [hid] using hxy⟩
  · rintro ⟨e, he, hxy⟩
    refine ⟨flipInside (n := n) I e, ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨e, he, rfl⟩
    -- Forward direction: if we flipped, swap the orientation; otherwise keep it.
    by_cases h : e.1.1 ∈ I ∧ e.1.2 ∈ I
    · have hflip : flipInside (n := n) I e = flipLabeledEdge (n := n) e :=
        flipInside_eq_flip_of_mem (n := n) (I := I) (e := e) h
      rcases hxy with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
      · exact Or.inr (by simpa [hflip, flipLabeledEdge] using And.intro hx2 hx1)
      · exact Or.inl (by simpa [hflip, flipLabeledEdge] using And.intro hx2 hx1)
    · have hid : flipInside (n := n) I e = e :=
        flipInside_eq_self_of_not (n := n) (I := I) (e := e) h
      simpa [hid] using hxy

/-- `x` and `y` are adjacent in `permuteLabeledEdgeSet σ E` if and only if `σ⁻¹ x` and `σ⁻¹ y`
are adjacent in `E`. -/
lemma adjacentIn_permuteLabeledEdgeSet_iff
    (σ : Equiv.Perm (Fin n)) (E : Finset (LabeledEdge n)) (x y : Fin n) :
    adjacentIn (n := n) x y (permuteLabeledEdgeSet (n := n) σ E) ↔
      adjacentIn (n := n) (σ⁻¹ x) (σ⁻¹ y) E := by
  classical
  constructor
  · rintro ⟨e, he, hxy⟩
    rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
    rcases hxy with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
    · refine ⟨e', he', Or.inl ?_⟩
      have hx1' := congrArg (fun z => σ⁻¹ z) hx1
      have hx2' := congrArg (fun z => σ⁻¹ z) hx2
      simpa [permuteLabeledEdge] using And.intro hx1' hx2'
    · refine ⟨e', he', Or.inr ?_⟩
      have hx1' := congrArg (fun z => σ⁻¹ z) hx1
      have hx2' := congrArg (fun z => σ⁻¹ z) hx2
      simpa [permuteLabeledEdge] using And.intro hx1' hx2'
  · rintro ⟨e, he, hxy⟩
    refine ⟨permuteLabeledEdge (n := n) σ e, ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨e, he, rfl⟩
    rcases hxy with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
    · left
      have hx1' := congrArg (fun z => σ z) hx1
      have hx2' := congrArg (fun z => σ z) hx2
      simpa [permuteLabeledEdge] using And.intro hx1' hx2'
    · right
      have hx1' := congrArg (fun z => σ z) hx1
      have hx2' := congrArg (fun z => σ z) hx2
      simpa [permuteLabeledEdge] using And.intro hx1' hx2'

/-- `x` and `y` are adjacent in `transformEdgeSet I π E` if and only if `π⁻¹ x` and `π⁻¹ y`
are adjacent in `E`. -/
lemma adjacentIn_transformEdgeSet_iff
    (I : Finset (Fin n)) (π : Equiv.Perm (Fin n))
    (E : Finset (LabeledEdge n)) (x y : Fin n) :
    adjacentIn (n := n) x y (transformEdgeSet (n := n) I π E) ↔
      adjacentIn (n := n) (π⁻¹ x) (π⁻¹ y) E := by
  classical
  -- `transformEdge = flipInside I ∘ permuteLabeledEdge π`.
  -- First drop the `flipInside` (orientation doesn't matter), then pull back the permutation.
  have :
      adjacentIn (n := n) x y (transformEdgeSet (n := n) I π E) ↔
        adjacentIn (n := n) x y (permuteLabeledEdgeSet (n := n) π E) := by
    -- `simp [transformEdge]` does not unfold the *unapplied* `transformEdge I π`,
    -- so feed simp its η-expanded (definitional) form.
    have htr : transformEdge (n := n) I π =
        flipInside (n := n) I ∘ permuteLabeledEdge (n := n) π := rfl
    simpa [transformEdgeSet, htr, permuteLabeledEdgeSet, Finset.image_image] using
      (adjacentIn_flipInside_iff (n := n) (I := I) (E := E.image (permuteLabeledEdge (n := n) π))
        (x := x) (y := y))
  -- Finish by transporting adjacency through the permutation.
  simpa [this] using
    (adjacentIn_permuteLabeledEdgeSet_iff (n := n) (σ := π) (E := E) (x := x) (y := y))

end TransformAdj

end Slice
