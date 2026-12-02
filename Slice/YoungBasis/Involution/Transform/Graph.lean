import Slice.YoungBasis.Involution.Interval
import Slice.YoungBasis.Involution.SignFlip
import Slice.YoungBasis.QuadraticGraph.Labels
open Finset

namespace Slice

open BigOperators

/-!
# The detach/reverse/reattach transform

The combinatorial core of the sign-reversing involution on quadratic products in the proof of
orthogonality of the Young basis (Filmus, *Orthogonal basis for functions over a slice of the
Boolean hypercube*, Theorem 3.1). Given a vertex set `I` and a permutation `π` preserving `I`,
`transformEdgeSet I π` transforms a labelled edge set by applying `π` to the endpoints and then
reversing exactly the edges with both endpoints in `I`.

When `π` is an involution preserving `I`, the transform is injective on edges, preserves the
number of edges and is an involution on edge sets (`transformEdgeSet_involutive`); it never
changes labels (`transformEdge_label`). The reversal `reverseOnSet I` maps `I` to itself
(`mem_iff_reverseOnSet_mem`).

`Slice.YoungBasis.Involution.Terminal.Transform` specializes `I` and `π` to the terminal interval
and its reversal permutation from `Slice.YoungBasis.Involution.Interval`.
-/

section EdgeSetTransform

variable {n : ℕ} [DecidableEq (Fin n)]

open scoped Classical

lemma reverseOnSet_mem_of_mem {I : Finset (Fin n)} {x : Fin n} (hx : x ∈ I) :
    reverseOnSet (n := n) I x ∈ I := by
  classical
  simp [reverseOnSet, hx, Finset.orderEmbOfFin_mem]

/-- `reverseOnSet I` maps `I` onto itself: `x ∈ I ↔ reverseOnSet I x ∈ I`. -/
lemma mem_iff_reverseOnSet_mem {I : Finset (Fin n)} {x : Fin n} :
    x ∈ I ↔ reverseOnSet (n := n) I x ∈ I := by
  classical
  constructor
  · intro hx
    exact reverseOnSet_mem_of_mem (n := n) (I := I) hx
  · intro hx
    -- Apply the involution; `reverseOnSet I` maps `I` to itself.
    have hx' : reverseOnSet (n := n) I (reverseOnSet (n := n) I x) ∈ I :=
      reverseOnSet_mem_of_mem (n := n) (I := I) hx
    have hinv : Function.Involutive (reverseOnSet (n := n) I) :=
      reverseOnSet_involutive (n := n) (I := I)
    simpa [hinv x] using hx'

/-- The image of a finset of labelled edges under `transformEdge I π`. -/
noncomputable def transformEdgeSet (I : Finset (Fin n)) (π : Equiv.Perm (Fin n))
    (E : Finset (LabeledEdge n)) : Finset (LabeledEdge n) :=
  E.image (transformEdge (n := n) I π)

@[simp] lemma mem_transformEdgeSet_iff {I : Finset (Fin n)} {π : Equiv.Perm (Fin n)}
    {E : Finset (LabeledEdge n)} {e : LabeledEdge n} :
    e ∈ transformEdgeSet (n := n) I π E ↔
      ∃ e' ∈ E, transformEdge (n := n) I π e' = e := by
  classical
  simp [transformEdgeSet]

lemma transformEdge_injective
    (I : Finset (Fin n)) (π : Equiv.Perm (Fin n))
    (hπ : Function.Involutive π)
    (hπI : ∀ x, x ∈ I ↔ π x ∈ I) :
    Function.Injective (transformEdge (n := n) I π) := by
  intro e₁ e₂ h
  have hinv : Function.Involutive (transformEdge (n := n) I π) :=
    transformEdge_involutive (n := n) (I := I) (π := π) hπ hπI
  have := congrArg (transformEdge (n := n) I π) h
  simpa [hinv e₁, hinv e₂] using this

/-- When `π` is an involution preserving `I`, `transformEdgeSet I π` preserves the number of
edges. -/
lemma transformEdgeSet_card_eq
    (I : Finset (Fin n)) (π : Equiv.Perm (Fin n))
    (hπ : Function.Involutive π)
    (hπI : ∀ x, x ∈ I ↔ π x ∈ I)
    (E : Finset (LabeledEdge n)) :
    (transformEdgeSet (n := n) I π E).card = E.card := by
  classical
  simpa [transformEdgeSet] using
    (Finset.card_image_of_injective (s := E) (f := transformEdge (n := n) I π)
      (transformEdge_injective (n := n) (I := I) (π := π) hπ hπI))

/-- When `π` is an involution preserving `I`, `transformEdgeSet I π` is an involution. -/
lemma transformEdgeSet_involutive
    (I : Finset (Fin n)) (π : Equiv.Perm (Fin n))
    (hπ : Function.Involutive π)
    (hπI : ∀ x, x ∈ I ↔ π x ∈ I) :
    Function.Involutive (transformEdgeSet (n := n) I π) := by
  classical
  intro E
  apply Finset.ext
  intro e
  constructor
  · intro he
    rcases (Finset.mem_image).1 he with ⟨e', he', rfl⟩
    rcases (Finset.mem_image).1 he' with ⟨e'', he'', rfl⟩
    have hinv : Function.Involutive (transformEdge (n := n) I π) :=
      transformEdge_involutive (n := n) (I := I) (π := π) hπ hπI
    simpa [transformEdgeSet, hinv e''] using he''
  · intro he
    refine Finset.mem_image.2 ?_
    -- Use `e` as the preimage; involutivity gives `transformEdge (transformEdge e) = e`.
    have hinv : Function.Involutive (transformEdge (n := n) I π) :=
      transformEdge_involutive (n := n) (I := I) (π := π) hπ hπI
    refine ⟨transformEdge (n := n) I π e, ?_, by simp [hinv e]⟩
    refine Finset.mem_image.2 ?_
    exact ⟨e, he, rfl⟩

lemma transformEdge_label (I : Finset (Fin n)) (π : Equiv.Perm (Fin n)) (e : LabeledEdge n) :
    (transformEdge (n := n) I π e).2 = e.2 := by
  classical
  -- The transform never touches the label component.
  unfold transformEdge flipInside permuteLabeledEdge flipLabeledEdge
  by_cases h : π e.1.1 ∈ I ∧ π e.1.2 ∈ I <;> simp [h]

end EdgeSetTransform

end Slice
