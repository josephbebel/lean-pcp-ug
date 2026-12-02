import Slice.YoungBasis.QuadraticGraph.InDegreeOne
import Slice.YoungBasis.QuadraticGraph.SimpleGraph
import Slice.YoungBasis.QuadraticGraph.Components
open Finset

namespace Slice

open BigOperators

/-!
# The chosen component

The component of the quadratic-product graph used in the proof of Theorem 3.1 of Filmus,
*Orthogonal basis for functions over a slice of the Boolean hypercube* (following Wimmer and
Friedgut). The proof chooses, among the connected components that contain a vertex of in-degree
one, the one with the largest vertex.

This file defines that component (`chosenComponent`) and its largest vertex
(`chosenMaxVertex`). The component is the input to the interval-reversal (matching) involution.
-/

section ChosenComponent

variable {n : ℕ} [DecidableEq (Fin n)]

/-!
We work with the quadratic graph coming from two matchings `(A₁,B₁)` and `(A₂,B₂)`.

The only hypotheses we use here are that both pairs are disjoint matchings and that `B₁ ≠ B₂`,
which implies the existence of at least one in-degree-one vertex.
-/

variable {A₁ B₁ A₂ B₂ : Finset (Fin n)}
variable (hcard₁ : A₁.card = B₁.card) (hcard₂ : A₂.card = B₂.card)
variable (hdisj₁ : Disjoint A₁ B₁) (hdisj₂ : Disjoint A₂ B₂)

/-- The quadratic-product graph of `(A₁, B₁)` and `(A₂, B₂)` (`quadraticGraph`). -/
noncomputable abbrev quadGraph : SimpleGraph (Fin n) :=
  quadraticGraph (n := n) A₁ B₁ A₂ B₂ hcard₁ hcard₂ hdisj₁ hdisj₂

/-- The vertices of in-degree one in the quadratic-product graph of `(A₁, B₁)` and
`(A₂, B₂)`. -/
noncomputable abbrev inDegOneVertices : Finset (Fin n) :=
  inDegOneSet (n := n)
    (labeledEdgeSet (n := n) A₁ B₁ hcard₁ EdgeLabel.first)
    (labeledEdgeSet (n := n) A₂ B₂ hcard₂ EdgeLabel.second)

open scoped Classical in
-- `SimpleGraph.Reachable` has no `Decidable` instance, so this filter needs classical
-- decidability; keep the `open scoped Classical` confined to this declaration.
/-- Vertices lying in a component that contains some `inDegOne` vertex. -/
noncomputable def eligibleVertices : Finset (Fin n) :=
  (Finset.univ : Finset (Fin n)).filter (fun x =>
    ∃ y : Fin n, y ∈ inDegOneVertices (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ ∧
      (quadGraph (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ hdisj₁ hdisj₂).Reachable y x)

lemma mem_eligibleVertices_iff {x : Fin n} :
    x ∈ eligibleVertices (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂ ↔
      ∃ y : Fin n,
        y ∈ inDegOneVertices (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
              hcard₁ hcard₂ ∧
          (quadGraph (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
              hcard₁ hcard₂ hdisj₁ hdisj₂).Reachable y x := by
  classical
  simp [eligibleVertices]

lemma eligibleVertices_nonempty_of_Bne (hBne : B₁ ≠ B₂) :
    (eligibleVertices (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂).Nonempty := by
  classical
  have hIn :
      (inDegOneVertices (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂).Nonempty :=
    inDegOneSet_nonempty_of_ne (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
      hcard₁ hcard₂ hBne
  rcases hIn with ⟨y, hy⟩
  refine ⟨y, ?_⟩
  -- `y` is reachable from itself.
  refine (mem_eligibleVertices_iff (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
    hcard₁ hcard₂ hdisj₁ hdisj₂).2 ?_
  exact ⟨y, hy, SimpleGraph.Reachable.refl y⟩

/-- The largest vertex lying in a component that contains an `inDegOne` vertex; it is the
maximum of the chosen component. -/
noncomputable def chosenMaxVertex (hBne : B₁ ≠ B₂) : Fin n :=
  (eligibleVertices (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
      hcard₁ hcard₂ hdisj₁ hdisj₂).max'
    (eligibleVertices_nonempty_of_Bne (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
      hcard₁ hcard₂ hdisj₁ hdisj₂ hBne)

lemma chosenMaxVertex_mem_eligible (hBne : B₁ ≠ B₂) :
    chosenMaxVertex (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂ hBne ∈
      eligibleVertices (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂ := by
  classical
  simpa [chosenMaxVertex] using
    Finset.max'_mem
      (eligibleVertices (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂)
      (eligibleVertices_nonempty_of_Bne (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂ hBne)

lemma le_chosenMaxVertex_of_mem_eligible (hBne : B₁ ≠ B₂) {x : Fin n}
    (hx :
      x ∈ eligibleVertices (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂) :
    x ≤ chosenMaxVertex (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂ hBne := by
  classical
  simpa [chosenMaxVertex] using
    Finset.le_max'
      (eligibleVertices (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂)
      x
      (by
        exact hx)

/-- The connected component (as a finset) containing `chosenMaxVertex`. -/
noncomputable def chosenComponent (hBne : B₁ ≠ B₂) : Finset (Fin n) :=
  componentFinset (n := n)
    (quadGraph (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
      hcard₁ hcard₂ hdisj₁ hdisj₂)
    (chosenMaxVertex (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
      hcard₁ hcard₂ hdisj₁ hdisj₂ hBne)

lemma chosenMaxVertex_mem_chosenComponent (hBne : B₁ ≠ B₂) :
    chosenMaxVertex (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂ hBne ∈
      chosenComponent (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂ hBne := by
  classical
  simp [chosenComponent, mem_componentFinset_iff]

/-- The chosen component contains a vertex of in-degree one. -/
lemma chosenComponent_has_inDegOneVertex (hBne : B₁ ≠ B₂) :
    ∃ y : Fin n,
      y ∈ inDegOneVertices (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ ∧
        y ∈ chosenComponent (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ hdisj₁ hdisj₂ hBne := by
  classical
  -- Unpack the definition of `eligibleVertices` at the chosen max vertex.
  have hmem :
      chosenMaxVertex (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ hdisj₁ hdisj₂ hBne ∈
        eligibleVertices (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ hdisj₁ hdisj₂ :=
    chosenMaxVertex_mem_eligible (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
      hcard₁ hcard₂ hdisj₁ hdisj₂ hBne
  rcases (mem_eligibleVertices_iff (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
      hcard₁ hcard₂ hdisj₁ hdisj₂).1 hmem with ⟨y, hyIn, hyReach⟩
  refine ⟨y, hyIn, ?_⟩
  -- `y` is reachable to the chosen max vertex, so it lies in the same component.
  have : (quadGraph (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂).Reachable
        (chosenMaxVertex (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ hdisj₁ hdisj₂ hBne)
        y :=
    hyReach.symm
  exact (mem_componentFinset_iff (n := n)
    (G := quadGraph (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
      hcard₁ hcard₂ hdisj₁ hdisj₂)
    (v := chosenMaxVertex (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
      hcard₁ hcard₂ hdisj₁ hdisj₂ hBne)
    (x := y)).2 this

/-- Every vertex of the chosen component is at most `chosenMaxVertex`. -/
lemma le_chosenMaxVertex_of_mem_chosenComponent (hBne : B₁ ≠ B₂) {x : Fin n}
    (hx :
      x ∈ chosenComponent (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂ hBne) :
    x ≤ chosenMaxVertex (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂ hBne := by
  classical
  -- Since every vertex in the chosen component is eligible (reachable from an inDegOne vertex in
  -- that component), it is bounded by the max of `eligibleVertices`.
  rcases chosenComponent_has_inDegOneVertex (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
      hcard₁ hcard₂ hdisj₁ hdisj₂ hBne with ⟨y, hyIn, hyC⟩
  have hyReach :
      (quadGraph (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂).Reachable y x := by
    -- Both `y` and `x` are in the same component.
    have hyR :
        (quadGraph (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ hdisj₁ hdisj₂).Reachable
            (chosenMaxVertex (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
              hcard₁ hcard₂ hdisj₁ hdisj₂ hBne)
            y :=
      (mem_componentFinset_iff (n := n)
        (G := quadGraph (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ hdisj₁ hdisj₂)
        (v := chosenMaxVertex (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ hdisj₁ hdisj₂ hBne)
        (x := y)).1 hyC
    have hxR :
        (quadGraph (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ hdisj₁ hdisj₂).Reachable
            (chosenMaxVertex (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
              hcard₁ hcard₂ hdisj₁ hdisj₂ hBne)
            x :=
      (mem_componentFinset_iff (n := n)
        (G := quadGraph (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ hdisj₁ hdisj₂)
        (v := chosenMaxVertex (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ hdisj₁ hdisj₂ hBne)
        (x := x)).1 hx
    exact hyR.symm.trans hxR
  have hxEligible :
      x ∈ eligibleVertices (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂ := by
    exact (mem_eligibleVertices_iff (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
      hcard₁ hcard₂ hdisj₁ hdisj₂).2 ⟨y, hyIn, hyReach⟩
  exact le_chosenMaxVertex_of_mem_eligible (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
    hcard₁ hcard₂ hdisj₁ hdisj₂ hBne hxEligible

end ChosenComponent

end Slice
