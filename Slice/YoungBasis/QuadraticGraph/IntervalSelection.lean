import Slice.YoungBasis.QuadraticGraph.ChosenComponent
import Slice.YoungBasis.QuadraticGraph.DegreeSimple
import Slice.YoungBasis.QuadraticGraph.ChosenComponentDegree
open Finset

namespace Slice

open BigOperators

/-!
# Interval selection

Interval selection inside the chosen quadratic-graph component, following the Wimmer–Friedgut
proof.

The proof of Theorem 3.1 of Filmus, *Orthogonal basis for functions over a slice of the Boolean
hypercube* constructs a decreasing sequence of "intervals" inside a connected component, terminating
at an interval with an odd number of edges.

In our formalization we:
- represent an "interval" as a connected vertex finset `I` inside the chosen component;
- measure parity via `I.card` (for a path, `#edges = I.card - 1`);
- after removing the maximum vertex, pick the largest vertex of `I` reachable from an
  in-degree-one vertex, and pass to its connected component.

This file defines the objects of one selection step (`initialInterval`, `restrictGraph`,
`chosenMaxVertexIn`, `chosenComponentIn`); the sign-reversing involution is built in the
modules under `Slice.YoungBasis.Involution`.
-/

section IntervalSelection

variable {n : ℕ} [DecidableEq (Fin n)]

variable {A₁ B₁ A₂ B₂ : Finset (Fin n)}
variable (hcard₁ : A₁.card = B₁.card) (hcard₂ : A₂.card = B₂.card)
variable (hdisj₁ : Disjoint A₁ B₁) (hdisj₂ : Disjoint A₂ B₂)

/-- In a connected component, neighbors of a vertex stay in the component. -/
lemma mem_chosenComponent_of_adj
    (hBne : B₁ ≠ B₂) {x y : Fin n}
    (hx : x ∈ chosenComponent (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
      hcard₁ hcard₂ hdisj₁ hdisj₂ hBne)
    (hxy : (quadGraph (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
      hcard₁ hcard₂ hdisj₁ hdisj₂).Adj x y) :
    y ∈ chosenComponent (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
      hcard₁ hcard₂ hdisj₁ hdisj₂ hBne := by
  classical
  -- `y` is reachable from `x`, and `x` is reachable from the chosen max vertex, hence `y` too.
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
  have hyR :
      (quadGraph (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂).Reachable
          (chosenMaxVertex (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
            hcard₁ hcard₂ hdisj₁ hdisj₂ hBne)
          y := by
    -- a one-edge walk gives reachability
    exact hxR.trans ⟨SimpleGraph.Walk.cons hxy SimpleGraph.Walk.nil⟩
  exact (mem_componentFinset_iff (n := n)
    (G := quadGraph (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
      hcard₁ hcard₂ hdisj₁ hdisj₂)
    (v := chosenMaxVertex (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
      hcard₁ hcard₂ hdisj₁ hdisj₂ hBne)
    (x := y)).2 hyR

/-- Every vertex of the chosen component has exactly two neighbours. Since the quadratic graph
has maximum degree two, this says the component is a cycle; it decides whether the maximum vertex
is removed at the start. -/

def isCycleComponent (hBne : B₁ ≠ B₂) : Prop :=
  ∀ x ∈ chosenComponent (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
      hcard₁ hcard₂ hdisj₁ hdisj₂ hBne,
    (neighborsFinset (n := n)
        (quadGraph (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ hdisj₁ hdisj₂) x).card = 2

lemma card_neighbors_le_two (x : Fin n) :
    (neighborsFinset (n := n)
        (quadGraph (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ hdisj₁ hdisj₂) x).card ≤ 2 := by
  classical
  exact
    card_neighborsFinset_quadratic_le_two (n := n)
      (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
      hcard₁ hcard₂ hdisj₁ hdisj₂ x

-- `isCycleComponent` is a bounded quantifier over a classically-defined finset; keep the
-- `open scoped Classical` supplying its `Decidable` instance confined to this declaration.
open scoped Classical in
/-- The initial interval: the chosen component with its maximum vertex removed if the component
is a cycle (as in the Wimmer–Friedgut proof), and the whole component otherwise. -/
noncomputable def initialInterval (hBne : B₁ ≠ B₂) : Finset (Fin n) :=
  if _ : isCycleComponent (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂ hBne
  then
    (chosenComponent (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
      hcard₁ hcard₂ hdisj₁ hdisj₂ hBne).erase
        (chosenMaxVertex (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ hdisj₁ hdisj₂ hBne)
  else
    chosenComponent (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
      hcard₁ hcard₂ hdisj₁ hdisj₂ hBne

lemma initialInterval_subset_chosenComponent (hBne : B₁ ≠ B₂) :
    initialInterval (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂ hBne ⊆
      chosenComponent (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂ hBne := by
  classical
  by_cases hcyc :
      isCycleComponent (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂ hBne
  · simp [initialInterval, hcyc, Finset.erase_subset]
  · simp [initialInterval, hcyc]

lemma chosenMaxVertex_mem_initialInterval_of_not_cycle (hBne : B₁ ≠ B₂)
    (hcyc :
      ¬ isCycleComponent (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ hdisj₁ hdisj₂ hBne) :
    chosenMaxVertex (n := n)
        (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂ hBne ∈
      initialInterval (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂ hBne := by
  classical
  -- In the non-cycle case `initialInterval = chosenComponent`.
  simpa [initialInterval, hcyc] using
    (chosenMaxVertex_mem_chosenComponent (n := n)
      (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
      hcard₁ hcard₂ hdisj₁ hdisj₂ hBne)

/-!
## Subinterval selection inside a finite vertex set

A restricted simple graph (keeping only edges internal to a vertex finset) describes the connected
components left after removing a vertex.
-/

/-- The quadratic graph restricted to `I`: `x` and `y` are adjacent iff they are adjacent in the
quadratic graph and both lie in `I`. -/
noncomputable def restrictGraph (I : Finset (Fin n)) : SimpleGraph (Fin n) :=
  { Adj := fun x y =>
      (quadGraph (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂).Adj x y ∧ x ∈ I ∧ y ∈ I
    symm := by
      -- The `symm` field has type `Std.Symm Adj`, a structure; `constructor` opens it.
      constructor
      intro x y h
      refine ⟨?_, h.2.2, h.2.1⟩
      exact (quadGraph (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂).adj_symm h.1
    loopless := ⟨fun x h =>
      (quadGraph (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂).loopless.irrefl x h.1⟩ }

lemma adj_restrictGraph_iff {I : Finset (Fin n)} {x y : Fin n} :
    (restrictGraph (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂ I).Adj x y ↔
      (quadGraph (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ hdisj₁ hdisj₂).Adj x y ∧ x ∈ I ∧ y ∈ I := by
  rfl

/-- The in-degree-one vertices of the quadratic graph that lie in `I`. -/
noncomputable def inDegOneVerticesIn (I : Finset (Fin n)) : Finset (Fin n) :=
  I.filter fun x =>
    x ∈ inDegOneVertices (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂) hcard₁ hcard₂

lemma mem_inDegOneVerticesIn_iff {I : Finset (Fin n)} {x : Fin n} :
    x ∈ inDegOneVerticesIn (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ (I := I) ↔
      x ∈ I ∧
        x ∈ inDegOneVertices (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ := by
  classical
  simp [inDegOneVerticesIn]

-- `SimpleGraph.Reachable` has no `Decidable` instance; keep the `open scoped Classical`
-- supplying it confined to this declaration.
open scoped Classical in
/-- The vertices of `I` reachable, inside the graph restricted to `I`, from some in-degree-one
vertex of `I`. -/
noncomputable def eligibleVerticesIn (I : Finset (Fin n)) : Finset (Fin n) :=
  I.filter (fun x =>
    ∃ y : Fin n,
      y ∈ inDegOneVerticesIn (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
            hcard₁ hcard₂ (I := I) ∧
        (restrictGraph (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ hdisj₁ hdisj₂ I).Reachable y x)

lemma eligibleVerticesIn_nonempty_of_inDegOneVerticesIn_nonempty
    {I : Finset (Fin n)}
    (hI :
      (inDegOneVerticesIn (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ (I := I)).Nonempty) :
    (eligibleVerticesIn (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂ I).Nonempty := by
  classical
  rcases hI with ⟨y, hy⟩
  refine ⟨y, ?_⟩
  have hyI : y ∈ I :=
    (mem_inDegOneVerticesIn_iff (n := n) (A₁ := A₁) (B₁ := B₁)
      (A₂ := A₂) (B₂ := B₂) hcard₁ hcard₂ (I := I)).1 hy |>.1
  refine (Finset.mem_filter).2 ?_
  refine ⟨hyI, ?_⟩
  exact ⟨y, hy, SimpleGraph.Reachable.refl y⟩

/-- The largest vertex of `I` reachable (inside `I`) from an in-degree-one vertex of `I`. -/
noncomputable def chosenMaxVertexIn (I : Finset (Fin n))
    (hI :
      (inDegOneVerticesIn (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ (I := I)).Nonempty) : Fin n :=
  (eligibleVerticesIn (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
      hcard₁ hcard₂ hdisj₁ hdisj₂ I).max'
    (eligibleVerticesIn_nonempty_of_inDegOneVerticesIn_nonempty (n := n)
      (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
      hcard₁ hcard₂ hdisj₁ hdisj₂ (I := I) hI)

/-- The connected component of `chosenMaxVertexIn` in the graph restricted to `I`: the next
interval of the selection. -/
noncomputable def chosenComponentIn (I : Finset (Fin n))
    (hI :
      (inDegOneVerticesIn (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ (I := I)).Nonempty) : Finset (Fin n) :=
  componentFinset (n := n)
    (restrictGraph (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
      hcard₁ hcard₂ hdisj₁ hdisj₂ I)
    (chosenMaxVertexIn (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
      hcard₁ hcard₂ hdisj₁ hdisj₂ I hI)

end IntervalSelection

end Slice
