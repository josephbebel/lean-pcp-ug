import Slice.YoungBasis.QuadraticGraph.Labels
open Finset

namespace Slice

open BigOperators

/-!
# Adjacency in quadratic-product graphs

The undirected adjacency relation of a set of labelled edges, obtained by forgetting labels and
orientations.
-/

section Adj

variable {n : ℕ} [DecidableEq (Fin n)]

/-- `x` and `y` are adjacent in `E` if some labelled edge of `E` joins them, in either
orientation and with any label. -/
def adjacentIn (x y : Fin n) (E : Finset (LabeledEdge n)) : Prop :=
  ∃ e ∈ E, (e.1.1 = x ∧ e.1.2 = y) ∨ (e.1.1 = y ∧ e.1.2 = x)

omit [DecidableEq (Fin n)] in
lemma adjacentIn_symm {x y : Fin n} {E : Finset (LabeledEdge n)} :
    adjacentIn (n := n) x y E ↔ adjacentIn (n := n) y x E := by
  constructor <;> intro h
  · rcases h with ⟨e, he, hxy⟩
    refine ⟨e, he, ?_⟩
    rcases hxy with hxy | hxy
    · exact Or.inr hxy
    · exact Or.inl hxy
  · rcases h with ⟨e, he, hxy⟩
    refine ⟨e, he, ?_⟩
    rcases hxy with hxy | hxy
    · exact Or.inr hxy
    · exact Or.inl hxy

omit [DecidableEq (Fin n)] in
lemma adjacentIn_of_edge_left {x y : Fin n} {E : Finset (LabeledEdge n)}
    {lab : EdgeLabel} (he : ((x, y), lab) ∈ E) :
    adjacentIn (n := n) x y E := by
  exact ⟨((x, y), lab), he, Or.inl ⟨rfl, rfl⟩⟩

omit [DecidableEq (Fin n)] in
lemma adjacentIn_of_edge_right {x y : Fin n} {E : Finset (LabeledEdge n)}
    {lab : EdgeLabel} (he : ((y, x), lab) ∈ E) :
    adjacentIn (n := n) x y E := by
  exact ⟨((y, x), lab), he, Or.inr ⟨rfl, rfl⟩⟩

end Adj

end Slice
