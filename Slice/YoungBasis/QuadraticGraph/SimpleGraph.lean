import Mathlib.Combinatorics.SimpleGraph.Basic
import Slice.YoungBasis.QuadraticGraph.Adj
open Finset

namespace Slice

open BigOperators

/-!
# Quadratic-product graphs as simple graphs

The adjacency relation of the labelled edge set of a quadratic product, as a `SimpleGraph`. The
graph is loopless because each edge joins a vertex of `Aᵢ` to one of `Bᵢ`, and `Aᵢ`, `Bᵢ` are
disjoint.
-/

section SimpleGraph

variable {n : ℕ} [DecidableEq (Fin n)]

lemma labeledEdgeSet_fst_mem_left {A B : Finset (Fin n)} (hcard : A.card = B.card)
    {lab : EdgeLabel} {e : LabeledEdge n}
    (he : e ∈ labeledEdgeSet (n := n) A B hcard lab) :
    e.1.1 ∈ A := by
  classical
  rcases (mem_labeledEdgeSet_iff (n := n) (A := A) (B := B) hcard lab).1 he with ⟨i, rfl⟩
  exact Finset.orderEmbOfFin_mem (s := A) (h := rfl) i

lemma labeledEdgeSet_snd_mem_right {A B : Finset (Fin n)} (hcard : A.card = B.card)
    {lab : EdgeLabel} {e : LabeledEdge n}
    (he : e ∈ labeledEdgeSet (n := n) A B hcard lab) :
    e.1.2 ∈ B := by
  classical
  rcases (mem_labeledEdgeSet_iff (n := n) (A := A) (B := B) hcard lab).1 he with ⟨i, rfl⟩
  exact Finset.orderEmbOfFin_mem (s := B) (h := hcard.symm) i

lemma adjacentIn_quadratic_ne
    {A₁ B₁ A₂ B₂ : Finset (Fin n)}
    (hcard₁ : A₁.card = B₁.card) (hcard₂ : A₂.card = B₂.card)
    (hdisj₁ : Disjoint A₁ B₁) (hdisj₂ : Disjoint A₂ B₂) {x : Fin n} :
    ¬ adjacentIn (n := n) x x
        (quadraticEdgeSet (n := n) A₁ B₁ A₂ B₂ hcard₁ hcard₂) := by
  classical
  intro hx
  rcases hx with ⟨e, he, hxy⟩
  rcases hxy with hxy | hxy
  · -- edge (x,x)
    have hx1 : e ∈ labeledEdgeSet (n := n) A₁ B₁ hcard₁ EdgeLabel.first ∨
        e ∈ labeledEdgeSet (n := n) A₂ B₂ hcard₂ EdgeLabel.second := by
      simpa [quadraticEdgeSet] using (Finset.mem_union.mp he)
    rcases hx1 with he₁ | he₂
    · have hA : e.1.1 ∈ A₁ := labeledEdgeSet_fst_mem_left (n := n) (A := A₁) (B := B₁) hcard₁ he₁
      have hB : e.1.2 ∈ B₁ := labeledEdgeSet_snd_mem_right (n := n) (A := A₁) (B := B₁) hcard₁ he₁
      have hEq : e.1.1 = e.1.2 := by simp [hxy.1, hxy.2]
      have hA' : e.1.1 ∈ B₁ := by simpa [hEq] using hB
      exact (Finset.disjoint_left.mp hdisj₁) hA hA'
    · have hA : e.1.1 ∈ A₂ := labeledEdgeSet_fst_mem_left (n := n) (A := A₂) (B := B₂) hcard₂ he₂
      have hB : e.1.2 ∈ B₂ := labeledEdgeSet_snd_mem_right (n := n) (A := A₂) (B := B₂) hcard₂ he₂
      have hEq : e.1.1 = e.1.2 := by simp [hxy.1, hxy.2]
      have hA' : e.1.1 ∈ B₂ := by simpa [hEq] using hB
      exact (Finset.disjoint_left.mp hdisj₂) hA hA'
  · -- the same edge `(x,x)`, matched in the reversed orientation
    have hx1 : e ∈ labeledEdgeSet (n := n) A₁ B₁ hcard₁ EdgeLabel.first ∨
        e ∈ labeledEdgeSet (n := n) A₂ B₂ hcard₂ EdgeLabel.second := by
      simpa [quadraticEdgeSet] using (Finset.mem_union.mp he)
    rcases hx1 with he₁ | he₂
    · have hA : e.1.1 ∈ A₁ := labeledEdgeSet_fst_mem_left (n := n) (A := A₁) (B := B₁) hcard₁ he₁
      have hB : e.1.2 ∈ B₁ := labeledEdgeSet_snd_mem_right (n := n) (A := A₁) (B := B₁) hcard₁ he₁
      have hEq : e.1.1 = e.1.2 := by simp [hxy.1, hxy.2]
      have hA' : e.1.1 ∈ B₁ := by simpa [hEq] using hB
      exact (Finset.disjoint_left.mp hdisj₁) hA hA'
    · have hA : e.1.1 ∈ A₂ := labeledEdgeSet_fst_mem_left (n := n) (A := A₂) (B := B₂) hcard₂ he₂
      have hB : e.1.2 ∈ B₂ := labeledEdgeSet_snd_mem_right (n := n) (A := A₂) (B := B₂) hcard₂ he₂
      have hEq : e.1.1 = e.1.2 := by simp [hxy.1, hxy.2]
      have hA' : e.1.1 ∈ B₂ := by simpa [hEq] using hB
      exact (Finset.disjoint_left.mp hdisj₂) hA hA'

/-- The quadratic graph of `χ_{A₁,B₁} · χ_{A₂,B₂}`: two vertices are adjacent iff some edge of
`quadraticEdgeSet` joins them, in either direction. -/
noncomputable def quadraticGraph
    (A₁ B₁ A₂ B₂ : Finset (Fin n))
    (hcard₁ : A₁.card = B₁.card) (hcard₂ : A₂.card = B₂.card)
    (hdisj₁ : Disjoint A₁ B₁) (hdisj₂ : Disjoint A₂ B₂) :
    SimpleGraph (Fin n) :=
  { Adj := fun x y =>
      adjacentIn (n := n) x y
        (quadraticEdgeSet (n := n) A₁ B₁ A₂ B₂ hcard₁ hcard₂)
    symm := by
      -- The `symm` field has type `Std.Symm Adj`, a structure, so the relation's binders sit
      -- behind its constructor.
      constructor
      intro x y h
      exact (adjacentIn_symm (n := n) (x := x) (y := y)
        (E := quadraticEdgeSet (n := n) A₁ B₁ A₂ B₂ hcard₁ hcard₂)).1 h
    loopless := ⟨fun x =>
      adjacentIn_quadratic_ne (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂ (x := x)⟩ }

end SimpleGraph

end Slice
