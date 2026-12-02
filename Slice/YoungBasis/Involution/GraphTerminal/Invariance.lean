import Slice.YoungBasis.Involution.GraphTerminal.Transform
import Slice.YoungBasis.Involution.Transform.Adj
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
open Finset

namespace Slice

open BigOperators

/-!
# Graph invariance of the reversal transform

Invariance lemmas for the terminal-interval reversal transform of the matching
involution (an argument Filmus attributes to Wimmer and Friedgut).

The invariance statement in the proof of Theorem 3.1 of Filmus, *Orthogonal basis for functions over
a slice of the Boolean hypercube* is: when we build `G^r` by detaching a terminal interval,
reversing it, and reattaching, then running the same construction on `G^r` yields the same interval
sequence.

This file records the basic graph isomorphism facts: `transformEdgeSet I π` transports the
underlying undirected adjacency, reachability and connected components by `π`.
-/

namespace GraphTerminal

section

variable {n : ℕ} [DecidableEq (Fin n)]

open scoped Classical

/-! ### `quadGraph` transport under `transformEdgeSet` -/

lemma adj_quadGraph_transformEdgeSet_iff
    (I : Finset (Fin n)) (π : Equiv.Perm (Fin n))
    (E : Finset (LabeledEdge n)) (x y : Fin n) :
    (quadGraph (n := n) (transformEdgeSet (n := n) I π E)).Adj x y ↔
      (quadGraph (n := n) E).Adj (π⁻¹ x) (π⁻¹ y) := by
  classical
  -- expand `quadGraph` and use `adjacentIn_transformEdgeSet_iff` for the adjacency part.
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro hEq
      apply h.1
      -- `π` is injective.
      simpa using congrArg π hEq
    · -- transport the undirected adjacency
      have : adjacentIn (n := n) x y (transformEdgeSet (n := n) I π E) :=
        h.2
      -- pull back along `π⁻¹`
      simpa using (adjacentIn_transformEdgeSet_iff (n := n) (I := I) (π := π) (E := E)
        (x := x) (y := y)).1 this
  · intro h
    refine ⟨?_, ?_⟩
    · intro hEq
      apply h.1
      -- apply `π⁻¹` to `x=y` and use injectivity
      have := congrArg (fun z => π⁻¹ z) hEq
      simpa using this
    · -- push forward adjacency
      have : adjacentIn (n := n) (π⁻¹ x) (π⁻¹ y) E := h.2
      -- transport by `π`
      simpa using (adjacentIn_transformEdgeSet_iff (n := n) (I := I) (π := π) (E := E)
        (x := x) (y := y)).2 this

/-- As an undirected graph, `quadGraph (transformEdgeSet I π E)` is isomorphic to `quadGraph E`
via the vertex permutation `π`. -/
noncomputable def quadGraphIso_transformEdgeSet
    (I : Finset (Fin n)) (π : Equiv.Perm (Fin n))
    (E : Finset (LabeledEdge n)) :
    quadGraph (n := n) E ≃g quadGraph (n := n) (transformEdgeSet (n := n) I π E) :=
  { toEquiv := π
    map_rel_iff' := by
      intro x y
      -- Use the transport lemma specialized to `x := π x`, `y := π y`.
      simpa using
        (adj_quadGraph_transformEdgeSet_iff (n := n) (I := I) (π := π) (E := E)
          (x := (π x)) (y := (π y))) }

lemma reachable_quadGraph_transformEdgeSet_iff
    (I : Finset (Fin n)) (π : Equiv.Perm (Fin n))
    (E : Finset (LabeledEdge n)) (x y : Fin n) :
    (quadGraph (n := n) (transformEdgeSet (n := n) I π E)).Reachable x y ↔
      (quadGraph (n := n) E).Reachable (π⁻¹ x) (π⁻¹ y) := by
  classical
  -- Apply reachability invariance under the graph isomorphism induced by `π`.
  simpa [quadGraphIso_transformEdgeSet] using
    (SimpleGraph.Iso.reachable_iff
      (φ := quadGraphIso_transformEdgeSet (n := n) (I := I) (π := π) (E := E))
      (u := (π⁻¹ x)) (v := (π⁻¹ y)))

/-- The component of `x` after the transform is the image under `π` of the component of `π⁻¹ x`
before it. -/
lemma componentFinset_transformEdgeSet_eq_image_componentFinset
    (I : Finset (Fin n)) (π : Equiv.Perm (Fin n))
    (E : Finset (LabeledEdge n)) (x : Fin n) :
    componentFinset (n := n) (quadGraph (n := n) (transformEdgeSet (n := n) I π E)) x =
      (componentFinset (n := n) (quadGraph (n := n) E) (π⁻¹ x)).image π := by
  classical
  apply Finset.ext
  intro y
  constructor
  · intro hy
    -- `y` is reachable from `x` in the transformed graph; pull back by `π⁻¹`.
    have hR :
        (quadGraph (n := n) E).Reachable (π⁻¹ x) (π⁻¹ y) := by
      have :=
        (reachable_quadGraph_transformEdgeSet_iff (n := n) (I := I) (π := π) (E := E)
          (x := x) (y := y)).1
      exact this ((mem_componentFinset_iff (n := n)
        (G := quadGraph (n := n) (transformEdgeSet (n := n) I π E))
        (v := x) (x := y)).1 hy)
    refine Finset.mem_image.mpr ?_
    refine ⟨π⁻¹ y, ?_, by simp⟩
    exact (mem_componentFinset_iff (n := n) (G := quadGraph (n := n) E)
      (v := π⁻¹ x) (x := π⁻¹ y)).2 hR
  · intro hy
    rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
    -- Push forward reachability along `π`.
    have hR :
        (quadGraph (n := n) (transformEdgeSet (n := n) I π E)).Reachable x (π z) := by
      have hEz :
          (quadGraph (n := n) E).Reachable (π⁻¹ x) z :=
        (mem_componentFinset_iff (n := n) (G := quadGraph (n := n) E)
          (v := π⁻¹ x) (x := z)).1 hz
      -- Convert to reachability in the transformed graph and simplify `π⁻¹ (π z) = z`.
      have h :=
        (reachable_quadGraph_transformEdgeSet_iff (n := n) (I := I) (π := π) (E := E)
          (x := x) (y := (π z))).2
      have hEz' :
          (quadGraph (n := n) E).Reachable (π⁻¹ x) (π⁻¹ (π z)) := by
        simpa using hEz
      simpa using h hEz'
    exact (mem_componentFinset_iff (n := n)
      (G := quadGraph (n := n) (transformEdgeSet (n := n) I π E))
      (v := x) (x := π z)).2 hR

end

end GraphTerminal

end Slice
