import Slice.YoungBasis.QuadraticGraph.Adj
import Slice.YoungBasis.QuadraticGraph.Components
import Slice.YoungBasis.QuadraticGraph.DegreeSimple
import Slice.YoungBasis.QuadraticGraph.InDegreeOne
import Slice.YoungBasis.QuadraticGraph.InOut
open Finset

namespace Slice

open BigOperators

/-!
# Terminal-interval recursion on labelled edge sets

This file defines the terminal interval of the interval-reversal involution directly from a
labelled directed edge set `E : Finset (LabeledEdge n)`, rather than from the finset data
`(A₁,B₁),(A₂,B₂)` of a quadratic product.

In the proof of Theorem 3.1 of Filmus, *Orthogonal basis for functions over a slice of the Boolean
hypercube*, the sign-reversing involution is defined on *quadratic products* `χ_{A₁,B₁} χ_{A₂,B₂}`
where `A₁,A₂` are sequences (not necessarily increasing). Graphically, the involution is performed
on the directed labelled graph and then one "reads off" the new quadratic product from the
transformed graph. The recursion is therefore stated purely at the edge-set level:

* `chosenComponent`: the component of the underlying undirected graph `quadGraph E` whose
  largest vertex is maximal among components containing an in-degree-one vertex;
* `initialInterval`: that component, minus its largest vertex if it is a cycle;
* `stepInterval`: one step shrinking an odd interval;
* `terminalInterval`: the result of iterating `stepInterval` until the cardinality is even.
-/

namespace GraphTerminal

section

variable {n : ℕ} [DecidableEq (Fin n)]

open scoped Classical

/-! ### Label splitting and in-degree-one vertices -/

/-- The edges of `E` carrying the label `EdgeLabel.first`. -/
def firstEdges (E : Finset (LabeledEdge n)) : Finset (LabeledEdge n) :=
  E.filter (fun e => e.2 = EdgeLabel.first)

/-- The edges of `E` carrying the label `EdgeLabel.second`. -/
def secondEdges (E : Finset (LabeledEdge n)) : Finset (LabeledEdge n) :=
  E.filter (fun e => e.2 = EdgeLabel.second)

omit [DecidableEq (Fin n)] in
lemma mem_firstEdges_iff {E : Finset (LabeledEdge n)} {e : LabeledEdge n} :
    e ∈ firstEdges (n := n) E ↔ e ∈ E ∧ e.2 = EdgeLabel.first := by
  classical
  simp [firstEdges]

omit [DecidableEq (Fin n)] in
lemma mem_secondEdges_iff {E : Finset (LabeledEdge n)} {e : LabeledEdge n} :
    e ∈ secondEdges (n := n) E ↔ e ∈ E ∧ e.2 = EdgeLabel.second := by
  classical
  simp [secondEdges]

/-- `x` is the head of an edge of exactly one of the two labels of `E` (the in-degree-one
condition `inDegOne` applied to `firstEdges E` and `secondEdges E`). -/
def inDegOneVertex (E : Finset (LabeledEdge n)) (x : Fin n) : Prop :=
  inDegOne (n := n) x (firstEdges (n := n) E) (secondEdges (n := n) E)

/-- The set of vertices satisfying `inDegOneVertex E`. -/
noncomputable def inDegOneVertices (E : Finset (LabeledEdge n)) : Finset (Fin n) :=
  (Finset.univ.filter fun x => inDegOneVertex (n := n) E x)

omit [DecidableEq (Fin n)] in
lemma mem_inDegOneVertices_iff {E : Finset (LabeledEdge n)} {x : Fin n} :
    x ∈ inDegOneVertices (n := n) E ↔ inDegOneVertex (n := n) E x := by
  classical
  simp [inDegOneVertices]

/-- The in-degree-one vertices of `E` lying in `I`. -/
noncomputable def inDegOneVerticesIn (E : Finset (LabeledEdge n)) (I : Finset (Fin n)) : Finset (Fin n) :=
  I.filter fun x => x ∈ inDegOneVertices (n := n) E

lemma mem_inDegOneVerticesIn_iff {E : Finset (LabeledEdge n)} {I : Finset (Fin n)} {x : Fin n} :
    x ∈ inDegOneVerticesIn (n := n) E I ↔ x ∈ I ∧ x ∈ inDegOneVertices (n := n) E := by
  classical
  simp [inDegOneVerticesIn]

/-! ### Underlying undirected graph -/

/-- The underlying undirected simple graph of `E`: distinct `x, y` are adjacent when some edge of
`E` (of either label and either direction) joins them. -/
noncomputable def quadGraph (E : Finset (LabeledEdge n)) : SimpleGraph (Fin n) :=
  { Adj := fun x y => x ≠ y ∧ adjacentIn (n := n) x y E
    symm := by
      -- The `symm` field has type `Std.Symm Adj`, a structure; `constructor` opens it.
      constructor
      intro x y h
      refine ⟨Ne.symm h.1, ?_⟩
      simpa [adjacentIn_symm (n := n) (x := x) (y := y) (E := E)] using h.2
    loopless := ⟨fun x h => h.1 rfl⟩ }

omit [DecidableEq (Fin n)] in
lemma adj_quadGraph_iff {E : Finset (LabeledEdge n)} {x y : Fin n} :
    (quadGraph (n := n) E).Adj x y ↔ x ≠ y ∧ adjacentIn (n := n) x y E := by
  rfl

/-! ### Choose the component containing an in-degree-one vertex -/

/-- The vertices reachable in `quadGraph E` from some in-degree-one vertex, i.e. the union of the
components that contain an in-degree-one vertex. -/
noncomputable def eligibleVertices (E : Finset (LabeledEdge n)) : Finset (Fin n) :=
  (Finset.univ.filter fun x =>
    ∃ y : Fin n, y ∈ inDegOneVertices (n := n) E ∧ (quadGraph (n := n) E).Reachable y x)

lemma mem_eligibleVertices_iff {E : Finset (LabeledEdge n)} {x : Fin n} :
    x ∈ eligibleVertices (n := n) E ↔
      ∃ y : Fin n, y ∈ inDegOneVertices (n := n) E ∧ (quadGraph (n := n) E).Reachable y x := by
  classical
  simp [eligibleVertices]

/-- The largest eligible vertex (see `eligibleVertices`); it exists when `E` has an in-degree-one
vertex. -/
noncomputable def chosenMaxVertex (E : Finset (LabeledEdge n))
    (hE : (inDegOneVertices (n := n) E).Nonempty) : Fin n :=
  (eligibleVertices (n := n) E).max' (by
    classical
    -- An in-degree-one vertex is eligible (reachable from itself).
    rcases hE with ⟨y, hy⟩
    refine ⟨y, ?_⟩
    refine (mem_eligibleVertices_iff (n := n) (E := E) (x := y)).2 ?_
    exact ⟨y, hy, SimpleGraph.Reachable.refl y⟩)

lemma chosenMaxVertex_mem_eligible (E : Finset (LabeledEdge n))
    (hE : (inDegOneVertices (n := n) E).Nonempty) :
    chosenMaxVertex (n := n) E hE ∈ eligibleVertices (n := n) E := by
  classical
  simpa [chosenMaxVertex] using
    Finset.max'_mem (eligibleVertices (n := n) E) _

/-- The connected component of `quadGraph E` containing `chosenMaxVertex E hE`. -/
noncomputable def chosenComponent (E : Finset (LabeledEdge n))
    (hE : (inDegOneVertices (n := n) E).Nonempty) : Finset (Fin n) :=
  componentFinset (n := n) (quadGraph (n := n) E) (chosenMaxVertex (n := n) E hE)

lemma chosenMaxVertex_mem_chosenComponent (E : Finset (LabeledEdge n))
    (hE : (inDegOneVertices (n := n) E).Nonempty) :
    chosenMaxVertex (n := n) E hE ∈ chosenComponent (n := n) E hE := by
  classical
  simp [chosenComponent, mem_componentFinset_iff]

/-! ### Initial interval and Wimmer step -/

/-- Every vertex of the chosen component has exactly two neighbours in `quadGraph E`, i.e. the
component is a cycle. -/
def isCycleComponent (E : Finset (LabeledEdge n))
    (hE : (inDegOneVertices (n := n) E).Nonempty) : Prop :=
  ∀ x ∈ chosenComponent (n := n) E hE,
    (neighborsFinset (n := n) (quadGraph (n := n) E) x).card = 2

/-- The starting interval of the recursion: the chosen component, with its largest vertex removed
when the component is a cycle. -/
noncomputable def initialInterval (E : Finset (LabeledEdge n))
    (hE : (inDegOneVertices (n := n) E).Nonempty) : Finset (Fin n) :=
    if isCycleComponent (n := n) E hE then
    (chosenComponent (n := n) E hE).erase (chosenMaxVertex (n := n) E hE)
  else
    chosenComponent (n := n) E hE

/-- The subgraph of `quadGraph E` keeping only the edges with both endpoints in `I`. Taking a
connected component of this graph selects a subinterval of `I`. -/
noncomputable def restrictGraph (E : Finset (LabeledEdge n)) (I : Finset (Fin n)) :
    SimpleGraph (Fin n) :=
  { Adj := fun x y => (quadGraph (n := n) E).Adj x y ∧ x ∈ I ∧ y ∈ I
    symm := by
      -- The `symm` field has type `Std.Symm Adj`, a structure; `constructor` opens it.
      constructor
      intro x y h
      refine ⟨(quadGraph (n := n) E).adj_symm h.1, h.2.2, h.2.1⟩
    loopless := ⟨fun x h =>
      (quadGraph (n := n) E).loopless.irrefl x h.1⟩ }

omit [DecidableEq (Fin n)] in
lemma adj_restrictGraph_iff {E : Finset (LabeledEdge n)} {I : Finset (Fin n)} {x y : Fin n} :
    (restrictGraph (n := n) E I).Adj x y ↔ (quadGraph (n := n) E).Adj x y ∧ x ∈ I ∧ y ∈ I := by
  rfl

/-- The neighbours of `x` in `quadGraph E` that lie in `I`. -/
noncomputable def neighborsIn (E : Finset (LabeledEdge n)) (I : Finset (Fin n)) (x : Fin n) :
    Finset (Fin n) :=
  (neighborsFinset (n := n) (quadGraph (n := n) E) x) ∩ I

lemma neighborsIn_subset (E : Finset (LabeledEdge n)) (I : Finset (Fin n)) (x : Fin n) :
    neighborsIn (n := n) E I x ⊆ I := by
  intro y hy
  exact (Finset.mem_inter.mp hy).2

/-- The largest element of a nonempty vertex set. -/
noncomputable def maxVertex (I : Finset (Fin n)) (hI : I.Nonempty) : Fin n :=
  I.max' hI

/-- One step of the interval recursion. Let `M` be the largest vertex of `I` and `I' = I \ {M}`.
If `M` has no neighbour in `I`, the result is `I'`. Otherwise let `u` be the largest neighbour and
`J` the component of `u` in `restrictGraph E I'`; if there is no second neighbour the result is `J`.
If there is one, with largest such `v` and component `K`, the result is whichever of `J`, `K`
contains an in-degree-one vertex, and when both or neither do, the one with the larger maximum
(`K` on ties). -/
noncomputable def stepInterval (E : Finset (LabeledEdge n)) (I : Finset (Fin n)) (hI : I.Nonempty) :
    Finset (Fin n) :=
  by
    classical
    let M : Fin n := maxVertex (n := n) (I := I) hI
    let I' : Finset (Fin n) := I.erase M
    let N : Finset (Fin n) := neighborsIn (n := n) E I M
    by_cases hN : N.Nonempty
    · -- Use the component of `I'` containing the maximal neighbor.
      let u : Fin n := N.max' hN
      let J : Finset (Fin n) :=
        componentFinset (n := n) (restrictGraph (n := n) E I') u
      let N' : Finset (Fin n) := N.erase u
      by_cases hN' : N'.Nonempty
      · -- Split case: compare the two sides.
        let v : Fin n := N'.max' hN'
        let K : Finset (Fin n) :=
          componentFinset (n := n) (restrictGraph (n := n) E I') v
        let hasJ : Prop := (inDegOneVerticesIn (n := n) E J).Nonempty
        let hasK : Prop := (inDegOneVerticesIn (n := n) E K).Nonempty
        by_cases hJ : hasJ
        · by_cases hK : hasK
          · by_cases hJne : J.Nonempty
            · by_cases hKne : K.Nonempty
              · let MJ : Fin n := J.max' hJne
                let MK : Fin n := K.max' hKne
                exact if MJ ≤ MK then K else J
              · exact J
            · exact K
          · exact J
        · by_cases hK : hasK
          · exact K
          · by_cases hJne : J.Nonempty
            · by_cases hKne : K.Nonempty
              · let MJ : Fin n := J.max' hJne
                let MK : Fin n := K.max' hKne
                exact if MJ ≤ MK then K else J
              · exact J
            · exact K
      · exact J
    · exact I'

/-! ### Fuel-bounded iteration and terminal interval -/

/-- Iterate `stepInterval` at most `k` times, stopping as soon as the interval has even
cardinality (or is empty). -/
noncomputable def iterateInterval (E : Finset (LabeledEdge n)) : ℕ → Finset (Fin n) → Finset (Fin n)
  | 0, I => I
  | Nat.succ k, I =>
      if Even I.card then
        I
      else if hI : I.Nonempty then
        iterateInterval E k (stepInterval (n := n) E I hI)
      else
        I

/-- The terminal interval: `initialInterval E hE` iterated under `iterateInterval` with fuel equal
to its cardinality, which suffices since every step removes a vertex. -/
noncomputable def terminalInterval (E : Finset (LabeledEdge n))
    (hE : (inDegOneVertices (n := n) E).Nonempty) : Finset (Fin n) :=
  let I₀ := initialInterval (n := n) E hE
  iterateInterval (n := n) E I₀.card I₀

end

end GraphTerminal

end Slice
