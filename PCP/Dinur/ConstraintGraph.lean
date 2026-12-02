import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card

/-!
# Constraint graphs (Dinur, "The PCP Theorem by Gap Amplification")

This is the basic data model for the Lean formalization of Dinur's
combinatorial proof of the PCP theorem.  We follow Dinur's
Definition 1.2: a **constraint graph** is an undirected graph whose vertices are
the CSP variables (valued in a finite alphabet `S`) and whose edges each carry a
binary constraint `c(e) ⊆ S × S`.

## Implementation notes: edges as a `Multiset`

The proof (graph powering, expanderization, degree reduction) requires
parallel edges and self-loops with multiplicities: powering
adds one edge per walk, and preprocessing takes multiset unions of edge sets.
Mathlib's `SimpleGraph` forbids both, so we represent the edge set as a
`Multiset` of labelled edges, each consisting of its two endpoints and its
constraint relation (a `Finset (S × S)` of accepted pairs, matching Dinur's
`c(e) ⊆ S × S`).  `ConstraintGraph.UNSAT` (in `PCP.Dinur.Unsat`) is then a
uniform average over this multiset, so multiplicities are weighted correctly.

The underlying multigraph is recovered by projecting each edge to its endpoints.
-/

namespace PCP.Dinur
section

/-- A labelled edge of a constraint graph: an ordered pair of endpoints together
with its binary constraint, the `Finset` of accepted alphabet pairs `c(e) ⊆ S × S`.

Edges are *labelled* (the constraint travels with the edge) so that parallel
edges between the same pair of vertices may carry different constraints, as the
powering and composition steps require. -/
structure ConstraintEdge (V S : Type*) where
  /-- The first endpoint. -/
  fst : V
  /-- The second endpoint. -/
  snd : V
  /-- The accepted alphabet pairs `c(e) ⊆ S × S`. -/
  rel : Finset (S × S)

/-- A constraint graph (Dinur, Definition 1.2): a finite multiset of labelled
edges over a vertex type `V` valued in a finite alphabet `S`.

The vertex set is `V` itself (the variables); the underlying graph is the
multiset of endpoint pairs `edges.map (fun e => (e.fst, e.snd))`. -/
structure ConstraintGraph (V S : Type*) where
  /-- The labelled edge multiset (parallel edges and self-loops allowed). -/
  edges : Multiset (ConstraintEdge V S)

namespace ConstraintGraph

variable {V S : Type*}

/-- An assignment of alphabet symbols to the variables/vertices. -/
abbrev Assignment (V S : Type*) := V → S

variable [DecidableEq S]

/-- The assignment `σ` satisfies the labelled edge `e` iff the pair of values it
gives to the endpoints lies in the edge's constraint. -/
def SatisfiesEdge (σ : Assignment V S) (e : ConstraintEdge V S) : Prop :=
  (σ e.fst, σ e.snd) ∈ e.rel

instance (σ : Assignment V S) (e : ConstraintEdge V S) :
    Decidable (SatisfiesEdge σ e) :=
  inferInstanceAs (Decidable (_ ∈ _))

/-- `σ` satisfies the whole constraint graph iff it satisfies every edge. -/
def Satisfies (G : ConstraintGraph V S) (σ : Assignment V S) : Prop :=
  ∀ e ∈ G.edges, SatisfiesEdge σ e

/-- A constraint graph is satisfiable iff some assignment satisfies every edge. -/
def Satisfiable (G : ConstraintGraph V S) : Prop :=
  ∃ σ : Assignment V S, G.Satisfies σ

/-- The multiset of edges left unsatisfied by `σ`. -/
def unsatEdges (G : ConstraintGraph V S) (σ : Assignment V S) :
    Multiset (ConstraintEdge V S) :=
  G.edges.filter (fun e => ¬ SatisfiesEdge σ e)

/-- The number of edges (with multiplicity) left unsatisfied by `σ`. -/
def unsatCount (G : ConstraintGraph V S) (σ : Assignment V S) : ℕ :=
  Multiset.card (G.unsatEdges σ)

/-- The number of edges, counted with multiplicity. -/
def numEdges (G : ConstraintGraph V S) : ℕ := Multiset.card G.edges

/-- The size of a constraint graph, `|V| + |E|` (Dinur's `size(G)`). -/
def size [Fintype V] (G : ConstraintGraph V S) : ℕ :=
  Fintype.card V + Multiset.card G.edges

/-- An assignment satisfies `G` iff it leaves no edge unsatisfied. -/
theorem satisfies_iff_unsatCount_eq_zero
    (G : ConstraintGraph V S) (σ : Assignment V S) :
    G.Satisfies σ ↔ G.unsatCount σ = 0 := by
  unfold unsatCount unsatEdges Satisfies
  rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
  constructor
  · intro h e he
    exact not_not.mpr (h e he)
  · intro h e he
    exact not_not.mp (h e he)

end ConstraintGraph

end
end PCP.Dinur
