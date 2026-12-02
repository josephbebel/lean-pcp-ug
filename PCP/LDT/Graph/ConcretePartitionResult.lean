import PCP.LDT.GraphDeletion.ConcreteProcess
import PCP.LDT.Graph.PartitionResult

/-!
# Component partition from the deletion process

`ConcreteGraphDeletionDescendant α E₀ Efinal` says that `Efinal` is obtained from `E₀` by finitely
many Operation 1 / Operation 2 steps of the Raz–Safra deletion process, as used by
Moshkovitz–Raz (MR) in *Sub-constant error low degree test of almost-linear size*. Such a graph
is a subrelation of `E₀`. This file shows that if `Efinal` is also stable, its component
partition satisfies `ComponentGraphPartitionResult`, provided at most `5α|V|²` ordered edges of
`E₀` are missing from `Efinal` (hypothesis `hmissing`).
`componentGraphPartitionResultOfFiniteTraceBudget` derives that count from bounds on the number
of edges deleted at each step.
-/

namespace PCP.Graph



noncomputable section

variable {V : Type*}

section ComponentResult

variable [Fintype V] [Nonempty V] [DecidableEq V]
variable {E₀ Efinal : V → V → Prop} {α : ℝ}

/--
Component partition of the final graph of the deletion process. If `Efinal` is reached from `E₀`
by deletion steps, is stable (`GraphStable`), and at most `5α|V|²` ordered edges of `E₀` are
missing from it, then its component partition satisfies
`ComponentGraphPartitionResult E₀ Efinal α`. The subgraph and stability hypotheses of
`componentGraphPartitionResultOfStableFinalGraph` follow from the deletion process; the
missing-edge bound is the counting part of the Raz–Safra proof.
-/
theorem componentGraphPartitionResultOfConcreteDeletionFinal
    (hdesc : ConcreteGraphDeletionDescendant α E₀ Efinal)
    (hstable : GraphStable Efinal α)
    (hmissing :
      (eventCard (missingCurrentOrderedEdge E₀ Efinal) : ℝ) ≤
        5 * α * (Fintype.card V : ℝ) ^ (2 : ℕ)) :
    ComponentGraphPartitionResult E₀ Efinal α :=
  componentGraphPartitionResultOfStableFinalGraph
    (V := V) (E₀ := E₀) (Efinal := Efinal) (α := α)
    (graphAdjSubgraph_of_subrelation
      (Ecur := Efinal) (E₀ := E₀)
      (concreteGraphDeletionDescendant_subrelation
        (α := α) hdesc))
    hstable.1 hstable.2 hmissing

/--
If every stable graph reachable from `E₀` by deletion steps misses at most `5α|V|²` ordered edges
of `E₀`, then some graph `Efinal` reachable from `E₀` has a component partition satisfying
`ComponentGraphPartitionResult E₀ Efinal α`. The deletion process always reaches a stable graph
(`exists_stable_concreteGraphDeletionDescendant`).
-/
theorem exists_componentGraphPartitionResult_of_concreteDeletionProcess
    (E₀ : V → V → Prop) (α : ℝ)
    (hmissing :
      ∀ Efinal : V → V → Prop,
        ConcreteGraphDeletionDescendant α E₀ Efinal → GraphStable Efinal α →
          (eventCard (missingCurrentOrderedEdge E₀ Efinal) : ℝ) ≤
            5 * α * (Fintype.card V : ℝ) ^ (2 : ℕ)) :
    ∃ Efinal : V → V → Prop,
      ConcreteGraphDeletionDescendant α E₀ Efinal ∧
        ComponentGraphPartitionResult E₀ Efinal α := by
  rcases exists_stable_concreteGraphDeletionDescendant
      (V := V) E₀ α with
    ⟨Efinal, hdesc, hstable⟩
  exact
    ⟨Efinal, hdesc,
      componentGraphPartitionResultOfConcreteDeletionFinal
        (V := V) (E₀ := E₀) (Efinal := Efinal) (α := α)
        hdesc hstable (hmissing Efinal hdesc hstable)⟩

end ComponentResult

end

end PCP.Graph
