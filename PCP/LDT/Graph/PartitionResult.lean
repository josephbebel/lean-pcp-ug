import PCP.LDT.Graph.ComponentPartition
import PCP.LDT.GraphDeletion.TraceInvariant

/-!
# The graph partition from a stable final deletion graph

This file states the graph-theoretic conclusion of the Raz–Safra deletion process used in the
Moshkovitz–Raz (MR) low-degree test. Suppose the final graph `Efinal` admits neither Operation 1
nor Operation 2 (`GraphNoOperationOne`, `GraphNoOperationTwo`), is a subgraph of the original
graph `E₀`, and at most `5α |V|²` ordered edges of `E₀` are missing from it. Then its connected
components form the desired partition (`componentGraphPartitionResultOfStableFinalGraph`):

* each nontrivial component is a clique in the original graph;
* each nontrivial component has mass larger than `2α`;
* a random ordered pair is a nonedge of `E₀` or lies inside one component with
  probability at least `1 - 5α`.
-/

namespace PCP.Graph

open Probability

noncomputable section

variable {V : Type*}

/-- The final graph-partition good event: nonedge, or both endpoints are in one final component. -/
def nonedgeOrSameComponent
    [Fintype V] (E₀ Efinal : V → V → Prop) (uv : V × V) : Prop :=
  ¬ E₀ uv.1 uv.2 ∨ graphComponentPart Efinal uv.1 = graphComponentPart Efinal uv.2

/--
The conclusion of the Raz–Safra graph-partition lemma for the partition of `V` into the
connected components of `Efinal`: distinct vertices in one component are adjacent in `E₀`, a
component containing two distinct vertices has mass more than `2α`, and a uniformly random ordered
pair is a nonedge of `E₀` or lies in one component with probability at least `1 - 5α`.
-/
structure ComponentGraphPartitionResult
    [Fintype V] [Nonempty V]
    (E₀ Efinal : V → V → Prop) (α : ℝ) where
  clique :
    ∀ u v : V, graphComponentPart Efinal u = graphComponentPart Efinal v →
      v ≠ u → graphAdj E₀ u v
  nontrivial_large :
    ∀ u v : V, graphComponentPart Efinal u = graphComponentPart Efinal v →
      v ≠ u → 2 * α < partMass (graphComponentPart Efinal) (graphComponentPart Efinal u)
  good_pair_bound :
    1 - 5 * α ≤ eventProb (nonedgeOrSameComponent E₀ Efinal)

section Result

variable [Fintype V] [Nonempty V] [DecidableEq V]
variable {E₀ Efinal : V → V → Prop} {α : ℝ}

/--
If at most `5α |V|²` ordered edges of `E₀` are missing from `Efinal`, then a uniformly random
ordered pair is a nonedge of `E₀` or lies in one component of `Efinal` with probability at least
`1 - 5α`.
-/
theorem eventProb_nonedgeOrSameComponent_ge_of_missing_bound
    (hmissing :
      (eventCard (missingCurrentOrderedEdge E₀ Efinal) : ℝ) ≤
        5 * α * (Fintype.card V : ℝ) ^ (2 : ℕ)) :
    1 - 5 * α ≤ eventProb (nonedgeOrSameComponent E₀ Efinal) := by
  classical
  let part : V → Finset V := graphComponentPart Efinal
  have hfailure_count :
      (eventCard (partitionFailure (V := V) (ι := Finset V) E₀ part) : ℝ) ≤
        5 * α * (Fintype.card V : ℝ) ^ (2 : ℕ) :=
    (eventCard_partitionFailure_componentPart_le_missingCurrentOrderedEdge
      (V := V) E₀ Efinal).trans hmissing
  have hfailure_prob :
      eventProb (partitionFailure (V := V) (ι := Finset V) E₀ part) ≤ 5 * α :=
    eventProb_partitionFailure_le_of_badOrderedPairs_le
      (V := V) (ι := Finset V) E₀ part hfailure_count
  have hnot :
      eventProb (fun uv : V × V =>
          ¬ partitionFailure (V := V) (ι := Finset V) E₀ part uv) =
        1 - eventProb (partitionFailure (V := V) (ι := Finset V) E₀ part) :=
    eventProb_not_eq_one_sub
      (Ω := V × V) (E := partitionFailure (V := V) (ι := Finset V) E₀ part)
  have hevent :
      (fun uv : V × V =>
          ¬ partitionFailure (V := V) (ι := Finset V) E₀ part uv) =
        nonedgeOrSameComponent E₀ Efinal := by
    funext uv
    apply propext
    by_cases hE : E₀ uv.1 uv.2
    · by_cases hsame : graphComponentPart Efinal uv.1 = graphComponentPart Efinal uv.2
      · simp [partitionFailure, nonedgeOrSameComponent, part, hE, hsame]
      · simp [partitionFailure, nonedgeOrSameComponent, part, hE, hsame]
    · simp [partitionFailure, nonedgeOrSameComponent, part, hE]
  calc
    1 - 5 * α
        ≤ 1 - eventProb (partitionFailure (V := V) (ι := Finset V) E₀ part) := by
          linarith
    _ = eventProb (fun uv : V × V =>
          ¬ partitionFailure (V := V) (ι := Finset V) E₀ part uv) := hnot.symm
    _ = eventProb (nonedgeOrSameComponent E₀ Efinal) := by rw [hevent]

/--
The Raz–Safra graph partition from a stable final deletion graph: if `Efinal ⊆ E₀` admits
neither Operation 1 nor Operation 2 and misses at most `5α |V|²` ordered edges of `E₀`, its
components satisfy `ComponentGraphPartitionResult`.

The stable final graph is constructed by the deletion process
(`componentGraphPartitionResultOfConcreteDeletionFinal`), and the bound `hmissing` comes from
its deleted-edge trace (`componentGraphPartitionResultOfFiniteTraceBudget`).
-/
theorem componentGraphPartitionResultOfStableFinalGraph
    (hsub_final : GraphAdjSubgraph Efinal E₀)
    (hno1 : GraphNoOperationOne Efinal α)
    (hno2 : GraphNoOperationTwo Efinal)
    (hmissing :
      (eventCard (missingCurrentOrderedEdge E₀ Efinal) : ℝ) ≤
        5 * α * (Fintype.card V : ℝ) ^ (2 : ℕ)) :
    ComponentGraphPartitionResult E₀ Efinal α where
  clique := by
    intro u v hsame hne
    exact hsub_final u v
      (graphAdj_of_graphComponentPart_eq_of_noOperationTwo
        (E := Efinal) hno2 hsame hne)
  nontrivial_large := by
    intro u v hsame hne
    exact partMass_graphComponentPart_gt_two_mul_of_noOperationOne
      (E := Efinal) hno1 hsame hne
  good_pair_bound :=
    eventProb_nonedgeOrSameComponent_ge_of_missing_bound
      (V := V) (E₀ := E₀) (Efinal := Efinal) hmissing

end Result

end

end PCP.Graph
