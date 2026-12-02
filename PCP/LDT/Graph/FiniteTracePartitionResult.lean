import PCP.LDT.Graph.ConcretePartitionResult
import PCP.LDT.GraphDeletion.FiniteTrace

/-!
# Component partition from a finite deletion trace

This is the finite-trace version of the Raz–Safra graph-partition theorem as used by
Moshkovitz–Raz (*Sub-constant error low degree test of almost-linear size*). Given a finite
sequence of deletion steps (`FiniteConcreteDeletionTrace`) ending in a stable graph, the bound
on missing edges required by `componentGraphPartitionResultOfConcreteDeletionFinal` follows from
bounds on the number of ordered edges deleted at each step, summed over the trace.
-/

namespace PCP.Graph



noncomputable section

variable {V : Type*}

section Endpoint

variable [Fintype V] [Nonempty V] [DecidableEq V]
variable {α : ℝ}

/--
Component partition from a finite deletion trace: if the trace ends in a stable graph, step `i`
deletes at most `budget i` ordered edges, and these bounds sum to at most `5α|V|²`, then the
component partition of the final graph satisfies `ComponentGraphPartitionResult`.
-/
theorem componentGraphPartitionResultOfFiniteTraceBudget
    (T : FiniteConcreteDeletionTrace (V := V) α)
    (hstable : GraphStable (T.state T.length) α)
    (budget : ℕ → ℝ)
    (hstage :
      ∀ i : ℕ, i < T.length →
        (eventCard (orderedDeletedAtStage T.state i) : ℝ) ≤ budget i)
    (hbudget :
      (∑ i ∈ Finset.range T.length, budget i) ≤
        5 * α * (Fintype.card V : ℝ) ^ (2 : ℕ)) :
    ComponentGraphPartitionResult (T.state 0) (T.state T.length) α :=
  componentGraphPartitionResultOfConcreteDeletionFinal
    (V := V) (E₀ := T.state 0) (Efinal := T.state T.length) (α := α)
    T.final_descendant_start hstable
    ((T.eventCard_missing_final_le_sum_stageBudget budget hstage).trans hbudget)

/--
The same with the step bounds `2 * T.stageDeletionBudget i` determined by the operation applied
at step `i` (the pivot degree for Operation 1, the number of directed edges between the defect set and the
neighbors of the pivot for Operation 2),
assuming the initial graph is symmetric.
-/
theorem componentGraphPartitionResultOfFiniteTraceStageBudgets
    (T : FiniteConcreteDeletionTrace (V := V) α)
    (hstable : GraphStable (T.state T.length) α)
    (hsymm0 : GraphSymmetric (T.state 0))
    (hbudget :
      (∑ i ∈ Finset.range T.length,
          (2 * (T.stageDeletionBudget i : ℝ))) ≤
        5 * α * (Fintype.card V : ℝ) ^ (2 : ℕ)) :
    ComponentGraphPartitionResult (T.state 0) (T.state T.length) α :=
  componentGraphPartitionResultOfConcreteDeletionFinal
    (V := V) (E₀ := T.state 0) (Efinal := T.state T.length) (α := α)
    T.final_descendant_start hstable
    ((T.eventCard_missing_final_le_sum_two_stageDeletionBudget hsymm0).trans hbudget)

end Endpoint

end

end PCP.Graph
