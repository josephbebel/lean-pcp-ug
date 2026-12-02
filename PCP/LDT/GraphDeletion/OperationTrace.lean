import PCP.LDT.GraphDeletion.OperationData
import PCP.LDT.GraphDeletion.TraceStageUniqueness

/-!
# Separation invariants along an indexed family of deletion steps

`PCP.LDT.GraphDeletion.OperationData` defines the data of the two Raz–Safra deletion operations
for a single step. The counting lemmas of `PCP.LDT.GraphDeletion.TraceStageUniqueness` need
facts about a whole family of steps indexed by `I`: the pivot of an Operation 1 step stays
isolated in every later graph, and the defect vertices and pivot neighbors of an Operation 2 step
stay disconnected in every later graph. This file proves both, assuming each later graph is a
deletion descendant of the graph after the step.
-/

namespace PCP.Graph



noncomputable section

variable {V I : Type*}

/-! ## Operation 1 trace data -/

section OperationOne

variable [Fintype V] {Ecur : I → V → V → Prop} {α : ℝ}

/-- The pivot of Operation 1 step `i`. -/
def operationOneChosen
    (S : ∀ i : I, OperationOneStepData (Ecur i) α) (i : I) : V :=
  (S i).pivot

/-- The degree of the pivot of Operation 1 step `i`, the number of undirected edges it deletes. -/
def operationOneLowDeleted
    (S : ∀ i : I, OperationOneStepData (Ecur i) α) (i : I) : ℝ :=
  ((graphNeighborFinset (Ecur i) (S i).pivot).card : ℝ)

/-- The pivot of each Operation 1 step lies in a nontrivial component of the graph before the
step. -/
theorem operationOneChosenNontrivialAt_of_stepData
    (S : ∀ i : I, OperationOneStepData (Ecur i) α) :
    OperationOneChosenNontrivialAt Ecur (operationOneChosen S) := by
  intro i
  exact (S i).nontrivial

/-- Each Operation 1 step deletes at most `2 α |V|` undirected edges. -/
theorem operationOneLowDeleted_le_of_stepData
    (S : ∀ i : I, OperationOneStepData (Ecur i) α) :
    ∀ i : I,
      operationOneLowDeleted S i ≤ 2 * α * (Fintype.card V : ℝ) := by
  intro i
  exact (S i).degree_le

variable [LinearOrder I]

/--
If for `i < j` the graph `Ecur j` is a deletion descendant of the graph after step `i`, then the
pivot of Operation 1 step `i` is disconnected from every other vertex in `Ecur j`.
-/
theorem operationOneChosenIsolatedAfter_of_stepData_descendant
    (S : ∀ i : I, OperationOneStepData (Ecur i) α)
    (hdesc :
      ∀ {i j : I}, i < j →
        GraphDeletionDescendant (OperationOneStepData.next (S i)) (Ecur j)) :
    OperationOneChosenIsolatedAfter Ecur (operationOneChosen S) := by
  intro i j u hij hne
  exact
    not_graphReach_of_graphDeletionDescendant
      (E := OperationOneStepData.next (S i)) (Efinal := Ecur j)
      (hdesc hij)
      (OperationOneStepData.isolated (S i) u hne)

end OperationOne

/-! ## Operation 2 trace data -/

section OperationTwo

variable [Fintype V] {Ecur : I → V → V → Prop} {α : ℝ}

/-- The pivot of Operation 2 step `i`. -/
def operationTwoPivot
    (S : ∀ i : I, OperationTwoStepData (Ecur i) α) (i : I) : V :=
  (S i).pivot

/-- The defect set of the pivot at Operation 2 step `i`. -/
def operationTwoDefect
    (S : ∀ i : I, OperationTwoStepData (Ecur i) α) (i : I) : Finset V :=
  OperationTwoStepData.defect (S i)

/-- The neighbor set of the pivot at Operation 2 step `i`. -/
def operationTwoNeighbors
    (S : ∀ i : I, OperationTwoStepData (Ecur i) α) (i : I) : Finset V :=
  OperationTwoStepData.neighbors (S i)

/-- The number of directed edges of `Ecur i` from the defect set to the neighbor set at Operation 2
step `i`. -/
def operationTwoHighDeleted [DecidableEq V]
    (S : ∀ i : I, OperationTwoStepData (Ecur i) α) (i : I) : ℝ :=
  ((directedEdgesBetweenFinset (Ecur i) (operationTwoDefect S i)
    (operationTwoNeighbors S i)).card : ℝ)

/-- The pivot of each Operation 2 step has more than `2 α |V|` neighbors. -/
theorem operationTwoNeighborLarge_of_stepData
    (S : ∀ i : I, OperationTwoStepData (Ecur i) α) :
    ∀ i : I,
      2 * α * (Fintype.card V : ℝ) <
        ((operationTwoNeighbors S i).card : ℝ) := by
  intro i
  exact (S i).neighbor_large

/-- The defect set of Operation 2 step `i` is the defect set of its pivot in `Ecur i`. -/
theorem operationTwoDefect_mem_graphDefect_of_stepData
    (S : ∀ i : I, OperationTwoStepData (Ecur i) α) :
    ∀ (i : I) (d : V), d ∈ operationTwoDefect S i →
      d ∈ graphDefectFinset (Ecur i) (operationTwoPivot S i) := by
  intro i d hd
  exact hd

/-- The neighbor set of Operation 2 step `i` is the neighbor set of its pivot in `Ecur i`. -/
theorem operationTwoNeighbor_mem_graphNeighbor_of_stepData
    (S : ∀ i : I, OperationTwoStepData (Ecur i) α) :
    ∀ (i : I) (n : V), n ∈ operationTwoNeighbors S i →
      n ∈ graphNeighborFinset (Ecur i) (operationTwoPivot S i) := by
  intro i n hn
  exact hn

/-- `operationTwoHighDeleted S i` is at most the number of directed defect-to-neighbor edges of
`Ecur i` (with equality by definition). -/
theorem operationTwoHighDeleted_le_directedEdgesBetween
    [DecidableEq V]
    (S : ∀ i : I, OperationTwoStepData (Ecur i) α) :
    ∀ i : I,
      operationTwoHighDeleted S i ≤
        ((directedEdgesBetweenFinset (Ecur i) (operationTwoDefect S i)
          (operationTwoNeighbors S i)).card : ℝ) := by
  intro i
  simp [operationTwoHighDeleted]

variable [LinearOrder I]

/--
If for `i < j` the graph `Ecur j` is a deletion descendant of the graph after step `i`, then every
defect vertex of Operation 2 step `i` is disconnected in `Ecur j` from every neighbor of its pivot.
-/
theorem operationTwoPairsSeparatedAfter_of_stepData_descendant
    (S : ∀ i : I, OperationTwoStepData (Ecur i) α)
    (hdesc :
      ∀ {i j : I}, i < j →
        GraphDeletionDescendant (OperationTwoStepData.next (S i)) (Ecur j)) :
    OperationTwoPairsSeparatedAfter Ecur (operationTwoDefect S) (operationTwoNeighbors S) := by
  intro i j d n hij hd hn
  exact
    not_graphReach_of_graphDeletionDescendant
      (E := OperationTwoStepData.next (S i)) (Efinal := Ecur j)
      (hdesc hij)
      (OperationTwoStepData.neighbor_defect_separated (S i) d n hd hn)

end OperationTwo

end

end PCP.Graph
