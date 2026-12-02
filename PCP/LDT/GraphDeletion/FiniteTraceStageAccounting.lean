import PCP.LDT.Graph.FiniteTracePartitionResult
import PCP.LDT.GraphDeletion.TraceStageUniqueness

/-!
# Per-operation deletion counts along a finite deletion trace

Given a finite deletion trace `T : FiniteConcreteDeletionTrace α`, this file splits its steps
into the Operation 1 steps (`OperationOneStage`) and the Operation 2 steps (`OperationTwoStage`)
and extracts at each step the pivot, the defect set, the neighbor set and the number of edges
charged. It proves the separation facts the counting lemmas of
`PCP.LDT.GraphDeletion.Accounting` and `PCP.LDT.GraphDeletion.TraceStageUniqueness` need, and
concludes that for an `ε`-almost transitive, symmetric, loopless initial graph with `ε ≤ α²`, the
charged ordered edges total at most `5 α |V|²`. With the stable final graph of
`exists_stable_finiteConcreteDeletionTrace` this gives the Raz–Safra graph partition used in the
Moshkovitz–Raz low-degree test (`exists_componentGraphPartitionResult_of_almostTransitive`).
-/

namespace PCP.Graph



noncomputable section

variable {V : Type*}

namespace FiniteConcreteDeletionTrace

variable [Fintype V] {α : ℝ} (T : FiniteConcreteDeletionTrace (V := V) α)

/-- The Operation 1 data of step `i` of the trace, or `none` if that step is Operation 2. -/
def operationOneStageData? (i : Fin T.length) :
    Option (OperationOneStepData (T.state i.val) α) :=
  match T.step i.val i.isLt with
  | ConcreteGraphDeletionStepData.operationOne S _ => some S
  | ConcreteGraphDeletionStepData.operationTwo _ _ => none

/-- The Operation 2 data of step `i` of the trace, or `none` if that step is Operation 1. -/
def operationTwoStageData? (i : Fin T.length) :
    Option (OperationTwoStepData (T.state i.val) α) :=
  match T.step i.val i.isLt with
  | ConcreteGraphDeletionStepData.operationOne _ _ => none
  | ConcreteGraphDeletionStepData.operationTwo S _ => some S

/-- Step `i` of the trace is an Operation 1 step. -/
def IsOperationOneStage (i : Fin T.length) : Prop :=
  (T.operationOneStageData? i).isSome = true

/-- Step `i` of the trace is an Operation 2 step. -/
def IsOperationTwoStage (i : Fin T.length) : Prop :=
  (T.operationTwoStageData? i).isSome = true

instance isOperationOneStageDecidable (i : Fin T.length) :
    Decidable (T.IsOperationOneStage i) := by
  unfold IsOperationOneStage
  infer_instance

instance isOperationTwoStageDecidable (i : Fin T.length) :
    Decidable (T.IsOperationTwoStage i) := by
  unfold IsOperationTwoStage
  infer_instance

/-- The steps of the trace that are Operation 1 steps. -/
abbrev OperationOneStage := { i : Fin T.length // T.IsOperationOneStage i }

/-- The steps of the trace that are Operation 2 steps. -/
abbrev OperationTwoStage := { i : Fin T.length // T.IsOperationTwoStage i }

noncomputable instance operationOneStageFintype : Fintype T.OperationOneStage := by
  classical
  infer_instance

noncomputable instance operationTwoStageFintype : Fintype T.OperationTwoStage := by
  classical
  infer_instance

/-- The Operation 1 data of an Operation 1 step. -/
noncomputable def operationOneStageData (i : T.OperationOneStage) :
    OperationOneStepData (T.state i.1.val) α :=
  (T.operationOneStageData? i.1).get i.2

/-- The Operation 2 data of an Operation 2 step. -/
noncomputable def operationTwoStageData (i : T.OperationTwoStage) :
    OperationTwoStepData (T.state i.1.val) α :=
  (T.operationTwoStageData? i.1).get i.2

/-- After an Operation 1 step, the next graph is the one produced by its Operation 1 data. -/
theorem operationOneStage_next_eq (i : T.OperationOneStage) :
    T.state (i.1.val + 1) =
      OperationOneStepData.next (T.operationOneStageData i) :=
by
  cases hstep : T.step i.1.val i.1.isLt with
  | operationOne S hnext =>
      simp [operationOneStageData, operationOneStageData?, hstep, hnext]
  | operationTwo S hnext =>
      have hfalse : False := by
        simpa [IsOperationOneStage, operationOneStageData?, hstep] using i.2
      exact False.elim hfalse

/-- After an Operation 2 step, the next graph is the one produced by its Operation 2 data. -/
theorem operationTwoStage_next_eq (i : T.OperationTwoStage) :
    T.state (i.1.val + 1) =
      OperationTwoStepData.next (T.operationTwoStageData i) :=
by
  cases hstep : T.step i.1.val i.1.isLt with
  | operationOne S hnext =>
      have hfalse : False := by
        simpa [IsOperationTwoStage, operationTwoStageData?, hstep] using i.2
      exact False.elim hfalse
  | operationTwo S hnext =>
      simp [operationTwoStageData, operationTwoStageData?, hstep, hnext]

/-- The graph before an Operation 1 step. -/
def operationOneStageCurrent (i : T.OperationOneStage) : V → V → Prop :=
  T.state i.1.val

/-- The graph before an Operation 2 step. -/
def operationTwoStageCurrent (i : T.OperationTwoStage) : V → V → Prop :=
  T.state i.1.val

/-- The pivot selected at an Operation 1 step. -/
noncomputable def operationOneStageChosen (i : T.OperationOneStage) : V :=
  (T.operationOneStageData i).pivot

/-- The pivot selected at an Operation 2 step. -/
noncomputable def operationTwoStagePivot (i : T.OperationTwoStage) : V :=
  (T.operationTwoStageData i).pivot

/-- The number of undirected edges charged to an Operation 1 step: the degree of its pivot. -/
noncomputable def operationOneStageDeleted (i : T.OperationOneStage) : ℝ :=
  ((graphNeighborFinset (T.operationOneStageCurrent i)
    (T.operationOneStageChosen i)).card : ℝ)

/-- The defect set `D(v)` of the pivot of an Operation 2 step. -/
noncomputable def operationTwoStageDefect (i : T.OperationTwoStage) : Finset V :=
  OperationTwoStepData.defect (T.operationTwoStageData i)

/-- The neighbor set of the pivot of an Operation 2 step. -/
noncomputable def operationTwoStageNeighbors (i : T.OperationTwoStage) : Finset V :=
  OperationTwoStepData.neighbors (T.operationTwoStageData i)

/-- The number of undirected edges charged to an Operation 2 step: the number of directed pairs
from its defect set to its neighbor set. -/
noncomputable def operationTwoStageDeleted [DecidableEq V]
    (i : T.OperationTwoStage) : ℝ :=
  ((directedEdgesBetweenFinset (T.operationTwoStageCurrent i)
    (T.operationTwoStageDefect i) (T.operationTwoStageNeighbors i)).card : ℝ)

/-- The pivot of every Operation 1 step lies in a nontrivial component of the graph before the
step. -/
theorem operationOneStage_nontrivial :
    OperationOneChosenNontrivialAt T.operationOneStageCurrent
      T.operationOneStageChosen := by
  intro i
  exact (T.operationOneStageData i).nontrivial

/-- Each Operation 1 step deletes at most `2 α |V|` edges (the low-degree condition). -/
theorem operationOneStageDeleted_le :
    ∀ i : T.OperationOneStage,
      T.operationOneStageDeleted i ≤
        2 * α * (Fintype.card V : ℝ) := by
  intro i
  exact (T.operationOneStageData i).degree_le

section Separation

variable [DecidableEq V]

/-- The pivot of an Operation 1 step is isolated in every later graph of the trace. -/
theorem operationOneStage_isolated_after :
    OperationOneChosenIsolatedAfter T.operationOneStageCurrent
      T.operationOneStageChosen := by
  intro i j u hij hne
  exact T.operationOneStep_pivot_isolated_later
    (i := i.1.val) (j := j.1.val) hij (Nat.le_of_lt j.1.isLt)
    (T.operationOneStageData i) (T.operationOneStage_next_eq i) u hne

omit [DecidableEq V] in
/-- The pivot of every Operation 2 step has more than `2 α |V|` neighbors. -/
theorem operationTwoStage_neighbor_large :
    ∀ i : T.OperationTwoStage,
      2 * α * (Fintype.card V : ℝ) <
        ((T.operationTwoStageNeighbors i).card : ℝ) := by
  intro i
  exact (T.operationTwoStageData i).neighbor_large

omit [DecidableEq V] in
/-- The defect set of an Operation 2 step is the defect set of its pivot in the graph before the
step. -/
theorem operationTwoStage_defect_mem :
    ∀ (i : T.OperationTwoStage) (d : V), d ∈ T.operationTwoStageDefect i →
      d ∈ graphDefectFinset (T.operationTwoStageCurrent i)
        (T.operationTwoStagePivot i) := by
  intro i d hd
  exact hd

omit [DecidableEq V] in
/-- The neighbor set of an Operation 2 step is the neighbor set of its pivot in the graph before
the step. -/
theorem operationTwoStage_neighbor_mem :
    ∀ (i : T.OperationTwoStage) (n : V), n ∈ T.operationTwoStageNeighbors i →
      n ∈ graphNeighborFinset (T.operationTwoStageCurrent i)
        (T.operationTwoStagePivot i) := by
  intro i n hn
  exact hn

/-- For every Operation 2 step, each defect vertex and each neighbor of its pivot are
disconnected in every later graph of the trace. -/
theorem operationTwoStage_pairs_separated_after :
    OperationTwoPairsSeparatedAfter T.operationTwoStageCurrent
      T.operationTwoStageDefect T.operationTwoStageNeighbors := by
  intro i j d n hij hd hn
  exact T.operationTwoStep_pairs_separated_later
    (i := i.1.val) (j := j.1.val) hij (Nat.le_of_lt j.1.isLt)
    (T.operationTwoStageData i) (T.operationTwoStage_next_eq i) d n hd hn

end Separation

section StageSums

variable [Nonempty V] [DecidableEq V]

omit [Nonempty V] in
/--
The Operation 1 steps of a finite trace delete at most `2 α |V|²` undirected edges in total.
-/
theorem operationOneStageDeleted_sum_le
    (hα_nonneg : 0 ≤ α) :
    (∑ i : T.OperationOneStage, T.operationOneStageDeleted i) ≤
      2 * α * (Fintype.card V : ℝ) ^ (2 : ℕ) :=
  lowDegreeDeletionSum_le_of_isolated_after_nontrivial
    (V := V) (I := T.OperationOneStage)
    (Ecur := T.operationOneStageCurrent)
    (chosen := T.operationOneStageChosen)
    T.operationOneStageDeleted hα_nonneg
    T.operationOneStage_isolated_after
    T.operationOneStage_nontrivial
    T.operationOneStageDeleted_le

/--
If the initial graph is `ε`-almost transitive, symmetric and loopless with `ε ≤ α²`, the
Operation 2 steps of a finite trace delete at most `(α/2)|V|²` undirected edges in total.
-/
theorem operationTwoStageDeleted_sum_le_of_almostTransitive
    {ε : ℝ} (hAT : AlmostTransitive (T.state 0) ε)
    (hsymm0 : GraphSymmetric (T.state 0))
    (hloop0 : GraphAdjLoopless (T.state 0))
    (hα_nonneg : 0 ≤ α) (hε_le : ε ≤ α ^ (2 : ℕ)) :
    (∑ i : T.OperationTwoStage, T.operationTwoStageDeleted i) ≤
      (α / 2) * (Fintype.card V : ℝ) ^ (2 : ℕ) :=
  highDegreeDeletionSum_le_of_almostTransitive_trace_separated_after
    (V := V) (I := T.OperationTwoStage)
    (E₀ := T.state 0) (Ecur := T.operationTwoStageCurrent)
    (D := T.operationTwoStageDefect) (N := T.operationTwoStageNeighbors)
    (ε := ε) (α := α) hAT
    (fun i =>
      T.state_subrelation_start i.1.val (Nat.le_of_lt i.1.isLt))
    hsymm0
    (fun i =>
      T.state_deletedOriginalEdgesSeparated hloop0
        i.1.val (Nat.le_of_lt i.1.isLt))
    T.operationTwoStagePivot
    T.operationTwoStage_pairs_separated_after
    T.operationTwoStageDeleted hα_nonneg hε_le
    T.operationTwoStage_neighbor_large
    T.operationTwoStage_defect_mem
    T.operationTwoStage_neighbor_mem
    (fun i => by simp [operationTwoStageDeleted])

omit [Nonempty V] in
/-- For each step `i`, `2 * stageDeletionBudget i` equals twice the Operation 1 count or twice
the Operation 2 count, according to the operation applied. -/
theorem orderedStageBudget_eq_operation_split (i : Fin T.length) :
    2 * (T.stageDeletionBudget i.val : ℝ) =
      (if h : T.IsOperationOneStage i then
        2 * T.operationOneStageDeleted ⟨i, h⟩
      else 0) +
      (if h : T.IsOperationTwoStage i then
        2 * T.operationTwoStageDeleted ⟨i, h⟩
      else 0) := by
  classical
  cases hstep : T.step i.val i.isLt with
  | operationOne S hnext =>
      simp [stageDeletionBudget, IsOperationOneStage, IsOperationTwoStage,
        operationOneStageDeleted, operationOneStageCurrent,
        operationOneStageChosen, operationOneStageData, operationOneStageData?,
        operationTwoStageData?, hstep]
  | operationTwo S hnext =>
      simp [stageDeletionBudget, IsOperationOneStage, IsOperationTwoStage,
        operationTwoStageDeleted, operationTwoStageCurrent, operationTwoStageDefect,
        operationTwoStageNeighbors, operationTwoStageData, operationTwoStageData?,
        operationOneStageData?, hstep]

omit [Nonempty V] in
/--
The sum of `2 * stageDeletionBudget i` over all steps equals twice the sum of the Operation 1
counts plus twice the sum of the Operation 2 counts.
-/
theorem orderedStageBudget_fin_sum_eq_operation_sums :
    (∑ i : Fin T.length, 2 * (T.stageDeletionBudget i.val : ℝ)) =
      (∑ i : T.OperationOneStage, 2 * T.operationOneStageDeleted i) +
        (∑ i : T.OperationTwoStage, 2 * T.operationTwoStageDeleted i) := by
  classical
  have hsum1 :
      (∑ i : T.OperationOneStage, 2 * T.operationOneStageDeleted i) =
        ∑ i : Fin T.length,
          if h : T.IsOperationOneStage i then
            2 * T.operationOneStageDeleted ⟨i, h⟩
          else 0 := by
    calc
      (∑ i : T.OperationOneStage, 2 * T.operationOneStageDeleted i)
          = ∑ i : T.OperationOneStage,
              if h : T.IsOperationOneStage i.1 then
                2 * T.operationOneStageDeleted ⟨i.1, h⟩
              else 0 := by
            apply Finset.sum_congr rfl
            intro i _hi
            simp [i.2]
      _ = ∑ i ∈ (Finset.univ.filter T.IsOperationOneStage),
              if h : T.IsOperationOneStage i then
                2 * T.operationOneStageDeleted ⟨i, h⟩
              else 0 := by
            exact
              (Finset.sum_subtype
                (s := (Finset.univ.filter T.IsOperationOneStage))
                (h := by intro i; simp)
                (f := fun i : Fin T.length =>
                  if h : T.IsOperationOneStage i then
                    2 * T.operationOneStageDeleted ⟨i, h⟩
                  else 0)).symm
      _ = ∑ i : Fin T.length,
          if h : T.IsOperationOneStage i then
            2 * T.operationOneStageDeleted ⟨i, h⟩
          else 0 := by
            rw [Finset.sum_filter]
            apply Finset.sum_congr rfl
            intro i _hi
            by_cases h : T.IsOperationOneStage i <;> simp [h]
  have hsum2 :
      (∑ i : T.OperationTwoStage, 2 * T.operationTwoStageDeleted i) =
        ∑ i : Fin T.length,
          if h : T.IsOperationTwoStage i then
            2 * T.operationTwoStageDeleted ⟨i, h⟩
          else 0 := by
    calc
      (∑ i : T.OperationTwoStage, 2 * T.operationTwoStageDeleted i)
          = ∑ i : T.OperationTwoStage,
              if h : T.IsOperationTwoStage i.1 then
                2 * T.operationTwoStageDeleted ⟨i.1, h⟩
              else 0 := by
            apply Finset.sum_congr rfl
            intro i _hi
            simp [i.2]
      _ = ∑ i ∈ (Finset.univ.filter T.IsOperationTwoStage),
              if h : T.IsOperationTwoStage i then
                2 * T.operationTwoStageDeleted ⟨i, h⟩
              else 0 := by
            exact
              (Finset.sum_subtype
                (s := (Finset.univ.filter T.IsOperationTwoStage))
                (h := by intro i; simp)
                (f := fun i : Fin T.length =>
                  if h : T.IsOperationTwoStage i then
                    2 * T.operationTwoStageDeleted ⟨i, h⟩
                  else 0)).symm
      _ = ∑ i : Fin T.length,
          if h : T.IsOperationTwoStage i then
            2 * T.operationTwoStageDeleted ⟨i, h⟩
          else 0 := by
            rw [Finset.sum_filter]
            apply Finset.sum_congr rfl
            intro i _hi
            by_cases h : T.IsOperationTwoStage i <;> simp [h]
  calc
    (∑ i : Fin T.length, 2 * (T.stageDeletionBudget i.val : ℝ))
        = ∑ i : Fin T.length,
            ((if h : T.IsOperationOneStage i then
                2 * T.operationOneStageDeleted ⟨i, h⟩
              else 0) +
              (if h : T.IsOperationTwoStage i then
                2 * T.operationTwoStageDeleted ⟨i, h⟩
              else 0)) := by
          apply Finset.sum_congr rfl
          intro i _hi
          exact T.orderedStageBudget_eq_operation_split i
    _ = (∑ i : Fin T.length,
          if h : T.IsOperationOneStage i then
            2 * T.operationOneStageDeleted ⟨i, h⟩
          else 0) +
        (∑ i : Fin T.length,
          if h : T.IsOperationTwoStage i then
            2 * T.operationTwoStageDeleted ⟨i, h⟩
          else 0) := by
          rw [Finset.sum_add_distrib]
    _ = (∑ i : T.OperationOneStage, 2 * T.operationOneStageDeleted i) +
        (∑ i : T.OperationTwoStage, 2 * T.operationTwoStageDeleted i) := by
          rw [← hsum1, ← hsum2]

/--
If the initial graph is `ε`-almost transitive, symmetric and loopless with `0 ≤ α` and
`ε ≤ α²`, then `∑ i, 2 * stageDeletionBudget i ≤ 5 α |V|²`: the bound of the Raz–Safra proof.
-/
theorem orderedStageBudget_fin_sum_le_of_almostTransitive
    {ε : ℝ} (hAT : AlmostTransitive (T.state 0) ε)
    (hsymm0 : GraphSymmetric (T.state 0))
    (hloop0 : GraphAdjLoopless (T.state 0))
    (hα_nonneg : 0 ≤ α) (hε_le : ε ≤ α ^ (2 : ℕ)) :
    (∑ i : Fin T.length, 2 * (T.stageDeletionBudget i.val : ℝ)) ≤
      5 * α * (Fintype.card V : ℝ) ^ (2 : ℕ) := by
  rw [T.orderedStageBudget_fin_sum_eq_operation_sums]
  have hlow := T.operationOneStageDeleted_sum_le hα_nonneg
  have hhigh :=
    T.operationTwoStageDeleted_sum_le_of_almostTransitive
      hAT hsymm0 hloop0 hα_nonneg hε_le
  have hlow_two :
      (∑ i : T.OperationOneStage, 2 * T.operationOneStageDeleted i) ≤
        4 * α * (Fintype.card V : ℝ) ^ (2 : ℕ) := by
    have hsum :
        (∑ i : T.OperationOneStage, 2 * T.operationOneStageDeleted i) =
          2 * ∑ i : T.OperationOneStage, T.operationOneStageDeleted i := by
      rw [Finset.mul_sum]
    nlinarith
  have hhigh_two :
      (∑ i : T.OperationTwoStage, 2 * T.operationTwoStageDeleted i) ≤
        α * (Fintype.card V : ℝ) ^ (2 : ℕ) := by
    have hsum :
        (∑ i : T.OperationTwoStage, 2 * T.operationTwoStageDeleted i) =
          2 * ∑ i : T.OperationTwoStage, T.operationTwoStageDeleted i := by
      rw [Finset.mul_sum]
    nlinarith
  nlinarith

/--
The bound of `orderedStageBudget_fin_sum_le_of_almostTransitive` with the sum over
`Finset.range T.length`, the form of the hypothesis of
`componentGraphPartitionResultOfFiniteTraceStageBudgets`.
-/
theorem orderedStageBudget_range_sum_le_of_almostTransitive
    {ε : ℝ} (hAT : AlmostTransitive (T.state 0) ε)
    (hsymm0 : GraphSymmetric (T.state 0))
    (hloop0 : GraphAdjLoopless (T.state 0))
    (hα_nonneg : 0 ≤ α) (hε_le : ε ≤ α ^ (2 : ℕ)) :
    (∑ i ∈ Finset.range T.length, (2 * (T.stageDeletionBudget i : ℝ))) ≤
      5 * α * (Fintype.card V : ℝ) ^ (2 : ℕ) := by
  have hfin :=
    T.orderedStageBudget_fin_sum_le_of_almostTransitive
      hAT hsymm0 hloop0 hα_nonneg hε_le
  rw [← Fin.sum_univ_eq_sum_range
    (fun i : ℕ => 2 * (T.stageDeletionBudget i : ℝ)) T.length]
  exact hfin

/--
The Raz–Safra graph partition for a finite trace: if the initial graph is `ε`-almost transitive,
symmetric and loopless, `0 ≤ α`, `ε ≤ α²`, and the final graph is stable, then the components of
the final graph satisfy `ComponentGraphPartitionResult`.
-/
theorem componentGraphPartitionResultOfFiniteTraceAlmostTransitive
    {ε : ℝ} (hstable : GraphStable (T.state T.length) α)
    (hAT : AlmostTransitive (T.state 0) ε)
    (hsymm0 : GraphSymmetric (T.state 0))
    (hloop0 : GraphAdjLoopless (T.state 0))
    (hα_nonneg : 0 ≤ α) (hε_le : ε ≤ α ^ (2 : ℕ)) :
    ComponentGraphPartitionResult (T.state 0) (T.state T.length) α :=
  componentGraphPartitionResultOfFiniteTraceStageBudgets
    (V := V) (α := α) T hstable hsymm0
    (T.orderedStageBudget_range_sum_le_of_almostTransitive
      hAT hsymm0 hloop0 hα_nonneg hε_le)

end StageSums

section ExistenceEndpoint

variable [Nonempty V] [DecidableEq V]

/--
The Raz–Safra graph partition: for an `ε`-almost transitive, symmetric, loopless graph `E₀` with
`0 ≤ α` and `ε ≤ α²`, some descendant `Efinal` of `E₀` under the deletion process has components
satisfying `ComponentGraphPartitionResult E₀ Efinal α`. The final graph is the end of the trace of
`exists_stable_finiteConcreteDeletionTrace`, and the `5 α |V|²` bound on missing edges comes
from `orderedStageBudget_range_sum_le_of_almostTransitive`.
-/
theorem exists_componentGraphPartitionResult_of_almostTransitive
    (E₀ : V → V → Prop) {ε α : ℝ}
    (hAT : AlmostTransitive E₀ ε)
    (hsymm0 : GraphSymmetric E₀)
    (hloop0 : GraphAdjLoopless E₀)
    (hα_nonneg : 0 ≤ α) (hε_le : ε ≤ α ^ (2 : ℕ)) :
    ∃ Efinal : V → V → Prop,
      ConcreteGraphDeletionDescendant α E₀ Efinal ∧
        ComponentGraphPartitionResult E₀ Efinal α := by
  rcases exists_stable_finiteConcreteDeletionTrace
      (V := V) E₀ α with
    ⟨T, hstart, hstable⟩
  refine ⟨T.state T.length, ?_, ?_⟩
  · simpa [hstart] using T.final_descendant_start
  · have hAT_T : AlmostTransitive (T.state 0) ε := by
      simpa [hstart] using hAT
    have hsymm_T : GraphSymmetric (T.state 0) := by
      simpa [hstart] using hsymm0
    have hloop_T : GraphAdjLoopless (T.state 0) := by
      simpa [hstart] using hloop0
    have hres :=
      T.componentGraphPartitionResultOfFiniteTraceAlmostTransitive
        hstable hAT_T hsymm_T hloop_T hα_nonneg hε_le
    simpa [hstart] using hres

end ExistenceEndpoint

end FiniteConcreteDeletionTrace

end

end PCP.Graph
