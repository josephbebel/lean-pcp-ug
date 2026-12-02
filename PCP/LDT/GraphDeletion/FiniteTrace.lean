import PCP.LDT.GraphDeletion.StepCounting

/-!
# Finite indexed deletion traces

This file defines `FiniteConcreteDeletionTrace`, a finite sequence of graphs
`state 0, …, state length` in which each graph arises from the previous one by Operation 1 or
Operation 2 of the Raz–Safra deletion process. This indexed form is what the edge-counting
argument of the Moshkovitz–Raz (MR) low-degree test uses: the original edges missing from the final
graph are covered by the union of the edges deleted at each step, and each step deletes at most
twice `stageDeletionBudget` ordered edges (the pivot degree for Operation 1, the defect-to-neighbor
cut for Operation 2).

The file also propagates symmetry, looplessness and the separation invariant along a trace, and
shows that every finite graph starts a trace ending in a stable graph
(`exists_stable_finiteConcreteDeletionTrace`).
-/

namespace PCP.Graph



noncomputable section

variable {V : Type*}

/-- A finite sequence of Raz–Safra deletion steps: graphs `state 0, …, state length` with step
data `step i` showing that `state (i + 1)` arises from `state i` by Operation 1 or 2. Values of
`state` beyond `length` are irrelevant. -/
structure FiniteConcreteDeletionTrace [Fintype V] (α : ℝ) where
  length : ℕ
  state : ℕ → V → V → Prop
  step :
    ∀ i : ℕ, i < length →
      ConcreteGraphDeletionStepData α (state i) (state (i + 1))

namespace FiniteConcreteDeletionTrace

variable [Fintype V] {α : ℝ} (T : FiniteConcreteDeletionTrace (V := V) α)

/-- Each adjacent transition in a finite deletion trace is monotone. -/
theorem monotone :
    ∀ i : ℕ, i < T.length →
      GraphSubrelation (T.state (i + 1)) (T.state i) := by
  intro i hi
  exact ConcreteGraphDeletionStepData.subrelation (T.step i hi)

/-- The original ordered edges missing from the final graph number at most the sum, over the
steps, of the ordered edges deleted at each step. -/
theorem eventCard_missing_final_le_sum_stageDeleted [DecidableEq V] :
    (eventCard (missingCurrentOrderedEdge (T.state 0) (T.state T.length)) : ℝ) ≤
      ∑ i ∈ Finset.range T.length,
        (eventCard (orderedDeletedAtStage T.state i) : ℝ) :=
  eventCard_missingCurrentOrderedEdge_le_sum_orderedDeletedAtStage
    T.state T.length T.monotone

/--
If step `i` deletes at most `budget i` ordered edges for each `i < length`, the ordered edges
missing from the final graph number at most `∑ i < length, budget i`.
-/
theorem eventCard_missing_final_le_sum_stageBudget
    [DecidableEq V] (budget : ℕ → ℝ)
    (hbudget :
      ∀ i : ℕ, i < T.length →
        (eventCard (orderedDeletedAtStage T.state i) : ℝ) ≤ budget i) :
    (eventCard (missingCurrentOrderedEdge (T.state 0) (T.state T.length)) : ℝ) ≤
      ∑ i ∈ Finset.range T.length, budget i := by
  have hcover := T.eventCard_missing_final_le_sum_stageDeleted
  refine hcover.trans ?_
  apply Finset.sum_le_sum
  intro i hi
  exact hbudget i (Finset.mem_range.mp hi)

/-- Every state in a finite deletion trace is a subrelation of the initial state. -/
theorem state_subrelation_start :
    ∀ i : ℕ, i ≤ T.length → GraphSubrelation (T.state i) (T.state 0) := by
  intro i hi
  induction i with
  | zero =>
      intro a b hab
      exact hab
  | succ i ih =>
      have hi_lt : i < T.length := Nat.lt_of_succ_le hi
      exact fun a b hab =>
        ih (Nat.le_of_lt hi_lt) a b (T.monotone i hi_lt a b hab)

/-- Every state in a finite deletion trace is a deletion descendant of the start. -/
theorem state_descendant_start :
    ∀ i : ℕ, i ≤ T.length →
      ConcreteGraphDeletionDescendant α (T.state 0) (T.state i) := by
  intro i hi
  induction i with
  | zero =>
      exact Relation.ReflTransGen.refl
  | succ i ih =>
      have hi_lt : i < T.length := Nat.lt_of_succ_le hi
      exact Relation.ReflTransGen.trans
        (ih (Nat.le_of_lt hi_lt))
        (Relation.ReflTransGen.single (T.step i hi_lt).toStep)

/-- The final state of a finite deletion trace is a deletion descendant of the initial state. -/
theorem final_descendant_start :
    ConcreteGraphDeletionDescendant α (T.state 0) (T.state T.length) :=
  T.state_descendant_start T.length le_rfl

/-- In a finite deletion trace, every later state descends from every earlier state. -/
theorem state_descendant_between :
    ∀ i j : ℕ, i ≤ j → j ≤ T.length →
      ConcreteGraphDeletionDescendant α (T.state i) (T.state j) := by
  intro i j hij hj
  induction j generalizing i with
  | zero =>
      have hi0 : i = 0 := Nat.eq_zero_of_le_zero hij
      subst i
      exact Relation.ReflTransGen.refl
  | succ j ih =>
      by_cases hij_last : i = j + 1
      · subst i
        exact Relation.ReflTransGen.refl
      · have hij_lt : i < j + 1 := lt_of_le_of_ne hij hij_last
        have hij_le_j : i ≤ j := Nat.le_of_lt_succ hij_lt
        have hj_lt : j < T.length := Nat.lt_of_succ_le hj
        exact Relation.ReflTransGen.trans
          (ih i hij_le_j (Nat.le_of_lt hj_lt))
          (Relation.ReflTransGen.single (T.step j hj_lt).toStep)

/-- Symmetry propagates through every state of a finite deletion trace. -/
theorem state_symmetric
    (hsymm0 : GraphSymmetric (T.state 0)) :
    ∀ i : ℕ, i ≤ T.length → GraphSymmetric (T.state i) := by
  intro i hi
  induction i with
  | zero =>
      exact hsymm0
  | succ i ih =>
      have hi_lt : i < T.length := Nat.lt_of_succ_le hi
      exact ConcreteGraphDeletionStepData.symmetric
        (ih (Nat.le_of_lt hi_lt)) (T.step i hi_lt)

/--
The number of undirected edges charged to step `i`: the degree of the pivot for an Operation 1
step, and the number of directed defect-to-neighbor pairs for an Operation 2 step (`0` for
`i ≥ length`).
-/
noncomputable def stageDeletionBudget [DecidableEq V] (i : ℕ) : ℕ :=
  if hi : i < T.length then
    match T.step i hi with
    | ConcreteGraphDeletionStepData.operationOne S _ =>
        (graphNeighborFinset (T.state i) S.pivot).card
    | ConcreteGraphDeletionStepData.operationTwo S _ =>
        (directedEdgesBetweenFinset (T.state i)
          (OperationTwoStepData.defect S) (OperationTwoStepData.neighbors S)).card
  else
    0

/--
If the initial graph is symmetric, step `i` deletes at most `2 * stageDeletionBudget i` ordered
edges.
-/
theorem eventCard_orderedDeletedAtStage_le_two_stageDeletionBudget
    [DecidableEq V] (hsymm0 : GraphSymmetric (T.state 0))
    {i : ℕ} (hi : i < T.length) :
    (eventCard (orderedDeletedAtStage T.state i) : ℕ) ≤
      2 * T.stageDeletionBudget i := by
  have hsymm_i : GraphSymmetric (T.state i) :=
    T.state_symmetric hsymm0 i (Nat.le_of_lt hi)
  unfold stageDeletionBudget
  simp [hi]
  cases hstep : T.step i hi with
  | operationOne S hnext =>
      simpa [hstep] using
        eventCard_orderedDeletedAtStage_le_of_operationOneStep
          (Eseq := T.state) (i := i) S hnext
  | operationTwo S hnext =>
      simpa [hstep] using
        eventCard_orderedDeletedAtStage_le_of_operationTwoStep
          (Eseq := T.state) (i := i) S hnext hsymm_i

/--
If the initial graph is symmetric, the original ordered edges missing from the final graph
number at most `∑ i < length, 2 * stageDeletionBudget i`.
-/
theorem eventCard_missing_final_le_sum_two_stageDeletionBudget
    [DecidableEq V] (hsymm0 : GraphSymmetric (T.state 0)) :
    (eventCard (missingCurrentOrderedEdge (T.state 0) (T.state T.length)) : ℝ) ≤
      ∑ i ∈ Finset.range T.length,
        (2 * (T.stageDeletionBudget i : ℝ)) := by
  apply T.eventCard_missing_final_le_sum_stageBudget
  intro i hi
  have hnat :=
    T.eventCard_orderedDeletedAtStage_le_two_stageDeletionBudget hsymm0 hi
  exact_mod_cast hnat

/-- Looplessness propagates through every state of a finite deletion trace. -/
theorem state_loopless
    (hloop0 : GraphAdjLoopless (T.state 0)) :
    ∀ i : ℕ, i ≤ T.length → GraphAdjLoopless (T.state i) := by
  intro i hi
  induction i with
  | zero =>
      exact hloop0
  | succ i ih =>
      have hi_lt : i < T.length := Nat.lt_of_succ_le hi
      exact ConcreteGraphDeletionStepData.loopless
        (ih (Nat.le_of_lt hi_lt)) (T.step i hi_lt)

/--
The deleted-original-edge separation invariant propagates through every state
of a finite deletion trace.
-/
theorem state_deletedOriginalEdgesSeparated
    (hloop0 : GraphAdjLoopless (T.state 0)) :
    ∀ i : ℕ, i ≤ T.length →
      DeletedOriginalEdgesSeparated (T.state 0) (T.state i) := by
  intro i hi
  induction i with
  | zero =>
      exact deletedOriginalEdgesSeparated_self (T.state 0)
  | succ i ih =>
      have hi_lt : i < T.length := Nat.lt_of_succ_le hi
      exact ConcreteGraphDeletionStepData.deletedOriginalEdgesSeparated
        (E₀ := T.state 0) hloop0
        (ih (Nat.le_of_lt hi_lt)) (T.step i hi_lt)

section StageSeparation

variable [DecidableEq V]

/--
If step `i` is an Operation 1 step, its pivot is isolated in every later
state of the finite trace.
-/
theorem operationOneStep_pivot_isolated_later
    {i j : ℕ} (hij : i < j) (hj : j ≤ T.length)
    (S : OperationOneStepData (T.state i) α)
    (hnext : T.state (i + 1) = OperationOneStepData.next S) :
    ∀ u : V, u ≠ S.pivot → ¬ graphReach (T.state j) S.pivot u := by
  intro u hne
  have hdescConcrete :
      ConcreteGraphDeletionDescendant α (T.state (i + 1)) (T.state j) :=
    T.state_descendant_between (i + 1) j (Nat.succ_le_of_lt hij) hj
  have hdesc :
      GraphDeletionDescendant (OperationOneStepData.next S) (T.state j) := by
    simpa [hnext] using
      concreteGraphDeletionDescendant_to_graphDeletionDescendant hdescConcrete
  exact not_graphReach_of_graphDeletionDescendant hdesc
    (OperationOneStepData.isolated S u hne)

/--
If step `i` is an Operation 2 step, every charged defect-neighbor pair is
separated in every later state of the finite trace.
-/
theorem operationTwoStep_pairs_separated_later
    {i j : ℕ} (hij : i < j) (hj : j ≤ T.length)
    (S : OperationTwoStepData (T.state i) α)
    (hnext : T.state (i + 1) = OperationTwoStepData.next S) :
    ∀ d n : V, d ∈ OperationTwoStepData.defect S →
      n ∈ OperationTwoStepData.neighbors S →
        ¬ graphReach (T.state j) d n := by
  intro d n hd hn
  have hdescConcrete :
      ConcreteGraphDeletionDescendant α (T.state (i + 1)) (T.state j) :=
    T.state_descendant_between (i + 1) j (Nat.succ_le_of_lt hij) hj
  have hdesc :
      GraphDeletionDescendant (OperationTwoStepData.next S) (T.state j) := by
    simpa [hnext] using
      concreteGraphDeletionDescendant_to_graphDeletionDescendant hdescConcrete
  exact not_graphReach_of_graphDeletionDescendant hdesc
    (OperationTwoStepData.neighbor_defect_separated S d n hd hn)

end StageSeparation

end FiniteConcreteDeletionTrace

section Existence

variable [Fintype V] [DecidableEq V]

/--
The Raz–Safra deletion algorithm terminates: every finite graph `E` is the initial state of a
finite trace whose final state is stable. This is the indexed version of
`exists_stable_concreteGraphDeletionDescendant`; the proof is strong induction on the number of
edges.
-/
theorem exists_stable_finiteConcreteDeletionTrace
    (E : V → V → Prop) (α : ℝ) :
    ∃ T : FiniteConcreteDeletionTrace (V := V) α,
      T.state 0 = E ∧ GraphStable (T.state T.length) α := by
  classical
  let P : ℕ → Prop := fun n =>
    ∀ Ecur : V → V → Prop, graphAdjEventCard Ecur = n →
      ∃ T : FiniteConcreteDeletionTrace (V := V) α,
        T.state 0 = Ecur ∧ GraphStable (T.state T.length) α
  have hP : ∀ n : ℕ, P n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro Ecur hcard
        by_cases hstable : GraphStable Ecur α
        · let T : FiniteConcreteDeletionTrace (V := V) α :=
            { length := 0
              state := fun _ => Ecur
              step := fun i hi => False.elim (Nat.not_lt_zero i hi) }
          exact ⟨T, rfl, hstable⟩
        · let stepData := concreteGraphDeletionStepDataOfNotStable
            (V := V) (E := Ecur) (α := α) hstable
          let Enext : V → V → Prop := stepData.1
          let hstep : ConcreteGraphDeletionStepData α Ecur Enext := stepData.2
          have hlt : graphAdjEventCard Enext < n := by
            rw [← hcard]
            exact (ConcreteGraphDeletionStepData.graphDeletionStep hstep).strict_card
          rcases ih (graphAdjEventCard Enext) hlt Enext rfl with
            ⟨Tnext, hstart_next, hstable_next⟩
          let T : FiniteConcreteDeletionTrace (V := V) α :=
            { length := Tnext.length + 1
              state := fun k =>
                match k with
                | 0 => Ecur
                | Nat.succ j => Tnext.state j
              step := by
                intro i hi
                cases i with
                | zero =>
                    change ConcreteGraphDeletionStepData α Ecur (Tnext.state 0)
                    rw [hstart_next]
                    exact hstep
                | succ i =>
                    have hi_next : i < Tnext.length :=
                      Nat.succ_lt_succ_iff.mp hi
                    exact Tnext.step i hi_next }
          refine ⟨T, rfl, ?_⟩
          simpa [T] using hstable_next
  exact hP (graphAdjEventCard E) E rfl

end Existence

end

end PCP.Graph
