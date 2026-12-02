import PCP.LDT.GraphDeletion.OperationData
import PCP.LDT.GraphDeletion.SeparationInvariant

/-!
# The Raz–Safra deletion process with its two operations

`PCP.LDT.GraphDeletion.Process` proves that any sequence of strict edge deletions terminates.
The Raz–Safra proof, as used in the Moshkovitz–Raz (MR) low-degree test, needs more: every step
must be Operation 1 or Operation 2, so that every deleted original edge has endpoints in different
components of the current graph. This file defines that step relation,
`ConcreteGraphDeletionStep`, and proves that from any finite graph some sequence of such steps
reaches a stable graph (one where neither operation applies) that is a subrelation of the original
graph and separates the endpoints of every deleted original edge
(`exists_stable_concreteGraphDeletionDescendant_with_invariants`).
-/

namespace PCP.Graph



noncomputable section

variable {V : Type*}

/-- One step of the Raz–Safra deletion algorithm: `E'` is obtained from `E` by Operation 1 or by
Operation 2. -/
inductive ConcreteGraphDeletionStep [Fintype V]
    (α : ℝ) (E E' : V → V → Prop) : Prop
  | operationOne (S : OperationOneStepData E α)
      (hE' : E' = OperationOneStepData.next S)
  | operationTwo (S : OperationTwoStepData E α)
      (hE' : E' = OperationTwoStepData.next S)

/--
The `Type`-valued version of `ConcreteGraphDeletionStep`, recording which operation was applied
and its data. Unlike the `Prop`, it can be eliminated into `Type`, which is needed to define
per-step quantities (such as the number of deleted edges) along an indexed trace.
-/
inductive ConcreteGraphDeletionStepData [Fintype V]
    (α : ℝ) (E E' : V → V → Prop) : Type _
  | operationOne (S : OperationOneStepData E α)
      (hE' : E' = OperationOneStepData.next S)
  | operationTwo (S : OperationTwoStepData E α)
      (hE' : E' = OperationTwoStepData.next S)

/-- Reachability by zero or more Raz–Safra deletion steps (`ConcreteGraphDeletionStep`). -/
def ConcreteGraphDeletionDescendant [Fintype V]
    (α : ℝ) (E Efinal : V → V → Prop) : Prop :=
  Relation.ReflTransGen (fun A B : V → V → Prop =>
    ConcreteGraphDeletionStep α A B) E Efinal

namespace ConcreteGraphDeletionStep

variable [Fintype V] {α : ℝ} {E E' : V → V → Prop}

/-- A Raz–Safra deletion step is a directed subrelation. -/
theorem subrelation (hstep : ConcreteGraphDeletionStep α E E') :
    GraphSubrelation E' E := by
  cases hstep with
  | operationOne S hE' =>
      subst E'
      exact deleteIncident_subrelation E S.pivot
  | operationTwo S hE' =>
      subst E'
      exact deleteBetweenNeighborDefect_subrelation E S.pivot

/-- A Raz–Safra deletion step is a strict deletion step (`GraphDeletionStep`). -/
theorem graphDeletionStep [DecidableEq V]
    (hstep : ConcreteGraphDeletionStep α E E') :
    GraphDeletionStep E E' := by
  cases hstep with
  | operationOne S hE' =>
      subst E'
      exact OperationOneStepData.deletionStep S
  | operationTwo S hE' =>
      subst E'
      exact OperationTwoStepData.deletionStep S

/-- A Raz–Safra deletion step preserves the deleted-original-edge separation invariant. -/
theorem deletedOriginalEdgesSeparated
    {E₀ : V → V → Prop} (hloop₀ : GraphAdjLoopless E₀)
    (hsep : DeletedOriginalEdgesSeparated E₀ E)
    (hstep : ConcreteGraphDeletionStep α E E') :
    DeletedOriginalEdgesSeparated E₀ E' := by
  cases hstep with
  | operationOne S hE' =>
      subst E'
      exact deletedOriginalEdgesSeparated_deleteIncident
        (E₀ := E₀) (Ecur := E) (v := S.pivot) hloop₀ hsep
  | operationTwo S hE' =>
      subst E'
      exact deletedOriginalEdgesSeparated_deleteBetweenNeighborDefect
        (E₀ := E₀) (Ecur := E) (v := S.pivot) hsep

/-- A Raz–Safra deletion step preserves symmetry. -/
theorem symmetric
    (hsymm : GraphSymmetric E)
    (hstep : ConcreteGraphDeletionStep α E E') :
    GraphSymmetric E' := by
  cases hstep with
  | operationOne S hE' =>
      subst E'
      exact graphSymmetric_deleteIncident
        (E := E) (v := S.pivot) hsymm
  | operationTwo S hE' =>
      subst E'
      exact graphSymmetric_deleteBetweenNeighborDefect
        (E := E) (v := S.pivot) hsymm

/-- A Raz–Safra deletion step preserves looplessness. -/
theorem loopless
    (hloop : GraphAdjLoopless E)
    (hstep : ConcreteGraphDeletionStep α E E') :
    GraphAdjLoopless E' :=
  graphAdjLoopless_of_subrelation
    (ConcreteGraphDeletionStep.subrelation hstep) hloop

end ConcreteGraphDeletionStep

namespace ConcreteGraphDeletionStepData

variable [Fintype V] {α : ℝ} {E E' : V → V → Prop}

/-- Forget `Type`-valued step data to the `Prop`-valued step relation. -/
theorem toStep (hstep : ConcreteGraphDeletionStepData α E E') :
    ConcreteGraphDeletionStep α E E' :=
  match hstep with
  | operationOne S hE' => ConcreteGraphDeletionStep.operationOne S hE'
  | operationTwo S hE' => ConcreteGraphDeletionStep.operationTwo S hE'

/-- Type-valued step data gives a directed subrelation. -/
theorem subrelation (hstep : ConcreteGraphDeletionStepData α E E') :
    GraphSubrelation E' E :=
  ConcreteGraphDeletionStep.subrelation hstep.toStep

/-- Type-valued step data gives an abstract strict deletion step. -/
theorem graphDeletionStep [DecidableEq V]
    (hstep : ConcreteGraphDeletionStepData α E E') :
    GraphDeletionStep E E' :=
  ConcreteGraphDeletionStep.graphDeletionStep hstep.toStep

/-- Type-valued step data preserves the deleted-original-edge separation invariant. -/
theorem deletedOriginalEdgesSeparated
    {E₀ : V → V → Prop} (hloop₀ : GraphAdjLoopless E₀)
    (hsep : DeletedOriginalEdgesSeparated E₀ E)
    (hstep : ConcreteGraphDeletionStepData α E E') :
    DeletedOriginalEdgesSeparated E₀ E' :=
  ConcreteGraphDeletionStep.deletedOriginalEdgesSeparated hloop₀ hsep hstep.toStep

/-- Type-valued step data preserves symmetry. -/
theorem symmetric
    (hsymm : GraphSymmetric E)
    (hstep : ConcreteGraphDeletionStepData α E E') :
    GraphSymmetric E' :=
  ConcreteGraphDeletionStep.symmetric hsymm hstep.toStep

/-- Type-valued step data preserves looplessness. -/
theorem loopless
    (hloop : GraphAdjLoopless E)
    (hstep : ConcreteGraphDeletionStepData α E E') :
    GraphAdjLoopless E' :=
  ConcreteGraphDeletionStep.loopless hloop hstep.toStep

end ConcreteGraphDeletionStepData

section Existence

variable [Fintype V] {E : V → V → Prop} {α : ℝ}

/--
If the current graph is not stable, Operation 1 or Operation 2 is
available.
-/
theorem exists_concreteGraphDeletionStep_of_not_stable
    (hnot : ¬ GraphStable E α) :
    ∃ E' : V → V → Prop, ConcreteGraphDeletionStep α E E' := by
  classical
  unfold GraphStable at hnot
  by_cases hno1 : GraphNoOperationOne E α
  · have hnot2 : ¬ GraphNoOperationTwo E := by
      intro hno2
      exact hnot ⟨hno1, hno2⟩
    rcases operationTwoStepData_of_noOperationOne_not_noOperationTwo
        (E := E) (α := α) hno1 hnot2 with ⟨S⟩
    exact ⟨OperationTwoStepData.next S,
      ConcreteGraphDeletionStep.operationTwo S rfl⟩
  · rcases operationOneStepData_of_not_noOperationOne
        (E := E) (α := α) hno1 with ⟨S⟩
    exact ⟨OperationOneStepData.next S,
      ConcreteGraphDeletionStep.operationOne S rfl⟩

/--
If the current graph is not stable, choose Operation 1 or Operation 2
operations as Type-valued step data.
-/
noncomputable def concreteGraphDeletionStepDataOfNotStable
    (hnot : ¬ GraphStable E α) :
    Σ E' : V → V → Prop, ConcreteGraphDeletionStepData α E E' := by
  classical
  unfold GraphStable at hnot
  by_cases hno1 : GraphNoOperationOne E α
  · have hnot2 : ¬ GraphNoOperationTwo E := by
      intro hno2
      exact hnot ⟨hno1, hno2⟩
    let S : OperationTwoStepData E α :=
      Classical.choice
        (operationTwoStepData_of_noOperationOne_not_noOperationTwo
          (E := E) (α := α) hno1 hnot2)
    exact ⟨OperationTwoStepData.next S,
      ConcreteGraphDeletionStepData.operationTwo S rfl⟩
  · let S : OperationOneStepData E α :=
      Classical.choice
        (operationOneStepData_of_not_noOperationOne
          (E := E) (α := α) hno1)
    exact ⟨OperationOneStepData.next S,
      ConcreteGraphDeletionStepData.operationOne S rfl⟩

end Existence

section Descent

variable [Fintype V] [DecidableEq V] {α : ℝ}

/-- Every finite graph has a stable descendant under Raz–Safra deletion steps. -/
theorem exists_stable_concreteGraphDeletionDescendant
    (E : V → V → Prop) (α : ℝ) :
    ∃ Efinal : V → V → Prop,
      ConcreteGraphDeletionDescendant α E Efinal ∧ GraphStable Efinal α := by
  classical
  let P : ℕ → Prop := fun n =>
    ∀ Ecur : V → V → Prop, graphAdjEventCard Ecur = n →
      ∃ Efinal : V → V → Prop,
        ConcreteGraphDeletionDescendant α Ecur Efinal ∧ GraphStable Efinal α
  have hP : ∀ n : ℕ, P n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro Ecur hcard
        by_cases hstable : GraphStable Ecur α
        · exact ⟨Ecur, Relation.ReflTransGen.refl, hstable⟩
        · rcases exists_concreteGraphDeletionStep_of_not_stable
              (E := Ecur) (α := α) hstable with
            ⟨Enext, hstep⟩
          have hlt : graphAdjEventCard Enext < n := by
            rw [← hcard]
            exact (ConcreteGraphDeletionStep.graphDeletionStep hstep).strict_card
          rcases ih (graphAdjEventCard Enext) hlt Enext rfl with
            ⟨Efinal, hdesc, hfinalStable⟩
          refine ⟨Efinal, ?_, hfinalStable⟩
          exact Relation.ReflTransGen.trans
            (Relation.ReflTransGen.single hstep) hdesc
  exact hP (graphAdjEventCard E) E rfl

end Descent

section Invariants

variable [Fintype V] {α : ℝ} {E Efinal : V → V → Prop}

/-- A Raz–Safra deletion descendant is a directed subrelation of its start. -/
theorem concreteGraphDeletionDescendant_subrelation
    (hdesc : ConcreteGraphDeletionDescendant α E Efinal) :
    GraphSubrelation Efinal E := by
  induction hdesc with
  | refl =>
      intro a b hab
      exact hab
  | tail hpath hstep ih =>
      intro a b hab
      exact ih a b (ConcreteGraphDeletionStep.subrelation hstep a b hab)

/-- A Raz–Safra deletion descendant is a `GraphDeletionDescendant`. -/
theorem concreteGraphDeletionDescendant_to_graphDeletionDescendant
    [DecidableEq V]
    (hdesc : ConcreteGraphDeletionDescendant α E Efinal) :
    GraphDeletionDescendant E Efinal := by
  induction hdesc with
  | refl =>
      exact Relation.ReflTransGen.refl
  | tail hpath hstep ih =>
      exact Relation.ReflTransGen.trans ih
        (Relation.ReflTransGen.single
          (ConcreteGraphDeletionStep.graphDeletionStep hstep))

omit [Fintype V] in
/-- At the initial graph, no original edge is missing. -/
theorem deletedOriginalEdgesSeparated_self (E : V → V → Prop) :
    DeletedOriginalEdgesSeparated E E := by
  intro a b hOrig hnot _hreach
  exact hnot hOrig

/--
Descendants preserve the invariant of the Raz–Safra proof: the endpoints of every original edge
that has been deleted lie in different components of the current graph.
-/
theorem concreteGraphDeletionDescendant_deletedOriginalEdgesSeparated
    {E₀ Efinal : V → V → Prop} (hloop₀ : GraphAdjLoopless E₀)
    (hdesc : ConcreteGraphDeletionDescendant α E₀ Efinal) :
    DeletedOriginalEdgesSeparated E₀ Efinal := by
  induction hdesc with
  | refl =>
      exact deletedOriginalEdgesSeparated_self E₀
  | tail hpath hstep ih =>
      exact ConcreteGraphDeletionStep.deletedOriginalEdgesSeparated
        (E₀ := E₀) hloop₀ ih hstep

/-- Raz–Safra deletion descendants preserve symmetry. -/
theorem concreteGraphDeletionDescendant_symmetric
    {E Efinal : V → V → Prop}
    (hdesc : ConcreteGraphDeletionDescendant α E Efinal)
    (hsymm : GraphSymmetric E) :
    GraphSymmetric Efinal := by
  induction hdesc with
  | refl =>
      exact hsymm
  | tail hpath hstep ih =>
      exact ConcreteGraphDeletionStep.symmetric ih hstep

/-- Raz–Safra deletion descendants preserve looplessness. -/
theorem concreteGraphDeletionDescendant_loopless
    {E Efinal : V → V → Prop}
    (hdesc : ConcreteGraphDeletionDescendant α E Efinal)
    (hloop : GraphAdjLoopless E) :
    GraphAdjLoopless Efinal := by
  induction hdesc with
  | refl =>
      exact hloop
  | tail hpath hstep ih =>
      exact ConcreteGraphDeletionStep.loopless ih hstep

end Invariants

section StableInvariantEndpoint

variable [Fintype V] [DecidableEq V]

/--
From any loopless finite graph `E₀`, some sequence of deletion steps reaches a stable graph
`Efinal` that is a subrelation of `E₀` and in which the endpoints of every original edge missing
from `Efinal` are not connected.
-/
theorem exists_stable_concreteGraphDeletionDescendant_with_invariants
    (E₀ : V → V → Prop) (α : ℝ) (hloop₀ : GraphAdjLoopless E₀) :
    ∃ Efinal : V → V → Prop,
      ConcreteGraphDeletionDescendant α E₀ Efinal ∧
        GraphSubrelation Efinal E₀ ∧
        DeletedOriginalEdgesSeparated E₀ Efinal ∧
        GraphStable Efinal α := by
  rcases exists_stable_concreteGraphDeletionDescendant
      (V := V) E₀ α with
    ⟨Efinal, hdesc, hstable⟩
  exact
    ⟨Efinal, hdesc,
      concreteGraphDeletionDescendant_subrelation (α := α) hdesc,
      concreteGraphDeletionDescendant_deletedOriginalEdgesSeparated
        (α := α) hloop₀ hdesc,
      hstable⟩

end StableInvariantEndpoint

end

end PCP.Graph
