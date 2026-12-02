import PCP.LDT.GraphDeletion.TraceInvariant

/-!
# The two deletion operations and termination of the deletion process

The Raz–Safra graph-partition lemma, as used in the Moshkovitz–Raz (MR) low-degree test, is
proved by repeatedly deleting edges from a graph until neither Operation 1 nor Operation 2
applies. This file defines the two operations (`deleteIncident`, `deleteBetweenNeighborDefect`)
and proves that if the graph is not stable, one of them strictly decreases the number of adjacent
ordered pairs (`exists_deletionStep_of_not_stable`). Hence every finite graph has a stable
descendant (`exists_stable_deletion_descendant`). The edge counting is in
`PCP.LDT.GraphDeletion.Accounting`.
-/

namespace PCP.Graph



noncomputable section

variable {V : Type*}

/-- Ordered pairs that are adjacent in the undirected graph associated to `E`. -/
@[reducible] def graphAdjEventFinset [Fintype V] (E : V → V → Prop) : Finset (V × V) := by
  classical
  exact (Finset.univ : Finset (V × V)).filter fun uv => graphAdj E uv.1 uv.2

@[simp] theorem mem_graphAdjEventFinset [Fintype V] (E : V → V → Prop) (a b : V) :
    (a, b) ∈ graphAdjEventFinset E ↔ graphAdj E a b := by
  classical
  unfold graphAdjEventFinset
  rw [Finset.mem_filter]
  simp

/-- The number of ordered pairs adjacent in the undirected graph associated to `E`. -/
def graphAdjEventCard [Fintype V] (E : V → V → Prop) : ℕ :=
  (graphAdjEventFinset E).card

/-- Operation 1: delete every directed edge incident to `v`. -/
def deleteIncident (E : V → V → Prop) (v : V) (a b : V) : Prop :=
  E a b ∧ a ≠ v ∧ b ≠ v

/-- Operation 2: delete every directed edge between the neighbor set of `v` and its defect set
`D(v)`, in either direction. -/
def deleteBetweenNeighborDefect [Fintype V]
    (E : V → V → Prop) (v : V) (a b : V) : Prop :=
  E a b ∧
    ¬ ((a ∈ graphNeighborFinset E v ∧ b ∈ graphDefectFinset E v) ∨
      (a ∈ graphDefectFinset E v ∧ b ∈ graphNeighborFinset E v))

/--
A strict deletion step: `E'` is a subrelation of `E` with strictly fewer adjacent ordered pairs.
-/
structure GraphDeletionStep [Fintype V] (E E' : V → V → Prop) where
  subrelation : GraphSubrelation E' E
  strict_card : graphAdjEventCard E' < graphAdjEventCard E

section Basic

variable [Fintype V] [DecidableEq V] {E : V → V → Prop} {v w u : V}

omit [Fintype V] [DecidableEq V] in
theorem deleteIncident_subrelation (E : V → V → Prop) (v : V) :
    GraphSubrelation (deleteIncident E v) E := by
  intro a b hab
  exact hab.1

omit [DecidableEq V] in
theorem deleteBetweenNeighborDefect_subrelation (E : V → V → Prop) (v : V) :
    GraphSubrelation (deleteBetweenNeighborDefect E v) E := by
  intro a b hab
  exact hab.1

omit [DecidableEq V] in
/-- If `v` reaches a vertex `u ≠ v`, then `v` has a neighbor. -/
theorem graphNeighborFinset_nonempty_of_reachable_ne
    (hreach : graphReach E v u) (hne : u ≠ v) :
    (graphNeighborFinset E v).Nonempty := by
  classical
  let S : Finset V := {v}
  have hvS : v ∈ S := by simp [S]
  have huNotS : u ∉ S := by
    simp [S, hne]
  rcases reflTransGen_crosses_finset
      (R := graphAdj E) S hvS huNotS hreach with
    ⟨a, haS, b, _hbNotS, hab⟩
  have hav : a = v := by
    simpa [S] using haS
  subst a
  exact ⟨b, (mem_graphNeighborFinset_iff (E := E) (v := v) (w := b)).2 hab⟩

omit [DecidableEq V] in
/-- If `v` has a neighbor, deleting all edges at `v` strictly decreases the number of adjacent
ordered pairs. -/
theorem graphAdjEventCard_deleteIncident_lt
    (hvw : graphAdj E v w) :
    graphAdjEventCard (deleteIncident E v) < graphAdjEventCard E := by
  classical
  let S' : Finset (V × V) := graphAdjEventFinset (deleteIncident E v)
  let S : Finset (V × V) := graphAdjEventFinset E
  have hsub : S' ⊆ S := by
    intro ab hab
    rcases ab with ⟨a, b⟩
    simp [S', S, graphAdj, deleteIncident] at hab ⊢
    rcases hab with hab | hba
    · exact Or.inl hab.1
    · exact Or.inr hba.1
  have hmemS : (v, w) ∈ S := by
    simp [S, hvw]
  have hnotS' : (v, w) ∉ S' := by
    simp [S', graphAdj, deleteIncident]
  have hne_sets : S' ≠ S := by
    intro h
    exact hnotS' (by simpa [h] using hmemS)
  have hssub : S' ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne_sets⟩
  exact Finset.card_lt_card hssub

omit [DecidableEq V] in
/--
If some neighbor `w` of `v` is adjacent to a defect vertex `u ∈ D(v)`, Operation 2 strictly
decreases the number of adjacent ordered pairs.
-/
theorem graphAdjEventCard_deleteBetweenNeighborDefect_lt
    (hw : w ∈ graphNeighborFinset E v)
    (hu : u ∈ graphDefectFinset E v)
    (hwu : graphAdj E w u) :
    graphAdjEventCard (deleteBetweenNeighborDefect E v) < graphAdjEventCard E := by
  classical
  let S' : Finset (V × V) := graphAdjEventFinset (deleteBetweenNeighborDefect E v)
  let S : Finset (V × V) := graphAdjEventFinset E
  have hsub : S' ⊆ S := by
    intro ab hab
    rcases ab with ⟨a, b⟩
    simp [S', S, graphAdj, deleteBetweenNeighborDefect] at hab ⊢
    rcases hab with hab | hba
    · exact Or.inl hab.1
    · exact Or.inr hba.1
  have hmemS : (w, u) ∈ S := by
    simp [S, hwu]
  have hnotS' : (w, u) ∉ S' := by
    simp [S', graphAdj, deleteBetweenNeighborDefect, hw, hu]
  have hne_sets : S' ≠ S := by
    intro h
    exact hnotS' (by simpa [h] using hmemS)
  have hssub : S' ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne_sets⟩
  exact Finset.card_lt_card hssub

end Basic

section Existence

variable [Fintype V] [DecidableEq V] {E : V → V → Prop} {α : ℝ}

omit [DecidableEq V] in
/--
If Operation 1 is available, the incident-edge deletion is a strict deletion
step.
-/
theorem exists_deletionStep_of_not_noOperationOne
    (hnot : ¬ GraphNoOperationOne E α) :
    ∃ E' : V → V → Prop, GraphDeletionStep E E' := by
  classical
  unfold GraphNoOperationOne at hnot
  rcases not_forall.mp hnot with ⟨v, hv⟩
  rcases Classical.not_imp.mp hv with ⟨hnontrivial, _hdegree⟩
  rcases hnontrivial with ⟨u, hne, hreach⟩
  rcases graphNeighborFinset_nonempty_of_reachable_ne
      (E := E) (v := v) (u := u) hreach hne with
    ⟨w, hw⟩
  have hvw : graphAdj E v w :=
    (mem_graphNeighborFinset_iff (E := E) (v := v) (w := w)).1 hw
  refine ⟨deleteIncident E v, ?_⟩
  exact
    { subrelation := deleteIncident_subrelation E v
      strict_card := graphAdjEventCard_deleteIncident_lt (E := E) hvw }

omit [DecidableEq V] in
/--
If Operation 2 is available, deleting the neighbor-defect cut is a strict
deletion step.
-/
theorem exists_deletionStep_of_not_noOperationTwo
    (hnot : ¬ GraphNoOperationTwo E) :
    ∃ E' : V → V → Prop, GraphDeletionStep E E' := by
  classical
  unfold GraphNoOperationTwo at hnot
  rcases not_forall.mp hnot with ⟨v, hv⟩
  rcases Classical.not_imp.mp hv with ⟨_hdefNonempty, hnot_all_w⟩
  rcases not_forall.mp hnot_all_w with ⟨w, hnot_w⟩
  rcases not_forall.mp hnot_w with ⟨u, hnot_u⟩
  rcases Classical.not_imp.mp hnot_u with ⟨hw, hnot_after_hw⟩
  rcases Classical.not_imp.mp hnot_after_hw with ⟨hu, hnot_not_adj⟩
  have hwu : graphAdj E w u := not_not.mp hnot_not_adj
  refine ⟨deleteBetweenNeighborDefect E v, ?_⟩
  exact
    { subrelation := deleteBetweenNeighborDefect_subrelation E v
      strict_card := graphAdjEventCard_deleteBetweenNeighborDefect_lt
        (E := E) (v := v) (w := w) (u := u) hw hu hwu }

omit [DecidableEq V] in
/--
One-step progress for the deletion algorithm: if Operation 1 or Operation 2 is available, there
is a strict deletion step.
-/
theorem exists_deletionStep_of_not_stable
    (hnot : ¬ (GraphNoOperationOne E α ∧ GraphNoOperationTwo E)) :
    ∃ E' : V → V → Prop, GraphDeletionStep E E' := by
  classical
  by_cases hno1 : GraphNoOperationOne E α
  · have hnot_no2 : ¬ GraphNoOperationTwo E := by
      intro hno2
      exact hnot ⟨hno1, hno2⟩
    exact exists_deletionStep_of_not_noOperationTwo (E := E) hnot_no2
  · exact exists_deletionStep_of_not_noOperationOne (E := E) (α := α) hno1

end Existence

section Descent

variable [Fintype V] [DecidableEq V] {α : ℝ}

/-- A graph is stable if neither Operation 1 nor Operation 2 is available. -/
def GraphStable (E : V → V → Prop) (α : ℝ) : Prop :=
  GraphNoOperationOne E α ∧ GraphNoOperationTwo E

/-- Reachability by zero or more strict deletion steps (`GraphDeletionStep`). -/
def GraphDeletionDescendant (E Efinal : V → V → Prop) : Prop :=
  Relation.ReflTransGen (fun A B : V → V → Prop => GraphDeletionStep A B) E Efinal

omit [DecidableEq V] in
/--
Every finite graph has a stable descendant under strict deletion steps; the proof is strong
induction on the number of adjacent ordered pairs, using `exists_deletionStep_of_not_stable`.

The statement does not record which operation was used at each step; the counting argument needs
that, and `exists_stable_concreteGraphDeletionDescendant` provides it.
-/
theorem exists_stable_deletion_descendant (E : V → V → Prop) (α : ℝ) :
    ∃ Efinal : V → V → Prop,
      GraphDeletionDescendant E Efinal ∧ GraphStable Efinal α := by
  classical
  let P : ℕ → Prop := fun n =>
    ∀ Ecur : V → V → Prop, graphAdjEventCard Ecur = n →
      ∃ Efinal : V → V → Prop,
        GraphDeletionDescendant Ecur Efinal ∧ GraphStable Efinal α
  have hP : ∀ n : ℕ, P n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro Ecur hcard
        by_cases hstable : GraphStable Ecur α
        · exact ⟨Ecur, Relation.ReflTransGen.refl, hstable⟩
        · rcases exists_deletionStep_of_not_stable (E := Ecur) (α := α) hstable with
            ⟨Enext, hstep⟩
          have hlt : graphAdjEventCard Enext < n := by
            rw [← hcard]
            exact hstep.strict_card
          rcases ih (graphAdjEventCard Enext) hlt Enext rfl with
            ⟨Efinal, hdesc, hfinalStable⟩
          refine ⟨Efinal, ?_, hfinalStable⟩
          exact Relation.ReflTransGen.trans
            (Relation.ReflTransGen.single hstep) hdesc
  exact hP (graphAdjEventCard E) E rfl

omit [DecidableEq V] in
/--
A deletion descendant is a directed subrelation of the starting graph.
-/
theorem graphDeletionDescendant_subrelation
    {E Efinal : V → V → Prop}
    (hdesc : GraphDeletionDescendant E Efinal) :
    GraphSubrelation Efinal E := by
  induction hdesc with
  | refl =>
      intro a b hab
      exact hab
  | tail hpath hstep ih =>
      intro a b hab
      exact ih a b (hstep.subrelation a b hab)

omit [DecidableEq V] in
/--
Every finite graph has a stable deletion descendant that is a directed subrelation of it.
-/
theorem exists_stable_deletion_descendant_subrelation
    (E : V → V → Prop) (α : ℝ) :
    ∃ Efinal : V → V → Prop,
      GraphDeletionDescendant E Efinal ∧
        GraphSubrelation Efinal E ∧ GraphStable Efinal α := by
  rcases exists_stable_deletion_descendant (V := V) E α with
    ⟨Efinal, hdesc, hstable⟩
  exact ⟨Efinal, hdesc, graphDeletionDescendant_subrelation hdesc, hstable⟩

end Descent

end

end PCP.Graph
