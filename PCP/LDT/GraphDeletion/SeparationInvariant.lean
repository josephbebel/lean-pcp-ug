import PCP.LDT.GraphDeletion.Separation

/-!
# Preservation of the deleted-edge separation invariant

The Raz–Safra deletion proof (as used in the Moshkovitz–Raz low-degree test) maintains the
invariant `DeletedOriginalEdgesSeparated`: every original edge missing from the current graph has
its endpoints in different components of the current graph. This file proves that each of the two
deletion operations preserves this invariant, and that both preserve symmetry of the edge
relation.
-/

namespace PCP.Graph



noncomputable section

variable {V : Type*}

/-- The undirected graph associated to an edge predicate has no loops. -/
def GraphAdjLoopless (E : V → V → Prop) : Prop :=
  ∀ v : V, ¬ graphAdj E v v

/-- The edge relation `E` is symmetric. -/
def GraphSymmetric (E : V → V → Prop) : Prop :=
  ∀ a b : V, E a b → E b a

section RelationProperties

variable {E E' : V → V → Prop}

/-- Looplessness descends along directed subrelations. -/
theorem graphAdjLoopless_of_subrelation
    (hsub : GraphSubrelation E' E) (hloop : GraphAdjLoopless E) :
    GraphAdjLoopless E' := by
  intro v hv
  exact hloop v ((graphAdjSubgraph_of_subrelation hsub) v v hv)

end RelationProperties

section OperationOne

variable {E₀ Ecur : V → V → Prop} {v : V}

/--
Operation 1 preserves the deleted-original-edge separation invariant.  The
loopless hypothesis is necessary because deleting a loop at the pivot could
not separate the pivot from itself.
-/
theorem deletedOriginalEdgesSeparated_deleteIncident
    (hloop₀ : GraphAdjLoopless E₀)
    (hsep : DeletedOriginalEdgesSeparated E₀ Ecur) :
    DeletedOriginalEdgesSeparated E₀ (deleteIncident Ecur v) := by
  intro a b hOrig hnotNext hreachNext
  let Enext : V → V → Prop := deleteIncident Ecur v
  have hsubNext : GraphSubrelation Enext Ecur :=
    deleteIncident_subrelation Ecur v
  by_cases hcur : graphAdj Ecur a b
  · have hincident : a = v ∨ b = v := by
      by_cases ha : a = v
      · exact Or.inl ha
      · by_cases hb : b = v
        · exact Or.inr hb
        · exfalso
          apply hnotNext
          rcases hcur with hab | hba
          · exact Or.inl ⟨hab, ha, hb⟩
          · exact Or.inr ⟨hba, hb, ha⟩
    rcases hincident with ha | hb
    · subst a
      have hbne : b ≠ v := by
        intro hb
        subst b
        exact False.elim (hloop₀ v hOrig)
      exact graph_noReach_deleteIncident_pivot_ne
        (E := Ecur) (v := v) (u := b) hbne hreachNext
    · subst b
      have hane : a ≠ v := by
        intro ha
        subst a
        exact False.elim (hloop₀ v hOrig)
      exact graph_noReach_deleteIncident_pivot_ne
        (E := Ecur) (v := v) (u := a) hane (graphReach_symm hreachNext)
  · exact hsep a b hOrig hcur
      (graphReach_mono_of_subrelation hsubNext hreachNext)

end OperationOne

section Symmetry

variable [Fintype V] {E : V → V → Prop} {v : V}

omit [Fintype V] in
/-- Operation 1 preserves symmetry. -/
theorem graphSymmetric_deleteIncident
    (hsymm : GraphSymmetric E) :
    GraphSymmetric (deleteIncident E v) := by
  intro a b hab
  exact ⟨hsymm a b hab.1, hab.2.2, hab.2.1⟩

/-- Operation 2 preserves symmetry. -/
theorem graphSymmetric_deleteBetweenNeighborDefect
    (hsymm : GraphSymmetric E) :
    GraphSymmetric (deleteBetweenNeighborDefect E v) := by
  intro a b hab
  refine ⟨hsymm a b hab.1, ?_⟩
  intro hcross
  apply hab.2
  rcases hcross with h | h
  · exact Or.inr ⟨h.2, h.1⟩
  · exact Or.inl ⟨h.2, h.1⟩

end Symmetry

section OperationTwo

variable [Fintype V] {E₀ Ecur : V → V → Prop} {v : V}

/-- A current adjacency removed by Operation 2 must cross the neighbor/defect cut. -/
theorem operationTwo_crossing_of_current_adj_not_next
    {a b : V} (hcur : graphAdj Ecur a b)
    (hnotNext : ¬ graphAdj (deleteBetweenNeighborDefect Ecur v) a b) :
    (a ∈ graphNeighborFinset Ecur v ∧ b ∈ graphDefectFinset Ecur v) ∨
      (a ∈ graphDefectFinset Ecur v ∧ b ∈ graphNeighborFinset Ecur v) := by
  classical
  rcases hcur with hab | hba
  · by_contra hcross
    apply hnotNext
    exact Or.inl ⟨hab, hcross⟩
  · by_contra hcross
    apply hnotNext
    have hcross_ba :
        ¬ ((b ∈ graphNeighborFinset Ecur v ∧ a ∈ graphDefectFinset Ecur v) ∨
          (b ∈ graphDefectFinset Ecur v ∧ a ∈ graphNeighborFinset Ecur v)) := by
      intro h
      rcases h with h | h
      · exact hcross (Or.inr ⟨h.2, h.1⟩)
      · exact hcross (Or.inl ⟨h.2, h.1⟩)
    exact Or.inr ⟨hba, hcross_ba⟩

/--
Operation 2 preserves the deleted-original-edge separation invariant. Edges deleted earlier stay
separated because reachability is monotone; an edge deleted by this operation joins a neighbor of
the pivot to its defect set, and `graph_noReach_deleteBetweenNeighborDefect_neighbor_defect`
shows its endpoints are disconnected afterwards.
-/
theorem deletedOriginalEdgesSeparated_deleteBetweenNeighborDefect
    (hsep : DeletedOriginalEdgesSeparated E₀ Ecur) :
    DeletedOriginalEdgesSeparated E₀ (deleteBetweenNeighborDefect Ecur v) := by
  intro a b hOrig hnotNext hreachNext
  let Enext : V → V → Prop := deleteBetweenNeighborDefect Ecur v
  have hsubNext : GraphSubrelation Enext Ecur :=
    deleteBetweenNeighborDefect_subrelation Ecur v
  by_cases hcur : graphAdj Ecur a b
  · rcases operationTwo_crossing_of_current_adj_not_next
        (Ecur := Ecur) (v := v) hcur hnotNext with hcross | hcross
    · exact graph_noReach_deleteBetweenNeighborDefect_neighbor_defect
        (E := Ecur) (v := v) (w := a) (u := b) hcross.1 hcross.2 hreachNext
    · exact graph_noReach_deleteBetweenNeighborDefect_neighbor_defect
        (E := Ecur) (v := v) (w := b) (u := a) hcross.2 hcross.1
        (graphReach_symm hreachNext)
  · exact hsep a b hOrig hcur
      (graphReach_mono_of_subrelation hsubNext hreachNext)

end OperationTwo

end

end PCP.Graph
