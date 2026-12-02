import PCP.LDT.GraphDeletion.Process

/-!
# Separation facts for the two deletion operations

`PCP.LDT.GraphDeletion.Process` proves that the two Raz–Safra deletion operations strictly
decrease the edge set. The charging argument of the counting proof also needs what they
disconnect: Operation 1 isolates its pivot, and Operation 2 disconnects the defect set of the
pivot from the pivot and from all its neighbors. This file proves these one-step facts, and that
two vertices disconnected in a graph stay disconnected in every deletion descendant.
-/

namespace PCP.Graph



noncomputable section

variable {V : Type*}

section OperationOne

variable {E : V → V → Prop} {v u : V}

/-- After Operation 1 at `v`, the pivot has no adjacent vertex. -/
theorem deleteIncident_pivot_isolated :
    ∀ w : V, ¬ graphAdj (deleteIncident E v) v w := by
  intro w hAdj
  rcases hAdj with h | h
  · exact h.2.1 rfl
  · exact h.2.2 rfl

/-- Operation 1 separates the chosen vertex from every distinct vertex. -/
theorem graph_noReach_deleteIncident_pivot_ne (hne : u ≠ v) :
    ¬ graphReach (deleteIncident E v) v u :=
  graph_noReach_ne_of_isolated
    (E := deleteIncident E v) deleteIncident_pivot_isolated hne

end OperationOne

section OperationTwo

variable [Fintype V]
variable {E : V → V → Prop} {v w u : V}

/-- Operation 2 leaves the pivot-neighbor adjacency in place. -/
theorem graphAdj_deleteBetweenNeighborDefect_pivot_neighbor
    (hw : w ∈ graphNeighborFinset E v) :
    graphAdj (deleteBetweenNeighborDefect E v) v w := by
  classical
  have hwAdj : graphAdj E v w :=
    (mem_graphNeighborFinset_iff (E := E) (v := v) (w := w)).1 hw
  have hv_not_def : v ∉ graphDefectFinset E v := by
    intro hv
    have hvInfo :=
      (mem_graphDefectFinset_iff (E := E) (v := v) (w := v)).1 hv
    exact hvInfo.2.1 rfl
  have hw_not_def : w ∉ graphDefectFinset E v := by
    intro hdef
    have hdefInfo :=
      (mem_graphDefectFinset_iff (E := E) (v := v) (w := w)).1 hdef
    exact hdefInfo.2.2 hwAdj
  rcases hwAdj with hvw | hwv
  · exact Or.inl ⟨hvw, by simp [hv_not_def, hw_not_def]⟩
  · exact Or.inr ⟨hwv, by simp [hv_not_def, hw_not_def]⟩

/-- Operation 2 deletes every adjacency from the neighbor side to the defect side. -/
theorem not_graphAdj_deleteBetweenNeighborDefect_neighbor_defect
    (hw : w ∈ graphNeighborFinset E v) (hu : u ∈ graphDefectFinset E v) :
    ¬ graphAdj (deleteBetweenNeighborDefect E v) w u := by
  intro hAdj
  rcases hAdj with hwu | huw
  · exact hwu.2 (Or.inl ⟨hw, hu⟩)
  · exact huw.2 (Or.inr ⟨hu, hw⟩)

/--
Operation 2 disconnects the pivot from every vertex of its defect set. Together with
`not_graphReach_of_graphDeletionDescendant`, this separation persists in all later graphs.
-/
theorem graph_noReach_deleteBetweenNeighborDefect_pivot_defect
    (hu : u ∈ graphDefectFinset E v) :
    ¬ graphReach (deleteBetweenNeighborDefect E v) v u := by
  classical
  apply graph_noReach_defect_after_cut
    (E := E) (E' := deleteBetweenNeighborDefect E v) (u := u) (v := v)
  · intro a b hab
    rcases hab with hab | hba
    · exact Or.inl hab.1
    · exact Or.inr hba.1
  · intro n d hn hd
    exact not_graphAdj_deleteBetweenNeighborDefect_neighbor_defect
      (E := E) (v := v) hn hd
  · exact hu

/--
Operation 2 disconnects every neighbor of the pivot from every vertex of its defect set.
-/
theorem graph_noReach_deleteBetweenNeighborDefect_neighbor_defect
    (hw : w ∈ graphNeighborFinset E v) (hu : u ∈ graphDefectFinset E v) :
    ¬ graphReach (deleteBetweenNeighborDefect E v) w u := by
  intro hreach
  have hvw : graphAdj (deleteBetweenNeighborDefect E v) v w :=
    graphAdj_deleteBetweenNeighborDefect_pivot_neighbor (E := E) (v := v) hw
  have hvu : graphReach (deleteBetweenNeighborDefect E v) v u :=
    graphReach_trans (graphReach_single hvw) hreach
  exact graph_noReach_deleteBetweenNeighborDefect_pivot_defect
    (E := E) (v := v) hu hvu

end OperationTwo

section Persistence

variable {E E' Efinal : V → V → Prop} {a b : V}

/-- Reachability is monotone under undirected subgraphs. -/
theorem graphReach_mono_of_graphAdjSubgraph
    (hsub : GraphAdjSubgraph E' E) (hreach : graphReach E' a b) :
    graphReach E a b := by
  induction hreach with
  | refl =>
      exact graphReach_refl E a
  | tail hpath hAdj ih =>
      exact graphReach_tail ih (hsub _ _ hAdj)

/-- Directed subrelations also give monotonicity of undirected reachability. -/
theorem graphReach_mono_of_subrelation
    (hsub : GraphSubrelation E' E) (hreach : graphReach E' a b) :
    graphReach E a b :=
  graphReach_mono_of_graphAdjSubgraph
    (graphAdjSubgraph_of_subrelation (Ecur := E') (E₀ := E) hsub) hreach

variable [Fintype V]

/-- A deletion descendant is an undirected subgraph of the starting graph. -/
theorem graphDeletionDescendant_adjSubgraph
    (hdesc : GraphDeletionDescendant E Efinal) :
    GraphAdjSubgraph Efinal E :=
  graphAdjSubgraph_of_subrelation
    (Ecur := Efinal) (E₀ := E)
    (graphDeletionDescendant_subrelation hdesc)

/--
Once two vertices are disconnected in a current graph, they remain
disconnected in every later deletion descendant.
-/
theorem not_graphReach_of_graphDeletionDescendant
    (hdesc : GraphDeletionDescendant E Efinal)
    (hno : ¬ graphReach E a b) :
    ¬ graphReach Efinal a b := by
  intro hreach
  exact hno (graphReach_mono_of_graphAdjSubgraph
    (graphDeletionDescendant_adjSubgraph hdesc) hreach)

end Persistence

end

end PCP.Graph
