import PCP.LDT.GraphDeletion.Separation

/-!
# Data of the two Raz–Safra deletion operations

`PCP.LDT.GraphDeletion.Process` shows that a graph that is not stable admits some strict
deletion step. The counting argument of the Raz–Safra proof, as used in the Moshkovitz–Raz
low-degree test, needs to know which operation was applied and to which pivot. This file defines
`OperationOneStepData` (a pivot of degree at most `2α|V|` in a nontrivial component, whose
incident edges are deleted) and `OperationTwoStepData` (a pivot of degree more than `2α|V|` with a
nonempty defect set and an edge from its neighbors into the defect set; all such edges are
deleted), proves that each gives a strict deletion step, and records the resulting separations.
-/

namespace PCP.Graph



noncomputable section

variable {V : Type*}

/-- Data of an Operation 1 step on `E`: a pivot that lies in a nontrivial component and has at most
`2α|V|` neighbors. The step deletes all edges at the pivot. -/
structure OperationOneStepData [Fintype V] (E : V → V → Prop) (α : ℝ) where
  pivot : V
  nontrivial : ∃ u : V, u ≠ pivot ∧ graphReach E pivot u
  degree_le :
    ((graphNeighborFinset E pivot).card : ℝ) ≤
      2 * α * (Fintype.card V : ℝ)

/-- Data of an Operation 2 step on `E`: a pivot `v` with nonempty defect set `D(v)`, more than
`2α|V|` neighbors, and some edge from a neighbor of `v` to a vertex of `D(v)`. The step deletes
all edges between the neighbors of `v` and `D(v)`. -/
structure OperationTwoStepData [Fintype V] (E : V → V → Prop) (α : ℝ) where
  pivot : V
  defect_nonempty : (graphDefectFinset E pivot).Nonempty
  neighbor_large :
    2 * α * (Fintype.card V : ℝ) <
      ((graphNeighborFinset E pivot).card : ℝ)
  crossing :
    ∃ w u : V,
      w ∈ graphNeighborFinset E pivot ∧
        u ∈ graphDefectFinset E pivot ∧ graphAdj E w u

namespace OperationOneStepData

variable [Fintype V] {E : V → V → Prop} {α : ℝ}

/-- The next graph after this Operation 1 step. -/
def next (S : OperationOneStepData E α) : V → V → Prop :=
  deleteIncident E S.pivot

/-- Operation 1 data gives a strict deletion step. -/
theorem deletionStep (S : OperationOneStepData E α) :
    GraphDeletionStep E S.next := by
  classical
  rcases S.nontrivial with ⟨u, hne, hreach⟩
  rcases graphNeighborFinset_nonempty_of_reachable_ne
      (E := E) (v := S.pivot) (u := u) hreach hne with
    ⟨w, hw⟩
  have hAdj : graphAdj E S.pivot w :=
    (mem_graphNeighborFinset_iff (E := E) (v := S.pivot) (w := w)).1 hw
  exact
    { subrelation := deleteIncident_subrelation E S.pivot
      strict_card := graphAdjEventCard_deleteIncident_lt (E := E) hAdj }

/-- Operation 1 isolates its pivot in the next graph. -/
theorem isolated (S : OperationOneStepData E α) :
    ∀ u : V, u ≠ S.pivot → ¬ graphReach S.next S.pivot u := by
  intro u hne
  exact graph_noReach_deleteIncident_pivot_ne (E := E) (v := S.pivot) hne

end OperationOneStepData

namespace OperationTwoStepData

variable [Fintype V] {E : V → V → Prop} {α : ℝ}

/-- The defect set `D(v)` of the pivot of an Operation 2 step. -/
def defect (S : OperationTwoStepData E α) : Finset V :=
  graphDefectFinset E S.pivot

/-- The neighbor set of the pivot of an Operation 2 step. -/
def neighbors (S : OperationTwoStepData E α) : Finset V :=
  graphNeighborFinset E S.pivot

/-- The next graph after this Operation 2 step. -/
def next (S : OperationTwoStepData E α) : V → V → Prop :=
  deleteBetweenNeighborDefect E S.pivot

/-- Operation 2 data gives a strict deletion step. -/
theorem deletionStep [DecidableEq V] (S : OperationTwoStepData E α) :
    GraphDeletionStep E S.next := by
  rcases S.crossing with ⟨w, u, hw, hu, hAdj⟩
  exact
    { subrelation := deleteBetweenNeighborDefect_subrelation E S.pivot
      strict_card := graphAdjEventCard_deleteBetweenNeighborDefect_lt
        (E := E) (v := S.pivot) (w := w) (u := u) hw hu hAdj }

/-- After an Operation 2 step, no defect vertex is connected to a neighbor of the pivot. -/
theorem neighbor_defect_separated (S : OperationTwoStepData E α) :
    ∀ (d n : V), d ∈ S.defect → n ∈ S.neighbors →
      ¬ graphReach S.next d n := by
  intro d n hd hn hreach
  have hnr :
      ¬ graphReach S.next n d :=
    graph_noReach_deleteBetweenNeighborDefect_neighbor_defect
      (E := E) (v := S.pivot) (w := n) (u := d) hn hd
  exact hnr (graphReach_symm hreach)

end OperationTwoStepData

section Existence

variable [Fintype V] {E : V → V → Prop} {α : ℝ}

/-- If `GraphNoOperationOne` fails, Operation 1 data exists. -/
theorem operationOneStepData_of_not_noOperationOne
    (hnot : ¬ GraphNoOperationOne E α) :
    Nonempty (OperationOneStepData E α) := by
  classical
  unfold GraphNoOperationOne at hnot
  rcases not_forall.mp hnot with ⟨v, hv⟩
  rcases Classical.not_imp.mp hv with ⟨hnontrivial, hnot_degree⟩
  exact ⟨OperationOneStepData.mk v hnontrivial (le_of_not_gt hnot_degree)⟩

/--
If Operation 1 is unavailable but Operation 2 is available, Operation 2 data exists; the
unavailability of Operation 1 supplies the degree bound `2α|V| < deg v`.
-/
theorem operationTwoStepData_of_noOperationOne_not_noOperationTwo
    (hno1 : GraphNoOperationOne E α) (hnot2 : ¬ GraphNoOperationTwo E) :
    Nonempty (OperationTwoStepData E α) := by
  classical
  unfold GraphNoOperationTwo at hnot2
  rcases not_forall.mp hnot2 with ⟨v, hv⟩
  rcases Classical.not_imp.mp hv with ⟨hdefNonempty, hnot_all_w⟩
  rcases not_forall.mp hnot_all_w with ⟨w, hnot_w⟩
  rcases not_forall.mp hnot_w with ⟨u, hnot_u⟩
  rcases Classical.not_imp.mp hnot_u with ⟨hw, hnot_after_hw⟩
  rcases Classical.not_imp.mp hnot_after_hw with ⟨hu, hnot_not_adj⟩
  have hAdj : graphAdj E w u := not_not.mp hnot_not_adj
  have huInfo :=
    (mem_graphDefectFinset_iff (E := E) (v := v) (w := u)).1 hu
  have hlarge :
      2 * α * (Fintype.card V : ℝ) <
        ((graphNeighborFinset E v).card : ℝ) :=
    hno1 v ⟨u, huInfo.2.1, huInfo.1⟩
  exact ⟨OperationTwoStepData.mk v hdefNonempty hlarge ⟨w, u, hw, hu, hAdj⟩⟩

end Existence

end

end PCP.Graph
