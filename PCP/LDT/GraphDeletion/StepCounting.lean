import PCP.LDT.GraphDeletion.ConcreteProcess
import PCP.LDT.GraphDeletion.TraceCoverage

/-!
# Ordered edges deleted by one step

The original ordered edges missing from the final graph of a deletion trace are covered by the
union of the ordered edges deleted at each step (`PCP.LDT.GraphDeletion.TraceCoverage`). This
file bounds the number of ordered edges one step deletes: at most twice the pivot degree for
Operation 1, and, for a symmetric graph, at most twice the number of directed defect-to-neighbor
edges for Operation 2.
-/

namespace PCP.Graph



noncomputable section

variable {V : Type*}

section OperationOne

variable [Fintype V] [DecidableEq V] {E : V → V → Prop} {v : V}

/--
Operation 1 at `v` deletes at most `2 * deg v` ordered edges.
-/
theorem eventCard_orderedDeletedBetween_deleteIncident_le
    (E : V → V → Prop) (v : V) :
    (eventCard (orderedDeletedBetween E (deleteIncident E v)) : ℕ) ≤
      2 * (graphNeighborFinset E v).card := by
  classical
  let deleted : Finset (V × V) :=
    (Finset.univ : Finset (V × V)).filter
      (orderedDeletedBetween E (deleteIncident E v))
  let left : Finset (V × V) :=
    (graphNeighborFinset E v).map ⟨fun w : V => (v, w), by
      intro a b h
      exact congrArg Prod.snd h⟩
  let right : Finset (V × V) :=
    (graphNeighborFinset E v).map ⟨fun w : V => (w, v), by
      intro a b h
      exact congrArg Prod.fst h⟩
  have hsub : deleted ⊆ left ∪ right := by
    intro uv huv
    have hdel :
        orderedDeletedBetween E (deleteIncident E v) uv := by
      simpa [deleted] using huv
    rcases uv with ⟨a, b⟩
    rcases hdel with ⟨hab, hnot⟩
    by_cases ha : a = v
    · subst a
      have hb_neigh : b ∈ graphNeighborFinset E v := by
        exact (mem_graphNeighborFinset_iff (E := E) (v := v) (w := b)).2
          (Or.inl hab)
      exact Finset.mem_union_left _ (by
        rw [Finset.mem_map]
        exact ⟨b, hb_neigh, rfl⟩)
    · have hb : b = v := by
        by_contra hb
        exact hnot ⟨hab, ha, hb⟩
      subst b
      have ha_neigh : a ∈ graphNeighborFinset E v := by
        exact (mem_graphNeighborFinset_iff (E := E) (v := v) (w := a)).2
          (Or.inr hab)
      exact Finset.mem_union_right _ (by
        rw [Finset.mem_map]
        exact ⟨a, ha_neigh, rfl⟩)
  have hcard_deleted : deleted.card ≤ (left ∪ right).card :=
    Finset.card_le_card hsub
  have hcard_union : (left ∪ right).card ≤ left.card + right.card :=
    Finset.card_union_le left right
  have hleft : left.card = (graphNeighborFinset E v).card := by
    simp [left]
  have hright : right.card = (graphNeighborFinset E v).card := by
    simp [right]
  have hnat : deleted.card ≤ 2 * (graphNeighborFinset E v).card := by
    calc
      deleted.card ≤ (left ∪ right).card := hcard_deleted
      _ ≤ left.card + right.card := hcard_union
      _ = 2 * (graphNeighborFinset E v).card := by
        rw [hleft]
        omega
  simpa [eventCard, deleted]
    using hnat

end OperationOne

section OperationTwo

variable [Fintype V] [DecidableEq V] {E : V → V → Prop} {v : V}

/--
For a symmetric graph, Operation 2 at `v` deletes at most twice as many ordered edges as there
are directed edges from the defect set `D(v)` to the neighbor set of `v`.
-/
theorem eventCard_orderedDeletedBetween_deleteBetweenNeighborDefect_le
    (E : V → V → Prop) (v : V) (hsymm : GraphSymmetric E) :
    (eventCard
        (orderedDeletedBetween E (deleteBetweenNeighborDefect E v)) : ℕ) ≤
      2 *
        (directedEdgesBetweenFinset E
          (graphDefectFinset E v) (graphNeighborFinset E v)).card := by
  classical
  let D : Finset V := graphDefectFinset E v
  let N : Finset V := graphNeighborFinset E v
  let cut : Finset (V × V) := directedEdgesBetweenFinset E D N
  let cutSwap : Finset (V × V) :=
    cut.map ⟨fun uv : V × V => (uv.2, uv.1), by
      intro x y h
      cases x
      cases y
      simp at h
      simp [h.1, h.2]⟩
  let deleted : Finset (V × V) :=
    (Finset.univ : Finset (V × V)).filter
      (orderedDeletedBetween E (deleteBetweenNeighborDefect E v))
  have hsub : deleted ⊆ cut ∪ cutSwap := by
    intro uv huv
    have hdel :
        orderedDeletedBetween E (deleteBetweenNeighborDefect E v) uv := by
      simpa [deleted] using huv
    rcases uv with ⟨a, b⟩
    rcases hdel with ⟨hab, hnot⟩
    have hcross :
        (a ∈ N ∧ b ∈ D) ∨ (a ∈ D ∧ b ∈ N) := by
      by_contra hcross
      exact hnot ⟨hab, by simpa [D, N] using hcross⟩
    rcases hcross with hND | hDN
    · have hba : E b a := hsymm a b hab
      have hbase : (b, a) ∈ cut := by
        simp [cut, directedEdgesBetweenFinset, D, N, hND.1, hND.2, hba]
      exact Finset.mem_union_right _ (by
        rw [Finset.mem_map]
        exact ⟨(b, a), hbase, rfl⟩)
    · have hbase : (a, b) ∈ cut := by
        simp [cut, directedEdgesBetweenFinset, D, N, hDN.1, hDN.2, hab]
      exact Finset.mem_union_left _ hbase
  have hcard_deleted : deleted.card ≤ (cut ∪ cutSwap).card :=
    Finset.card_le_card hsub
  have hcard_union : (cut ∪ cutSwap).card ≤ cut.card + cutSwap.card :=
    Finset.card_union_le cut cutSwap
  have hswap : cutSwap.card = cut.card := by
    simp [cutSwap]
  have hnat : deleted.card ≤ 2 * cut.card := by
    calc
      deleted.card ≤ (cut ∪ cutSwap).card := hcard_deleted
      _ ≤ cut.card + cutSwap.card := hcard_union
      _ = 2 * cut.card := by
        rw [hswap]
        omega
  simpa [eventCard, deleted, cut, D, N]
    using hnat

end OperationTwo

section StageBounds

variable [Fintype V] [DecidableEq V]
variable {Eseq : ℕ → V → V → Prop} {α : ℝ} {i : ℕ}

/-- If step `i` of a sequence `Eseq` is an Operation 1 step, it deletes at most twice the pivot
degree in ordered edges. -/
theorem eventCard_orderedDeletedAtStage_le_of_operationOneStep
    (S : OperationOneStepData (Eseq i) α)
    (hnext : Eseq (i + 1) = OperationOneStepData.next S) :
    (eventCard (orderedDeletedAtStage Eseq i) : ℕ) ≤
      2 * (graphNeighborFinset (Eseq i) S.pivot).card := by
  rw [orderedDeletedAtStage_eq_between, hnext]
  exact eventCard_orderedDeletedBetween_deleteIncident_le (Eseq i) S.pivot

/-- If step `i` of a sequence `Eseq` is an Operation 2 step on a symmetric graph, it deletes at
most twice the number of directed defect-to-neighbor edges in ordered edges. -/
theorem eventCard_orderedDeletedAtStage_le_of_operationTwoStep
    (S : OperationTwoStepData (Eseq i) α)
    (hnext : Eseq (i + 1) = OperationTwoStepData.next S)
    (hsymm : GraphSymmetric (Eseq i)) :
    (eventCard (orderedDeletedAtStage Eseq i) : ℕ) ≤
      2 *
        (directedEdgesBetweenFinset (Eseq i)
          (OperationTwoStepData.defect S) (OperationTwoStepData.neighbors S)).card := by
  rw [orderedDeletedAtStage_eq_between, hnext]
  exact eventCard_orderedDeletedBetween_deleteBetweenNeighborDefect_le
    (Eseq i) S.pivot hsymm

end StageBounds

end

end PCP.Graph
