import ForMathlib.Order.DisjointSup
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.Card

/-! # Prescribed and forbidden edges of spanning subgraphs -/

namespace SimpleGraph

variable {V : Type*}

/-- A spanning subgraph is determined by the subset of the available edges that it uses. -/
def spanningSubgraphsEquivEdgeSubsets (G : SimpleGraph V) :
    {H : SimpleGraph V // H ≤ G} ≃ Set G.edgeSet where
  toFun H := Subtype.val ⁻¹' H.1.edgeSet
  invFun s := ⟨fromEdgeSet (Subtype.val '' s), by
    rw [← edgeSet_subset_edgeSet, edgeSet_fromEdgeSet]
    rintro e ⟨⟨⟨f, hf⟩, _, rfl⟩, _⟩
    exact hf⟩
  left_inv H := by
    apply Subtype.ext
    change fromEdgeSet (Subtype.val '' (Subtype.val ⁻¹' H.1.edgeSet : Set G.edgeSet)) = H.1
    rw [Set.image_preimage_eq_of_subset]
    · exact fromEdgeSet_edgeSet _
    · intro e he
      exact ⟨⟨e, edgeSet_mono H.2 he⟩, rfl⟩
  right_inv s := by
    change Subtype.val ⁻¹' (fromEdgeSet (Subtype.val '' s)).edgeSet = s
    rw [edgeSet_fromEdgeSet, sdiff_eq_left.mpr]
    · exact Set.preimage_image_eq _ Subtype.val_injective
    · refine Set.disjoint_left.mpr ?_
      rintro e ⟨f, _, rfl⟩ he
      exact G.not_isDiag_of_mem_edgeSet f.2 he

/-- Each available edge can independently be included or omitted. -/
theorem card_spanningSubgraphs (G : SimpleGraph V) [Finite G.edgeSet] :
    Nat.card {H : SimpleGraph V // H ≤ G} = 2 ^ Nat.card G.edgeSet := by
  classical
  let := Fintype.ofFinite G.edgeSet
  rw [Nat.card_congr (spanningSubgraphsEquivEdgeSubsets G),
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_set]

/-- Counting spanning subgraphs with a fixed number of edges is a binomial count. -/
theorem card_spanningSubgraphs_of_edgeCount (G : SimpleGraph V) [Finite G.edgeSet] (k : ℕ) :
    Nat.card {H : {H : SimpleGraph V // H ≤ G} // Nat.card H.1.edgeSet = k} =
      (Nat.card G.edgeSet).choose k := by
  classical
  let : Fintype G.edgeSet := Fintype.ofFinite _
  let e := (spanningSubgraphsEquivEdgeSubsets G).trans Fintype.finsetEquivSet.symm
  have hcard (H : {H : SimpleGraph V // H ≤ G}) : (e H).card = Nat.card H.1.edgeSet := by
    have hcoe : (e H : Set G.edgeSet) = Subtype.val ⁻¹' H.1.edgeSet :=
      Fintype.finsetEquivSet.apply_symm_apply ((spanningSubgraphsEquivEdgeSubsets G) H)
    have hsubset : H.1.edgeSet ⊆ Set.range (Subtype.val : G.edgeSet → Sym2 V) := by
      intro x hx
      exact ⟨⟨x, edgeSet_mono H.2 hx⟩, rfl⟩
    rw [← Set.ncard_coe_finset, hcoe,
      Set.ncard_preimage_of_injective_subset_range Subtype.val_injective hsubset]
    rfl
  let ek := e.subtypeEquiv (p := fun H => Nat.card H.1.edgeSet = k)
    (q := fun s => s.card = k) (fun H => by rw [hcard H])
  rw [Nat.card_congr ek,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_finset_len]

/-- Inside a host graph, the spanning subgraphs that contain all required edges
and avoid the forbidden edges are indexed by the spanning subgraphs on the optional edges. -/
def constrainedSpanningSubgraphsEquiv {G D E : SimpleGraph V} (hEG : E ≤ G)
    (hDE : Disjoint D E) :
    {H : SimpleGraph V // (Disjoint D H ∧ E ≤ H) ∧ H ≤ G} ≃
      {R : SimpleGraph V // R ≤ G \ (D ⊔ E)} := by
  let e := (disjointSupOrderIso hDE).symm.toEquiv
  have hle (H : {H : SimpleGraph V // Disjoint D H ∧ E ≤ H}) :
      H.1 ≤ G ↔ (e H).1 ≤ G := by
    change H.1 ≤ G ↔ H.1 \ E ≤ G
    refine ⟨fun h => sdiff_le.trans h, fun h => ?_⟩
    rw [← sup_sdiff_cancel_right H.2.2]
    exact sup_le hEG h
  exact (Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm.trans
    ((e.subtypeEquiv hle).trans
      ((Equiv.subtypeSubtypeEquivSubtypeInter _ _).trans
        (Equiv.subtypeEquivRight fun R => by
          rw [le_sdiff, and_comm, disjoint_comm])))

/-- The number of constrained spanning subgraphs is two to the number of optional edges. -/
theorem card_constrainedSpanningSubgraphs {G D E : SimpleGraph V}
    [Finite (G \ (D ⊔ E)).edgeSet] (hEG : E ≤ G) (hDE : Disjoint D E) :
    Nat.card {H : SimpleGraph V // (Disjoint D H ∧ E ≤ H) ∧ H ≤ G} =
      2 ^ Nat.card (G \ (D ⊔ E)).edgeSet :=
  (Nat.card_congr (constrainedSpanningSubgraphsEquiv hEG hDE)).trans (card_spanningSubgraphs _)

/-- There is a free choice exactly on the edges that are neither required nor forbidden. -/
theorem card_with_required_and_forbidden_edges [Finite V]
    {D E : SimpleGraph V} (hDE : Disjoint D E) :
    Nat.card {H : SimpleGraph V // Disjoint D H ∧ E ≤ H} =
      2 ^ Nat.card ((D ⊔ E)ᶜ).edgeSet := by
  rw [← Nat.card_congr (disjointSupOrderIso hDE).toEquiv]
  exact (Nat.card_congr (Equiv.subtypeEquivRight fun H =>
    le_compl_iff_disjoint_left.symm)).trans (card_spanningSubgraphs ((D ⊔ E)ᶜ))

/-- Count constrained graphs with exactly `k` additional edges. -/
theorem card_with_required_and_forbidden_edges_of_extraCount [Finite V]
    {D E : SimpleGraph V} (hDE : Disjoint D E) (k : ℕ) :
    Nat.card {H : {H : SimpleGraph V // Disjoint D H ∧ E ≤ H} //
        Nat.card (H.1 \ E).edgeSet = k} =
      (Nat.card ((D ⊔ E)ᶜ).edgeSet).choose k := by
  let e := (disjointSupOrderIso hDE).symm.toEquiv.trans
    (Equiv.subtypeEquivRight fun _ => le_compl_iff_disjoint_left.symm)
  exact (Nat.card_congr (e.subtypeEquiv (fun _ => Iff.rfl))).trans
    (card_spanningSubgraphs_of_edgeCount ((D ⊔ E)ᶜ) k)

end SimpleGraph
