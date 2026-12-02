import Games.FeigeKilian.McKayWormald.Lemma34.PrescribedGraph

/-!
# McKay--Wormald: two-support class as a prescribed residual graph

When two ordered endpoint pairs are not already edges of the fixed double-link graph `D`, their
simultaneous support condition says exactly that the residual graph contains the union of the two
edges.  This finite identity connects the two-support incidence identity with the prescribed-graph
probability estimate of Lemma 3.4.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical

/-- For two non-loop pairs that are not edges of `D`, the residual graphs supporting both are
exactly those containing the union of the two edges. -/
theorem mckayWormaldCleanResidualGraph_withTwoSupportEdges_card_eq_prescribedGraph_card
    {n d : ℕ} (D : SimpleGraph (Fin n))
    (e f : Fin n × Fin n)
    (he : e.1 ≠ e.2) (hf : f.1 ≠ f.2)
    (hDe : ¬ D.Adj e.1 e.2) (hDf : ¬ D.Adj f.1 f.2) :
    Fintype.card
        (mckayWormaldCleanResidualGraphWithTwoSupportEdges (d := d) D e f) =
      Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D (SimpleGraph.edge e.1 e.2 ⊔ SimpleGraph.edge f.1 f.2)) := by
  let G : SimpleGraph (Fin n) :=
    SimpleGraph.edge e.1 e.2 ⊔ SimpleGraph.edge f.1 f.2
  let A := mckayWormaldCleanResidualGraphWithTwoSupportEdges (d := d) D e f
  let B := mckayWormaldCleanResidualGraphWithPrescribedGraph (d := d) D G
  have hGe (u v : Fin n) : G.Adj u v ↔
      (SimpleGraph.edge e.1 e.2).Adj u v ∨
        (SimpleGraph.edge f.1 f.2).Adj u v := by
    simp [G, SimpleGraph.sup_adj]
  let equiv : A ≃ B :=
    { toFun := fun S =>
        ⟨S.1, by
          intro u v huv
          rw [hGe] at huv
          rcases huv with huv | huv
          · rcases (SimpleGraph.edge_adj e.1 e.2 u v).mp huv with huv | huv
            · rcases huv with ⟨rfl, rfl⟩
              rcases S.2.1 with hD | hS
              · exact (hDe hD).elim
              · exact hS
            · rcases huv with ⟨rfl, rfl⟩
              rcases S.2.1 with hD | hS
              · exact (hDe hD).elim
              · exact (S.1.1.adj_comm e.1 e.2).mp hS
          · rcases (SimpleGraph.edge_adj f.1 f.2 u v).mp huv with huv | huv
            · rcases huv with ⟨rfl, rfl⟩
              rcases S.2.2 with hD | hS
              · exact (hDf hD).elim
              · exact hS
            · rcases huv with ⟨rfl, rfl⟩
              rcases S.2.2 with hD | hS
              · exact (hDf hD).elim
              · exact (S.1.1.adj_comm f.1 f.2).mp hS⟩
      invFun := fun S =>
        ⟨S.1, by
          constructor
          · by_cases hD : D.Adj e.1 e.2
            · exact Or.inl hD
            · exact Or.inr (S.2 e.1 e.2 (by
                rw [hGe]
                exact Or.inl ((SimpleGraph.edge_adj e.1 e.2 e.1 e.2).mpr
                  ⟨Or.inl ⟨rfl, rfl⟩, he⟩)))
          · by_cases hD : D.Adj f.1 f.2
            · exact Or.inl hD
            · exact Or.inr (S.2 f.1 f.2 (by
                rw [hGe]
                exact Or.inr ((SimpleGraph.edge_adj f.1 f.2 f.1 f.2).mpr
                  ⟨Or.inl ⟨rfl, rfl⟩, hf⟩)))⟩
      left_inv := by
        intro S
        rfl
      right_inv := by
        intro S
        rfl }
  exact Fintype.card_congr equiv

/-- For two non-loop pairs, the number of residual graphs supporting both is given by four cases
according to which pairs are already edges of `D`.  In the last case both pairs are kept in the
prescribed union graph, which may have one edge if the pairs describe the same edge. -/
theorem mckayWormaldCleanResidualGraph_withTwoSupportEdges_card_eq_cases
    {n d : ℕ} (D : SimpleGraph (Fin n))
    (e f : Fin n × Fin n)
    (he : e.1 ≠ e.2) (hf : f.1 ≠ f.2) :
    (if D.Adj e.1 e.2 then
      if D.Adj f.1 f.2 then
        Fintype.card (mckayWormaldCleanResidualGraph (d := d) D)
      else
        Fintype.card
          (mckayWormaldCleanResidualGraphWithEdge (d := d) D f.1 f.2)
    else if D.Adj f.1 f.2 then
      Fintype.card
        (mckayWormaldCleanResidualGraphWithEdge (d := d) D e.1 e.2)
    else
      Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D (SimpleGraph.edge e.1 e.2 ⊔ SimpleGraph.edge f.1 f.2))) =
      Fintype.card
        (mckayWormaldCleanResidualGraphWithTwoSupportEdges (d := d) D e f) := by
  by_cases hDe : D.Adj e.1 e.2
  · by_cases hDf : D.Adj f.1 f.2
    · simp only [ite_eq_left hDe, ite_eq_left hDf]
      let equiv :
          mckayWormaldCleanResidualGraph (d := d) D ≃
            mckayWormaldCleanResidualGraphWithTwoSupportEdges (d := d) D e f :=
        { toFun := fun S => ⟨S, ⟨Or.inl hDe, Or.inl hDf⟩⟩
          invFun := fun S => S.1
          left_inv := by intro S; rfl
          right_inv := by
            intro S
            apply Subtype.ext
            rfl }
      exact Fintype.card_congr equiv
    · simp only [ite_eq_left hDe, ite_eq_right hDf]
      let equiv :
          mckayWormaldCleanResidualGraphWithEdge (d := d) D f.1 f.2 ≃
            mckayWormaldCleanResidualGraphWithTwoSupportEdges (d := d) D e f :=
        { toFun := fun S => ⟨S.1, ⟨Or.inl hDe, Or.inr S.2⟩⟩
          invFun := fun S => ⟨S.1, Or.resolve_left S.2.2 hDf⟩
          left_inv := by intro S; rfl
          right_inv := by
            intro S
            apply Subtype.ext
            rfl }
      exact Fintype.card_congr equiv
  · by_cases hDf : D.Adj f.1 f.2
    · simp only [ite_eq_right hDe, ite_eq_left hDf]
      let equiv :
          mckayWormaldCleanResidualGraphWithEdge (d := d) D e.1 e.2 ≃
            mckayWormaldCleanResidualGraphWithTwoSupportEdges (d := d) D e f :=
        { toFun := fun S => ⟨S.1, ⟨Or.inr S.2, Or.inl hDf⟩⟩
          invFun := fun S => ⟨S.1, Or.resolve_left S.2.1 hDe⟩
          left_inv := by intro S; rfl
          right_inv := by
            intro S
            apply Subtype.ext
            rfl }
      exact Fintype.card_congr equiv
    · simp only [ite_eq_right hDe, ite_eq_right hDf]
      exact (mckayWormaldCleanResidualGraph_withTwoSupportEdges_card_eq_prescribedGraph_card
        D e f he hf hDe hDf).symm

end
end
end Games.FeigeKilian
