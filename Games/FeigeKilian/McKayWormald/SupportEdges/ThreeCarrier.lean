import Games.FeigeKilian.McKayWormald.Lemma34.PrescribedGraph

/-!
# McKay--Wormald: three-edge support as a prescribed residual graph

The shared intersections in the `P₁` term of Lemma 4.4 of McKay--Wormald retain one selected
single link and two cross-links.  After conditioning on the double-link graph `D`, their
simultaneous support event is the set of residual graphs containing a prescribed three-edge
graph, the event estimated by Lemma 3.4.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical

/-- The clean residual graphs `S` (for the double-link graph `D`) in which each of the three
ordered pairs `e, f, g` is an edge of `D` or of `S`. -/
def mckayWormaldCleanResidualGraphWithThreeSupportEdges {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (e f g : Fin n × Fin n) :=
  {S : mckayWormaldCleanResidualGraph (d := d) D //
    (D.Adj e.1 e.2 ∨ S.1.Adj e.1 e.2) ∧
      (D.Adj f.1 f.2 ∨ S.1.Adj f.1 f.2) ∧
        (D.Adj g.1 g.2 ∨ S.1.Adj g.1 g.2)}

noncomputable instance mckayWormaldCleanResidualGraphWithThreeSupportEdgesFintype
    {n d : ℕ} (D : SimpleGraph (Fin n))
    (e f g : Fin n × Fin n) :
    Fintype (mckayWormaldCleanResidualGraphWithThreeSupportEdges (d := d) D e f g) := by
  unfold mckayWormaldCleanResidualGraphWithThreeSupportEdges
  infer_instance

/-- For three non-loop pairs that are not edges of `D`, the three support conditions say exactly
that `S` contains the union of the three edges, so the two residual classes have the same
cardinality. -/
theorem mckayWormaldCleanResidualGraph_withThreeSupportEdges_card_eq_prescribedGraph_card
    {n d : ℕ} (D : SimpleGraph (Fin n))
    (e f g : Fin n × Fin n)
    (he : e.1 ≠ e.2) (hf : f.1 ≠ f.2) (hg : g.1 ≠ g.2)
    (hDe : ¬ D.Adj e.1 e.2) (hDf : ¬ D.Adj f.1 f.2) (hDg : ¬ D.Adj g.1 g.2) :
    Fintype.card
        (mckayWormaldCleanResidualGraphWithThreeSupportEdges (d := d) D e f g) =
      Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
          (SimpleGraph.edge e.1 e.2 ⊔
            SimpleGraph.edge f.1 f.2 ⊔
              SimpleGraph.edge g.1 g.2)) := by
  let G : SimpleGraph (Fin n) :=
    SimpleGraph.edge e.1 e.2 ⊔
      SimpleGraph.edge f.1 f.2 ⊔
        SimpleGraph.edge g.1 g.2
  have hG (u v : Fin n) : G.Adj u v ↔
      (SimpleGraph.edge e.1 e.2).Adj u v ∨
    (SimpleGraph.edge f.1 f.2).Adj u v ∨
          (SimpleGraph.edge g.1 g.2).Adj u v := by
    simp only [G, SimpleGraph.sup_adj]
    constructor
    · intro h
      rcases h with h | h
      · rcases h with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · intro h
      rcases h with h | h
      · exact Or.inl (Or.inl h)
      · rcases h with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
  have hEdge {S : mckayWormaldCleanResidualGraph (d := d) D}
      (x y : Fin n) (hxy : x ≠ y) (hDxy : ¬ D.Adj x y)
      (hSxy : D.Adj x y ∨ S.1.Adj x y) {u v : Fin n}
      (huv : (SimpleGraph.edge x y).Adj u v) : S.1.Adj u v := by
    rcases (SimpleGraph.edge_adj x y u v).mp huv with huv | huv
    · rcases huv with ⟨rfl, rfl⟩
      rcases hSxy with hD | hS
      · exact (hDxy hD).elim
      · exact hS
    · rcases huv with ⟨rfl, rfl⟩
      rcases hSxy with hD | hS
      · exact (hDxy hD).elim
      · exact (S.1.adj_comm _ _).mp hS
  let equiv :
      mckayWormaldCleanResidualGraphWithThreeSupportEdges (d := d) D e f g ≃
        mckayWormaldCleanResidualGraphWithPrescribedGraph (d := d) D G :=
    { toFun := fun S =>
        ⟨S.1, by
          intro u v huv
          rw [hG] at huv
          rcases huv with huv | huv | huv
          · exact hEdge e.1 e.2 he hDe S.2.1 huv
          · exact hEdge f.1 f.2 hf hDf S.2.2.1 huv
          · exact hEdge g.1 g.2 hg hDg S.2.2.2 huv⟩
      invFun := fun S =>
        ⟨S.1, by
          constructor
          · by_cases hD : D.Adj e.1 e.2
            · exact Or.inl hD
            · exact Or.inr (S.2 e.1 e.2 (by
                rw [hG]
                exact Or.inl ((SimpleGraph.edge_adj e.1 e.2 e.1 e.2).mpr
                  ⟨Or.inl ⟨rfl, rfl⟩, he⟩)))
          · constructor
            · by_cases hD : D.Adj f.1 f.2
              · exact Or.inl hD
              · exact Or.inr (S.2 f.1 f.2 (by
                  rw [hG]
                  exact Or.inr (Or.inl ((SimpleGraph.edge_adj f.1 f.2 f.1 f.2).mpr
                    ⟨Or.inl ⟨rfl, rfl⟩, hf⟩))))
            · by_cases hD : D.Adj g.1 g.2
              · exact Or.inl hD
              · exact Or.inr (S.2 g.1 g.2 (by
                  rw [hG]
                  exact Or.inr (Or.inr ((SimpleGraph.edge_adj g.1 g.2 g.1 g.2).mpr
                    ⟨Or.inl ⟨rfl, rfl⟩, hg⟩))))⟩
      left_inv := by
        intro S
        rfl
      right_inv := by
        intro S
        rfl }
  simpa [G] using Fintype.card_congr equiv

end
end
end Games.FeigeKilian
