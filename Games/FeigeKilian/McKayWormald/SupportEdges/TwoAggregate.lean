import Games.FeigeKilian.McKayWormald.SupportEdges.TwoCarrier

/-!
# McKay--Wormald: weighted four-way two-support aggregate

The two-support incidence sum is reindexed by its ordered endpoint pairs and then split according
to which pairs are already edges of the fixed double-link graph.  Diagonal endpoint pairs
contribute nothing because all support graphs are simple.  This is an exact finite identity; no
probability estimate is used here.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

/-- The weighted two-support incidence sum, restricted to pairs of non-loop pairs, splits into four
cases according to which of the two pairs are edges of `D`: all clean residual graphs, the
residual graphs containing one prescribed edge, or those containing the union of both edges. -/
theorem mckayWormaldCleanResidualGraph_weightedTwoSupportEdge_incidence_eq_cases
    {n d : ℕ} (D : SimpleGraph (Fin n))
    (w : ((Fin n × Fin n) × (Fin n × Fin n)) → ℕ) :
    (∑ e : (Fin n × Fin n) × (Fin n × Fin n),
      w e *
        Fintype.card
          (mckayWormaldCleanResidualGraphWithTwoSupportEdges
            (d := d) D e.1 e.2)) =
      ∑ e ∈ (Finset.univ.filter
        (fun e : (Fin n × Fin n) × (Fin n × Fin n) =>
          e.1.1 ≠ e.1.2 ∧ e.2.1 ≠ e.2.2)),
        w e *
          (if D.Adj e.1.1 e.1.2 then
            if D.Adj e.2.1 e.2.2 then
              Fintype.card (mckayWormaldCleanResidualGraph (d := d) D)
            else
              Fintype.card
                (mckayWormaldCleanResidualGraphWithEdge
                  (d := d) D e.2.1 e.2.2)
          else if D.Adj e.2.1 e.2.2 then
            Fintype.card
              (mckayWormaldCleanResidualGraphWithEdge
                (d := d) D e.1.1 e.1.2)
          else
            Fintype.card
              (mckayWormaldCleanResidualGraphWithPrescribedGraph
                (d := d) D
                  (SimpleGraph.edge e.1.1 e.1.2 ⊔
                    SimpleGraph.edge e.2.1 e.2.2))) := by
  let valid : ((Fin n × Fin n) × (Fin n × Fin n)) → Prop := fun e =>
    e.1.1 ≠ e.1.2 ∧ e.2.1 ≠ e.2.2
  let caseCard : ((Fin n × Fin n) × (Fin n × Fin n)) → ℕ := fun e =>
    if D.Adj e.1.1 e.1.2 then
      if D.Adj e.2.1 e.2.2 then
        Fintype.card (mckayWormaldCleanResidualGraph (d := d) D)
      else
        Fintype.card
          (mckayWormaldCleanResidualGraphWithEdge
            (d := d) D e.2.1 e.2.2)
    else if D.Adj e.2.1 e.2.2 then
      Fintype.card
        (mckayWormaldCleanResidualGraphWithEdge
          (d := d) D e.1.1 e.1.2)
    else
      Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
            (SimpleGraph.edge e.1.1 e.1.2 ⊔
              SimpleGraph.edge e.2.1 e.2.2))
  have hzero_left {e f : Fin n × Fin n}
      (heq : e.1 = e.2) :
      Fintype.card
          (mckayWormaldCleanResidualGraphWithTwoSupportEdges
            (d := d) D e f) = 0 := by
    let : IsEmpty
        (mckayWormaldCleanResidualGraphWithTwoSupportEdges
          (d := d) D e f) :=
      ⟨fun S => by
        rcases S.2.1 with hD | hS
        · exact (D.irrefl (v := e.1)) (by simp [heq] at hD)
        · exact (S.1.1.irrefl (v := e.1)) (by simp [heq] at hS)⟩
    exact Fintype.card_eq_zero
  have hzero_right {e f : Fin n × Fin n}
      (heq : f.1 = f.2) :
      Fintype.card
          (mckayWormaldCleanResidualGraphWithTwoSupportEdges
            (d := d) D e f) = 0 := by
    let : IsEmpty
        (mckayWormaldCleanResidualGraphWithTwoSupportEdges
          (d := d) D e f) :=
      ⟨fun S => by
        rcases S.2.2 with hD | hS
        · exact (D.irrefl (v := f.1)) (by simp [heq] at hD)
        · exact (S.1.1.irrefl (v := f.1)) (by simp [heq] at hS)⟩
    exact Fintype.card_eq_zero
  change
    (∑ e : (Fin n × Fin n) × (Fin n × Fin n),
      w e *
        Fintype.card
          (mckayWormaldCleanResidualGraphWithTwoSupportEdges
            (d := d) D e.1 e.2)) =
      ∑ e ∈ Finset.univ.filter valid, w e * caseCard e
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e he
  by_cases hvalid : valid e
  · rw [ite_eq_left hvalid]
    dsimp [valid] at hvalid
    dsimp [caseCard]
    exact congrArg (fun x : ℕ => w e * x)
      (mckayWormaldCleanResidualGraph_withTwoSupportEdges_card_eq_cases
        D e.1 e.2 hvalid.1 hvalid.2).symm
  · rw [ite_eq_right hvalid]
    have hbad : e.1.1 = e.1.2 ∨ e.2.1 = e.2.2 := by
      by_contra h
      exact hvalid ⟨by
        intro heq
        exact h (Or.inl heq), by
        intro heq
        exact h (Or.inr heq)⟩
    have hcard :
        Fintype.card
            (mckayWormaldCleanResidualGraphWithTwoSupportEdges
              (d := d) D e.1 e.2) = 0 := by
      rcases hbad with heq | heq
      · exact hzero_left heq
      · exact hzero_right heq
    simp [hcard]

end
end
end Games.FeigeKilian
