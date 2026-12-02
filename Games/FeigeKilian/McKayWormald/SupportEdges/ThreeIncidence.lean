import Games.FeigeKilian.McKayWormald.SupportEdges.ThreeCarrier

/-!
# McKay--Wormald: three prescribed support edges in a fixed-`D` fibre

This file proves an exact finite incidence identity for the shared intersections in the `P₁` term
of Lemma 4.4 of McKay--Wormald.  A weighted sum over residual graphs and the ordered triples of
pairs they support is rewritten as a sum over triples, each weighted by the number of residual
graphs in its three-edge support class.  No asymptotic estimate is used here.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

/-- Double counting: summing a weight `w` over pairs (residual graph `S`, ordered triple of pairs
supported by `D ⊔ S`) equals summing `w` over all triples, each times the number of residual
graphs supporting that triple. -/
theorem mckayWormaldCleanResidualGraph_weightedThreeSupportEdge_incidence
    {n d : ℕ} (D : SimpleGraph (Fin n))
    (w : (((Fin n × Fin n) × (Fin n × Fin n)) × (Fin n × Fin n)) → ℕ) :
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
      ∑ e : {e : (((Fin n × Fin n) × (Fin n × Fin n)) × (Fin n × Fin n)) //
          (D.Adj e.1.1.1 e.1.1.2 ∨ S.1.Adj e.1.1.1 e.1.1.2) ∧
            (D.Adj e.1.2.1 e.1.2.2 ∨ S.1.Adj e.1.2.1 e.1.2.2) ∧
              (D.Adj e.2.1 e.2.2 ∨ S.1.Adj e.2.1 e.2.2)},
        w e.1) =
      ∑ e : ((Fin n × Fin n) × (Fin n × Fin n)) × (Fin n × Fin n),
        w e *
          Fintype.card
            (mckayWormaldCleanResidualGraphWithThreeSupportEdges
              (d := d) D e.1.1 e.1.2 e.2) := by
  let E := ((Fin n × Fin n) × (Fin n × Fin n)) × (Fin n × Fin n)
  let A :=
    Σ S : mckayWormaldCleanResidualGraph (d := d) D,
      {e : E //
        (D.Adj e.1.1.1 e.1.1.2 ∨ S.1.Adj e.1.1.1 e.1.1.2) ∧
          (D.Adj e.1.2.1 e.1.2.2 ∨ S.1.Adj e.1.2.1 e.1.2.2) ∧
            (D.Adj e.2.1 e.2.2 ∨ S.1.Adj e.2.1 e.2.2)}
  let B :=
    Σ e : E,
      mckayWormaldCleanResidualGraphWithThreeSupportEdges
        (d := d) D e.1.1 e.1.2 e.2
  let e : A ≃ B :=
    { toFun := fun z => ⟨z.2.1, ⟨z.1, z.2.2⟩⟩
      invFun := fun z => ⟨z.2.1, ⟨z.1, z.2.2⟩⟩
      left_inv := by
        rintro ⟨S, e⟩
        rfl
      right_inv := by
        rintro ⟨e, S⟩
        rfl }
  let f : A → ℕ := fun z => w z.2.1
  let g : B → ℕ := fun z => w z.1
  calc
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        ∑ e : {e : E //
            (D.Adj e.1.1.1 e.1.1.2 ∨ S.1.Adj e.1.1.1 e.1.1.2) ∧
              (D.Adj e.1.2.1 e.1.2.2 ∨ S.1.Adj e.1.2.1 e.1.2.2) ∧
                (D.Adj e.2.1 e.2.2 ∨ S.1.Adj e.2.1 e.2.2)},
          w e.1) =
        ∑ z : A, f z := by
      rw [Fintype.sum_sigma]
    _ = ∑ z : B, g z := by
      exact Fintype.sum_equiv e f g (by intro z; rfl)
    _ = ∑ e : E,
        w e *
          Fintype.card
            (mckayWormaldCleanResidualGraphWithThreeSupportEdges
              (d := d) D e.1.1 e.1.2 e.2) := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro e he
      have hsum :
          (∑ _ : mckayWormaldCleanResidualGraphWithThreeSupportEdges
              (d := d) D e.1.1 e.1.2 e.2,
            w e) =
          Fintype.card
              (mckayWormaldCleanResidualGraphWithThreeSupportEdges
                (d := d) D e.1.1 e.1.2 e.2) * w e := by
        simp
      rw [hsum]
      ring

end
end
end Games.FeigeKilian
