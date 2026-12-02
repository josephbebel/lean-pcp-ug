import Games.FeigeKilian.McKayWormald.P1Shared.FixedDAggregate

/-!
# McKay--Wormald: shape-preserving incidence for the shared `P₁` cell carrier

A cell quadruple `((x, x'), (v, u))` of the shared intersection `p₁p₂ ∩ p₅p₆` gives the ordered
edge triple `((x, x'), (x, v), (x', u))`, with `v-u` an edge of the double-link graph.  This file
identifies the cell carrier with the triples of that shape in the generic three-support incidence,
and rewrites the sum over clean residual graphs of the cell-carrier sizes as a sum over edge triples
with an indicator weight.  Lemma 3.4 can then be applied to exactly these three support edges.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

/-- The ordered edge triple `((x, x'), (x, v), (x', u))` attached to the cell quadruple
`((x, x'), (v, u))`. -/
def mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleOf
    {n : ℕ} (t : (Fin n × Fin n) × (Fin n × Fin n)) :
    (((Fin n × Fin n) × (Fin n × Fin n)) × (Fin n × Fin n)) :=
  ((t.1, (t.1.1, t.2.1)), (t.1.2, t.2.2))

/-- An ordered edge triple `((a, b), (c, e), (f, g))` has the shared-cell shape if `a = c`,
`b = f`, `e-g` is an edge of `D`, and none of the three pairs is an edge of `D`. -/
def mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleShape
    {n : ℕ} (D : SimpleGraph (Fin n))
    (e : ((Fin n × Fin n) × (Fin n × Fin n)) × (Fin n × Fin n)) : Prop :=
  e.1.1.1 = e.1.2.1 ∧
    e.1.1.2 = e.2.1 ∧
      D.Adj e.1.2.2 e.2.2 ∧
        ¬D.Adj e.1.1.1 e.1.1.2 ∧
          ¬D.Adj e.1.2.1 e.1.2.2 ∧
            ¬D.Adj e.2.1 e.2.2

/-- The indicator weight of the shared-cell shape
`mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleShape`. -/
def mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleWeight
    {n : ℕ} (D : SimpleGraph (Fin n))
    (e : ((Fin n × Fin n) × (Fin n × Fin n)) × (Fin n × Fin n)) : ℕ :=
  if mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleShape D e then 1 else 0

/-- For `S` disjoint from `D`, the cell carrier of `p₁p₂ ∩ p₅p₆` is equivalent to the edge
triples of shared-cell shape all of whose pairs lie in `D ∪ S`. -/
noncomputable def mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellCarrier_shapeSupport_equiv
    {n : ℕ} (D S : SimpleGraph (Fin n))
    (hdisjoint : Disjoint D S) :
    mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellCarrier D S ≃
      {e : {e : ((Fin n × Fin n) × (Fin n × Fin n)) × (Fin n × Fin n) //
          (D.Adj e.1.1.1 e.1.1.2 ∨ S.Adj e.1.1.1 e.1.1.2) ∧
            (D.Adj e.1.2.1 e.1.2.2 ∨ S.Adj e.1.2.1 e.1.2.2) ∧
              (D.Adj e.2.1 e.2.2 ∨ S.Adj e.2.1 e.2.2)} //
        mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleShape D e.1}
      := by
  have hnotD (u v : Fin n) (hS : S.Adj u v) : ¬D.Adj u v := by
    intro hD
    have hdisjointEdge : Disjoint D.edgeSet S.edgeSet :=
      SimpleGraph.disjoint_edgeSet.mpr hdisjoint
    exact (Set.disjoint_left.mp hdisjointEdge
      ((SimpleGraph.mem_edgeSet D).mpr hD))
      ((SimpleGraph.mem_edgeSet S).mpr hS)
  let E := ((Fin n × Fin n) × (Fin n × Fin n)) × (Fin n × Fin n)
  let G := {e : E //
    (D.Adj e.1.1.1 e.1.1.2 ∨ S.Adj e.1.1.1 e.1.1.2) ∧
      (D.Adj e.1.2.1 e.1.2.2 ∨ S.Adj e.1.2.1 e.1.2.2) ∧
        (D.Adj e.2.1 e.2.2 ∨ S.Adj e.2.1 e.2.2)}
  let H := {e : G //
    mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleShape D e.1}
  let toFun : mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellCarrier D S → H :=
    fun t =>
      ⟨⟨mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleOf t.1,
          ⟨Or.inr t.2.2.1, Or.inr t.2.2.2.1, Or.inr t.2.2.2.2⟩⟩,
        ⟨rfl, rfl, t.2.1,
          hnotD _ _ t.2.2.1,
          hnotD _ _ t.2.2.2.1,
          hnotD _ _ t.2.2.2.2⟩⟩
  let invFun : H → mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellCarrier D S :=
    fun z =>
      let e := z.1
      let hs := z.2
      ⟨(e.1.1.1, (e.1.1.2.2, e.1.2.2)), by
        refine ⟨hs.2.2.1, ?_, ?_, ?_⟩
        · exact e.2.1.resolve_left hs.2.2.2.1
        · rw [hs.1]
          exact e.2.2.1.resolve_left hs.2.2.2.2.1
        · rw [hs.2.1]
          exact e.2.2.2.resolve_left hs.2.2.2.2.2⟩
  have e0 :
      mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellCarrier D S ≃ H :=
    { toFun := toFun
      invFun := invFun
      left_inv := by
        intro t
        apply Subtype.ext
        dsimp [invFun, toFun,
          mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleOf]
      right_inv := by
        rintro ⟨e, hs⟩
        apply Subtype.ext
        apply Subtype.ext
        apply Prod.ext
        · apply Prod.ext
          · rfl
          · apply Prod.ext
            · exact hs.1
            · rfl
        · apply Prod.ext
          · exact hs.2.1
          · rfl }
  exact e0

/-- The total number of `p₁p₂ ∩ p₅p₆` cell quadruples over all clean residual graphs `S` of `D`
equals `∑ₑ w(e) · #{clean residual graphs supporting the three pairs of e}`, where `w` is the
shared-cell indicator weight. -/
theorem mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellCarrier_sum_eq_weightedThreeSupport_sum
    {n d : ℕ} (D : SimpleGraph (Fin n)) :
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
      Fintype.card
        (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellCarrier D S.1)) =
      ∑ e : ((Fin n × Fin n) × (Fin n × Fin n)) × (Fin n × Fin n),
        mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleWeight D e *
          Fintype.card
            (mckayWormaldCleanResidualGraphWithThreeSupportEdges
              (d := d) D e.1.1 e.1.2 e.2) := by
  let E := ((Fin n × Fin n) × (Fin n × Fin n)) × (Fin n × Fin n)
  let G := fun S : mckayWormaldCleanResidualGraph (d := d) D =>
    {e : E //
      (D.Adj e.1.1.1 e.1.1.2 ∨ S.1.Adj e.1.1.1 e.1.1.2) ∧
        (D.Adj e.1.2.1 e.1.2.2 ∨ S.1.Adj e.1.2.1 e.1.2.2) ∧
          (D.Adj e.2.1 e.2.2 ∨ S.1.Adj e.2.1 e.2.2)}
  have hweight (S : mckayWormaldCleanResidualGraph (d := d) D) :
      (∑ e : G S, mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleWeight D e.1) =
        Fintype.card
          {e : G S //
            mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleShape D e.1} := by
    simp [mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleWeight,
      Fintype.card_subtype,
      Finset.sum_boole (fun e : G S =>
        mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleShape D e.1)
        (Finset.univ : Finset (G S))]
  calc
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        Fintype.card
          (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellCarrier D S.1)) =
        ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
          Fintype.card
            {e : G S //
              mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleShape D e.1} := by
      apply Finset.sum_congr rfl
      intro S hS
      exact Fintype.card_congr
        (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellCarrier_shapeSupport_equiv
          D S.1 S.2.1)
    _ = ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
          ∑ e : G S,
            mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleWeight D e.1 := by
      apply Finset.sum_congr rfl
      intro S hS
      exact (hweight S).symm
    _ = ∑ e : E,
          mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleWeight D e *
            Fintype.card
              (mckayWormaldCleanResidualGraphWithThreeSupportEdges
                (d := d) D e.1.1 e.1.2 e.2) := by
      simpa [G, E] using
        (mckayWormaldCleanResidualGraph_weightedThreeSupportEdge_incidence
          (d := d) D
          (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleWeight D))

end
end
end Games.FeigeKilian
