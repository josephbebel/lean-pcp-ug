import Games.FeigeKilian.McKayWormald.Lemma34.CarrierRatio
import Games.FeigeKilian.McKayWormald.SingleEdgeMainTerm

/-!
# McKay–Wormald: endpoints with zero residual degree

The estimate for the probability that a residual graph of a fixed double-link graph `D`
contains a prescribed edge `xx'` is needed only when the residual degree `d - 2 deg_D x` is
positive. This file treats the remaining cases exactly: if the residual degree at `x` is zero, or
if `x = x'` or `xx'` is an edge of `D`, no compatible residual graph contains `xx'`; and in the
zero-degree case the main term of the class ratio also vanishes.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical

/-- If `d ≤ 2 deg_D x` (so the residual degree `d - 2 deg_D x` is zero), no residual graph
compatible with `D` contains the edge `xx'`. -/
theorem mckayWormaldCleanResidualGraphWithEdge_card_eq_zero_of_residual_degree_zero
    {n d : ℕ} (D : SimpleGraph (Fin n)) (x x' : Fin n)
    (hzero : d - 2 * D.degree x = 0) :
    Fintype.card
      (mckayWormaldCleanResidualGraphWithEdge (d := d) D x x') = 0 := by
  apply (Fintype.card_eq_zero_iff).2
  exact ⟨fun S => by
    have hprofile : S.1.1.degree x + 2 * D.degree x = d := S.1.2.2 x
    have hdegree : S.1.1.degree x = 0 := by
      omega
    have hpositive : 0 < S.1.1.degree x :=
      SimpleGraph.Adj.degree_pos_left S.2
    omega⟩

/-- If `x = x'` or `xx'` is an edge of `D`, no residual graph compatible with `D` contains
`xx'`. -/
theorem mckayWormaldCleanResidualGraphWithEdge_card_eq_zero_of_forbiddenEndpoint
    {n d : ℕ} (D : SimpleGraph (Fin n)) (x x' : Fin n)
    (hbad : x = x' ∨ D.Adj x x') :
    Fintype.card
      (mckayWormaldCleanResidualGraphWithEdge (d := d) D x x') = 0 := by
  apply (Fintype.card_eq_zero_iff).2
  exact ⟨fun S => by
    rcases hbad with rfl | hD
    · exact (SimpleGraph.irrefl S.1.1) S.2
    · exact (SimpleGraph.disjoint_left.mp S.1.2.1 x x' hD) S.2⟩

/-- If `x ≠ x'`, `xx'` is not an edge of `D` and `d ≤ 2 deg_D x`, the main term of the class
ratio for adding the edge `xx'` is zero. -/
theorem mckayWormaldGraphClassRatioMainTerm_doubleProfile_singleEdge_eq_zero_of_residual_degree_zero
    {n d : ℕ} (D : SimpleGraph (Fin n)) (x x' : Fin n)
    (hne : x ≠ x') (hDx : ¬ D.Adj x x')
    (hzero : d - 2 * D.degree x = 0) :
    mckayWormaldGraphClassRatioMainTerm
        (mckayWormaldDoubleProfileMultigraph D)
        (mckayWormaldSingleEdgeMultigraph x x')
        (fun _ : Fin n => d) = 0 := by
  rw [mckayWormaldGraphClassRatioMainTerm_doubleProfile_singleEdge
    D x x' hne hDx]
  simp [hzero]

end
end
end Games.FeigeKilian
