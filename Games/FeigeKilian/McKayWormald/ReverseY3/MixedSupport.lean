import Games.FeigeKilian.McKayWormald.ReverseY3.FixedD
import Games.FeigeKilian.McKayWormald.Lemma34.PrescribedGraph

/-!
# McKay–Wormald: the mixed-support case of the reverse `Y₃` overlap

When the first reverse `Y₃` support link is supplied by the fixed double-link graph `D` and the
second by the residual graph `S`, the non-diagonal local endpoint profiles leave five residual
links. This file identifies the contribution of this case with the number of clean residual
graphs containing the corresponding five-edge graph; that number is estimated by the fixed-`D`
form of Lemma 3.4 of McKay–Wormald.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

/-- The five residual links in the mixed-support reverse `Y₃` case. -/
def mckayWormaldDSwitchingReverseY3MixedSupportFiveEdgeGraph
    {n d : ℕ}
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n)) : SimpleGraph (Fin n) :=
  ((((SimpleGraph.edge e.2.1 e.2.2 ⊔
    SimpleGraph.edge z.1.1 e.1.1) ⊔
    SimpleGraph.edge z.1.1 e.2.1) ⊔
    SimpleGraph.edge z.2.1 e.1.2) ⊔
    SimpleGraph.edge z.2.1 e.2.2)

/-- Containment in the five-edge graph is exactly the five residual adjacency conditions. -/
theorem mckayWormaldDSwitchingReverseY3MixedSupportFiveEdgeGraph_contains_iff
    {n d : ℕ}
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (S : SimpleGraph (Fin n))
    (hneq :
      e.2.1 ≠ e.2.2 ∧ z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1 ∧
      z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2) :
    (∀ u v,
      (mckayWormaldDSwitchingReverseY3MixedSupportFiveEdgeGraph z e).Adj u v → S.Adj u v) ↔
      (S.Adj e.2.1 e.2.2 ∧
        S.Adj z.1.1 e.1.1 ∧
        S.Adj z.1.1 e.2.1 ∧
        S.Adj z.2.1 e.1.2 ∧
        S.Adj z.2.1 e.2.2) := by
  have hsup {A B : SimpleGraph (Fin n)}
      (hA : ∀ u v, A.Adj u v → S.Adj u v)
      (hB : ∀ u v, B.Adj u v → S.Adj u v) :
      ∀ u v, (A ⊔ B).Adj u v → S.Adj u v := by
    intro u v huv
    rw [SimpleGraph.sup_adj] at huv
    exact huv.elim (hA u v) (hB u v)
  have htransport {a b : Fin n} (hab : S.Adj a b)
      {u v : Fin n} (huv : (SimpleGraph.edge a b).Adj u v) : S.Adj u v := by
    rw [SimpleGraph.edge_adj] at huv
    have huv' := huv.1
    rcases huv' with ⟨hua, hvb⟩ | ⟨hub, hva⟩
    · subst u
      subst v
      exact hab
    · subst u
      subst v
      exact (S.adj_comm _ _).mp hab
  constructor
  · intro h
    have h1 : S.Adj e.2.1 e.2.2 := by
      apply h
      dsimp [mckayWormaldDSwitchingReverseY3MixedSupportFiveEdgeGraph]
      left
      left
      left
      left
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, hneq.1⟩
    have h2 : S.Adj z.1.1 e.1.1 := by
      apply h
      dsimp [mckayWormaldDSwitchingReverseY3MixedSupportFiveEdgeGraph]
      left
      left
      left
      right
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, hneq.2.1⟩
    have h3 : S.Adj z.1.1 e.2.1 := by
      apply h
      dsimp [mckayWormaldDSwitchingReverseY3MixedSupportFiveEdgeGraph]
      left
      left
      right
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, hneq.2.2.1⟩
    have h4 : S.Adj z.2.1 e.1.2 := by
      apply h
      dsimp [mckayWormaldDSwitchingReverseY3MixedSupportFiveEdgeGraph]
      left
      right
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, hneq.2.2.2.1⟩
    have h5 : S.Adj z.2.1 e.2.2 := by
      apply h
      dsimp [mckayWormaldDSwitchingReverseY3MixedSupportFiveEdgeGraph]
      right
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, hneq.2.2.2.2⟩
    exact ⟨h1, h2, h3, h4, h5⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have h1' : ∀ u v, (SimpleGraph.edge e.2.1 e.2.2).Adj u v → S.Adj u v :=
      fun u v huv => htransport h1 huv
    have h2' : ∀ u v, (SimpleGraph.edge z.1.1 e.1.1).Adj u v → S.Adj u v :=
      fun u v huv => htransport h2 huv
    have h3' : ∀ u v, (SimpleGraph.edge z.1.1 e.2.1).Adj u v → S.Adj u v :=
      fun u v huv => htransport h3 huv
    have h4' : ∀ u v, (SimpleGraph.edge z.2.1 e.1.2).Adj u v → S.Adj u v :=
      fun u v huv => htransport h4 huv
    have h5' : ∀ u v, (SimpleGraph.edge z.2.1 e.2.2).Adj u v → S.Adj u v :=
      fun u v huv => htransport h5 huv
    have h12 := hsup h1' h2'
    have h123 := hsup h12 h3'
    have h1234 := hsup h123 h4'
    intro u v huv
    dsimp [mckayWormaldDSwitchingReverseY3MixedSupportFiveEdgeGraph] at huv
    exact hsup h1234 h5' u v huv

/-- The mixed-support case's profile weight is the indicator of the five-edge carrier. -/
theorem mckayWormaldDSwitchingReverseY3MixedSupportFiveEdge_profile_indicator
    {n d : ℕ}
    (D S : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (hneq :
      e.2.1 ≠ e.2.2 ∧ z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1 ∧
      z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2 ∧
      e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2)
    (hD :
      D.Adj e.1.1 e.1.2 ∧ ¬ D.Adj e.2.1 e.2.2 ∧
      ¬ D.Adj z.1.1 e.1.1 ∧ ¬ D.Adj z.1.1 e.2.1 ∧
      ¬ D.Adj z.2.1 e.1.2 ∧ ¬ D.Adj z.2.1 e.2.2) :
    (if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e then
        w *
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2
      else 0) =
      (if ∀ u v,
          (mckayWormaldDSwitchingReverseY3MixedSupportFiveEdgeGraph z e).Adj u v → S.Adj u v then
        w else 0) := by
  rcases hneq with ⟨hcd, hza, hzc, hwb, hwd, hac, hbd⟩
  rcases hD with ⟨hDab, hDcd, hDza, hDzc, hDwb, hDwd⟩
  have hprof1 :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 =
        if S.Adj z.1.1 e.1.1 ∧ S.Adj z.1.1 e.2.1 then 1 else 0 := by
    by_cases ha : S.Adj z.1.1 e.1.1 <;>
      by_cases hc : S.Adj z.1.1 e.2.1 <;>
        simp [mckayWormaldDSIncidenceTwoEndpointProfile, hac, hDza, hDzc, ha, hc]
  have hprof2 :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2 =
        if S.Adj z.2.1 e.1.2 ∧ S.Adj z.2.1 e.2.2 then 1 else 0 := by
    by_cases hb : S.Adj z.2.1 e.1.2 <;>
      by_cases hd : S.Adj z.2.1 e.2.2 <;>
        simp [mckayWormaldDSIncidenceTwoEndpointProfile, hbd, hDwb, hDwd, hb, hd]
  have hsupp :
      mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e =
        S.Adj e.2.1 e.2.2 := by
    simp [mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported, hDab, hDcd]
  have hcarrier :
      (∀ u v,
        (mckayWormaldDSwitchingReverseY3MixedSupportFiveEdgeGraph z e).Adj u v → S.Adj u v) ↔
        (S.Adj e.2.1 e.2.2 ∧
          S.Adj z.1.1 e.1.1 ∧
          S.Adj z.1.1 e.2.1 ∧
          S.Adj z.2.1 e.1.2 ∧
          S.Adj z.2.1 e.2.2) :=
    mckayWormaldDSwitchingReverseY3MixedSupportFiveEdgeGraph_contains_iff z e S
      ⟨hcd, hza, hzc, hwb, hwd⟩
  by_cases hfive :
      S.Adj e.2.1 e.2.2 ∧ S.Adj z.1.1 e.1.1 ∧
        S.Adj z.1.1 e.2.1 ∧ S.Adj z.2.1 e.1.2 ∧ S.Adj z.2.1 e.2.2
  · have hP : ∀ u v,
        (mckayWormaldDSwitchingReverseY3MixedSupportFiveEdgeGraph z e).Adj u v → S.Adj u v :=
      hcarrier.mpr hfive
    rw [ite_eq_left hP]
    simp only [hsupp, hprof1, hprof2]
    simp [hfive]
  · have hP : ¬ (∀ u v,
        (mckayWormaldDSwitchingReverseY3MixedSupportFiveEdgeGraph z e).Adj u v → S.Adj u v) := by
      intro hP
      exact hfive (hcarrier.mp hP)
    rw [ite_eq_right hP]
    simp only [hsupp, hprof1, hprof2]
    by_cases hcd' : S.Adj e.2.1 e.2.2 <;>
      by_cases hza' : S.Adj z.1.1 e.1.1 <;>
        by_cases hzc' : S.Adj z.1.1 e.2.1 <;>
          by_cases hwb' : S.Adj z.2.1 e.1.2 <;>
            by_cases hwd' : S.Adj z.2.1 e.2.2 <;>
              simp [hcd', hza', hzc', hwb', hwd'] at hfive ⊢

/-- Summing the mixed-support case over the clean residual carrier gives the prescribed
five-edge carrier cardinality. -/
theorem mckayWormaldDSwitchingReverseY3MixedSupportFiveEdge_sum_eq_prescribedGraph_card
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (hneq :
      e.2.1 ≠ e.2.2 ∧ z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1 ∧
      z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2 ∧
      e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2)
    (hD :
      D.Adj e.1.1 e.1.2 ∧ ¬ D.Adj e.2.1 e.2.2 ∧
      ¬ D.Adj z.1.1 e.1.1 ∧ ¬ D.Adj z.1.1 e.2.1 ∧
      ¬ D.Adj z.2.1 e.1.2 ∧ ¬ D.Adj z.2.1 e.2.2) :
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
      if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S.1 e then
        w *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
      else 0) =
      w * Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
          (mckayWormaldDSwitchingReverseY3MixedSupportFiveEdgeGraph z e)) := by
  let P : mckayWormaldCleanResidualGraph (d := d) D → Prop :=
    fun S => ∀ u v,
      (mckayWormaldDSwitchingReverseY3MixedSupportFiveEdgeGraph z e).Adj u v → S.1.Adj u v
  calc
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S.1 e then
          w *
            mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
            mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
        else 0) =
        ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
          if P S then w else 0 := by
      apply Finset.sum_congr rfl
      intro S hS
      exact mckayWormaldDSwitchingReverseY3MixedSupportFiveEdge_profile_indicator
        D S.1 z e w hneq hD
    _ = w * Fintype.card
        {S : mckayWormaldCleanResidualGraph (d := d) D // P S} := by
      rw [Fintype.card_subtype]
      rw [Finset.sum_ite]
      simp [Nat.mul_comm]
    _ = w * Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
          (mckayWormaldDSwitchingReverseY3MixedSupportFiveEdgeGraph z e)) := by
      rfl

end
end
end Games.FeigeKilian
