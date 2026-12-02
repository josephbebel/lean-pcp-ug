import Games.FeigeKilian.McKayWormald.ReverseY3.FixedD
import Games.FeigeKilian.McKayWormald.Lemma34.PrescribedGraph

/-!
# McKay--Wormald: the generic six-edge reverse `Y₃` case

In the case where both support edges and all four local source-to-endpoint links are absent
from the fixed double-link graph `D`, the two local endpoint profiles reduce to six residual
adjacency tests.  This file computes the exact prescribed residual graph and its finite carrier;
the asymptotic estimate is given by the fixed-`D` form of Lemma 3.4 of McKay and Wormald.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

/-- The graph of the six prescribed residual links in the generic reverse `Y₃` case: the support
edges `e.1`, `e.2` and the four source-to-endpoint edges from `z.1.1` and `z.2.1`. -/
def mckayWormaldDSwitchingReverseY3GenericSixEdgeGraph
    {n d : ℕ}
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n)) : SimpleGraph (Fin n) :=
  (((((SimpleGraph.edge e.1.1 e.1.2 ⊔
    SimpleGraph.edge e.2.1 e.2.2) ⊔
    SimpleGraph.edge z.1.1 e.1.1) ⊔
    SimpleGraph.edge z.1.1 e.2.1) ⊔
    SimpleGraph.edge z.2.1 e.1.2) ⊔
    SimpleGraph.edge z.2.1 e.2.2)

/-- Under the relevant distinctness conditions, `S` contains the six-edge graph exactly when it
has the six residual adjacencies. -/
theorem mckayWormaldDSwitchingReverseY3GenericSixEdgeGraph_contains_iff
    {n d : ℕ}
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (S : SimpleGraph (Fin n))
    (hneq :
      z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1 ∧
      z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2 ∧
      e.1.1 ≠ e.1.2 ∧ e.2.1 ≠ e.2.2) :
    (∀ u v,
      (mckayWormaldDSwitchingReverseY3GenericSixEdgeGraph z e).Adj u v → S.Adj u v) ↔
      (S.Adj e.1.1 e.1.2 ∧
        S.Adj e.2.1 e.2.2 ∧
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
    have h1 : S.Adj e.1.1 e.1.2 := by
      apply h
      dsimp [mckayWormaldDSwitchingReverseY3GenericSixEdgeGraph]
      left
      left
      left
      left
      left
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, hneq.2.2.2.2.1⟩
    have h2 : S.Adj e.2.1 e.2.2 := by
      apply h
      dsimp [mckayWormaldDSwitchingReverseY3GenericSixEdgeGraph]
      left
      left
      left
      left
      right
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, hneq.2.2.2.2.2⟩
    have h3 : S.Adj z.1.1 e.1.1 := by
      apply h
      dsimp [mckayWormaldDSwitchingReverseY3GenericSixEdgeGraph]
      left
      left
      left
      right
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, hneq.1⟩
    have h4 : S.Adj z.1.1 e.2.1 := by
      apply h
      dsimp [mckayWormaldDSwitchingReverseY3GenericSixEdgeGraph]
      left
      left
      right
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, hneq.2.1⟩
    have h5 : S.Adj z.2.1 e.1.2 := by
      apply h
      dsimp [mckayWormaldDSwitchingReverseY3GenericSixEdgeGraph]
      left
      right
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, hneq.2.2.1⟩
    have h6 : S.Adj z.2.1 e.2.2 := by
      apply h
      dsimp [mckayWormaldDSwitchingReverseY3GenericSixEdgeGraph]
      right
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, hneq.2.2.2.1⟩
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    have h1' : ∀ u v, (SimpleGraph.edge e.1.1 e.1.2).Adj u v → S.Adj u v :=
      fun u v huv => htransport h1 huv
    have h2' : ∀ u v, (SimpleGraph.edge e.2.1 e.2.2).Adj u v → S.Adj u v :=
      fun u v huv => htransport h2 huv
    have h3' : ∀ u v, (SimpleGraph.edge z.1.1 e.1.1).Adj u v → S.Adj u v :=
      fun u v huv => htransport h3 huv
    have h4' : ∀ u v, (SimpleGraph.edge z.1.1 e.2.1).Adj u v → S.Adj u v :=
      fun u v huv => htransport h4 huv
    have h5' : ∀ u v, (SimpleGraph.edge z.2.1 e.1.2).Adj u v → S.Adj u v :=
      fun u v huv => htransport h5 huv
    have h6' : ∀ u v, (SimpleGraph.edge z.2.1 e.2.2).Adj u v → S.Adj u v :=
      fun u v huv => htransport h6 huv
    have h12 := hsup h1' h2'
    have h123 := hsup h12 h3'
    have h1234 := hsup h123 h4'
    have h12345 := hsup h1234 h5'
    intro u v huv
    dsimp [mckayWormaldDSwitchingReverseY3GenericSixEdgeGraph] at huv
    exact hsup h12345 h6' u v huv

/-- In the generic case, the profile weight of `S` is `w` times the indicator that `S` contains
the six-edge graph. -/
theorem mckayWormaldDSwitchingReverseY3GenericSixEdge_profile_indicator
    {n d : ℕ}
    (D S : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (hneq :
      z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1 ∧
      z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2 ∧
      e.1.1 ≠ e.1.2 ∧ e.2.1 ≠ e.2.2 ∧
      e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2)
    (hD :
      ¬ D.Adj e.1.1 e.1.2 ∧ ¬ D.Adj e.2.1 e.2.2 ∧
      ¬ D.Adj z.1.1 e.1.1 ∧ ¬ D.Adj z.1.1 e.2.1 ∧
      ¬ D.Adj z.2.1 e.1.2 ∧ ¬ D.Adj z.2.1 e.2.2) :
    (if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e then
        w *
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2
      else 0) =
      (if ∀ u v,
          (mckayWormaldDSwitchingReverseY3GenericSixEdgeGraph z e).Adj u v → S.Adj u v then
        w else 0) := by
  rcases hneq with ⟨hza, hzc, hwb, hwd, hab, hcd, hac, hbd⟩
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
        (S.Adj e.1.1 e.1.2 ∧ S.Adj e.2.1 e.2.2) := by
    simp [mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported, hDab, hDcd]
  have hcarrier :
      (∀ u v,
        (mckayWormaldDSwitchingReverseY3GenericSixEdgeGraph z e).Adj u v → S.Adj u v) ↔
        (S.Adj e.1.1 e.1.2 ∧
          S.Adj e.2.1 e.2.2 ∧
          S.Adj z.1.1 e.1.1 ∧
          S.Adj z.1.1 e.2.1 ∧
          S.Adj z.2.1 e.1.2 ∧
          S.Adj z.2.1 e.2.2) :=
    mckayWormaldDSwitchingReverseY3GenericSixEdgeGraph_contains_iff z e S
      ⟨hza, hzc, hwb, hwd, hab, hcd⟩
  by_cases hsix :
      S.Adj e.1.1 e.1.2 ∧ S.Adj e.2.1 e.2.2 ∧
        S.Adj z.1.1 e.1.1 ∧ S.Adj z.1.1 e.2.1 ∧
        S.Adj z.2.1 e.1.2 ∧ S.Adj z.2.1 e.2.2
  · have hP :
        ∀ u v,
          (mckayWormaldDSwitchingReverseY3GenericSixEdgeGraph z e).Adj u v → S.Adj u v :=
      hcarrier.mpr hsix
    rw [ite_eq_left hP, hsupp, ite_eq_left ⟨hsix.1, hsix.2.1⟩, hprof1, hprof2]
    simp [hsix]
  · have hP : ¬ (∀ u v,
        (mckayWormaldDSwitchingReverseY3GenericSixEdgeGraph z e).Adj u v → S.Adj u v) := by
      intro hP
      exact hsix (hcarrier.mp hP)
    rw [ite_eq_right hP, hsupp, hprof1, hprof2]
    by_cases hab' : S.Adj e.1.1 e.1.2 <;>
      by_cases hcd' : S.Adj e.2.1 e.2.2 <;>
        by_cases hza' : S.Adj z.1.1 e.1.1 <;>
          by_cases hzc' : S.Adj z.1.1 e.2.1 <;>
            by_cases hwb' : S.Adj z.2.1 e.1.2 <;>
              by_cases hwd' : S.Adj z.2.1 e.2.2 <;>
                simp [hab', hcd', hza', hzc', hwb', hwd'] at hsix ⊢

/-- Summing the generic-case profile weight over the clean residual graphs gives `w` times the
number of clean residual graphs containing the six-edge graph. -/
theorem mckayWormaldDSwitchingReverseY3GenericSixEdge_sum_eq_prescribedGraph_card
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (hneq :
      z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1 ∧
      z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2 ∧
      e.1.1 ≠ e.1.2 ∧ e.2.1 ≠ e.2.2 ∧
      e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2)
    (hD :
      ¬ D.Adj e.1.1 e.1.2 ∧ ¬ D.Adj e.2.1 e.2.2 ∧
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
          (mckayWormaldDSwitchingReverseY3GenericSixEdgeGraph z e)) := by
  let P : mckayWormaldCleanResidualGraph (d := d) D → Prop :=
    fun S => ∀ u v,
      (mckayWormaldDSwitchingReverseY3GenericSixEdgeGraph z e).Adj u v → S.1.Adj u v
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
      exact mckayWormaldDSwitchingReverseY3GenericSixEdge_profile_indicator
        D S.1 z e w hneq hD
    _ = w * Fintype.card
        {S : mckayWormaldCleanResidualGraph (d := d) D // P S} := by
      rw [Fintype.card_subtype]
      rw [Finset.sum_ite]
      simp [Nat.mul_comm]
    _ = w * Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
          (mckayWormaldDSwitchingReverseY3GenericSixEdgeGraph z e)) := by
      rfl

end
end
end Games.FeigeKilian
