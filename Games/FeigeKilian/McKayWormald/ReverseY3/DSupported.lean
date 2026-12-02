import Games.FeigeKilian.McKayWormald.ReverseY3.FixedD
import Games.FeigeKilian.McKayWormald.Lemma34.PrescribedGraph

/-!
# McKay–Wormald: the `D`-supported case of the reverse `Y₃` overlap

When both reverse `Y₃` support links are supplied by the fixed double-link graph `D`, the
non-diagonal local endpoint profiles leave four residual source-to-endpoint links. This file
splits the contribution of this case by which of the four source links lie in `D` (sixteen
slices), identifies each slice with the number of clean residual graphs containing a prescribed
graph of at most four edges, and combines the slices into one sum
(`mckayWormaldDSwitchingReverseY3SupportedNonDiagonalSourceLinkPartition_sum_eq_residualGraph_card`).
The prescribed-graph counts are estimated by the fixed-`D` form of Lemma 3.4 of McKay–Wormald.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

/-- The four residual links left after both support links are supplied by `D`. -/
def mckayWormaldDSwitchingReverseY3DSupportedFourEdgeGraph
    {n d : ℕ}
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n)) : SimpleGraph (Fin n) :=
  (((SimpleGraph.edge z.1.1 e.1.1 ⊔
    SimpleGraph.edge z.1.1 e.2.1) ⊔
    SimpleGraph.edge z.2.1 e.1.2) ⊔
    SimpleGraph.edge z.2.1 e.2.2)

/-- Containment in the four-edge graph is exactly the four residual adjacency conditions. -/
theorem mckayWormaldDSwitchingReverseY3DSupportedFourEdgeGraph_contains_iff
    {n d : ℕ}
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (S : SimpleGraph (Fin n))
    (hneq :
      z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1 ∧
      z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2) :
    (∀ u v,
      (mckayWormaldDSwitchingReverseY3DSupportedFourEdgeGraph z e).Adj u v → S.Adj u v) ↔
      (S.Adj z.1.1 e.1.1 ∧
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
    have h1 : S.Adj z.1.1 e.1.1 := by
      apply h
      dsimp [mckayWormaldDSwitchingReverseY3DSupportedFourEdgeGraph]
      left
      left
      left
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, hneq.1⟩
    have h2 : S.Adj z.1.1 e.2.1 := by
      apply h
      dsimp [mckayWormaldDSwitchingReverseY3DSupportedFourEdgeGraph]
      left
      left
      right
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, hneq.2.1⟩
    have h3 : S.Adj z.2.1 e.1.2 := by
      apply h
      dsimp [mckayWormaldDSwitchingReverseY3DSupportedFourEdgeGraph]
      left
      right
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, hneq.2.2.1⟩
    have h4 : S.Adj z.2.1 e.2.2 := by
      apply h
      dsimp [mckayWormaldDSwitchingReverseY3DSupportedFourEdgeGraph]
      right
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, hneq.2.2.2⟩
    exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    have h1' : ∀ u v, (SimpleGraph.edge z.1.1 e.1.1).Adj u v → S.Adj u v :=
      fun u v huv => htransport h1 huv
    have h2' : ∀ u v, (SimpleGraph.edge z.1.1 e.2.1).Adj u v → S.Adj u v :=
      fun u v huv => htransport h2 huv
    have h3' : ∀ u v, (SimpleGraph.edge z.2.1 e.1.2).Adj u v → S.Adj u v :=
      fun u v huv => htransport h3 huv
    have h4' : ∀ u v, (SimpleGraph.edge z.2.1 e.2.2).Adj u v → S.Adj u v :=
      fun u v huv => htransport h4 huv
    have h12 := hsup h1' h2'
    have h123 := hsup h12 h3'
    intro u v huv
    dsimp [mckayWormaldDSwitchingReverseY3DSupportedFourEdgeGraph] at huv
    exact hsup h123 h4' u v huv

/-- The D-supported case's profile weight is the indicator of the four-edge carrier. -/
theorem mckayWormaldDSwitchingReverseY3DSupportedFourEdge_profile_indicator
    {n d : ℕ}
    (D S : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (hneq :
      z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1 ∧
      z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2 ∧
      e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2)
    (hD :
      D.Adj e.1.1 e.1.2 ∧ D.Adj e.2.1 e.2.2 ∧
      ¬ D.Adj z.1.1 e.1.1 ∧ ¬ D.Adj z.1.1 e.2.1 ∧
      ¬ D.Adj z.2.1 e.1.2 ∧ ¬ D.Adj z.2.1 e.2.2) :
    (if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e then
        w *
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2
      else 0) =
      (if ∀ u v,
          (mckayWormaldDSwitchingReverseY3DSupportedFourEdgeGraph z e).Adj u v → S.Adj u v then
        w else 0) := by
  rcases hneq with ⟨hza, hzc, hwb, hwd, hac, hbd⟩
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
      mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e := by
    simp [mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported, hDab, hDcd]
  have hcarrier :
      (∀ u v,
        (mckayWormaldDSwitchingReverseY3DSupportedFourEdgeGraph z e).Adj u v → S.Adj u v) ↔
        (S.Adj z.1.1 e.1.1 ∧
          S.Adj z.1.1 e.2.1 ∧
          S.Adj z.2.1 e.1.2 ∧
          S.Adj z.2.1 e.2.2) :=
    mckayWormaldDSwitchingReverseY3DSupportedFourEdgeGraph_contains_iff z e S
      ⟨hza, hzc, hwb, hwd⟩
  by_cases hfour :
      S.Adj z.1.1 e.1.1 ∧ S.Adj z.1.1 e.2.1 ∧
        S.Adj z.2.1 e.1.2 ∧ S.Adj z.2.1 e.2.2
  · have hP : ∀ u v,
        (mckayWormaldDSwitchingReverseY3DSupportedFourEdgeGraph z e).Adj u v → S.Adj u v :=
      hcarrier.mpr hfour
    rw [ite_eq_left hP]
    simp only [hsupp, ite_true, hprof1, hprof2]
    simp [hfour]
  · have hP : ¬ (∀ u v,
        (mckayWormaldDSwitchingReverseY3DSupportedFourEdgeGraph z e).Adj u v → S.Adj u v) := by
      intro hP
      exact hfour (hcarrier.mp hP)
    rw [ite_eq_right hP]
    simp only [hsupp, ite_true, hprof1, hprof2]
    by_cases hza' : S.Adj z.1.1 e.1.1 <;>
      by_cases hzc' : S.Adj z.1.1 e.2.1 <;>
        by_cases hwb' : S.Adj z.2.1 e.1.2 <;>
          by_cases hwd' : S.Adj z.2.1 e.2.2 <;>
            simp [hza', hzc', hwb', hwd'] at hfour ⊢

/-- Summing the D-supported case over the clean residual carrier gives the prescribed
four-edge carrier cardinality. -/
theorem mckayWormaldDSwitchingReverseY3DSupportedFourEdge_sum_eq_prescribedGraph_card
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (hneq :
      z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1 ∧
      z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2 ∧
      e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2)
    (hD :
      D.Adj e.1.1 e.1.2 ∧ D.Adj e.2.1 e.2.2 ∧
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
          (mckayWormaldDSwitchingReverseY3DSupportedFourEdgeGraph z e)) := by
  let P : mckayWormaldCleanResidualGraph (d := d) D → Prop :=
    fun S => ∀ u v,
      (mckayWormaldDSwitchingReverseY3DSupportedFourEdgeGraph z e).Adj u v → S.1.Adj u v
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
      exact mckayWormaldDSwitchingReverseY3DSupportedFourEdge_profile_indicator
        D S.1 z e w hneq hD
    _ = w * Fintype.card
        {S : mckayWormaldCleanResidualGraph (d := d) D // P S} := by
      rw [Fintype.card_subtype]
      rw [Finset.sum_ite]
      simp [Nat.mul_comm]
    _ = w * Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
          (mckayWormaldDSwitchingReverseY3DSupportedFourEdgeGraph z e)) := by
      rfl

/-- The non-diagonal all-`D` source pattern.  Both endpoint pairs are
non-diagonal, but all four source-to-endpoint links are supplied by `D`, so each local profile
contributes `2 · 2`. -/
theorem mckayWormaldDSwitchingReverseY3DSupportedAllD_profile_indicator
    {n d : ℕ}
    (D S : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (hneq :
      z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1 ∧
      z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2 ∧
      e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2)
    (hD :
      D.Adj e.1.1 e.1.2 ∧ D.Adj e.2.1 e.2.2 ∧
      D.Adj z.1.1 e.1.1 ∧ D.Adj z.1.1 e.2.1 ∧
      D.Adj z.2.1 e.1.2 ∧ D.Adj z.2.1 e.2.2) :
    (if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e then
        w *
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2
      else 0) =
      16 * w := by
  rcases hneq with ⟨hza, hzc, hwb, hwd, hac, hbd⟩
  rcases hD with ⟨hDab, hDcd, hDza, hDzc, hDwb, hDwd⟩
  have hprof1 :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 = 4 := by
    simp [mckayWormaldDSIncidenceTwoEndpointProfile, hac, hDza, hDzc]
  have hprof2 :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2 = 4 := by
    simp [mckayWormaldDSIncidenceTwoEndpointProfile, hbd, hDwb, hDwd]
  have hsupp :
      mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e := by
    simp [mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported, hDab, hDcd]
  rw [ite_eq_left hsupp, hprof1, hprof2]
  ring

/-- Sum the all-`D`, non-diagonal source pattern over the clean residual carrier. -/
theorem mckayWormaldDSwitchingReverseY3DSupportedAllD_sum_eq_cleanResidual_card
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (hneq :
      z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1 ∧
      z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2 ∧
      e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2)
    (hD :
      D.Adj e.1.1 e.1.2 ∧ D.Adj e.2.1 e.2.2 ∧
      D.Adj z.1.1 e.1.1 ∧ D.Adj z.1.1 e.2.1 ∧
      D.Adj z.2.1 e.1.2 ∧ D.Adj z.2.1 e.2.2) :
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
      if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S.1 e then
        w *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
      else 0) =
      16 * w * Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) := by
  calc
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S.1 e then
          w *
            mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
            mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
        else 0) =
        ∑ S : mckayWormaldCleanResidualGraph (d := d) D, 16 * w := by
      apply Finset.sum_congr rfl
      intro S hS
      exact mckayWormaldDSwitchingReverseY3DSupportedAllD_profile_indicator
        D S.1 z e w hneq hD
    _ = 16 * w * Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) := by
      simp [Nat.mul_comm]

/-- The same all-`D`, non-diagonal case in the empty prescribed-graph carrier. -/
theorem mckayWormaldDSwitchingReverseY3DSupportedAllD_sum_eq_prescribedGraph_card
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (hneq :
      z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1 ∧
      z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2 ∧
      e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2)
    (hD :
      D.Adj e.1.1 e.1.2 ∧ D.Adj e.2.1 e.2.2 ∧
      D.Adj z.1.1 e.1.1 ∧ D.Adj z.1.1 e.2.1 ∧
      D.Adj z.2.1 e.1.2 ∧ D.Adj z.2.1 e.2.2) :
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
      if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S.1 e then
        w *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
      else 0) =
      16 * w * Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D (⊥ : SimpleGraph (Fin n))) := by
  have hsum :=
    mckayWormaldDSwitchingReverseY3DSupportedAllD_sum_eq_cleanResidual_card
      D z e w hneq hD
  let ecard :
      mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D (⊥ : SimpleGraph (Fin n)) ≃
        mckayWormaldCleanResidualGraph (d := d) D :=
    { toFun := fun S => S.1
      invFun := fun S => ⟨S, by simp⟩
      left_inv := by intro S; rfl
      right_inv := by intro S; rfl }
  have hcard := Fintype.card_congr ecard
  rw [hsum, hcard]

/-- The three residual source links when the first source link is supplied by `D`. -/
def mckayWormaldDSwitchingReverseY3DSupportedFirstSourceDThreeResidualGraph
    {n d : ℕ}
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n)) : SimpleGraph (Fin n) :=
  (SimpleGraph.edge z.1.1 e.2.1 ⊔
    SimpleGraph.edge z.2.1 e.1.2) ⊔
    SimpleGraph.edge z.2.1 e.2.2

/-- Containment in the three-edge graph is exactly its three residual adjacency conditions. -/
theorem mckayWormaldDSwitchingReverseY3DSupportedFirstSourceDThreeResidualGraph_contains_iff
    {n d : ℕ}
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (S : SimpleGraph (Fin n))
    (hneq :
      z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1 ∧
      z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2 ∧
      e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2) :
    (∀ u v,
      (mckayWormaldDSwitchingReverseY3DSupportedFirstSourceDThreeResidualGraph z e).Adj u v →
        S.Adj u v) ↔
      (S.Adj z.1.1 e.2.1 ∧
        S.Adj z.2.1 e.1.2 ∧ S.Adj z.2.1 e.2.2) := by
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
    have h1 : S.Adj z.1.1 e.2.1 := by
      apply h
      dsimp [mckayWormaldDSwitchingReverseY3DSupportedFirstSourceDThreeResidualGraph]
      left
      left
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, hneq.2.1⟩
    have h2 : S.Adj z.2.1 e.1.2 := by
      apply h
      dsimp [mckayWormaldDSwitchingReverseY3DSupportedFirstSourceDThreeResidualGraph]
      left
      right
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, hneq.2.2.1⟩
    have h3 : S.Adj z.2.1 e.2.2 := by
      apply h
      dsimp [mckayWormaldDSwitchingReverseY3DSupportedFirstSourceDThreeResidualGraph]
      right
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, hneq.2.2.2.1⟩
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    have h1' : ∀ u v, (SimpleGraph.edge z.1.1 e.2.1).Adj u v → S.Adj u v :=
      fun u v huv => htransport h1 huv
    have h2' : ∀ u v, (SimpleGraph.edge z.2.1 e.1.2).Adj u v → S.Adj u v :=
      fun u v huv => htransport h2 huv
    have h3' : ∀ u v, (SimpleGraph.edge z.2.1 e.2.2).Adj u v → S.Adj u v :=
      fun u v huv => htransport h3 huv
    have h12 := hsup h1' h2'
    intro u v huv
    dsimp [mckayWormaldDSwitchingReverseY3DSupportedFirstSourceDThreeResidualGraph] at huv
    exact hsup h12 h3' u v huv

/-- The one-`D`/three-residual non-diagonal summand is the indicator of its three-edge carrier. -/
theorem mckayWormaldDSwitchingReverseY3DSupportedFirstSourceDThreeResidual_profile_indicator
    {n d : ℕ}
    (D S : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (hneq :
      z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1 ∧
      z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2 ∧
      e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2)
    (hD :
      D.Adj e.1.1 e.1.2 ∧ D.Adj e.2.1 e.2.2 ∧
      D.Adj z.1.1 e.1.1 ∧ ¬ D.Adj z.1.1 e.2.1 ∧
      ¬ D.Adj z.2.1 e.1.2 ∧ ¬ D.Adj z.2.1 e.2.2) :
    (if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e then
        w *
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2
      else 0) =
      (if ∀ u v,
          (mckayWormaldDSwitchingReverseY3DSupportedFirstSourceDThreeResidualGraph z e).Adj u v →
            S.Adj u v then
        2 * w else 0) := by
  rcases hneq with ⟨hza, hzc, hwb, hwd, hac, hbd⟩
  rcases hD with ⟨hDab, hDcd, hDza, hDzc, hDwb, hDwd⟩
  have hprof1 :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 =
        2 * (if S.Adj z.1.1 e.2.1 then 1 else 0) := by
    by_cases hc : S.Adj z.1.1 e.2.1 <;>
      simp [mckayWormaldDSIncidenceTwoEndpointProfile, hac, hDza, hDzc, hc]
  have hprof2 :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2 =
        (if S.Adj z.2.1 e.1.2 then 1 else 0) *
          (if S.Adj z.2.1 e.2.2 then 1 else 0) := by
    by_cases hb : S.Adj z.2.1 e.1.2 <;>
      by_cases hd : S.Adj z.2.1 e.2.2 <;>
        simp [mckayWormaldDSIncidenceTwoEndpointProfile, hbd, hDwb, hDwd, hb, hd]
  have hsupp :
      mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e := by
    simp [mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported, hDab, hDcd]
  have hcarrier :
      (∀ u v,
        (mckayWormaldDSwitchingReverseY3DSupportedFirstSourceDThreeResidualGraph z e).Adj u v →
          S.Adj u v) ↔
        (S.Adj z.1.1 e.2.1 ∧
          S.Adj z.2.1 e.1.2 ∧ S.Adj z.2.1 e.2.2) :=
    mckayWormaldDSwitchingReverseY3DSupportedFirstSourceDThreeResidualGraph_contains_iff
      z e S ⟨hza, hzc, hwb, hwd, hac, hbd⟩
  by_cases hthree :
      S.Adj z.1.1 e.2.1 ∧ S.Adj z.2.1 e.1.2 ∧ S.Adj z.2.1 e.2.2
  · have hP : ∀ u v,
        (mckayWormaldDSwitchingReverseY3DSupportedFirstSourceDThreeResidualGraph z e).Adj u v →
          S.Adj u v := hcarrier.mpr hthree
    rw [ite_eq_left hsupp, ite_eq_left hP, hprof1, hprof2]
    simp [hthree, Nat.mul_comm]
  · have hP : ¬ (∀ u v,
        (mckayWormaldDSwitchingReverseY3DSupportedFirstSourceDThreeResidualGraph z e).Adj u v →
          S.Adj u v) := by
      intro hP
      exact hthree (hcarrier.mp hP)
    rw [ite_eq_left hsupp, ite_eq_right hP, hprof1, hprof2]
    by_cases hc : S.Adj z.1.1 e.2.1 <;>
      by_cases hb : S.Adj z.2.1 e.1.2 <;>
        by_cases hd : S.Adj z.2.1 e.2.2 <;>
          simp [hc, hb, hd] at hthree ⊢

/-- Summing the one-`D`/three-residual case gives its prescribed three-edge carrier. -/
theorem mckayWormaldDSwitchingReverseY3DSupportedFirstSourceDThreeResidual_sum_eq_prescribedGraph_card
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (hneq :
      z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1 ∧
      z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2 ∧
      e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2)
    (hD :
      D.Adj e.1.1 e.1.2 ∧ D.Adj e.2.1 e.2.2 ∧
      D.Adj z.1.1 e.1.1 ∧ ¬ D.Adj z.1.1 e.2.1 ∧
      ¬ D.Adj z.2.1 e.1.2 ∧ ¬ D.Adj z.2.1 e.2.2) :
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
      if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S.1 e then
        w *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
      else 0) =
      2 * w * Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
          (mckayWormaldDSwitchingReverseY3DSupportedFirstSourceDThreeResidualGraph z e)) := by
  let P : mckayWormaldCleanResidualGraph (d := d) D → Prop :=
    fun S => ∀ u v,
      (mckayWormaldDSwitchingReverseY3DSupportedFirstSourceDThreeResidualGraph z e).Adj u v →
        S.1.Adj u v
  calc
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S.1 e then
          w *
            mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
            mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
        else 0) =
        ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
          if P S then 2 * w else 0 := by
      apply Finset.sum_congr rfl
      intro S hS
      exact mckayWormaldDSwitchingReverseY3DSupportedFirstSourceDThreeResidual_profile_indicator
        D S.1 z e w hneq hD
    _ = 2 * w * Fintype.card
        {S : mckayWormaldCleanResidualGraph (d := d) D // P S} := by
      rw [Fintype.card_subtype]
      rw [Finset.sum_ite]
      simp [Nat.mul_comm]
    _ = 2 * w * Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
          (mckayWormaldDSwitchingReverseY3DSupportedFirstSourceDThreeResidualGraph z e)) := by
      rfl

/-- The three residual source links when the second first-local source link is supplied by `D`. -/
def mckayWormaldDSwitchingReverseY3DSupportedSecondSourceDThreeResidualGraph
    {n d : ℕ}
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n)) : SimpleGraph (Fin n) :=
  (SimpleGraph.edge z.1.1 e.1.1 ⊔
    SimpleGraph.edge z.2.1 e.1.2) ⊔
    SimpleGraph.edge z.2.1 e.2.2

/-- Containment in the symmetric three-edge graph is exactly its residual adjacency conditions. -/
theorem mckayWormaldDSwitchingReverseY3DSupportedSecondSourceDThreeResidualGraph_contains_iff
    {n d : ℕ}
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (S : SimpleGraph (Fin n))
    (hneq :
      z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1 ∧
      z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2 ∧
      e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2) :
    (∀ u v,
      (mckayWormaldDSwitchingReverseY3DSupportedSecondSourceDThreeResidualGraph z e).Adj u v →
        S.Adj u v) ↔
      (S.Adj z.1.1 e.1.1 ∧
        S.Adj z.2.1 e.1.2 ∧ S.Adj z.2.1 e.2.2) := by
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
    have h1 : S.Adj z.1.1 e.1.1 := by
      apply h
      dsimp [mckayWormaldDSwitchingReverseY3DSupportedSecondSourceDThreeResidualGraph]
      left
      left
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, hneq.1⟩
    have h2 : S.Adj z.2.1 e.1.2 := by
      apply h
      dsimp [mckayWormaldDSwitchingReverseY3DSupportedSecondSourceDThreeResidualGraph]
      left
      right
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, hneq.2.2.1⟩
    have h3 : S.Adj z.2.1 e.2.2 := by
      apply h
      dsimp [mckayWormaldDSwitchingReverseY3DSupportedSecondSourceDThreeResidualGraph]
      right
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, hneq.2.2.2.1⟩
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    have h1' : ∀ u v, (SimpleGraph.edge z.1.1 e.1.1).Adj u v → S.Adj u v :=
      fun u v huv => htransport h1 huv
    have h2' : ∀ u v, (SimpleGraph.edge z.2.1 e.1.2).Adj u v → S.Adj u v :=
      fun u v huv => htransport h2 huv
    have h3' : ∀ u v, (SimpleGraph.edge z.2.1 e.2.2).Adj u v → S.Adj u v :=
      fun u v huv => htransport h3 huv
    have h12 := hsup h1' h2'
    intro u v huv
    dsimp [mckayWormaldDSwitchingReverseY3DSupportedSecondSourceDThreeResidualGraph] at huv
    exact hsup h12 h3' u v huv

/-- The symmetric one-`D`/three-residual non-diagonal summand is the indicator of its carrier. -/
theorem mckayWormaldDSwitchingReverseY3DSupportedSecondSourceDThreeResidual_profile_indicator
    {n d : ℕ}
    (D S : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (hneq :
      z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1 ∧
      z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2 ∧
      e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2)
    (hD :
      D.Adj e.1.1 e.1.2 ∧ D.Adj e.2.1 e.2.2 ∧
      ¬ D.Adj z.1.1 e.1.1 ∧ D.Adj z.1.1 e.2.1 ∧
      ¬ D.Adj z.2.1 e.1.2 ∧ ¬ D.Adj z.2.1 e.2.2) :
    (if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e then
        w *
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2
      else 0) =
      (if ∀ u v,
          (mckayWormaldDSwitchingReverseY3DSupportedSecondSourceDThreeResidualGraph z e).Adj u v →
            S.Adj u v then
        2 * w else 0) := by
  rcases hneq with ⟨hza, hzc, hwb, hwd, hac, hbd⟩
  rcases hD with ⟨hDab, hDcd, hDza, hDzc, hDwb, hDwd⟩
  have hprof1 :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 =
        (if S.Adj z.1.1 e.1.1 then 1 else 0) * 2 := by
    by_cases ha : S.Adj z.1.1 e.1.1 <;>
      simp [mckayWormaldDSIncidenceTwoEndpointProfile, hac, hDza, hDzc, ha]
  have hprof2 :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2 =
        (if S.Adj z.2.1 e.1.2 then 1 else 0) *
          (if S.Adj z.2.1 e.2.2 then 1 else 0) := by
    by_cases hb : S.Adj z.2.1 e.1.2 <;>
      by_cases hd : S.Adj z.2.1 e.2.2 <;>
        simp [mckayWormaldDSIncidenceTwoEndpointProfile, hbd, hDwb, hDwd, hb, hd]
  have hsupp :
      mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e := by
    simp [mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported, hDab, hDcd]
  have hcarrier :
      (∀ u v,
        (mckayWormaldDSwitchingReverseY3DSupportedSecondSourceDThreeResidualGraph z e).Adj u v →
          S.Adj u v) ↔
        (S.Adj z.1.1 e.1.1 ∧
          S.Adj z.2.1 e.1.2 ∧ S.Adj z.2.1 e.2.2) :=
    mckayWormaldDSwitchingReverseY3DSupportedSecondSourceDThreeResidualGraph_contains_iff
      z e S ⟨hza, hzc, hwb, hwd, hac, hbd⟩
  by_cases hthree :
      S.Adj z.1.1 e.1.1 ∧ S.Adj z.2.1 e.1.2 ∧ S.Adj z.2.1 e.2.2
  · have hP : ∀ u v,
        (mckayWormaldDSwitchingReverseY3DSupportedSecondSourceDThreeResidualGraph z e).Adj u v →
          S.Adj u v := hcarrier.mpr hthree
    rw [ite_eq_left hsupp, ite_eq_left hP, hprof1, hprof2]
    simp [hthree, Nat.mul_comm]
  · have hP : ¬ (∀ u v,
        (mckayWormaldDSwitchingReverseY3DSupportedSecondSourceDThreeResidualGraph z e).Adj u v →
          S.Adj u v) := by
      intro hP
      exact hthree (hcarrier.mp hP)
    rw [ite_eq_left hsupp, ite_eq_right hP, hprof1, hprof2]
    by_cases ha : S.Adj z.1.1 e.1.1 <;>
      by_cases hb : S.Adj z.2.1 e.1.2 <;>
        by_cases hd : S.Adj z.2.1 e.2.2 <;>
          simp [ha, hb, hd] at hthree ⊢

/-- Summing the symmetric one-`D`/three-residual case gives its prescribed carrier. -/
theorem mckayWormaldDSwitchingReverseY3DSupportedSecondSourceDThreeResidual_sum_eq_prescribedGraph_card
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (hneq :
      z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1 ∧
      z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2 ∧
      e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2)
    (hD :
      D.Adj e.1.1 e.1.2 ∧ D.Adj e.2.1 e.2.2 ∧
      ¬ D.Adj z.1.1 e.1.1 ∧ D.Adj z.1.1 e.2.1 ∧
      ¬ D.Adj z.2.1 e.1.2 ∧ ¬ D.Adj z.2.1 e.2.2) :
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
      if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S.1 e then
        w *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
      else 0) =
      2 * w * Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
          (mckayWormaldDSwitchingReverseY3DSupportedSecondSourceDThreeResidualGraph z e)) := by
  let P : mckayWormaldCleanResidualGraph (d := d) D → Prop :=
    fun S => ∀ u v,
      (mckayWormaldDSwitchingReverseY3DSupportedSecondSourceDThreeResidualGraph z e).Adj u v →
        S.1.Adj u v
  calc
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S.1 e then
          w *
            mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
            mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
        else 0) =
        ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
          if P S then 2 * w else 0 := by
      apply Finset.sum_congr rfl
      intro S hS
      exact mckayWormaldDSwitchingReverseY3DSupportedSecondSourceDThreeResidual_profile_indicator
        D S.1 z e w hneq hD
    _ = 2 * w * Fintype.card
        {S : mckayWormaldCleanResidualGraph (d := d) D // P S} := by
      rw [Fintype.card_subtype]
      rw [Finset.sum_ite]
      simp [Nat.mul_comm]
    _ = 2 * w * Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
          (mckayWormaldDSwitchingReverseY3DSupportedSecondSourceDThreeResidualGraph z e)) := by
      rfl

/-- The three residual source links when the first source link of the second local profile is in
`D`. -/
def mckayWormaldDSwitchingReverseY3DSupportedThirdSourceDThreeResidualGraph
    {n d : ℕ}
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n)) : SimpleGraph (Fin n) :=
  (SimpleGraph.edge z.1.1 e.1.1 ⊔
    SimpleGraph.edge z.1.1 e.2.1) ⊔
    SimpleGraph.edge z.2.1 e.2.2

/-- Containment in this three-edge graph is exactly its residual adjacency conditions. -/
theorem mckayWormaldDSwitchingReverseY3DSupportedThirdSourceDThreeResidualGraph_contains_iff
    {n d : ℕ}
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (S : SimpleGraph (Fin n))
    (hneq :
      z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1 ∧
      z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2 ∧
      e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2) :
    (∀ u v,
      (mckayWormaldDSwitchingReverseY3DSupportedThirdSourceDThreeResidualGraph z e).Adj u v →
        S.Adj u v) ↔
      (S.Adj z.1.1 e.1.1 ∧
        S.Adj z.1.1 e.2.1 ∧ S.Adj z.2.1 e.2.2) := by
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
    have h1 : S.Adj z.1.1 e.1.1 := by
      apply h
      dsimp [mckayWormaldDSwitchingReverseY3DSupportedThirdSourceDThreeResidualGraph]
      left
      left
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, hneq.1⟩
    have h2 : S.Adj z.1.1 e.2.1 := by
      apply h
      dsimp [mckayWormaldDSwitchingReverseY3DSupportedThirdSourceDThreeResidualGraph]
      left
      right
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, hneq.2.1⟩
    have h3 : S.Adj z.2.1 e.2.2 := by
      apply h
      dsimp [mckayWormaldDSwitchingReverseY3DSupportedThirdSourceDThreeResidualGraph]
      right
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, hneq.2.2.2.1⟩
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    have h1' : ∀ u v, (SimpleGraph.edge z.1.1 e.1.1).Adj u v → S.Adj u v :=
      fun u v huv => htransport h1 huv
    have h2' : ∀ u v, (SimpleGraph.edge z.1.1 e.2.1).Adj u v → S.Adj u v :=
      fun u v huv => htransport h2 huv
    have h3' : ∀ u v, (SimpleGraph.edge z.2.1 e.2.2).Adj u v → S.Adj u v :=
      fun u v huv => htransport h3 huv
    have h12 := hsup h1' h2'
    intro u v huv
    dsimp [mckayWormaldDSwitchingReverseY3DSupportedThirdSourceDThreeResidualGraph] at huv
    exact hsup h12 h3' u v huv

/-- The one-`D` second-local-profile summand is the indicator of its three-edge carrier. -/
theorem mckayWormaldDSwitchingReverseY3DSupportedThirdSourceDThreeResidual_profile_indicator
    {n d : ℕ}
    (D S : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (hneq :
      z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1 ∧
      z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2 ∧
      e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2)
    (hD :
      D.Adj e.1.1 e.1.2 ∧ D.Adj e.2.1 e.2.2 ∧
      ¬ D.Adj z.1.1 e.1.1 ∧ ¬ D.Adj z.1.1 e.2.1 ∧
      D.Adj z.2.1 e.1.2 ∧ ¬ D.Adj z.2.1 e.2.2) :
    (if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e then
        w *
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2
      else 0) =
      (if ∀ u v,
          (mckayWormaldDSwitchingReverseY3DSupportedThirdSourceDThreeResidualGraph z e).Adj u v →
            S.Adj u v then
        2 * w else 0) := by
  rcases hneq with ⟨hza, hzc, hwb, hwd, hac, hbd⟩
  rcases hD with ⟨hDab, hDcd, hDza, hDzc, hDwb, hDwd⟩
  have hprof1 :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 =
        (if S.Adj z.1.1 e.1.1 then 1 else 0) *
          (if S.Adj z.1.1 e.2.1 then 1 else 0) := by
    by_cases ha : S.Adj z.1.1 e.1.1 <;>
      by_cases hc : S.Adj z.1.1 e.2.1 <;>
        simp [mckayWormaldDSIncidenceTwoEndpointProfile, hac, hDza, hDzc, ha, hc]
  have hprof2 :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2 =
        2 * (if S.Adj z.2.1 e.2.2 then 1 else 0) := by
    by_cases hd : S.Adj z.2.1 e.2.2 <;>
      simp [mckayWormaldDSIncidenceTwoEndpointProfile, hbd, hDwb, hDwd, hd]
  have hsupp :
      mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e := by
    simp [mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported, hDab, hDcd]
  have hcarrier :
      (∀ u v,
        (mckayWormaldDSwitchingReverseY3DSupportedThirdSourceDThreeResidualGraph z e).Adj u v →
          S.Adj u v) ↔
        (S.Adj z.1.1 e.1.1 ∧
          S.Adj z.1.1 e.2.1 ∧ S.Adj z.2.1 e.2.2) :=
    mckayWormaldDSwitchingReverseY3DSupportedThirdSourceDThreeResidualGraph_contains_iff
      z e S ⟨hza, hzc, hwb, hwd, hac, hbd⟩
  by_cases hthree :
      S.Adj z.1.1 e.1.1 ∧ S.Adj z.1.1 e.2.1 ∧ S.Adj z.2.1 e.2.2
  · have hP : ∀ u v,
        (mckayWormaldDSwitchingReverseY3DSupportedThirdSourceDThreeResidualGraph z e).Adj u v →
          S.Adj u v := hcarrier.mpr hthree
    rw [ite_eq_left hsupp, ite_eq_left hP, hprof1, hprof2]
    simp [hthree, Nat.mul_comm]
  · have hP : ¬ (∀ u v,
        (mckayWormaldDSwitchingReverseY3DSupportedThirdSourceDThreeResidualGraph z e).Adj u v →
          S.Adj u v) := by
      intro hP
      exact hthree (hcarrier.mp hP)
    rw [ite_eq_left hsupp, ite_eq_right hP, hprof1, hprof2]
    by_cases ha : S.Adj z.1.1 e.1.1 <;>
      by_cases hc : S.Adj z.1.1 e.2.1 <;>
        by_cases hd : S.Adj z.2.1 e.2.2 <;>
          simp [ha, hc, hd] at hthree ⊢

/-- Summing the one-`D` second-local-profile case gives its prescribed carrier. -/
theorem mckayWormaldDSwitchingReverseY3DSupportedThirdSourceDThreeResidual_sum_eq_prescribedGraph_card
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (hneq :
      z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1 ∧
      z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2 ∧
      e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2)
    (hD :
      D.Adj e.1.1 e.1.2 ∧ D.Adj e.2.1 e.2.2 ∧
      ¬ D.Adj z.1.1 e.1.1 ∧ ¬ D.Adj z.1.1 e.2.1 ∧
      D.Adj z.2.1 e.1.2 ∧ ¬ D.Adj z.2.1 e.2.2) :
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
      if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S.1 e then
        w *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
      else 0) =
      2 * w * Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
          (mckayWormaldDSwitchingReverseY3DSupportedThirdSourceDThreeResidualGraph z e)) := by
  let P : mckayWormaldCleanResidualGraph (d := d) D → Prop :=
    fun S => ∀ u v,
      (mckayWormaldDSwitchingReverseY3DSupportedThirdSourceDThreeResidualGraph z e).Adj u v →
        S.1.Adj u v
  calc
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S.1 e then
          w *
            mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
            mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
        else 0) =
        ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
          if P S then 2 * w else 0 := by
      apply Finset.sum_congr rfl
      intro S hS
      exact mckayWormaldDSwitchingReverseY3DSupportedThirdSourceDThreeResidual_profile_indicator
        D S.1 z e w hneq hD
    _ = 2 * w * Fintype.card
        {S : mckayWormaldCleanResidualGraph (d := d) D // P S} := by
      rw [Fintype.card_subtype]
      rw [Finset.sum_ite]
      simp [Nat.mul_comm]
    _ = 2 * w * Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
          (mckayWormaldDSwitchingReverseY3DSupportedThirdSourceDThreeResidualGraph z e)) := by
      rfl

/-- The three residual source links when the last source link is supplied by `D`. -/
def mckayWormaldDSwitchingReverseY3DSupportedFourthSourceDThreeResidualGraph
    {n d : ℕ}
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n)) : SimpleGraph (Fin n) :=
  (SimpleGraph.edge z.1.1 e.1.1 ⊔
    SimpleGraph.edge z.1.1 e.2.1) ⊔
    SimpleGraph.edge z.2.1 e.1.2

/-- Containment in this three-edge graph is exactly its residual adjacency conditions. -/
theorem mckayWormaldDSwitchingReverseY3DSupportedFourthSourceDThreeResidualGraph_contains_iff
    {n d : ℕ}
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (S : SimpleGraph (Fin n))
    (hneq :
      z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1 ∧
      z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2 ∧
      e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2) :
    (∀ u v,
      (mckayWormaldDSwitchingReverseY3DSupportedFourthSourceDThreeResidualGraph z e).Adj u v →
        S.Adj u v) ↔
      (S.Adj z.1.1 e.1.1 ∧
        S.Adj z.1.1 e.2.1 ∧ S.Adj z.2.1 e.1.2) := by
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
    have h1 : S.Adj z.1.1 e.1.1 := by
      apply h
      dsimp [mckayWormaldDSwitchingReverseY3DSupportedFourthSourceDThreeResidualGraph]
      left
      left
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, hneq.1⟩
    have h2 : S.Adj z.1.1 e.2.1 := by
      apply h
      dsimp [mckayWormaldDSwitchingReverseY3DSupportedFourthSourceDThreeResidualGraph]
      left
      right
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, hneq.2.1⟩
    have h3 : S.Adj z.2.1 e.1.2 := by
      apply h
      dsimp [mckayWormaldDSwitchingReverseY3DSupportedFourthSourceDThreeResidualGraph]
      right
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, hneq.2.2.1⟩
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    have h1' : ∀ u v, (SimpleGraph.edge z.1.1 e.1.1).Adj u v → S.Adj u v :=
      fun u v huv => htransport h1 huv
    have h2' : ∀ u v, (SimpleGraph.edge z.1.1 e.2.1).Adj u v → S.Adj u v :=
      fun u v huv => htransport h2 huv
    have h3' : ∀ u v, (SimpleGraph.edge z.2.1 e.1.2).Adj u v → S.Adj u v :=
      fun u v huv => htransport h3 huv
    have h12 := hsup h1' h2'
    intro u v huv
    dsimp [mckayWormaldDSwitchingReverseY3DSupportedFourthSourceDThreeResidualGraph] at huv
    exact hsup h12 h3' u v huv

/-- The final one-`D` source pattern is the indicator of its three-edge carrier. -/
theorem mckayWormaldDSwitchingReverseY3DSupportedFourthSourceDThreeResidual_profile_indicator
    {n d : ℕ}
    (D S : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (hneq :
      z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1 ∧
      z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2 ∧
      e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2)
    (hD :
      D.Adj e.1.1 e.1.2 ∧ D.Adj e.2.1 e.2.2 ∧
      ¬ D.Adj z.1.1 e.1.1 ∧ ¬ D.Adj z.1.1 e.2.1 ∧
      ¬ D.Adj z.2.1 e.1.2 ∧ D.Adj z.2.1 e.2.2) :
    (if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e then
        w *
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2
      else 0) =
      (if ∀ u v,
          (mckayWormaldDSwitchingReverseY3DSupportedFourthSourceDThreeResidualGraph z e).Adj u v →
            S.Adj u v then
        2 * w else 0) := by
  rcases hneq with ⟨hza, hzc, hwb, hwd, hac, hbd⟩
  rcases hD with ⟨hDab, hDcd, hDza, hDzc, hDwb, hDwd⟩
  have hprof1 :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 =
        (if S.Adj z.1.1 e.1.1 then 1 else 0) *
          (if S.Adj z.1.1 e.2.1 then 1 else 0) := by
    by_cases ha : S.Adj z.1.1 e.1.1 <;>
      by_cases hc : S.Adj z.1.1 e.2.1 <;>
        simp [mckayWormaldDSIncidenceTwoEndpointProfile, hac, hDza, hDzc, ha, hc]
  have hprof2 :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2 =
        (if S.Adj z.2.1 e.1.2 then 1 else 0) * 2 := by
    by_cases hb : S.Adj z.2.1 e.1.2 <;>
      simp [mckayWormaldDSIncidenceTwoEndpointProfile, hbd, hDwb, hDwd, hb]
  have hsupp :
      mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e := by
    simp [mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported, hDab, hDcd]
  have hcarrier :
      (∀ u v,
        (mckayWormaldDSwitchingReverseY3DSupportedFourthSourceDThreeResidualGraph z e).Adj u v →
          S.Adj u v) ↔
        (S.Adj z.1.1 e.1.1 ∧
          S.Adj z.1.1 e.2.1 ∧ S.Adj z.2.1 e.1.2) :=
    mckayWormaldDSwitchingReverseY3DSupportedFourthSourceDThreeResidualGraph_contains_iff
      z e S ⟨hza, hzc, hwb, hwd, hac, hbd⟩
  by_cases hthree :
      S.Adj z.1.1 e.1.1 ∧ S.Adj z.1.1 e.2.1 ∧ S.Adj z.2.1 e.1.2
  · have hP : ∀ u v,
        (mckayWormaldDSwitchingReverseY3DSupportedFourthSourceDThreeResidualGraph z e).Adj u v →
          S.Adj u v := hcarrier.mpr hthree
    rw [ite_eq_left hsupp, ite_eq_left hP, hprof1, hprof2]
    simp [hthree, Nat.mul_comm]
  · have hP : ¬ (∀ u v,
        (mckayWormaldDSwitchingReverseY3DSupportedFourthSourceDThreeResidualGraph z e).Adj u v →
          S.Adj u v) := by
      intro hP
      exact hthree (hcarrier.mp hP)
    rw [ite_eq_left hsupp, ite_eq_right hP, hprof1, hprof2]
    by_cases ha : S.Adj z.1.1 e.1.1 <;>
      by_cases hc : S.Adj z.1.1 e.2.1 <;>
        by_cases hb : S.Adj z.2.1 e.1.2 <;>
          simp [ha, hc, hb] at hthree ⊢

/-- Summing the final one-`D` source pattern gives its prescribed carrier. -/
theorem mckayWormaldDSwitchingReverseY3DSupportedFourthSourceDThreeResidual_sum_eq_prescribedGraph_card
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (hneq :
      z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1 ∧
      z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2 ∧
      e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2)
    (hD :
      D.Adj e.1.1 e.1.2 ∧ D.Adj e.2.1 e.2.2 ∧
      ¬ D.Adj z.1.1 e.1.1 ∧ ¬ D.Adj z.1.1 e.2.1 ∧
      ¬ D.Adj z.2.1 e.1.2 ∧ D.Adj z.2.1 e.2.2) :
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
      if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S.1 e then
        w *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
      else 0) =
      2 * w * Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
          (mckayWormaldDSwitchingReverseY3DSupportedFourthSourceDThreeResidualGraph z e)) := by
  let P : mckayWormaldCleanResidualGraph (d := d) D → Prop :=
    fun S => ∀ u v,
      (mckayWormaldDSwitchingReverseY3DSupportedFourthSourceDThreeResidualGraph z e).Adj u v →
        S.1.Adj u v
  calc
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S.1 e then
          w *
            mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
            mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
        else 0) =
        ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
          if P S then 2 * w else 0 := by
      apply Finset.sum_congr rfl
      intro S hS
      exact mckayWormaldDSwitchingReverseY3DSupportedFourthSourceDThreeResidual_profile_indicator
        D S.1 z e w hneq hD
    _ = 2 * w * Fintype.card
        {S : mckayWormaldCleanResidualGraph (d := d) D // P S} := by
      rw [Fintype.card_subtype]
      rw [Finset.sum_ite]
      simp [Nat.mul_comm]
    _ = 2 * w * Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
          (mckayWormaldDSwitchingReverseY3DSupportedFourthSourceDThreeResidualGraph z e)) := by
      rfl

/-- The two residual source links when both first-local source links are supplied by `D`. -/
def mckayWormaldDSwitchingReverseY3DSupportedFirstLocalBothDTwoResidualGraph
    {n d : ℕ}
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n)) : SimpleGraph (Fin n) :=
  SimpleGraph.edge z.2.1 e.1.2 ⊔ SimpleGraph.edge z.2.1 e.2.2

/-- Containment in the two-edge graph is exactly the two residual adjacency conditions. -/
theorem mckayWormaldDSwitchingReverseY3DSupportedFirstLocalBothDTwoResidualGraph_contains_iff
    {n d : ℕ}
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (S : SimpleGraph (Fin n))
    (hneq :
      z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1 ∧
      z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2 ∧
      e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2) :
    (∀ u v,
      (mckayWormaldDSwitchingReverseY3DSupportedFirstLocalBothDTwoResidualGraph z e).Adj u v →
        S.Adj u v) ↔
      (S.Adj z.2.1 e.1.2 ∧ S.Adj z.2.1 e.2.2) := by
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
    have h1 : S.Adj z.2.1 e.1.2 := by
      apply h
      dsimp [mckayWormaldDSwitchingReverseY3DSupportedFirstLocalBothDTwoResidualGraph]
      left
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, hneq.2.2.1⟩
    have h2 : S.Adj z.2.1 e.2.2 := by
      apply h
      dsimp [mckayWormaldDSwitchingReverseY3DSupportedFirstLocalBothDTwoResidualGraph]
      right
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, hneq.2.2.2.1⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    have h1' : ∀ u v, (SimpleGraph.edge z.2.1 e.1.2).Adj u v → S.Adj u v :=
      fun u v huv => htransport h1 huv
    have h2' : ∀ u v, (SimpleGraph.edge z.2.1 e.2.2).Adj u v → S.Adj u v :=
      fun u v huv => htransport h2 huv
    intro u v huv
    dsimp [mckayWormaldDSwitchingReverseY3DSupportedFirstLocalBothDTwoResidualGraph] at huv
    exact hsup h1' h2' u v huv

/-- The first-local-both-`D` summand is the indicator of its two-edge carrier. -/
theorem mckayWormaldDSwitchingReverseY3DSupportedFirstLocalBothDTwoResidual_profile_indicator
    {n d : ℕ}
    (D S : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (hneq :
      z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1 ∧
      z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2 ∧
      e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2)
    (hD :
      D.Adj e.1.1 e.1.2 ∧ D.Adj e.2.1 e.2.2 ∧
      D.Adj z.1.1 e.1.1 ∧ D.Adj z.1.1 e.2.1 ∧
      ¬ D.Adj z.2.1 e.1.2 ∧ ¬ D.Adj z.2.1 e.2.2) :
    (if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e then
        w *
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2
      else 0) =
      (if ∀ u v,
          (mckayWormaldDSwitchingReverseY3DSupportedFirstLocalBothDTwoResidualGraph z e).Adj u v →
            S.Adj u v then
        4 * w else 0) := by
  rcases hneq with ⟨hza, hzc, hwb, hwd, hac, hbd⟩
  rcases hD with ⟨hDab, hDcd, hDza, hDzc, hDwb, hDwd⟩
  have hprof1 :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 = 4 := by
    simp [mckayWormaldDSIncidenceTwoEndpointProfile, hac, hDza, hDzc]
  have hprof2 :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2 =
        (if S.Adj z.2.1 e.1.2 then 1 else 0) *
          (if S.Adj z.2.1 e.2.2 then 1 else 0) := by
    by_cases hb : S.Adj z.2.1 e.1.2 <;>
      by_cases hd : S.Adj z.2.1 e.2.2 <;>
        simp [mckayWormaldDSIncidenceTwoEndpointProfile, hbd, hDwb, hDwd, hb, hd]
  have hsupp :
      mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e := by
    simp [mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported, hDab, hDcd]
  have hcarrier :
      (∀ u v,
        (mckayWormaldDSwitchingReverseY3DSupportedFirstLocalBothDTwoResidualGraph z e).Adj u v →
          S.Adj u v) ↔
        (S.Adj z.2.1 e.1.2 ∧ S.Adj z.2.1 e.2.2) :=
    mckayWormaldDSwitchingReverseY3DSupportedFirstLocalBothDTwoResidualGraph_contains_iff
      z e S ⟨hza, hzc, hwb, hwd, hac, hbd⟩
  by_cases htwo : S.Adj z.2.1 e.1.2 ∧ S.Adj z.2.1 e.2.2
  · have hP : ∀ u v,
        (mckayWormaldDSwitchingReverseY3DSupportedFirstLocalBothDTwoResidualGraph z e).Adj u v →
          S.Adj u v := hcarrier.mpr htwo
    rw [ite_eq_left hsupp, ite_eq_left hP, hprof1, hprof2]
    simp [htwo, Nat.mul_comm]
  · have hP : ¬ (∀ u v,
        (mckayWormaldDSwitchingReverseY3DSupportedFirstLocalBothDTwoResidualGraph z e).Adj u v →
          S.Adj u v) := by
      intro hP
      exact htwo (hcarrier.mp hP)
    rw [ite_eq_left hsupp, ite_eq_right hP, hprof1, hprof2]
    by_cases hb : S.Adj z.2.1 e.1.2 <;>
      by_cases hd : S.Adj z.2.1 e.2.2 <;>
        simp [hb, hd] at htwo ⊢

/-- Summing the first-local-both-`D` case gives its prescribed two-edge carrier. -/
theorem mckayWormaldDSwitchingReverseY3DSupportedFirstLocalBothDTwoResidual_sum_eq_prescribedGraph_card
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (hneq :
      z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1 ∧
      z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2 ∧
      e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2)
    (hD :
      D.Adj e.1.1 e.1.2 ∧ D.Adj e.2.1 e.2.2 ∧
      D.Adj z.1.1 e.1.1 ∧ D.Adj z.1.1 e.2.1 ∧
      ¬ D.Adj z.2.1 e.1.2 ∧ ¬ D.Adj z.2.1 e.2.2) :
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
      if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S.1 e then
        w *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
      else 0) =
      4 * w * Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
          (mckayWormaldDSwitchingReverseY3DSupportedFirstLocalBothDTwoResidualGraph z e)) := by
  let P : mckayWormaldCleanResidualGraph (d := d) D → Prop :=
    fun S => ∀ u v,
      (mckayWormaldDSwitchingReverseY3DSupportedFirstLocalBothDTwoResidualGraph z e).Adj u v →
        S.1.Adj u v
  calc
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S.1 e then
          w *
            mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
            mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
        else 0) =
        ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
          if P S then 4 * w else 0 := by
      apply Finset.sum_congr rfl
      intro S hS
      exact mckayWormaldDSwitchingReverseY3DSupportedFirstLocalBothDTwoResidual_profile_indicator
        D S.1 z e w hneq hD
    _ = 4 * w * Fintype.card
        {S : mckayWormaldCleanResidualGraph (d := d) D // P S} := by
      rw [Fintype.card_subtype]
      rw [Finset.sum_ite]
      simp [Nat.mul_comm]
    _ = 4 * w * Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
          (mckayWormaldDSwitchingReverseY3DSupportedFirstLocalBothDTwoResidualGraph z e)) := by
      rfl

/-- The two residual links when the first source link of each local profile is supplied by `D`. -/
def mckayWormaldDSwitchingReverseY3DSupportedFirstAndThirdSourceDBothTwoResidualGraph
    {n d : ℕ}
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n)) : SimpleGraph (Fin n) :=
  SimpleGraph.edge z.1.1 e.2.1 ⊔ SimpleGraph.edge z.2.1 e.2.2

/-- Containment in the cross two-edge graph is exactly the two residual adjacency conditions. -/
theorem mckayWormaldDSwitchingReverseY3DSupportedFirstAndThirdSourceDBothTwoResidualGraph_contains_iff
    {n d : ℕ}
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (S : SimpleGraph (Fin n))
    (hneq :
      z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1 ∧
      z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2 ∧
      e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2) :
    (∀ u v,
      (mckayWormaldDSwitchingReverseY3DSupportedFirstAndThirdSourceDBothTwoResidualGraph z e).Adj
          u v → S.Adj u v) ↔
      (S.Adj z.1.1 e.2.1 ∧ S.Adj z.2.1 e.2.2) := by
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
    have h1 : S.Adj z.1.1 e.2.1 := by
      apply h
      dsimp [mckayWormaldDSwitchingReverseY3DSupportedFirstAndThirdSourceDBothTwoResidualGraph]
      left
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, hneq.2.1⟩
    have h2 : S.Adj z.2.1 e.2.2 := by
      apply h
      dsimp [mckayWormaldDSwitchingReverseY3DSupportedFirstAndThirdSourceDBothTwoResidualGraph]
      right
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, hneq.2.2.2.1⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    have h1' : ∀ u v, (SimpleGraph.edge z.1.1 e.2.1).Adj u v → S.Adj u v :=
      fun u v huv => htransport h1 huv
    have h2' : ∀ u v, (SimpleGraph.edge z.2.1 e.2.2).Adj u v → S.Adj u v :=
      fun u v huv => htransport h2 huv
    intro u v huv
    dsimp [mckayWormaldDSwitchingReverseY3DSupportedFirstAndThirdSourceDBothTwoResidualGraph] at huv
    rw [SimpleGraph.sup_adj] at huv
    exact huv.elim (h1' u v) (h2' u v)

/-- The first-and-third-`D` summand is the indicator of its two-edge carrier. -/
theorem mckayWormaldDSwitchingReverseY3DSupportedFirstAndThirdSourceDBothTwoResidual_profile_indicator
    {n d : ℕ}
    (D S : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (hneq :
      z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1 ∧
      z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2 ∧
      e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2)
    (hD :
      D.Adj e.1.1 e.1.2 ∧ D.Adj e.2.1 e.2.2 ∧
      D.Adj z.1.1 e.1.1 ∧ ¬ D.Adj z.1.1 e.2.1 ∧
      D.Adj z.2.1 e.1.2 ∧ ¬ D.Adj z.2.1 e.2.2) :
    (if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e then
        w *
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2
      else 0) =
      (if ∀ u v,
          (mckayWormaldDSwitchingReverseY3DSupportedFirstAndThirdSourceDBothTwoResidualGraph z e).Adj
              u v → S.Adj u v then
        4 * w else 0) := by
  rcases hneq with ⟨hza, hzc, hwb, hwd, hac, hbd⟩
  rcases hD with ⟨hDab, hDcd, hDza, hDzc, hDwb, hDwd⟩
  have hprof1 :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 =
        2 * (if S.Adj z.1.1 e.2.1 then 1 else 0) := by
    by_cases hc : S.Adj z.1.1 e.2.1 <;>
      simp [mckayWormaldDSIncidenceTwoEndpointProfile, hac, hDza, hDzc, hc]
  have hprof2 :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2 =
        2 * (if S.Adj z.2.1 e.2.2 then 1 else 0) := by
    by_cases hd : S.Adj z.2.1 e.2.2 <;>
      simp [mckayWormaldDSIncidenceTwoEndpointProfile, hbd, hDwb, hDwd, hd]
  have hsupp :
      mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e := by
    simp [mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported, hDab, hDcd]
  have hcarrier :
      (∀ u v,
        (mckayWormaldDSwitchingReverseY3DSupportedFirstAndThirdSourceDBothTwoResidualGraph z e).Adj
            u v → S.Adj u v) ↔
        (S.Adj z.1.1 e.2.1 ∧ S.Adj z.2.1 e.2.2) :=
    mckayWormaldDSwitchingReverseY3DSupportedFirstAndThirdSourceDBothTwoResidualGraph_contains_iff
      z e S ⟨hza, hzc, hwb, hwd, hac, hbd⟩
  by_cases htwo : S.Adj z.1.1 e.2.1 ∧ S.Adj z.2.1 e.2.2
  · have hP : ∀ u v,
        (mckayWormaldDSwitchingReverseY3DSupportedFirstAndThirdSourceDBothTwoResidualGraph z e).Adj
            u v → S.Adj u v := hcarrier.mpr htwo
    rw [ite_eq_left hsupp, ite_eq_left hP, hprof1, hprof2]
    simp [htwo, Nat.mul_comm]
    ring
  · have hP : ¬ (∀ u v,
        (mckayWormaldDSwitchingReverseY3DSupportedFirstAndThirdSourceDBothTwoResidualGraph z e).Adj
            u v → S.Adj u v) := by
      intro hP
      exact htwo (hcarrier.mp hP)
    rw [ite_eq_left hsupp, ite_eq_right hP, hprof1, hprof2]
    by_cases hc : S.Adj z.1.1 e.2.1 <;>
      by_cases hd : S.Adj z.2.1 e.2.2 <;>
        simp [hc, hd] at htwo ⊢

/-- Summing the first-and-third-`D` case gives its prescribed two-edge carrier. -/
theorem mckayWormaldDSwitchingReverseY3DSupportedFirstAndThirdSourceDBothTwoResidual_sum_eq_prescribedGraph_card
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (hneq :
      z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1 ∧
      z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2 ∧
      e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2)
    (hD :
      D.Adj e.1.1 e.1.2 ∧ D.Adj e.2.1 e.2.2 ∧
      D.Adj z.1.1 e.1.1 ∧ ¬ D.Adj z.1.1 e.2.1 ∧
      D.Adj z.2.1 e.1.2 ∧ ¬ D.Adj z.2.1 e.2.2) :
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
      if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S.1 e then
        w *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
      else 0) =
      4 * w * Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
          (mckayWormaldDSwitchingReverseY3DSupportedFirstAndThirdSourceDBothTwoResidualGraph z e)) := by
  let P : mckayWormaldCleanResidualGraph (d := d) D → Prop :=
    fun S => ∀ u v,
      (mckayWormaldDSwitchingReverseY3DSupportedFirstAndThirdSourceDBothTwoResidualGraph z e).Adj
          u v → S.1.Adj u v
  calc
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S.1 e then
          w *
            mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
            mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
        else 0) =
        ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
          if P S then 4 * w else 0 := by
      apply Finset.sum_congr rfl
      intro S hS
      exact mckayWormaldDSwitchingReverseY3DSupportedFirstAndThirdSourceDBothTwoResidual_profile_indicator
        D S.1 z e w hneq hD
    _ = 4 * w * Fintype.card
        {S : mckayWormaldCleanResidualGraph (d := d) D // P S} := by
      rw [Fintype.card_subtype]
      rw [Finset.sum_ite]
      simp [Nat.mul_comm]
    _ = 4 * w * Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
          (mckayWormaldDSwitchingReverseY3DSupportedFirstAndThirdSourceDBothTwoResidualGraph z e)) := by
      rfl

/-- The two residual links when the first source link of the first profile and the second source
link of the second profile are supplied by `D`. -/
def mckayWormaldDSwitchingReverseY3DSupportedFirstAndFourthSourceDBothTwoResidualGraph
    {n d : ℕ}
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n)) : SimpleGraph (Fin n) :=
  SimpleGraph.edge z.1.1 e.2.1 ⊔ SimpleGraph.edge z.2.1 e.1.2

/-- Containment in this cross two-edge graph is exactly the two residual adjacency conditions. -/
theorem mckayWormaldDSwitchingReverseY3DSupportedFirstAndFourthSourceDBothTwoResidualGraph_contains_iff
    {n d : ℕ}
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (S : SimpleGraph (Fin n))
    (hneq :
      z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1 ∧
      z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2 ∧
      e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2) :
    (∀ u v,
      (mckayWormaldDSwitchingReverseY3DSupportedFirstAndFourthSourceDBothTwoResidualGraph z e).Adj
          u v → S.Adj u v) ↔
      (S.Adj z.1.1 e.2.1 ∧ S.Adj z.2.1 e.1.2) := by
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
    have h1 : S.Adj z.1.1 e.2.1 := by
      apply h
      dsimp [mckayWormaldDSwitchingReverseY3DSupportedFirstAndFourthSourceDBothTwoResidualGraph]
      left
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, hneq.2.1⟩
    have h2 : S.Adj z.2.1 e.1.2 := by
      apply h
      dsimp [mckayWormaldDSwitchingReverseY3DSupportedFirstAndFourthSourceDBothTwoResidualGraph]
      right
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, hneq.2.2.1⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    have h1' : ∀ u v, (SimpleGraph.edge z.1.1 e.2.1).Adj u v → S.Adj u v :=
      fun u v huv => htransport h1 huv
    have h2' : ∀ u v, (SimpleGraph.edge z.2.1 e.1.2).Adj u v → S.Adj u v :=
      fun u v huv => htransport h2 huv
    intro u v huv
    dsimp [mckayWormaldDSwitchingReverseY3DSupportedFirstAndFourthSourceDBothTwoResidualGraph] at huv
    rw [SimpleGraph.sup_adj] at huv
    exact huv.elim (h1' u v) (h2' u v)

/-- The first-and-fourth-`D` summand is the indicator of its two-edge carrier. -/
theorem mckayWormaldDSwitchingReverseY3DSupportedFirstAndFourthSourceDBothTwoResidual_profile_indicator
    {n d : ℕ}
    (D S : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (hneq :
      z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1 ∧
      z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2 ∧
      e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2)
    (hD :
      D.Adj e.1.1 e.1.2 ∧ D.Adj e.2.1 e.2.2 ∧
      D.Adj z.1.1 e.1.1 ∧ ¬ D.Adj z.1.1 e.2.1 ∧
      ¬ D.Adj z.2.1 e.1.2 ∧ D.Adj z.2.1 e.2.2) :
    (if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e then
        w *
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2
      else 0) =
      (if ∀ u v,
          (mckayWormaldDSwitchingReverseY3DSupportedFirstAndFourthSourceDBothTwoResidualGraph z e).Adj
              u v → S.Adj u v then
        4 * w else 0) := by
  rcases hneq with ⟨hza, hzc, hwb, hwd, hac, hbd⟩
  rcases hD with ⟨hDab, hDcd, hDza, hDzc, hDwb, hDwd⟩
  have hprof1 :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 =
        2 * (if S.Adj z.1.1 e.2.1 then 1 else 0) := by
    by_cases hc : S.Adj z.1.1 e.2.1 <;>
      simp [mckayWormaldDSIncidenceTwoEndpointProfile, hac, hDza, hDzc, hc]
  have hprof2 :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2 =
        (if S.Adj z.2.1 e.1.2 then 1 else 0) * 2 := by
    by_cases hb : S.Adj z.2.1 e.1.2 <;>
      simp [mckayWormaldDSIncidenceTwoEndpointProfile, hbd, hDwb, hDwd, hb]
  have hsupp :
      mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e := by
    simp [mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported, hDab, hDcd]
  have hcarrier :
      (∀ u v,
        (mckayWormaldDSwitchingReverseY3DSupportedFirstAndFourthSourceDBothTwoResidualGraph z e).Adj
            u v → S.Adj u v) ↔
        (S.Adj z.1.1 e.2.1 ∧ S.Adj z.2.1 e.1.2) :=
    mckayWormaldDSwitchingReverseY3DSupportedFirstAndFourthSourceDBothTwoResidualGraph_contains_iff
      z e S ⟨hza, hzc, hwb, hwd, hac, hbd⟩
  by_cases htwo : S.Adj z.1.1 e.2.1 ∧ S.Adj z.2.1 e.1.2
  · have hP : ∀ u v,
        (mckayWormaldDSwitchingReverseY3DSupportedFirstAndFourthSourceDBothTwoResidualGraph z e).Adj
            u v → S.Adj u v := hcarrier.mpr htwo
    rw [ite_eq_left hsupp, ite_eq_left hP, hprof1, hprof2]
    simp [htwo, Nat.mul_comm]
    ring
  · have hP : ¬ (∀ u v,
        (mckayWormaldDSwitchingReverseY3DSupportedFirstAndFourthSourceDBothTwoResidualGraph z e).Adj
            u v → S.Adj u v) := by
      intro hP
      exact htwo (hcarrier.mp hP)
    rw [ite_eq_left hsupp, ite_eq_right hP, hprof1, hprof2]
    by_cases hc : S.Adj z.1.1 e.2.1 <;>
      by_cases hb : S.Adj z.2.1 e.1.2 <;>
        simp [hc, hb] at htwo ⊢

/-- Summing the first-and-fourth-`D` case gives its prescribed two-edge carrier. -/
theorem mckayWormaldDSwitchingReverseY3DSupportedFirstAndFourthSourceDBothTwoResidual_sum_eq_prescribedGraph_card
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (hneq :
      z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1 ∧
      z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2 ∧
      e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2)
    (hD :
      D.Adj e.1.1 e.1.2 ∧ D.Adj e.2.1 e.2.2 ∧
      D.Adj z.1.1 e.1.1 ∧ ¬ D.Adj z.1.1 e.2.1 ∧
      ¬ D.Adj z.2.1 e.1.2 ∧ D.Adj z.2.1 e.2.2) :
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
      if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S.1 e then
        w *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
      else 0) =
      4 * w * Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
          (mckayWormaldDSwitchingReverseY3DSupportedFirstAndFourthSourceDBothTwoResidualGraph z e)) := by
  let P : mckayWormaldCleanResidualGraph (d := d) D → Prop :=
    fun S => ∀ u v,
      (mckayWormaldDSwitchingReverseY3DSupportedFirstAndFourthSourceDBothTwoResidualGraph z e).Adj
          u v → S.1.Adj u v
  calc
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S.1 e then
          w *
            mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
            mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
        else 0) =
        ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
          if P S then 4 * w else 0 := by
      apply Finset.sum_congr rfl
      intro S hS
      exact mckayWormaldDSwitchingReverseY3DSupportedFirstAndFourthSourceDBothTwoResidual_profile_indicator
        D S.1 z e w hneq hD
    _ = 4 * w * Fintype.card
        {S : mckayWormaldCleanResidualGraph (d := d) D // P S} := by
      rw [Fintype.card_subtype]
      rw [Finset.sum_ite]
      simp [Nat.mul_comm]
    _ = 4 * w * Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
          (mckayWormaldDSwitchingReverseY3DSupportedFirstAndFourthSourceDBothTwoResidualGraph z e)) := by
      rfl

/-- The two residual links when the second source link of the first profile and the first source
link of the second profile are supplied by `D`. -/
def mckayWormaldDSwitchingReverseY3DSupportedSecondAndThirdSourceDBothTwoResidualGraph
    {n d : ℕ}
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n)) : SimpleGraph (Fin n) :=
  SimpleGraph.edge z.1.1 e.1.1 ⊔ SimpleGraph.edge z.2.1 e.2.2

/-- Containment in this cross two-edge graph is exactly the two residual adjacency conditions. -/
theorem mckayWormaldDSwitchingReverseY3DSupportedSecondAndThirdSourceDBothTwoResidualGraph_contains_iff
    {n d : ℕ}
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (S : SimpleGraph (Fin n))
    (hneq :
      z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1 ∧
      z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2 ∧
      e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2) :
    (∀ u v,
      (mckayWormaldDSwitchingReverseY3DSupportedSecondAndThirdSourceDBothTwoResidualGraph z e).Adj
          u v → S.Adj u v) ↔
      (S.Adj z.1.1 e.1.1 ∧ S.Adj z.2.1 e.2.2) := by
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
    have h1 : S.Adj z.1.1 e.1.1 := by
      apply h
      dsimp [mckayWormaldDSwitchingReverseY3DSupportedSecondAndThirdSourceDBothTwoResidualGraph]
      left
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, hneq.1⟩
    have h2 : S.Adj z.2.1 e.2.2 := by
      apply h
      dsimp [mckayWormaldDSwitchingReverseY3DSupportedSecondAndThirdSourceDBothTwoResidualGraph]
      right
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, hneq.2.2.2.1⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    have h1' : ∀ u v, (SimpleGraph.edge z.1.1 e.1.1).Adj u v → S.Adj u v :=
      fun u v huv => htransport h1 huv
    have h2' : ∀ u v, (SimpleGraph.edge z.2.1 e.2.2).Adj u v → S.Adj u v :=
      fun u v huv => htransport h2 huv
    intro u v huv
    dsimp [mckayWormaldDSwitchingReverseY3DSupportedSecondAndThirdSourceDBothTwoResidualGraph] at huv
    rw [SimpleGraph.sup_adj] at huv
    exact huv.elim (h1' u v) (h2' u v)

/-- The second-and-third-`D` summand is the indicator of its two-edge carrier. -/
theorem mckayWormaldDSwitchingReverseY3DSupportedSecondAndThirdSourceDBothTwoResidual_profile_indicator
    {n d : ℕ}
    (D S : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (hneq :
      z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1 ∧
      z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2 ∧
      e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2)
    (hD :
      D.Adj e.1.1 e.1.2 ∧ D.Adj e.2.1 e.2.2 ∧
      ¬ D.Adj z.1.1 e.1.1 ∧ D.Adj z.1.1 e.2.1 ∧
      D.Adj z.2.1 e.1.2 ∧ ¬ D.Adj z.2.1 e.2.2) :
    (if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e then
        w *
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2
      else 0) =
      (if ∀ u v,
          (mckayWormaldDSwitchingReverseY3DSupportedSecondAndThirdSourceDBothTwoResidualGraph z e).Adj
              u v → S.Adj u v then
        4 * w else 0) := by
  rcases hneq with ⟨hza, hzc, hwb, hwd, hac, hbd⟩
  rcases hD with ⟨hDab, hDcd, hDza, hDzc, hDwb, hDwd⟩
  have hprof1 :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 =
        (if S.Adj z.1.1 e.1.1 then 1 else 0) * 2 := by
    by_cases ha : S.Adj z.1.1 e.1.1 <;>
      simp [mckayWormaldDSIncidenceTwoEndpointProfile, hac, hDza, hDzc, ha]
  have hprof2 :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2 =
        2 * (if S.Adj z.2.1 e.2.2 then 1 else 0) := by
    by_cases hd : S.Adj z.2.1 e.2.2 <;>
      simp [mckayWormaldDSIncidenceTwoEndpointProfile, hbd, hDwb, hDwd, hd]
  have hsupp :
      mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e := by
    simp [mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported, hDab, hDcd]
  have hcarrier :
      (∀ u v,
        (mckayWormaldDSwitchingReverseY3DSupportedSecondAndThirdSourceDBothTwoResidualGraph z e).Adj
            u v → S.Adj u v) ↔
        (S.Adj z.1.1 e.1.1 ∧ S.Adj z.2.1 e.2.2) :=
    mckayWormaldDSwitchingReverseY3DSupportedSecondAndThirdSourceDBothTwoResidualGraph_contains_iff
      z e S ⟨hza, hzc, hwb, hwd, hac, hbd⟩
  by_cases htwo : S.Adj z.1.1 e.1.1 ∧ S.Adj z.2.1 e.2.2
  · have hP : ∀ u v,
        (mckayWormaldDSwitchingReverseY3DSupportedSecondAndThirdSourceDBothTwoResidualGraph z e).Adj
            u v → S.Adj u v := hcarrier.mpr htwo
    rw [ite_eq_left hsupp, ite_eq_left hP, hprof1, hprof2]
    simp [htwo, Nat.mul_comm]
    ring
  · have hP : ¬ (∀ u v,
        (mckayWormaldDSwitchingReverseY3DSupportedSecondAndThirdSourceDBothTwoResidualGraph z e).Adj
            u v → S.Adj u v) := by
      intro hP
      exact htwo (hcarrier.mp hP)
    rw [ite_eq_left hsupp, ite_eq_right hP, hprof1, hprof2]
    by_cases ha : S.Adj z.1.1 e.1.1 <;>
      by_cases hd : S.Adj z.2.1 e.2.2 <;>
        simp [ha, hd] at htwo ⊢

/-- Summing the second-and-third-`D` case gives its prescribed two-edge carrier. -/
theorem mckayWormaldDSwitchingReverseY3DSupportedSecondAndThirdSourceDBothTwoResidual_sum_eq_prescribedGraph_card
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (hneq :
      z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1 ∧
      z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2 ∧
      e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2)
    (hD :
      D.Adj e.1.1 e.1.2 ∧ D.Adj e.2.1 e.2.2 ∧
      ¬ D.Adj z.1.1 e.1.1 ∧ D.Adj z.1.1 e.2.1 ∧
      D.Adj z.2.1 e.1.2 ∧ ¬ D.Adj z.2.1 e.2.2) :
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
      if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S.1 e then
        w *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
      else 0) =
      4 * w * Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
          (mckayWormaldDSwitchingReverseY3DSupportedSecondAndThirdSourceDBothTwoResidualGraph z e)) := by
  let P : mckayWormaldCleanResidualGraph (d := d) D → Prop :=
    fun S => ∀ u v,
      (mckayWormaldDSwitchingReverseY3DSupportedSecondAndThirdSourceDBothTwoResidualGraph z e).Adj
          u v → S.1.Adj u v
  calc
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S.1 e then
          w *
            mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
            mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
        else 0) =
        ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
          if P S then 4 * w else 0 := by
      apply Finset.sum_congr rfl
      intro S hS
      exact mckayWormaldDSwitchingReverseY3DSupportedSecondAndThirdSourceDBothTwoResidual_profile_indicator
        D S.1 z e w hneq hD
    _ = 4 * w * Fintype.card
        {S : mckayWormaldCleanResidualGraph (d := d) D // P S} := by
      rw [Fintype.card_subtype]
      rw [Finset.sum_ite]
      simp [Nat.mul_comm]
    _ = 4 * w * Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
          (mckayWormaldDSwitchingReverseY3DSupportedSecondAndThirdSourceDBothTwoResidualGraph z e)) := by
      rfl

/-- The two residual links when the second source link of the first profile and the second source
link of the second profile are supplied by `D`. -/
def mckayWormaldDSwitchingReverseY3DSupportedSecondAndFourthSourceDBothTwoResidualGraph
    {n d : ℕ}
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n)) : SimpleGraph (Fin n) :=
  SimpleGraph.edge z.1.1 e.1.1 ⊔ SimpleGraph.edge z.2.1 e.1.2

/-- Containment in this cross two-edge graph is exactly the two residual adjacency conditions. -/
theorem mckayWormaldDSwitchingReverseY3DSupportedSecondAndFourthSourceDBothTwoResidualGraph_contains_iff
    {n d : ℕ}
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (S : SimpleGraph (Fin n))
    (hneq :
      z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1 ∧
      z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2 ∧
      e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2) :
    (∀ u v,
      (mckayWormaldDSwitchingReverseY3DSupportedSecondAndFourthSourceDBothTwoResidualGraph z e).Adj
          u v → S.Adj u v) ↔
      (S.Adj z.1.1 e.1.1 ∧ S.Adj z.2.1 e.1.2) := by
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
    have h1 : S.Adj z.1.1 e.1.1 := by
      apply h
      dsimp [mckayWormaldDSwitchingReverseY3DSupportedSecondAndFourthSourceDBothTwoResidualGraph]
      left
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, hneq.1⟩
    have h2 : S.Adj z.2.1 e.1.2 := by
      apply h
      dsimp [mckayWormaldDSwitchingReverseY3DSupportedSecondAndFourthSourceDBothTwoResidualGraph]
      right
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, hneq.2.2.1⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    have h1' : ∀ u v, (SimpleGraph.edge z.1.1 e.1.1).Adj u v → S.Adj u v :=
      fun u v huv => htransport h1 huv
    have h2' : ∀ u v, (SimpleGraph.edge z.2.1 e.1.2).Adj u v → S.Adj u v :=
      fun u v huv => htransport h2 huv
    intro u v huv
    dsimp [mckayWormaldDSwitchingReverseY3DSupportedSecondAndFourthSourceDBothTwoResidualGraph]
      at huv
    rw [SimpleGraph.sup_adj] at huv
    exact huv.elim (h1' u v) (h2' u v)

/-- The second-and-fourth-`D` summand is the indicator of its two-edge carrier. -/
theorem mckayWormaldDSwitchingReverseY3DSupportedSecondAndFourthSourceDBothTwoResidual_profile_indicator
    {n d : ℕ}
    (D S : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (hneq :
      z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1 ∧
      z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2 ∧
      e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2)
    (hD :
      D.Adj e.1.1 e.1.2 ∧ D.Adj e.2.1 e.2.2 ∧
      ¬ D.Adj z.1.1 e.1.1 ∧ D.Adj z.1.1 e.2.1 ∧
      ¬ D.Adj z.2.1 e.1.2 ∧ D.Adj z.2.1 e.2.2) :
    (if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e then
        w *
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2
      else 0) =
      (if ∀ u v,
          (mckayWormaldDSwitchingReverseY3DSupportedSecondAndFourthSourceDBothTwoResidualGraph z e).Adj
              u v → S.Adj u v then
        4 * w else 0) := by
  rcases hneq with ⟨hza, hzc, hwb, hwd, hac, hbd⟩
  rcases hD with ⟨hDab, hDcd, hDza, hDzc, hDwb, hDwd⟩
  have hprof1 :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 =
        (if S.Adj z.1.1 e.1.1 then 1 else 0) * 2 := by
    by_cases ha : S.Adj z.1.1 e.1.1 <;>
      simp [mckayWormaldDSIncidenceTwoEndpointProfile, hac, hDza, hDzc, ha]
  have hprof2 :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2 =
        (if S.Adj z.2.1 e.1.2 then 1 else 0) * 2 := by
    by_cases hb : S.Adj z.2.1 e.1.2 <;>
      simp [mckayWormaldDSIncidenceTwoEndpointProfile, hbd, hDwb, hDwd, hb]
  have hsupp :
      mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e := by
    simp [mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported, hDab, hDcd]
  have hcarrier :
      (∀ u v,
        (mckayWormaldDSwitchingReverseY3DSupportedSecondAndFourthSourceDBothTwoResidualGraph z e).Adj
            u v → S.Adj u v) ↔
        (S.Adj z.1.1 e.1.1 ∧ S.Adj z.2.1 e.1.2) :=
    mckayWormaldDSwitchingReverseY3DSupportedSecondAndFourthSourceDBothTwoResidualGraph_contains_iff
      z e S ⟨hza, hzc, hwb, hwd, hac, hbd⟩
  by_cases htwo : S.Adj z.1.1 e.1.1 ∧ S.Adj z.2.1 e.1.2
  · have hP : ∀ u v,
        (mckayWormaldDSwitchingReverseY3DSupportedSecondAndFourthSourceDBothTwoResidualGraph z e).Adj
            u v → S.Adj u v := hcarrier.mpr htwo
    rw [ite_eq_left hsupp, ite_eq_left hP, hprof1, hprof2]
    simp [htwo, Nat.mul_comm]
    ring
  · have hP : ¬ (∀ u v,
        (mckayWormaldDSwitchingReverseY3DSupportedSecondAndFourthSourceDBothTwoResidualGraph z e).Adj
            u v → S.Adj u v) := by
      intro hP
      exact htwo (hcarrier.mp hP)
    rw [ite_eq_left hsupp, ite_eq_right hP, hprof1, hprof2]
    by_cases ha : S.Adj z.1.1 e.1.1 <;>
      by_cases hb : S.Adj z.2.1 e.1.2 <;>
        simp [ha, hb] at htwo ⊢

/-- Summing the second-and-fourth-`D` case gives its prescribed two-edge carrier. -/
theorem mckayWormaldDSwitchingReverseY3DSupportedSecondAndFourthSourceDBothTwoResidual_sum_eq_prescribedGraph_card
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (hneq :
      z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1 ∧
      z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2 ∧
      e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2)
    (hD :
      D.Adj e.1.1 e.1.2 ∧ D.Adj e.2.1 e.2.2 ∧
      ¬ D.Adj z.1.1 e.1.1 ∧ D.Adj z.1.1 e.2.1 ∧
      ¬ D.Adj z.2.1 e.1.2 ∧ D.Adj z.2.1 e.2.2) :
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
      if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S.1 e then
        w *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
      else 0) =
      4 * w * Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
          (mckayWormaldDSwitchingReverseY3DSupportedSecondAndFourthSourceDBothTwoResidualGraph z e)) := by
  let P : mckayWormaldCleanResidualGraph (d := d) D → Prop :=
    fun S => ∀ u v,
      (mckayWormaldDSwitchingReverseY3DSupportedSecondAndFourthSourceDBothTwoResidualGraph z e).Adj
          u v → S.1.Adj u v
  calc
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S.1 e then
          w *
            mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
            mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
        else 0) =
        ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
          if P S then 4 * w else 0 := by
      apply Finset.sum_congr rfl
      intro S hS
      exact mckayWormaldDSwitchingReverseY3DSupportedSecondAndFourthSourceDBothTwoResidual_profile_indicator
        D S.1 z e w hneq hD
    _ = 4 * w * Fintype.card
        {S : mckayWormaldCleanResidualGraph (d := d) D // P S} := by
      rw [Fintype.card_subtype]
      rw [Finset.sum_ite]
      simp [Nat.mul_comm]
    _ = 4 * w * Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
          (mckayWormaldDSwitchingReverseY3DSupportedSecondAndFourthSourceDBothTwoResidualGraph z e)) := by
      rfl

/-- The two residual links when both source links of the second profile are supplied by `D`. -/
def mckayWormaldDSwitchingReverseY3DSupportedSecondLocalBothDTwoResidualGraph
    {n d : ℕ}
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n)) : SimpleGraph (Fin n) :=
  SimpleGraph.edge z.1.1 e.1.1 ⊔ SimpleGraph.edge z.1.1 e.2.1

/-- Containment in the two-edge graph is exactly the two residual adjacency conditions. -/
theorem mckayWormaldDSwitchingReverseY3DSupportedSecondLocalBothDTwoResidualGraph_contains_iff
    {n d : ℕ}
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (S : SimpleGraph (Fin n))
    (hneq :
      z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1 ∧
      z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2 ∧
      e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2) :
    (∀ u v,
      (mckayWormaldDSwitchingReverseY3DSupportedSecondLocalBothDTwoResidualGraph z e).Adj u v →
        S.Adj u v) ↔
      (S.Adj z.1.1 e.1.1 ∧ S.Adj z.1.1 e.2.1) := by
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
    have h1 : S.Adj z.1.1 e.1.1 := by
      apply h
      dsimp [mckayWormaldDSwitchingReverseY3DSupportedSecondLocalBothDTwoResidualGraph]
      left
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, hneq.1⟩
    have h2 : S.Adj z.1.1 e.2.1 := by
      apply h
      dsimp [mckayWormaldDSwitchingReverseY3DSupportedSecondLocalBothDTwoResidualGraph]
      right
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, hneq.2.1⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    have h1' : ∀ u v, (SimpleGraph.edge z.1.1 e.1.1).Adj u v → S.Adj u v :=
      fun u v huv => htransport h1 huv
    have h2' : ∀ u v, (SimpleGraph.edge z.1.1 e.2.1).Adj u v → S.Adj u v :=
      fun u v huv => htransport h2 huv
    intro u v huv
    dsimp [mckayWormaldDSwitchingReverseY3DSupportedSecondLocalBothDTwoResidualGraph] at huv
    rw [SimpleGraph.sup_adj] at huv
    exact huv.elim (h1' u v) (h2' u v)

/-- The second-local-both-`D` summand is the indicator of its two-edge carrier. -/
theorem mckayWormaldDSwitchingReverseY3DSupportedSecondLocalBothDTwoResidual_profile_indicator
    {n d : ℕ}
    (D S : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (hneq :
      z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1 ∧
      z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2 ∧
      e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2)
    (hD :
      D.Adj e.1.1 e.1.2 ∧ D.Adj e.2.1 e.2.2 ∧
      ¬ D.Adj z.1.1 e.1.1 ∧ ¬ D.Adj z.1.1 e.2.1 ∧
      D.Adj z.2.1 e.1.2 ∧ D.Adj z.2.1 e.2.2) :
    (if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e then
        w *
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2
      else 0) =
      (if ∀ u v,
          (mckayWormaldDSwitchingReverseY3DSupportedSecondLocalBothDTwoResidualGraph z e).Adj u v →
            S.Adj u v then
        4 * w else 0) := by
  rcases hneq with ⟨hza, hzc, hwb, hwd, hac, hbd⟩
  rcases hD with ⟨hDab, hDcd, hDza, hDzc, hDwb, hDwd⟩
  have hprof1 :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 =
        (if S.Adj z.1.1 e.1.1 then 1 else 0) *
          (if S.Adj z.1.1 e.2.1 then 1 else 0) := by
    by_cases ha : S.Adj z.1.1 e.1.1 <;>
      by_cases hc : S.Adj z.1.1 e.2.1 <;>
        simp [mckayWormaldDSIncidenceTwoEndpointProfile, hac, hDza, hDzc, ha, hc]
  have hprof2 :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2 = 4 := by
    simp [mckayWormaldDSIncidenceTwoEndpointProfile, hbd, hDwb, hDwd]
  have hsupp :
      mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e := by
    simp [mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported, hDab, hDcd]
  have hcarrier :
      (∀ u v,
        (mckayWormaldDSwitchingReverseY3DSupportedSecondLocalBothDTwoResidualGraph z e).Adj
            u v → S.Adj u v) ↔
        (S.Adj z.1.1 e.1.1 ∧ S.Adj z.1.1 e.2.1) :=
    mckayWormaldDSwitchingReverseY3DSupportedSecondLocalBothDTwoResidualGraph_contains_iff
      z e S ⟨hza, hzc, hwb, hwd, hac, hbd⟩
  by_cases htwo : S.Adj z.1.1 e.1.1 ∧ S.Adj z.1.1 e.2.1
  · have hP : ∀ u v,
        (mckayWormaldDSwitchingReverseY3DSupportedSecondLocalBothDTwoResidualGraph z e).Adj
            u v → S.Adj u v := hcarrier.mpr htwo
    rw [ite_eq_left hsupp, ite_eq_left hP, hprof1, hprof2]
    simp [htwo, Nat.mul_comm]
  · have hP : ¬ (∀ u v,
        (mckayWormaldDSwitchingReverseY3DSupportedSecondLocalBothDTwoResidualGraph z e).Adj
            u v → S.Adj u v) := by
      intro hP
      exact htwo (hcarrier.mp hP)
    rw [ite_eq_left hsupp, ite_eq_right hP, hprof1, hprof2]
    by_cases ha : S.Adj z.1.1 e.1.1 <;>
      by_cases hc : S.Adj z.1.1 e.2.1 <;>
        simp [ha, hc] at htwo ⊢

/-- Summing the second-local-both-`D` case gives its prescribed two-edge carrier. -/
theorem mckayWormaldDSwitchingReverseY3DSupportedSecondLocalBothDTwoResidual_sum_eq_prescribedGraph_card
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (hneq :
      z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1 ∧
      z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2 ∧
      e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2)
    (hD :
      D.Adj e.1.1 e.1.2 ∧ D.Adj e.2.1 e.2.2 ∧
      ¬ D.Adj z.1.1 e.1.1 ∧ ¬ D.Adj z.1.1 e.2.1 ∧
      D.Adj z.2.1 e.1.2 ∧ D.Adj z.2.1 e.2.2) :
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
      if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S.1 e then
        w *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
      else 0) =
      4 * w * Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
          (mckayWormaldDSwitchingReverseY3DSupportedSecondLocalBothDTwoResidualGraph z e)) := by
  let P : mckayWormaldCleanResidualGraph (d := d) D → Prop :=
    fun S => ∀ u v,
      (mckayWormaldDSwitchingReverseY3DSupportedSecondLocalBothDTwoResidualGraph z e).Adj
          u v → S.1.Adj u v
  calc
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S.1 e then
          w *
            mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
            mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
        else 0) =
        ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
          if P S then 4 * w else 0 := by
      apply Finset.sum_congr rfl
      intro S hS
      exact mckayWormaldDSwitchingReverseY3DSupportedSecondLocalBothDTwoResidual_profile_indicator
        D S.1 z e w hneq hD
    _ = 4 * w * Fintype.card
        {S : mckayWormaldCleanResidualGraph (d := d) D // P S} := by
      rw [Fintype.card_subtype]
      rw [Finset.sum_ite]
      simp [Nat.mul_comm]
    _ = 4 * w * Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
          (mckayWormaldDSwitchingReverseY3DSupportedSecondLocalBothDTwoResidualGraph z e)) := by
      rfl

/-- The single residual link when the first three source links are supplied by `D`. -/
def mckayWormaldDSwitchingReverseY3DSupportedFirstSecondThirdSourceDOneResidualGraph
    {n d : ℕ}
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n)) : SimpleGraph (Fin n) :=
  SimpleGraph.edge z.2.1 e.2.2

/-- Containment in the one-edge graph is exactly the residual adjacency condition. -/
theorem mckayWormaldDSwitchingReverseY3DSupportedFirstSecondThirdSourceDOneResidualGraph_contains_iff
    {n d : ℕ}
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (S : SimpleGraph (Fin n))
    (hneq :
      z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1 ∧
      z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2 ∧
      e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2) :
    (∀ u v,
      (mckayWormaldDSwitchingReverseY3DSupportedFirstSecondThirdSourceDOneResidualGraph z e).Adj
          u v → S.Adj u v) ↔
      S.Adj z.2.1 e.2.2 := by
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
    apply h
    dsimp [mckayWormaldDSwitchingReverseY3DSupportedFirstSecondThirdSourceDOneResidualGraph]
    rw [SimpleGraph.edge_adj]
    exact ⟨Or.inl ⟨rfl, rfl⟩, hneq.2.2.2.1⟩
  · intro h
    dsimp [mckayWormaldDSwitchingReverseY3DSupportedFirstSecondThirdSourceDOneResidualGraph]
    intro u v huv
    exact htransport h huv

/-- The first-three-`D` summand is the indicator of its single-edge carrier. -/
theorem mckayWormaldDSwitchingReverseY3DSupportedFirstSecondThirdSourceDOneResidual_profile_indicator
    {n d : ℕ}
    (D S : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (hneq :
      z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1 ∧
      z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2 ∧
      e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2)
    (hD :
      D.Adj e.1.1 e.1.2 ∧ D.Adj e.2.1 e.2.2 ∧
      D.Adj z.1.1 e.1.1 ∧ D.Adj z.1.1 e.2.1 ∧
      D.Adj z.2.1 e.1.2 ∧ ¬ D.Adj z.2.1 e.2.2) :
    (if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e then
        w *
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2
      else 0) =
      (if ∀ u v,
          (mckayWormaldDSwitchingReverseY3DSupportedFirstSecondThirdSourceDOneResidualGraph z e).Adj
              u v → S.Adj u v then
        8 * w else 0) := by
  rcases hneq with ⟨hza, hzc, hwb, hwd, hac, hbd⟩
  rcases hD with ⟨hDab, hDcd, hDza, hDzc, hDwb, hDwd⟩
  have hprof1 :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 = 4 := by
    simp [mckayWormaldDSIncidenceTwoEndpointProfile, hac, hDza, hDzc]
  have hprof2 :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2 =
        (if S.Adj z.2.1 e.2.2 then 1 else 0) * 2 := by
    by_cases hd : S.Adj z.2.1 e.2.2 <;>
      simp [mckayWormaldDSIncidenceTwoEndpointProfile, hbd, hDwb, hDwd, hd]
  have hsupp :
      mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e := by
    simp [mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported, hDab, hDcd]
  have hcarrier :
      (∀ u v,
        (mckayWormaldDSwitchingReverseY3DSupportedFirstSecondThirdSourceDOneResidualGraph z e).Adj
            u v → S.Adj u v) ↔
        S.Adj z.2.1 e.2.2 :=
    mckayWormaldDSwitchingReverseY3DSupportedFirstSecondThirdSourceDOneResidualGraph_contains_iff
      z e S ⟨hza, hzc, hwb, hwd, hac, hbd⟩
  by_cases hres : S.Adj z.2.1 e.2.2
  · have hP : ∀ u v,
        (mckayWormaldDSwitchingReverseY3DSupportedFirstSecondThirdSourceDOneResidualGraph z e).Adj
            u v → S.Adj u v := hcarrier.mpr hres
    rw [ite_eq_left hsupp, ite_eq_left hP, hprof1, hprof2]
    simp [hres, Nat.mul_comm]
    ring
  · have hP : ¬ (∀ u v,
        (mckayWormaldDSwitchingReverseY3DSupportedFirstSecondThirdSourceDOneResidualGraph z e).Adj
            u v → S.Adj u v) := by
      intro hP
      exact hres (hcarrier.mp hP)
    rw [ite_eq_left hsupp, ite_eq_right hP, hprof1, hprof2]
    simp [hres]

/-- Summing the first-three-`D` case gives its prescribed single-edge carrier. -/
theorem mckayWormaldDSwitchingReverseY3DSupportedFirstSecondThirdSourceDOneResidual_sum_eq_prescribedGraph_card
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (hneq :
      z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1 ∧
      z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2 ∧
      e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2)
    (hD :
      D.Adj e.1.1 e.1.2 ∧ D.Adj e.2.1 e.2.2 ∧
      D.Adj z.1.1 e.1.1 ∧ D.Adj z.1.1 e.2.1 ∧
      D.Adj z.2.1 e.1.2 ∧ ¬ D.Adj z.2.1 e.2.2) :
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
      if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S.1 e then
        w *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
      else 0) =
      8 * w * Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
          (mckayWormaldDSwitchingReverseY3DSupportedFirstSecondThirdSourceDOneResidualGraph z e)) := by
  let P : mckayWormaldCleanResidualGraph (d := d) D → Prop :=
    fun S => ∀ u v,
      (mckayWormaldDSwitchingReverseY3DSupportedFirstSecondThirdSourceDOneResidualGraph z e).Adj
          u v → S.1.Adj u v
  calc
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S.1 e then
          w *
            mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
            mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
        else 0) =
        ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
          if P S then 8 * w else 0 := by
      apply Finset.sum_congr rfl
      intro S hS
      exact mckayWormaldDSwitchingReverseY3DSupportedFirstSecondThirdSourceDOneResidual_profile_indicator
        D S.1 z e w hneq hD
    _ = 8 * w * Fintype.card
        {S : mckayWormaldCleanResidualGraph (d := d) D // P S} := by
      rw [Fintype.card_subtype]
      rw [Finset.sum_ite]
      simp [Nat.mul_comm]
    _ = 8 * w * Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
          (mckayWormaldDSwitchingReverseY3DSupportedFirstSecondThirdSourceDOneResidualGraph z e)) := by
      rfl

/-- The single residual link when the first and second source links of the first profile and the
second source link of the second profile are supplied by `D`. -/
def mckayWormaldDSwitchingReverseY3DSupportedFirstSecondFourthSourceDOneResidualGraph
    {n d : ℕ}
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n)) : SimpleGraph (Fin n) :=
  SimpleGraph.edge z.2.1 e.1.2

/-- Containment in the one-edge graph is exactly the residual adjacency condition. -/
theorem mckayWormaldDSwitchingReverseY3DSupportedFirstSecondFourthSourceDOneResidualGraph_contains_iff
    {n d : ℕ}
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (S : SimpleGraph (Fin n))
    (hneq :
      z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1 ∧
      z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2 ∧
      e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2) :
    (∀ u v,
      (mckayWormaldDSwitchingReverseY3DSupportedFirstSecondFourthSourceDOneResidualGraph z e).Adj
          u v → S.Adj u v) ↔
      S.Adj z.2.1 e.1.2 := by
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
    apply h
    dsimp [mckayWormaldDSwitchingReverseY3DSupportedFirstSecondFourthSourceDOneResidualGraph]
    rw [SimpleGraph.edge_adj]
    exact ⟨Or.inl ⟨rfl, rfl⟩, hneq.2.2.1⟩
  · intro h
    dsimp [mckayWormaldDSwitchingReverseY3DSupportedFirstSecondFourthSourceDOneResidualGraph]
    intro u v huv
    exact htransport h huv

/-- The first-second-fourth-`D` summand is the indicator of its single-edge carrier. -/
theorem mckayWormaldDSwitchingReverseY3DSupportedFirstSecondFourthSourceDOneResidual_profile_indicator
    {n d : ℕ}
    (D S : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (hneq :
      z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1 ∧
      z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2 ∧
      e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2)
    (hD :
      D.Adj e.1.1 e.1.2 ∧ D.Adj e.2.1 e.2.2 ∧
      D.Adj z.1.1 e.1.1 ∧ D.Adj z.1.1 e.2.1 ∧
      ¬ D.Adj z.2.1 e.1.2 ∧ D.Adj z.2.1 e.2.2) :
    (if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e then
        w *
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2
      else 0) =
      (if ∀ u v,
          (mckayWormaldDSwitchingReverseY3DSupportedFirstSecondFourthSourceDOneResidualGraph z e).Adj
              u v → S.Adj u v then
        8 * w else 0) := by
  rcases hneq with ⟨hza, hzc, hwb, hwd, hac, hbd⟩
  rcases hD with ⟨hDab, hDcd, hDza, hDzc, hDwb, hDwd⟩
  have hprof1 :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 = 4 := by
    simp [mckayWormaldDSIncidenceTwoEndpointProfile, hac, hDza, hDzc]
  have hprof2 :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2 =
        (if S.Adj z.2.1 e.1.2 then 1 else 0) * 2 := by
    by_cases hb : S.Adj z.2.1 e.1.2 <;>
      simp [mckayWormaldDSIncidenceTwoEndpointProfile, hbd, hDwb, hDwd, hb]
  have hsupp :
      mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e := by
    simp [mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported, hDab, hDcd]
  have hcarrier :
      (∀ u v,
        (mckayWormaldDSwitchingReverseY3DSupportedFirstSecondFourthSourceDOneResidualGraph z e).Adj
            u v → S.Adj u v) ↔
        S.Adj z.2.1 e.1.2 :=
    mckayWormaldDSwitchingReverseY3DSupportedFirstSecondFourthSourceDOneResidualGraph_contains_iff
      z e S ⟨hza, hzc, hwb, hwd, hac, hbd⟩
  by_cases hres : S.Adj z.2.1 e.1.2
  · have hP : ∀ u v,
        (mckayWormaldDSwitchingReverseY3DSupportedFirstSecondFourthSourceDOneResidualGraph z e).Adj
            u v → S.Adj u v := hcarrier.mpr hres
    rw [ite_eq_left hsupp, ite_eq_left hP, hprof1, hprof2]
    simp [hres, Nat.mul_comm]
    ring
  · have hP : ¬ (∀ u v,
        (mckayWormaldDSwitchingReverseY3DSupportedFirstSecondFourthSourceDOneResidualGraph z e).Adj
            u v → S.Adj u v) := by
      intro hP
      exact hres (hcarrier.mp hP)
    rw [ite_eq_left hsupp, ite_eq_right hP, hprof1, hprof2]
    simp [hres]

/-- Summing the first-second-fourth-`D` case gives its prescribed single-edge carrier. -/
theorem mckayWormaldDSwitchingReverseY3DSupportedFirstSecondFourthSourceDOneResidual_sum_eq_prescribedGraph_card
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (hneq :
      z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1 ∧
      z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2 ∧
      e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2)
    (hD :
      D.Adj e.1.1 e.1.2 ∧ D.Adj e.2.1 e.2.2 ∧
      D.Adj z.1.1 e.1.1 ∧ D.Adj z.1.1 e.2.1 ∧
      ¬ D.Adj z.2.1 e.1.2 ∧ D.Adj z.2.1 e.2.2) :
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
      if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S.1 e then
        w *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
      else 0) =
      8 * w * Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
          (mckayWormaldDSwitchingReverseY3DSupportedFirstSecondFourthSourceDOneResidualGraph z e)) := by
  let P : mckayWormaldCleanResidualGraph (d := d) D → Prop :=
    fun S => ∀ u v,
      (mckayWormaldDSwitchingReverseY3DSupportedFirstSecondFourthSourceDOneResidualGraph z e).Adj
          u v → S.1.Adj u v
  calc
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S.1 e then
          w *
            mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
            mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
        else 0) =
        ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
          if P S then 8 * w else 0 := by
      apply Finset.sum_congr rfl
      intro S hS
      exact mckayWormaldDSwitchingReverseY3DSupportedFirstSecondFourthSourceDOneResidual_profile_indicator
        D S.1 z e w hneq hD
    _ = 8 * w * Fintype.card
        {S : mckayWormaldCleanResidualGraph (d := d) D // P S} := by
      rw [Fintype.card_subtype]
      rw [Finset.sum_ite]
      simp [Nat.mul_comm]
    _ = 8 * w * Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
          (mckayWormaldDSwitchingReverseY3DSupportedFirstSecondFourthSourceDOneResidualGraph z e)) := by
      rfl

/-- The single residual link when the first source link of the first profile and both source links
of the second profile are supplied by `D`. -/
def mckayWormaldDSwitchingReverseY3DSupportedFirstThirdFourthSourceDOneResidualGraph
    {n d : ℕ}
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n)) : SimpleGraph (Fin n) :=
  SimpleGraph.edge z.1.1 e.2.1

/-- Containment in the one-edge graph is exactly the residual adjacency condition. -/
theorem mckayWormaldDSwitchingReverseY3DSupportedFirstThirdFourthSourceDOneResidualGraph_contains_iff
    {n d : ℕ}
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (S : SimpleGraph (Fin n))
    (hneq :
      z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1 ∧
      z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2 ∧
      e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2) :
    (∀ u v,
      (mckayWormaldDSwitchingReverseY3DSupportedFirstThirdFourthSourceDOneResidualGraph z e).Adj
          u v → S.Adj u v) ↔
      S.Adj z.1.1 e.2.1 := by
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
    apply h
    dsimp [mckayWormaldDSwitchingReverseY3DSupportedFirstThirdFourthSourceDOneResidualGraph]
    rw [SimpleGraph.edge_adj]
    exact ⟨Or.inl ⟨rfl, rfl⟩, hneq.2.1⟩
  · intro h
    dsimp [mckayWormaldDSwitchingReverseY3DSupportedFirstThirdFourthSourceDOneResidualGraph]
    intro u v huv
    exact htransport h huv

/-- The first-third-fourth-`D` summand is the indicator of its single-edge carrier. -/
theorem mckayWormaldDSwitchingReverseY3DSupportedFirstThirdFourthSourceDOneResidual_profile_indicator
    {n d : ℕ}
    (D S : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (hneq :
      z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1 ∧
      z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2 ∧
      e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2)
    (hD :
      D.Adj e.1.1 e.1.2 ∧ D.Adj e.2.1 e.2.2 ∧
      D.Adj z.1.1 e.1.1 ∧ ¬ D.Adj z.1.1 e.2.1 ∧
      D.Adj z.2.1 e.1.2 ∧ D.Adj z.2.1 e.2.2) :
    (if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e then
        w *
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2
      else 0) =
      (if ∀ u v,
          (mckayWormaldDSwitchingReverseY3DSupportedFirstThirdFourthSourceDOneResidualGraph z e).Adj
              u v → S.Adj u v then
        8 * w else 0) := by
  rcases hneq with ⟨hza, hzc, hwb, hwd, hac, hbd⟩
  rcases hD with ⟨hDab, hDcd, hDza, hDzc, hDwb, hDwd⟩
  have hprof1 :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 =
        2 * (if S.Adj z.1.1 e.2.1 then 1 else 0) := by
    by_cases hc : S.Adj z.1.1 e.2.1 <;>
      simp [mckayWormaldDSIncidenceTwoEndpointProfile, hac, hDza, hDzc, hc]
  have hprof2 :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2 = 4 := by
    simp [mckayWormaldDSIncidenceTwoEndpointProfile, hbd, hDwb, hDwd]
  have hsupp :
      mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e := by
    simp [mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported, hDab, hDcd]
  have hcarrier :
      (∀ u v,
        (mckayWormaldDSwitchingReverseY3DSupportedFirstThirdFourthSourceDOneResidualGraph z e).Adj
            u v → S.Adj u v) ↔
        S.Adj z.1.1 e.2.1 :=
    mckayWormaldDSwitchingReverseY3DSupportedFirstThirdFourthSourceDOneResidualGraph_contains_iff
      z e S ⟨hza, hzc, hwb, hwd, hac, hbd⟩
  by_cases hres : S.Adj z.1.1 e.2.1
  · have hP : ∀ u v,
        (mckayWormaldDSwitchingReverseY3DSupportedFirstThirdFourthSourceDOneResidualGraph z e).Adj
            u v → S.Adj u v := hcarrier.mpr hres
    rw [ite_eq_left hsupp, ite_eq_left hP, hprof1, hprof2]
    simp [hres, Nat.mul_comm]
    ring
  · have hP : ¬ (∀ u v,
        (mckayWormaldDSwitchingReverseY3DSupportedFirstThirdFourthSourceDOneResidualGraph z e).Adj
            u v → S.Adj u v) := by
      intro hP
      exact hres (hcarrier.mp hP)
    rw [ite_eq_left hsupp, ite_eq_right hP, hprof1, hprof2]
    simp [hres]

/-- Summing the first-third-fourth-`D` case gives its prescribed single-edge carrier. -/
theorem mckayWormaldDSwitchingReverseY3DSupportedFirstThirdFourthSourceDOneResidual_sum_eq_prescribedGraph_card
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (hneq :
      z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1 ∧
      z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2 ∧
      e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2)
    (hD :
      D.Adj e.1.1 e.1.2 ∧ D.Adj e.2.1 e.2.2 ∧
      D.Adj z.1.1 e.1.1 ∧ ¬ D.Adj z.1.1 e.2.1 ∧
      D.Adj z.2.1 e.1.2 ∧ D.Adj z.2.1 e.2.2) :
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
      if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S.1 e then
        w *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
      else 0) =
      8 * w * Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
          (mckayWormaldDSwitchingReverseY3DSupportedFirstThirdFourthSourceDOneResidualGraph z e)) := by
  let P : mckayWormaldCleanResidualGraph (d := d) D → Prop :=
    fun S => ∀ u v,
      (mckayWormaldDSwitchingReverseY3DSupportedFirstThirdFourthSourceDOneResidualGraph z e).Adj
          u v → S.1.Adj u v
  calc
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S.1 e then
          w *
            mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
            mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
        else 0) =
        ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
          if P S then 8 * w else 0 := by
      apply Finset.sum_congr rfl
      intro S hS
      exact mckayWormaldDSwitchingReverseY3DSupportedFirstThirdFourthSourceDOneResidual_profile_indicator
        D S.1 z e w hneq hD
    _ = 8 * w * Fintype.card
        {S : mckayWormaldCleanResidualGraph (d := d) D // P S} := by
      rw [Fintype.card_subtype]
      rw [Finset.sum_ite]
      simp [Nat.mul_comm]
    _ = 8 * w * Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
          (mckayWormaldDSwitchingReverseY3DSupportedFirstThirdFourthSourceDOneResidualGraph z e)) := by
      rfl

/-- The single residual link when the second source link of the first profile and both source links
of the second profile are supplied by `D`. -/
def mckayWormaldDSwitchingReverseY3DSupportedSecondThirdFourthSourceDOneResidualGraph
    {n d : ℕ}
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n)) : SimpleGraph (Fin n) :=
  SimpleGraph.edge z.1.1 e.1.1

/-- Containment in the one-edge graph is exactly the residual adjacency condition. -/
theorem mckayWormaldDSwitchingReverseY3DSupportedSecondThirdFourthSourceDOneResidualGraph_contains_iff
    {n d : ℕ}
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (S : SimpleGraph (Fin n))
    (hneq :
      z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1 ∧
      z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2 ∧
      e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2) :
    (∀ u v,
      (mckayWormaldDSwitchingReverseY3DSupportedSecondThirdFourthSourceDOneResidualGraph z e).Adj
          u v → S.Adj u v) ↔
      S.Adj z.1.1 e.1.1 := by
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
    apply h
    dsimp [mckayWormaldDSwitchingReverseY3DSupportedSecondThirdFourthSourceDOneResidualGraph]
    rw [SimpleGraph.edge_adj]
    exact ⟨Or.inl ⟨rfl, rfl⟩, hneq.1⟩
  · intro h
    dsimp [mckayWormaldDSwitchingReverseY3DSupportedSecondThirdFourthSourceDOneResidualGraph]
    intro u v huv
    exact htransport h huv

/-- The second-third-fourth-`D` summand is the indicator of its single-edge carrier. -/
theorem mckayWormaldDSwitchingReverseY3DSupportedSecondThirdFourthSourceDOneResidual_profile_indicator
    {n d : ℕ}
    (D S : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (hneq :
      z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1 ∧
      z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2 ∧
      e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2)
    (hD :
      D.Adj e.1.1 e.1.2 ∧ D.Adj e.2.1 e.2.2 ∧
      ¬ D.Adj z.1.1 e.1.1 ∧ D.Adj z.1.1 e.2.1 ∧
      D.Adj z.2.1 e.1.2 ∧ D.Adj z.2.1 e.2.2) :
    (if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e then
        w *
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2
      else 0) =
      (if ∀ u v,
          (mckayWormaldDSwitchingReverseY3DSupportedSecondThirdFourthSourceDOneResidualGraph z e).Adj
              u v → S.Adj u v then
        8 * w else 0) := by
  rcases hneq with ⟨hza, hzc, hwb, hwd, hac, hbd⟩
  rcases hD with ⟨hDab, hDcd, hDza, hDzc, hDwb, hDwd⟩
  have hprof1 :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 =
        2 * (if S.Adj z.1.1 e.1.1 then 1 else 0) := by
    by_cases ha : S.Adj z.1.1 e.1.1 <;>
      simp [mckayWormaldDSIncidenceTwoEndpointProfile, hac, hDza, hDzc, ha]
  have hprof2 :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2 = 4 := by
    simp [mckayWormaldDSIncidenceTwoEndpointProfile, hbd, hDwb, hDwd]
  have hsupp :
      mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e := by
    simp [mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported, hDab, hDcd]
  have hcarrier :
      (∀ u v,
        (mckayWormaldDSwitchingReverseY3DSupportedSecondThirdFourthSourceDOneResidualGraph z e).Adj
            u v → S.Adj u v) ↔
        S.Adj z.1.1 e.1.1 :=
    mckayWormaldDSwitchingReverseY3DSupportedSecondThirdFourthSourceDOneResidualGraph_contains_iff
      z e S ⟨hza, hzc, hwb, hwd, hac, hbd⟩
  by_cases hres : S.Adj z.1.1 e.1.1
  · have hP : ∀ u v,
        (mckayWormaldDSwitchingReverseY3DSupportedSecondThirdFourthSourceDOneResidualGraph z e).Adj
            u v → S.Adj u v := hcarrier.mpr hres
    rw [ite_eq_left hsupp, ite_eq_left hP, hprof1, hprof2]
    simp [hres, Nat.mul_comm]
    ring
  · have hP : ¬ (∀ u v,
        (mckayWormaldDSwitchingReverseY3DSupportedSecondThirdFourthSourceDOneResidualGraph z e).Adj
            u v → S.Adj u v) := by
      intro hP
      exact hres (hcarrier.mp hP)
    rw [ite_eq_left hsupp, ite_eq_right hP, hprof1, hprof2]
    simp [hres]

/-- Summing the second-third-fourth-`D` case gives its prescribed single-edge carrier. -/
theorem mckayWormaldDSwitchingReverseY3DSupportedSecondThirdFourthSourceDOneResidual_sum_eq_prescribedGraph_card
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (hneq :
      z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1 ∧
      z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2 ∧
      e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2)
    (hD :
      D.Adj e.1.1 e.1.2 ∧ D.Adj e.2.1 e.2.2 ∧
      ¬ D.Adj z.1.1 e.1.1 ∧ D.Adj z.1.1 e.2.1 ∧
      D.Adj z.2.1 e.1.2 ∧ D.Adj z.2.1 e.2.2) :
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
      if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S.1 e then
        w *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
      else 0) =
      8 * w * Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
          (mckayWormaldDSwitchingReverseY3DSupportedSecondThirdFourthSourceDOneResidualGraph z e)) := by
  let P : mckayWormaldCleanResidualGraph (d := d) D → Prop :=
    fun S => ∀ u v,
      (mckayWormaldDSwitchingReverseY3DSupportedSecondThirdFourthSourceDOneResidualGraph z e).Adj
          u v → S.1.Adj u v
  calc
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S.1 e then
          w *
            mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
            mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
        else 0) =
        ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
          if P S then 8 * w else 0 := by
      apply Finset.sum_congr rfl
      intro S hS
      exact mckayWormaldDSwitchingReverseY3DSupportedSecondThirdFourthSourceDOneResidual_profile_indicator
        D S.1 z e w hneq hD
    _ = 8 * w * Fintype.card
        {S : mckayWormaldCleanResidualGraph (d := d) D // P S} := by
      rw [Fintype.card_subtype]
      rw [Finset.sum_ite]
      simp [Nat.mul_comm]
    _ = 8 * w * Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
          (mckayWormaldDSwitchingReverseY3DSupportedSecondThirdFourthSourceDOneResidualGraph z e)) := by
      rfl

/-- The residual source graph of a reverse `Y₃` choice `z` and endpoint cells `e`: the four
source-to-endpoint links `z.1.1 e.1.1`, `z.1.1 e.2.1`, `z.2.1 e.1.2`, `z.2.1 e.2.2`, minus those
already in `D`. -/
def mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n)) : SimpleGraph (Fin n) :=
  (((if D.Adj z.1.1 e.1.1 then (⊥ : SimpleGraph (Fin n)) else
      SimpleGraph.edge z.1.1 e.1.1) ⊔
    (if D.Adj z.1.1 e.2.1 then (⊥ : SimpleGraph (Fin n)) else
      SimpleGraph.edge z.1.1 e.2.1)) ⊔
    (if D.Adj z.2.1 e.1.2 then (⊥ : SimpleGraph (Fin n)) else
      SimpleGraph.edge z.2.1 e.1.2)) ⊔
    (if D.Adj z.2.1 e.2.2 then (⊥ : SimpleGraph (Fin n)) else
      SimpleGraph.edge z.2.1 e.2.2)

/-- The product, over the four source-to-endpoint links of `(z, e)`, of the local `D`
multiplicity: `2` if the link lies in `D` and `1` otherwise. -/
def mckayWormaldDSwitchingReverseY3NonDiagonalSourceFactor
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n)) : ℕ :=
  (if D.Adj z.1.1 e.1.1 then 2 else 1) *
    (if D.Adj z.1.1 e.2.1 then 2 else 1) *
    (if D.Adj z.2.1 e.1.2 then 2 else 1) *
    (if D.Adj z.2.1 e.2.2 then 2 else 1)

/-- For non-diagonal endpoint cells whose two support pairs lie in `D`, the sum over clean
residual graphs `S` of the weighted local incidence profiles equals the source factor times `w`
times the number of clean residual graphs containing the residual source graph. The proof
combines the sixteen cases according to which source links lie in `D`. -/
theorem mckayWormaldDSwitchingReverseY3SupportedNonDiagonalSourceLinkPartition_sum_eq_residualGraph_card
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (hneq :
      z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1 ∧
      z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2 ∧
      e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2)
    (hDsupport : D.Adj e.1.1 e.1.2 ∧ D.Adj e.2.1 e.2.2) :
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
      if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S.1 e then
        w *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
      else 0) =
      mckayWormaldDSwitchingReverseY3NonDiagonalSourceFactor D z e * w *
        Fintype.card
          (mckayWormaldCleanResidualGraphWithPrescribedGraph
            (d := d) D
            (mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph D z e)) := by
  let A : ℕ :=
    ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
      if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S.1 e then
        w *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
      else 0
  change A =
    mckayWormaldDSwitchingReverseY3NonDiagonalSourceFactor D z e * w *
      Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph (d := d) D (mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph D z e))
  have card_of_graph_eq {G H : SimpleGraph (Fin n)} (hGH : G = H) :
      Fintype.card (mckayWormaldCleanResidualGraphWithPrescribedGraph (d := d) D G) =
        Fintype.card (mckayWormaldCleanResidualGraphWithPrescribedGraph (d := d) D H) := by
    exact Fintype.card_congr
      (Equiv.cast (congrArg (fun K : SimpleGraph (Fin n) =>
        mckayWormaldCleanResidualGraphWithPrescribedGraph (d := d) D K) hGH))
  have transportSlice {G : SimpleGraph (Fin n)} {c : ℕ}
      (hgraph : mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph D z e = G)
      (hslice :
        A = c * w * Fintype.card (mckayWormaldCleanResidualGraphWithPrescribedGraph (d := d) D G))
      (hfactor : mckayWormaldDSwitchingReverseY3NonDiagonalSourceFactor D z e = c) :
      A =
        mckayWormaldDSwitchingReverseY3NonDiagonalSourceFactor D z e * w *
          Fintype.card (mckayWormaldCleanResidualGraphWithPrescribedGraph (d := d) D (mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph D z e)) := by
    have hcard := card_of_graph_eq hgraph
    calc
      A = c * w * Fintype.card (mckayWormaldCleanResidualGraphWithPrescribedGraph (d := d) D G) := hslice
      _ = mckayWormaldDSwitchingReverseY3NonDiagonalSourceFactor D z e * w *
          Fintype.card (mckayWormaldCleanResidualGraphWithPrescribedGraph (d := d) D (mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph D z e)) := by
        rw [hcard, hfactor]
  rcases hDsupport with ⟨hDab, hDcd⟩
  by_cases hza : D.Adj z.1.1 e.1.1
  · by_cases hzc : D.Adj z.1.1 e.2.1
    · by_cases hwb : D.Adj z.2.1 e.1.2
      · by_cases hwd : D.Adj z.2.1 e.2.2
        · exact transportSlice
            (G := (⊥ : SimpleGraph (Fin n))) (c := 16)
            (by
              simp [mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph, hza, hzc, hwb, hwd])
            (by
              simpa [A] using
                (mckayWormaldDSwitchingReverseY3DSupportedAllD_sum_eq_prescribedGraph_card
                  D z e w hneq ⟨hDab, hDcd, hza, hzc, hwb, hwd⟩))
            (by
              simp [mckayWormaldDSwitchingReverseY3NonDiagonalSourceFactor, hza, hzc, hwb, hwd])
        · exact transportSlice
            (G := mckayWormaldDSwitchingReverseY3DSupportedFirstSecondThirdSourceDOneResidualGraph z e) (c := 8)
            (by
              simp [mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph, mckayWormaldDSwitchingReverseY3DSupportedFirstSecondThirdSourceDOneResidualGraph, hza, hzc, hwb, hwd])
            (by
              simpa [A] using
                (mckayWormaldDSwitchingReverseY3DSupportedFirstSecondThirdSourceDOneResidual_sum_eq_prescribedGraph_card
                  D z e w hneq ⟨hDab, hDcd, hza, hzc, hwb, hwd⟩))
            (by
              simp [mckayWormaldDSwitchingReverseY3NonDiagonalSourceFactor, hza, hzc, hwb, hwd])
      · by_cases hwd : D.Adj z.2.1 e.2.2
        · exact transportSlice
            (G := mckayWormaldDSwitchingReverseY3DSupportedFirstSecondFourthSourceDOneResidualGraph z e) (c := 8)
            (by
              simp [mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph, mckayWormaldDSwitchingReverseY3DSupportedFirstSecondFourthSourceDOneResidualGraph, hza, hzc, hwb, hwd])
            (by
              simpa [A] using
                (mckayWormaldDSwitchingReverseY3DSupportedFirstSecondFourthSourceDOneResidual_sum_eq_prescribedGraph_card
                  D z e w hneq ⟨hDab, hDcd, hza, hzc, hwb, hwd⟩))
            (by
              simp [mckayWormaldDSwitchingReverseY3NonDiagonalSourceFactor, hza, hzc, hwb, hwd])
        · exact transportSlice
            (G := mckayWormaldDSwitchingReverseY3DSupportedFirstLocalBothDTwoResidualGraph z e) (c := 4)
            (by
              simp [mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph, mckayWormaldDSwitchingReverseY3DSupportedFirstLocalBothDTwoResidualGraph, hza, hzc, hwb, hwd])
            (by
              simpa [A] using
                (mckayWormaldDSwitchingReverseY3DSupportedFirstLocalBothDTwoResidual_sum_eq_prescribedGraph_card
                  D z e w hneq ⟨hDab, hDcd, hza, hzc, hwb, hwd⟩))
            (by
              simp [mckayWormaldDSwitchingReverseY3NonDiagonalSourceFactor, hza, hzc, hwb, hwd])
    · by_cases hwb : D.Adj z.2.1 e.1.2
      · by_cases hwd : D.Adj z.2.1 e.2.2
        · exact transportSlice
            (G := mckayWormaldDSwitchingReverseY3DSupportedFirstThirdFourthSourceDOneResidualGraph z e) (c := 8)
            (by
              simp [mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph, mckayWormaldDSwitchingReverseY3DSupportedFirstThirdFourthSourceDOneResidualGraph, hza, hzc, hwb, hwd])
            (by
              simpa [A] using
                (mckayWormaldDSwitchingReverseY3DSupportedFirstThirdFourthSourceDOneResidual_sum_eq_prescribedGraph_card
                  D z e w hneq ⟨hDab, hDcd, hza, hzc, hwb, hwd⟩))
            (by
              simp [mckayWormaldDSwitchingReverseY3NonDiagonalSourceFactor, hza, hzc, hwb, hwd])
        · exact transportSlice
            (G := mckayWormaldDSwitchingReverseY3DSupportedFirstAndThirdSourceDBothTwoResidualGraph z e) (c := 4)
            (by
              simp [mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph, mckayWormaldDSwitchingReverseY3DSupportedFirstAndThirdSourceDBothTwoResidualGraph, hza, hzc, hwb, hwd])
            (by
              simpa [A] using
                (mckayWormaldDSwitchingReverseY3DSupportedFirstAndThirdSourceDBothTwoResidual_sum_eq_prescribedGraph_card
                  D z e w hneq ⟨hDab, hDcd, hza, hzc, hwb, hwd⟩))
            (by
              simp [mckayWormaldDSwitchingReverseY3NonDiagonalSourceFactor, hza, hzc, hwb, hwd])
      · by_cases hwd : D.Adj z.2.1 e.2.2
        · exact transportSlice
            (G := mckayWormaldDSwitchingReverseY3DSupportedFirstAndFourthSourceDBothTwoResidualGraph z e) (c := 4)
            (by
              simp [mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph, mckayWormaldDSwitchingReverseY3DSupportedFirstAndFourthSourceDBothTwoResidualGraph, hza, hzc, hwb, hwd])
            (by
              simpa [A] using
                (mckayWormaldDSwitchingReverseY3DSupportedFirstAndFourthSourceDBothTwoResidual_sum_eq_prescribedGraph_card
                  D z e w hneq ⟨hDab, hDcd, hza, hzc, hwb, hwd⟩))
            (by
              simp [mckayWormaldDSwitchingReverseY3NonDiagonalSourceFactor, hza, hzc, hwb, hwd])
        · exact transportSlice
            (G := mckayWormaldDSwitchingReverseY3DSupportedFirstSourceDThreeResidualGraph z e) (c := 2)
            (by
              simp [mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph, mckayWormaldDSwitchingReverseY3DSupportedFirstSourceDThreeResidualGraph, hza, hzc, hwb, hwd])
            (by
              simpa [A] using
                (mckayWormaldDSwitchingReverseY3DSupportedFirstSourceDThreeResidual_sum_eq_prescribedGraph_card
                  D z e w hneq ⟨hDab, hDcd, hza, hzc, hwb, hwd⟩))
            (by
              simp [mckayWormaldDSwitchingReverseY3NonDiagonalSourceFactor, hza, hzc, hwb, hwd])
  · by_cases hzc : D.Adj z.1.1 e.2.1
    · by_cases hwb : D.Adj z.2.1 e.1.2
      · by_cases hwd : D.Adj z.2.1 e.2.2
        · exact transportSlice
            (G := mckayWormaldDSwitchingReverseY3DSupportedSecondThirdFourthSourceDOneResidualGraph z e) (c := 8)
            (by
              simp [mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph, mckayWormaldDSwitchingReverseY3DSupportedSecondThirdFourthSourceDOneResidualGraph, hza, hzc, hwb, hwd])
            (by
              simpa [A] using
                (mckayWormaldDSwitchingReverseY3DSupportedSecondThirdFourthSourceDOneResidual_sum_eq_prescribedGraph_card
                  D z e w hneq ⟨hDab, hDcd, hza, hzc, hwb, hwd⟩))
            (by
              simp [mckayWormaldDSwitchingReverseY3NonDiagonalSourceFactor, hza, hzc, hwb, hwd])
        · exact transportSlice
            (G := mckayWormaldDSwitchingReverseY3DSupportedSecondAndThirdSourceDBothTwoResidualGraph z e) (c := 4)
            (by
              simp [mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph, mckayWormaldDSwitchingReverseY3DSupportedSecondAndThirdSourceDBothTwoResidualGraph, hza, hzc, hwb, hwd])
            (by
              simpa [A] using
                (mckayWormaldDSwitchingReverseY3DSupportedSecondAndThirdSourceDBothTwoResidual_sum_eq_prescribedGraph_card
                  D z e w hneq ⟨hDab, hDcd, hza, hzc, hwb, hwd⟩))
            (by
              simp [mckayWormaldDSwitchingReverseY3NonDiagonalSourceFactor, hza, hzc, hwb, hwd])
      · by_cases hwd : D.Adj z.2.1 e.2.2
        · exact transportSlice
            (G := mckayWormaldDSwitchingReverseY3DSupportedSecondAndFourthSourceDBothTwoResidualGraph z e) (c := 4)
            (by
              simp [mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph, mckayWormaldDSwitchingReverseY3DSupportedSecondAndFourthSourceDBothTwoResidualGraph, hza, hzc, hwb, hwd])
            (by
              simpa [A] using
                (mckayWormaldDSwitchingReverseY3DSupportedSecondAndFourthSourceDBothTwoResidual_sum_eq_prescribedGraph_card
                  D z e w hneq ⟨hDab, hDcd, hza, hzc, hwb, hwd⟩))
            (by
              simp [mckayWormaldDSwitchingReverseY3NonDiagonalSourceFactor, hza, hzc, hwb, hwd])
        · exact transportSlice
            (G := mckayWormaldDSwitchingReverseY3DSupportedSecondSourceDThreeResidualGraph z e) (c := 2)
            (by
              simp [mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph, mckayWormaldDSwitchingReverseY3DSupportedSecondSourceDThreeResidualGraph, hza, hzc, hwb, hwd])
            (by
              simpa [A] using
                (mckayWormaldDSwitchingReverseY3DSupportedSecondSourceDThreeResidual_sum_eq_prescribedGraph_card
                  D z e w hneq ⟨hDab, hDcd, hza, hzc, hwb, hwd⟩))
            (by
              simp [mckayWormaldDSwitchingReverseY3NonDiagonalSourceFactor, hza, hzc, hwb, hwd])
    · by_cases hwb : D.Adj z.2.1 e.1.2
      · by_cases hwd : D.Adj z.2.1 e.2.2
        · exact transportSlice
            (G := mckayWormaldDSwitchingReverseY3DSupportedSecondLocalBothDTwoResidualGraph z e) (c := 4)
            (by
              simp [mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph, mckayWormaldDSwitchingReverseY3DSupportedSecondLocalBothDTwoResidualGraph, hza, hzc, hwb, hwd])
            (by
              simpa [A] using
                (mckayWormaldDSwitchingReverseY3DSupportedSecondLocalBothDTwoResidual_sum_eq_prescribedGraph_card
                  D z e w hneq ⟨hDab, hDcd, hza, hzc, hwb, hwd⟩))
            (by
              simp [mckayWormaldDSwitchingReverseY3NonDiagonalSourceFactor, hza, hzc, hwb, hwd])
        · exact transportSlice
            (G := mckayWormaldDSwitchingReverseY3DSupportedThirdSourceDThreeResidualGraph z e) (c := 2)
            (by
              simp [mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph, mckayWormaldDSwitchingReverseY3DSupportedThirdSourceDThreeResidualGraph, hza, hzc, hwb, hwd])
            (by
              simpa [A] using
                (mckayWormaldDSwitchingReverseY3DSupportedThirdSourceDThreeResidual_sum_eq_prescribedGraph_card
                  D z e w hneq ⟨hDab, hDcd, hza, hzc, hwb, hwd⟩))
            (by
              simp [mckayWormaldDSwitchingReverseY3NonDiagonalSourceFactor, hza, hzc, hwb, hwd])
      · by_cases hwd : D.Adj z.2.1 e.2.2
        · exact transportSlice
            (G := mckayWormaldDSwitchingReverseY3DSupportedFourthSourceDThreeResidualGraph z e) (c := 2)
            (by
              simp [mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph, mckayWormaldDSwitchingReverseY3DSupportedFourthSourceDThreeResidualGraph, hza, hzc, hwb, hwd])
            (by
              simpa [A] using
                (mckayWormaldDSwitchingReverseY3DSupportedFourthSourceDThreeResidual_sum_eq_prescribedGraph_card
                  D z e w hneq ⟨hDab, hDcd, hza, hzc, hwb, hwd⟩))
            (by
              simp [mckayWormaldDSwitchingReverseY3NonDiagonalSourceFactor, hza, hzc, hwb, hwd])
        · exact transportSlice
            (G := mckayWormaldDSwitchingReverseY3DSupportedFourEdgeGraph z e) (c := 1)
            (by
              simp [mckayWormaldDSwitchingReverseY3NonDiagonalResidualSourceGraph, mckayWormaldDSwitchingReverseY3DSupportedFourEdgeGraph, hza, hzc, hwb, hwd])
            (by
              simpa [A] using
                (mckayWormaldDSwitchingReverseY3DSupportedFourEdge_sum_eq_prescribedGraph_card
                  D z e w hneq ⟨hDab, hDcd, hza, hzc, hwb, hwd⟩))
            (by
              simp [mckayWormaldDSwitchingReverseY3NonDiagonalSourceFactor, hza, hzc, hwb, hwd])

end
end
end Games.FeigeKilian
