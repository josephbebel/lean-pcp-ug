import Games.FeigeKilian.McKayWormald.ReverseY3.FixedD
import Games.FeigeKilian.McKayWormald.Lemma34.PrescribedGraph

/-!
# McKay–Wormald: the diagonal cases of the reverse `Y₃` overlap

An endpoint-cell tuple `e` of a reverse `Y₃` choice is *diagonal* at a local profile when its two
endpoint cells there coincide. This file treats the tuples that are diagonal at one or both local
profiles. When both profiles are diagonal and both support links lie in the fixed double-link
graph `D`, each local two-incidence profile contributes exactly two choices, giving a factor of
four over the clean residual graphs. When only one profile is diagonal, the contribution is split
according to which support and source links lie in `D`, and each piece is identified with the
number of clean residual graphs containing a prescribed graph of at most four edges, the form
estimated by the fixed-`D` Lemma 3.4 of McKay–Wormald.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

/-- The doubly diagonal D-supported summand is exactly four times its endpoint weight. -/
theorem mckayWormaldDSwitchingReverseY3DiagonalDSupported_profile_indicator
    {n d : ℕ}
    (D S : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (heq : e.2.1 = e.1.1 ∧ e.2.2 = e.1.2)
    (hD :
      D.Adj e.1.1 e.1.2 ∧
      D.Adj z.1.1 e.1.1 ∧
      D.Adj z.2.1 e.1.2) :
    (if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e then
        w *
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2
      else 0) =
      4 * w := by
  rcases heq with ⟨heq1, heq2⟩
  rcases hD with ⟨hDsupport, hDza, hDzb⟩
  have hDsupport2 : D.Adj e.2.1 e.2.2 := by
    rw [heq1, heq2]
    exact hDsupport
  have hprof1 :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 = 2 := by
    simp [mckayWormaldDSIncidenceTwoEndpointProfile, heq1, hDza]
  have hprof2 :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2 = 2 := by
    simp [mckayWormaldDSIncidenceTwoEndpointProfile, heq2, hDzb]
  have hsupp :
      mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e := by
    simp [mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported,
      hDsupport, hDsupport2]
  rw [ite_eq_left hsupp]
  rw [hprof1, hprof2]
  ring

/-- Summing the doubly diagonal D-supported case gives four times the empty-carrier count. -/
theorem mckayWormaldDSwitchingReverseY3DiagonalDSupported_sum_eq_cleanResidual_card
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (heq : e.2.1 = e.1.1 ∧ e.2.2 = e.1.2)
    (hD :
      D.Adj e.1.1 e.1.2 ∧
      D.Adj z.1.1 e.1.1 ∧
      D.Adj z.2.1 e.1.2) :
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
      if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S.1 e then
        w *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
      else 0) =
      4 * w * Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) := by
  calc
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S.1 e then
          w *
            mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
            mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
        else 0) =
        ∑ S : mckayWormaldCleanResidualGraph (d := d) D, 4 * w := by
      apply Finset.sum_congr rfl
      intro S hS
      exact mckayWormaldDSwitchingReverseY3DiagonalDSupported_profile_indicator
        D S.1 z e w heq hD
    _ = 4 * w * Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) := by
      simp [Nat.mul_comm]

/-- The same count written with the empty prescribed-graph carrier used by Lemma 3.4. -/
theorem mckayWormaldDSwitchingReverseY3DiagonalDSupported_sum_eq_prescribedGraph_card
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (heq : e.2.1 = e.1.1 ∧ e.2.2 = e.1.2)
    (hD :
      D.Adj e.1.1 e.1.2 ∧
      D.Adj z.1.1 e.1.1 ∧
      D.Adj z.2.1 e.1.2) :
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
      if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S.1 e then
        w *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
      else 0) =
      4 * w * Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D (⊥ : SimpleGraph (Fin n))) := by
  have hsum :=
    mckayWormaldDSwitchingReverseY3DiagonalDSupported_sum_eq_cleanResidual_card
      D z e w heq hD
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

/-- The first-diagonal, second-non-diagonal D-supported summand is eight times its weight. -/
theorem mckayWormaldDSwitchingReverseY3DiagonalFirstDSupported_profile_indicator
    {n d : ℕ}
    (D S : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (heq : e.2.1 = e.1.1)
    (hne : e.1.2 ≠ e.2.2)
    (hD :
      D.Adj e.1.1 e.1.2 ∧ D.Adj e.2.1 e.2.2 ∧
      D.Adj z.1.1 e.1.1 ∧ D.Adj z.2.1 e.1.2 ∧
      D.Adj z.2.1 e.2.2) :
    (if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e then
        w *
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2
      else 0) =
      8 * w := by
  rcases hD with ⟨hDab, hDcd, hDza, hDzc, hDzd⟩
  have hprof1 :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 = 2 := by
    simp [mckayWormaldDSIncidenceTwoEndpointProfile, heq, hDza]
  have hprof2 :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2 = 4 := by
    simp [mckayWormaldDSIncidenceTwoEndpointProfile, hne, hDzc, hDzd]
  have hsupp :
      mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e := by
    simp [mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported, hDab, hDcd]
  rw [ite_eq_left hsupp]
  rw [hprof1, hprof2]
  ring

/-- Summing the first-diagonal D-supported case gives eight times the clean residual count. -/
theorem mckayWormaldDSwitchingReverseY3DiagonalFirstDSupported_sum_eq_cleanResidual_card
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (heq : e.2.1 = e.1.1)
    (hne : e.1.2 ≠ e.2.2)
    (hD :
      D.Adj e.1.1 e.1.2 ∧ D.Adj e.2.1 e.2.2 ∧
      D.Adj z.1.1 e.1.1 ∧ D.Adj z.2.1 e.1.2 ∧
      D.Adj z.2.1 e.2.2) :
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
      if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S.1 e then
        w *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
      else 0) =
      8 * w * Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) := by
  calc
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S.1 e then
          w *
            mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
            mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
        else 0) =
        ∑ S : mckayWormaldCleanResidualGraph (d := d) D, 8 * w := by
      apply Finset.sum_congr rfl
      intro S hS
      exact mckayWormaldDSwitchingReverseY3DiagonalFirstDSupported_profile_indicator
        D S.1 z e w heq hne hD
    _ = 8 * w * Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) := by
      simp [Nat.mul_comm]

/-- The first-diagonal D-supported count in the empty prescribed-graph carrier. -/
theorem mckayWormaldDSwitchingReverseY3DiagonalFirstDSupported_sum_eq_prescribedGraph_card
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (heq : e.2.1 = e.1.1)
    (hne : e.1.2 ≠ e.2.2)
    (hD :
      D.Adj e.1.1 e.1.2 ∧ D.Adj e.2.1 e.2.2 ∧
      D.Adj z.1.1 e.1.1 ∧ D.Adj z.2.1 e.1.2 ∧
      D.Adj z.2.1 e.2.2) :
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
      if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S.1 e then
        w *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
      else 0) =
      8 * w * Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D (⊥ : SimpleGraph (Fin n))) := by
  have hsum :=
    mckayWormaldDSwitchingReverseY3DiagonalFirstDSupported_sum_eq_cleanResidual_card
      D z e w heq hne hD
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

/-- The two residual links of the second source-cell profile. -/
def mckayWormaldDSwitchingReverseY3DiagonalFirstResidualSecondSourceGraph
    {n d : ℕ}
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n)) : SimpleGraph (Fin n) :=
  SimpleGraph.edge z.2.1 e.1.2 ⊔ SimpleGraph.edge z.2.1 e.2.2

/-- Containment in the two residual source links is exactly their two adjacency conditions. -/
theorem mckayWormaldDSwitchingReverseY3DiagonalFirstResidualSecondSourceGraph_contains_iff
    {n d : ℕ}
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (S : SimpleGraph (Fin n))
    (hneq : z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2) :
    (∀ u v,
      (mckayWormaldDSwitchingReverseY3DiagonalFirstResidualSecondSourceGraph z e).Adj u v →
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
      dsimp [mckayWormaldDSwitchingReverseY3DiagonalFirstResidualSecondSourceGraph]
      left
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, hneq.1⟩
    have h2 : S.Adj z.2.1 e.2.2 := by
      apply h
      dsimp [mckayWormaldDSwitchingReverseY3DiagonalFirstResidualSecondSourceGraph]
      right
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, hneq.2⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    have h1' : ∀ u v, (SimpleGraph.edge z.2.1 e.1.2).Adj u v → S.Adj u v :=
      fun u v huv => htransport h1 huv
    have h2' : ∀ u v, (SimpleGraph.edge z.2.1 e.2.2).Adj u v → S.Adj u v :=
      fun u v huv => htransport h2 huv
    intro u v huv
    dsimp [mckayWormaldDSwitchingReverseY3DiagonalFirstResidualSecondSourceGraph] at huv
    exact hsup h1' h2' u v huv

/-- The first-diagonal residual-source summand is the indicator of the two-edge carrier. -/
theorem mckayWormaldDSwitchingReverseY3DiagonalFirstResidualSecondSource_profile_indicator
    {n d : ℕ}
    (D S : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (heq : e.2.1 = e.1.1)
    (hne : e.1.2 ≠ e.2.2)
    (hneq : z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2)
    (hD :
      D.Adj e.1.1 e.1.2 ∧ D.Adj e.2.1 e.2.2 ∧ D.Adj z.1.1 e.1.1 ∧
      ¬ D.Adj z.2.1 e.1.2 ∧ ¬ D.Adj z.2.1 e.2.2) :
    (if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e then
        w *
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2
      else 0) =
      (if ∀ u v,
          (mckayWormaldDSwitchingReverseY3DiagonalFirstResidualSecondSourceGraph z e).Adj u v →
            S.Adj u v then
        2 * w else 0) := by
  rcases hD with ⟨hDab, hDcd, hDza, hDzc, hDzd⟩
  have hprof1 :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 = 2 := by
    simp [mckayWormaldDSIncidenceTwoEndpointProfile, heq, hDza]
  have hprof2 :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2 =
        if S.Adj z.2.1 e.1.2 ∧ S.Adj z.2.1 e.2.2 then 1 else 0 := by
    by_cases hc : S.Adj z.2.1 e.1.2 <;>
      by_cases hd : S.Adj z.2.1 e.2.2 <;>
        simp [mckayWormaldDSIncidenceTwoEndpointProfile, hne, hDzc, hDzd, hc, hd]
  have hsupp :
      mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e := by
    simp [mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported, hDab, hDcd]
  have hcarrier :
      (∀ u v,
        (mckayWormaldDSwitchingReverseY3DiagonalFirstResidualSecondSourceGraph z e).Adj u v →
          S.Adj u v) ↔
        (S.Adj z.2.1 e.1.2 ∧ S.Adj z.2.1 e.2.2) :=
    mckayWormaldDSwitchingReverseY3DiagonalFirstResidualSecondSourceGraph_contains_iff
      z e S hneq
  by_cases hlinks : S.Adj z.2.1 e.1.2 ∧ S.Adj z.2.1 e.2.2
  · have hP : ∀ u v,
        (mckayWormaldDSwitchingReverseY3DiagonalFirstResidualSecondSourceGraph z e).Adj u v →
          S.Adj u v := hcarrier.mpr hlinks
    rw [ite_eq_left hP]
    simp only [hsupp, hprof1, hprof2]
    simp [hlinks, Nat.mul_comm]
  · have hP : ¬ (∀ u v,
        (mckayWormaldDSwitchingReverseY3DiagonalFirstResidualSecondSourceGraph z e).Adj u v →
          S.Adj u v) := by
      intro hP
      exact hlinks (hcarrier.mp hP)
    rw [ite_eq_right hP]
    simp only [hsupp, hprof1, hprof2]
    by_cases hc : S.Adj z.2.1 e.1.2 <;>
      by_cases hd : S.Adj z.2.1 e.2.2 <;>
        simp [hc, hd] at hlinks ⊢

/-- Summing the first-diagonal residual-source case gives its prescribed two-edge carrier. -/
theorem mckayWormaldDSwitchingReverseY3DiagonalFirstResidualSecondSource_sum_eq_prescribedGraph_card
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (heq : e.2.1 = e.1.1)
    (hne : e.1.2 ≠ e.2.2)
    (hneq : z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2)
    (hD :
      D.Adj e.1.1 e.1.2 ∧ D.Adj e.2.1 e.2.2 ∧ D.Adj z.1.1 e.1.1 ∧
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
          (mckayWormaldDSwitchingReverseY3DiagonalFirstResidualSecondSourceGraph z e)) := by
  let P : mckayWormaldCleanResidualGraph (d := d) D → Prop :=
    fun S => ∀ u v,
      (mckayWormaldDSwitchingReverseY3DiagonalFirstResidualSecondSourceGraph z e).Adj u v →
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
      exact mckayWormaldDSwitchingReverseY3DiagonalFirstResidualSecondSource_profile_indicator
        D S.1 z e w heq hne hneq hD
    _ = 2 * w * Fintype.card
        {S : mckayWormaldCleanResidualGraph (d := d) D // P S} := by
      rw [Fintype.card_subtype]
      rw [Finset.sum_ite]
      simp [Nat.mul_comm]
    _ = 2 * w * Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
          (mckayWormaldDSwitchingReverseY3DiagonalFirstResidualSecondSourceGraph z e)) := by
      rfl

/-- The first support edge together with the two residual second-source links. -/
def mckayWormaldDSwitchingReverseY3DiagonalFirstSupportResidualGraph
    {n d : ℕ}
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n)) : SimpleGraph (Fin n) :=
  SimpleGraph.edge e.1.1 e.1.2 ⊔
    mckayWormaldDSwitchingReverseY3DiagonalFirstResidualSecondSourceGraph z e

/-- Containment in the three residual links is exactly their three adjacency conditions. -/
theorem mckayWormaldDSwitchingReverseY3DiagonalFirstSupportResidualGraph_contains_iff
    {n d : ℕ}
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (S : SimpleGraph (Fin n))
    (hneq :
      e.1.1 ≠ e.1.2 ∧ z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2) :
    (∀ u v,
      (mckayWormaldDSwitchingReverseY3DiagonalFirstSupportResidualGraph z e).Adj u v →
        S.Adj u v) ↔
      (S.Adj e.1.1 e.1.2 ∧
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
    have h1 : S.Adj e.1.1 e.1.2 := by
      apply h
      dsimp [mckayWormaldDSwitchingReverseY3DiagonalFirstSupportResidualGraph]
      left
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, hneq.1⟩
    have h2 : S.Adj z.2.1 e.1.2 := by
      apply h
      dsimp [mckayWormaldDSwitchingReverseY3DiagonalFirstSupportResidualGraph,
        mckayWormaldDSwitchingReverseY3DiagonalFirstResidualSecondSourceGraph]
      right
      left
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, hneq.2.1⟩
    have h3 : S.Adj z.2.1 e.2.2 := by
      apply h
      dsimp [mckayWormaldDSwitchingReverseY3DiagonalFirstSupportResidualGraph,
        mckayWormaldDSwitchingReverseY3DiagonalFirstResidualSecondSourceGraph]
      right
      right
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, hneq.2.2⟩
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    have h1' : ∀ u v, (SimpleGraph.edge e.1.1 e.1.2).Adj u v → S.Adj u v :=
      fun u v huv => htransport h1 huv
    have h2' : ∀ u v, (SimpleGraph.edge z.2.1 e.1.2).Adj u v → S.Adj u v :=
      fun u v huv => htransport h2 huv
    have h3' : ∀ u v, (SimpleGraph.edge z.2.1 e.2.2).Adj u v → S.Adj u v :=
      fun u v huv => htransport h3 huv
    have h23 : ∀ u v,
        mckayWormaldDSwitchingReverseY3DiagonalFirstResidualSecondSourceGraph z e |>.Adj u v →
          S.Adj u v := by
      intro u v huv
      dsimp [mckayWormaldDSwitchingReverseY3DiagonalFirstResidualSecondSourceGraph] at huv
      exact hsup h2' h3' u v huv
    intro u v huv
    dsimp [mckayWormaldDSwitchingReverseY3DiagonalFirstSupportResidualGraph] at huv
    exact hsup h1' h23 u v huv

/-- The first-diagonal, first-support-residual summand is the indicator of its three-edge
carrier. -/
theorem mckayWormaldDSwitchingReverseY3DiagonalFirstSupportResidual_profile_indicator
    {n d : ℕ}
    (D S : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (heq : e.2.1 = e.1.1)
    (hne : e.1.2 ≠ e.2.2)
    (hneq :
      e.1.1 ≠ e.1.2 ∧ z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2)
    (hD :
      ¬ D.Adj e.1.1 e.1.2 ∧ D.Adj e.2.1 e.2.2 ∧ D.Adj z.1.1 e.1.1 ∧
      ¬ D.Adj z.2.1 e.1.2 ∧ ¬ D.Adj z.2.1 e.2.2) :
    (if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e then
        w *
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2
      else 0) =
      (if ∀ u v,
          (mckayWormaldDSwitchingReverseY3DiagonalFirstSupportResidualGraph z e).Adj u v →
            S.Adj u v then
        2 * w else 0) := by
  rcases hD with ⟨hDab, hDcd, hDza, hDzc, hDzd⟩
  have hprof1 :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 = 2 := by
    simp [mckayWormaldDSIncidenceTwoEndpointProfile, heq, hDza]
  have hprof2 :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2 =
        if S.Adj z.2.1 e.1.2 ∧ S.Adj z.2.1 e.2.2 then 1 else 0 := by
    by_cases hc : S.Adj z.2.1 e.1.2 <;>
      by_cases hd : S.Adj z.2.1 e.2.2 <;>
        simp [mckayWormaldDSIncidenceTwoEndpointProfile, hne, hDzc, hDzd, hc, hd]
  have hsupp :
      mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e =
        S.Adj e.1.1 e.1.2 := by
    simp [mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported, hDab, hDcd]
  have hcarrier :
      (∀ u v,
        (mckayWormaldDSwitchingReverseY3DiagonalFirstSupportResidualGraph z e).Adj u v →
          S.Adj u v) ↔
        (S.Adj e.1.1 e.1.2 ∧
          S.Adj z.2.1 e.1.2 ∧ S.Adj z.2.1 e.2.2) :=
    mckayWormaldDSwitchingReverseY3DiagonalFirstSupportResidualGraph_contains_iff
      z e S hneq
  by_cases hthree :
      S.Adj e.1.1 e.1.2 ∧ S.Adj z.2.1 e.1.2 ∧ S.Adj z.2.1 e.2.2
  · have hP : ∀ u v,
        (mckayWormaldDSwitchingReverseY3DiagonalFirstSupportResidualGraph z e).Adj u v →
          S.Adj u v := hcarrier.mpr hthree
    rw [ite_eq_left hP, hsupp, hprof1, hprof2]
    simp [hthree, Nat.mul_comm]
  · have hP : ¬ (∀ u v,
        (mckayWormaldDSwitchingReverseY3DiagonalFirstSupportResidualGraph z e).Adj u v →
          S.Adj u v) := by
      intro hP
      exact hthree (hcarrier.mp hP)
    rw [ite_eq_right hP, hsupp, hprof1, hprof2]
    by_cases hab : S.Adj e.1.1 e.1.2 <;>
      by_cases hc : S.Adj z.2.1 e.1.2 <;>
        by_cases hd : S.Adj z.2.1 e.2.2 <;>
          simp [hab, hc, hd] at hthree ⊢

/-- Summing the first-support-residual case gives its prescribed three-edge carrier. -/
theorem mckayWormaldDSwitchingReverseY3DiagonalFirstSupportResidual_sum_eq_prescribedGraph_card
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (heq : e.2.1 = e.1.1)
    (hne : e.1.2 ≠ e.2.2)
    (hneq :
      e.1.1 ≠ e.1.2 ∧ z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2)
    (hD :
      ¬ D.Adj e.1.1 e.1.2 ∧ D.Adj e.2.1 e.2.2 ∧ D.Adj z.1.1 e.1.1 ∧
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
      (mckayWormaldDSwitchingReverseY3DiagonalFirstSupportResidualGraph z e)) := by
  let P : mckayWormaldCleanResidualGraph (d := d) D → Prop :=
    fun S => ∀ u v,
      (mckayWormaldDSwitchingReverseY3DiagonalFirstSupportResidualGraph z e).Adj u v →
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
      exact mckayWormaldDSwitchingReverseY3DiagonalFirstSupportResidual_profile_indicator
        D S.1 z e w heq hne hneq hD
    _ = 2 * w * Fintype.card
        {S : mckayWormaldCleanResidualGraph (d := d) D // P S} := by
      rw [Fintype.card_subtype]
      rw [Finset.sum_ite]
      simp [Nat.mul_comm]
    _ = 2 * w * Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
          (mckayWormaldDSwitchingReverseY3DiagonalFirstSupportResidualGraph z e)) := by
      rfl

/-- The residual second support edge in the D-supported source case. -/
def mckayWormaldDSwitchingReverseY3DiagonalFirstDSupportedSecondSupportResidualGraph
    {n : ℕ}
    (e : (Fin n × Fin n) × (Fin n × Fin n)) : SimpleGraph (Fin n) :=
  SimpleGraph.edge e.2.1 e.2.2

/-- Containment in the residual second support edge is its adjacency condition. -/
theorem mckayWormaldDSwitchingReverseY3DiagonalFirstDSupportedSecondSupportResidualGraph_contains_iff
    {n : ℕ}
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (S : SimpleGraph (Fin n))
    (hneq : e.2.1 ≠ e.2.2) :
    (∀ u v,
      (mckayWormaldDSwitchingReverseY3DiagonalFirstDSupportedSecondSupportResidualGraph e).Adj u v →
        S.Adj u v) ↔
      S.Adj e.2.1 e.2.2 := by
  constructor
  · intro h
    apply h
    dsimp [mckayWormaldDSwitchingReverseY3DiagonalFirstDSupportedSecondSupportResidualGraph]
    rw [SimpleGraph.edge_adj]
    exact ⟨Or.inl ⟨rfl, rfl⟩, hneq⟩
  · intro h u v huv
    dsimp [mckayWormaldDSwitchingReverseY3DiagonalFirstDSupportedSecondSupportResidualGraph] at huv
    rw [SimpleGraph.edge_adj] at huv
    have huv' := huv.1
    rcases huv' with ⟨hua, hvb⟩ | ⟨hub, hva⟩
    · subst u
      subst v
      exact h
    · subst u
      subst v
      exact (S.adj_comm _ _).mp h

/-- The D-supported-source, residual-support summand is the indicator of its one-edge carrier. -/
theorem mckayWormaldDSwitchingReverseY3DiagonalFirstDSupportedSecondSupportResidual_profile_indicator
    {n d : ℕ}
    (D S : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (heq : e.2.1 = e.1.1)
    (hne : e.1.2 ≠ e.2.2)
    (hneq : e.2.1 ≠ e.2.2)
    (hD :
      D.Adj e.1.1 e.1.2 ∧ ¬ D.Adj e.2.1 e.2.2 ∧
      D.Adj z.1.1 e.1.1 ∧ D.Adj z.2.1 e.1.2 ∧
      D.Adj z.2.1 e.2.2) :
    (if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e then
        w *
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2
      else 0) =
      (if ∀ u v,
          (mckayWormaldDSwitchingReverseY3DiagonalFirstDSupportedSecondSupportResidualGraph e).Adj u v →
            S.Adj u v then
        8 * w else 0) := by
  rcases hD with ⟨hDab, hDcd, hDza, hDzb, hDzd⟩
  have hprof1 :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 = 2 := by
    simp [mckayWormaldDSIncidenceTwoEndpointProfile, heq, hDza]
  have hprof2 :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2 = 4 := by
    simp [mckayWormaldDSIncidenceTwoEndpointProfile, hne, hDzb, hDzd]
  have hsupp :
      mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e =
        S.Adj e.2.1 e.2.2 := by
    simp [mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported, hDab, hDcd]
  have hcarrier :
      (∀ u v,
        (mckayWormaldDSwitchingReverseY3DiagonalFirstDSupportedSecondSupportResidualGraph e).Adj u v →
          S.Adj u v) ↔
        S.Adj e.2.1 e.2.2 :=
    mckayWormaldDSwitchingReverseY3DiagonalFirstDSupportedSecondSupportResidualGraph_contains_iff
      e S hneq
  by_cases hEdge : S.Adj e.2.1 e.2.2
  · have hP : ∀ u v,
        (mckayWormaldDSwitchingReverseY3DiagonalFirstDSupportedSecondSupportResidualGraph e).Adj u v →
          S.Adj u v := hcarrier.mpr hEdge
    rw [ite_eq_left hP, hsupp, hprof1, hprof2]
    simp [hEdge, Nat.mul_comm]
    ring
  · have hP : ¬ (∀ u v,
        (mckayWormaldDSwitchingReverseY3DiagonalFirstDSupportedSecondSupportResidualGraph e).Adj u v →
          S.Adj u v) := by
      intro hP
      exact hEdge (hcarrier.mp hP)
    rw [ite_eq_right hP, hsupp, hprof1, hprof2]
    simp [hEdge]

/-- Summing the D-supported-source, residual-support case gives its prescribed one-edge carrier. -/
theorem mckayWormaldDSwitchingReverseY3DiagonalFirstDSupportedSecondSupportResidual_sum_eq_prescribedGraph_card
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (heq : e.2.1 = e.1.1)
    (hne : e.1.2 ≠ e.2.2)
    (hneq : e.2.1 ≠ e.2.2)
    (hD :
      D.Adj e.1.1 e.1.2 ∧ ¬ D.Adj e.2.1 e.2.2 ∧
      D.Adj z.1.1 e.1.1 ∧ D.Adj z.2.1 e.1.2 ∧
      D.Adj z.2.1 e.2.2) :
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
      if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S.1 e then
        w *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
      else 0) =
      8 * w * Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
          (mckayWormaldDSwitchingReverseY3DiagonalFirstDSupportedSecondSupportResidualGraph e)) := by
  let P : mckayWormaldCleanResidualGraph (d := d) D → Prop :=
    fun S => ∀ u v,
      (mckayWormaldDSwitchingReverseY3DiagonalFirstDSupportedSecondSupportResidualGraph e).Adj u v →
        S.1.Adj u v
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
      exact mckayWormaldDSwitchingReverseY3DiagonalFirstDSupportedSecondSupportResidual_profile_indicator
        D S.1 z e w heq hne hneq hD
    _ = 8 * w * Fintype.card
        {S : mckayWormaldCleanResidualGraph (d := d) D // P S} := by
      rw [Fintype.card_subtype]
      rw [Finset.sum_ite]
      simp [Nat.mul_comm]
    _ = 8 * w * Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
          (mckayWormaldDSwitchingReverseY3DiagonalFirstDSupportedSecondSupportResidualGraph e)) := by
      rfl

/-- The residual second support edge and the residual second-source link. -/
def mckayWormaldDSwitchingReverseY3DiagonalFirstDSupportedSecondSupportResidualMixedSourceGraph
    {n d : ℕ}
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n)) : SimpleGraph (Fin n) :=
  SimpleGraph.edge e.2.1 e.2.2 ⊔ SimpleGraph.edge z.2.1 e.2.2

/-- Containment in the two residual links is exactly their two adjacency conditions. -/
theorem mckayWormaldDSwitchingReverseY3DiagonalFirstDSupportedSecondSupportResidualMixedSourceGraph_contains_iff
    {n d : ℕ}
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (S : SimpleGraph (Fin n))
    (hneq : e.2.1 ≠ e.2.2 ∧ z.2.1 ≠ e.2.2) :
    (∀ u v,
      (mckayWormaldDSwitchingReverseY3DiagonalFirstDSupportedSecondSupportResidualMixedSourceGraph z e).Adj u v →
        S.Adj u v) ↔
      (S.Adj e.2.1 e.2.2 ∧ S.Adj z.2.1 e.2.2) := by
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
      dsimp [mckayWormaldDSwitchingReverseY3DiagonalFirstDSupportedSecondSupportResidualMixedSourceGraph]
      left
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, hneq.1⟩
    have h2 : S.Adj z.2.1 e.2.2 := by
      apply h
      dsimp [mckayWormaldDSwitchingReverseY3DiagonalFirstDSupportedSecondSupportResidualMixedSourceGraph]
      right
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, hneq.2⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    have h1' : ∀ u v, (SimpleGraph.edge e.2.1 e.2.2).Adj u v → S.Adj u v :=
      fun u v huv => htransport h1 huv
    have h2' : ∀ u v, (SimpleGraph.edge z.2.1 e.2.2).Adj u v → S.Adj u v :=
      fun u v huv => htransport h2 huv
    intro u v huv
    dsimp [mckayWormaldDSwitchingReverseY3DiagonalFirstDSupportedSecondSupportResidualMixedSourceGraph]
      at huv
    exact hsup h1' h2' u v huv

/-- The mixed-source residual-support summand is the indicator of its two-edge carrier. -/
theorem mckayWormaldDSwitchingReverseY3DiagonalFirstDSupportedSecondSupportResidualMixedSource_profile_indicator
    {n d : ℕ}
    (D S : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (heq : e.2.1 = e.1.1)
    (hne : e.1.2 ≠ e.2.2)
    (hneq : e.2.1 ≠ e.2.2 ∧ z.2.1 ≠ e.2.2)
    (hD :
      D.Adj e.1.1 e.1.2 ∧ ¬ D.Adj e.2.1 e.2.2 ∧
      D.Adj z.1.1 e.1.1 ∧ D.Adj z.2.1 e.1.2 ∧
      ¬ D.Adj z.2.1 e.2.2) :
    (if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e then
        w *
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2
      else 0) =
      (if ∀ u v,
          (mckayWormaldDSwitchingReverseY3DiagonalFirstDSupportedSecondSupportResidualMixedSourceGraph z e).Adj u v →
            S.Adj u v then
        4 * w else 0) := by
  rcases hD with ⟨hDab, hDcd, hDza, hDzb, hDzd⟩
  have hprof1 :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 = 2 := by
    simp [mckayWormaldDSIncidenceTwoEndpointProfile, heq, hDza]
  have hprof2 :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2 =
        if S.Adj z.2.1 e.2.2 then 2 else 0 := by
    by_cases hd : S.Adj z.2.1 e.2.2
    · simp [mckayWormaldDSIncidenceTwoEndpointProfile, hne, hDzb, hDzd, hd]
    · simp [mckayWormaldDSIncidenceTwoEndpointProfile, hne, hDzb, hDzd, hd]
  have hsupp :
      mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e =
        S.Adj e.2.1 e.2.2 := by
    simp [mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported, hDab, hDcd]
  have hcarrier :
      (∀ u v,
        (mckayWormaldDSwitchingReverseY3DiagonalFirstDSupportedSecondSupportResidualMixedSourceGraph z e).Adj u v →
          S.Adj u v) ↔
        (S.Adj e.2.1 e.2.2 ∧ S.Adj z.2.1 e.2.2) :=
    mckayWormaldDSwitchingReverseY3DiagonalFirstDSupportedSecondSupportResidualMixedSourceGraph_contains_iff
      z e S hneq
  by_cases htwo : S.Adj e.2.1 e.2.2 ∧ S.Adj z.2.1 e.2.2
  · have hP : ∀ u v,
        (mckayWormaldDSwitchingReverseY3DiagonalFirstDSupportedSecondSupportResidualMixedSourceGraph z e).Adj u v →
          S.Adj u v := hcarrier.mpr htwo
    rw [ite_eq_left hP, hsupp, hprof1, hprof2]
    simp [htwo, Nat.mul_comm]
    ring
  · have hP : ¬ (∀ u v,
        (mckayWormaldDSwitchingReverseY3DiagonalFirstDSupportedSecondSupportResidualMixedSourceGraph z e).Adj u v →
          S.Adj u v) := by
      intro hP
      exact htwo (hcarrier.mp hP)
    rw [ite_eq_right hP, hsupp, hprof1, hprof2]
    by_cases hcd : S.Adj e.2.1 e.2.2 <;>
      by_cases hd : S.Adj z.2.1 e.2.2 <;>
        simp [hcd, hd] at htwo ⊢

/-- Summing the mixed-source residual-support case gives its prescribed two-edge carrier. -/
theorem mckayWormaldDSwitchingReverseY3DiagonalFirstDSupportedSecondSupportResidualMixedSource_sum_eq_prescribedGraph_card
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (heq : e.2.1 = e.1.1)
    (hne : e.1.2 ≠ e.2.2)
    (hneq : e.2.1 ≠ e.2.2 ∧ z.2.1 ≠ e.2.2)
    (hD :
      D.Adj e.1.1 e.1.2 ∧ ¬ D.Adj e.2.1 e.2.2 ∧
      D.Adj z.1.1 e.1.1 ∧ D.Adj z.2.1 e.1.2 ∧
      ¬ D.Adj z.2.1 e.2.2) :
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
      if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S.1 e then
        w *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
      else 0) =
      4 * w * Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
          (mckayWormaldDSwitchingReverseY3DiagonalFirstDSupportedSecondSupportResidualMixedSourceGraph z e)) := by
  let P : mckayWormaldCleanResidualGraph (d := d) D → Prop :=
    fun S => ∀ u v,
      (mckayWormaldDSwitchingReverseY3DiagonalFirstDSupportedSecondSupportResidualMixedSourceGraph z e).Adj u v →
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
      exact mckayWormaldDSwitchingReverseY3DiagonalFirstDSupportedSecondSupportResidualMixedSource_profile_indicator
        D S.1 z e w heq hne hneq hD
    _ = 4 * w * Fintype.card
        {S : mckayWormaldCleanResidualGraph (d := d) D // P S} := by
      rw [Fintype.card_subtype]
      rw [Finset.sum_ite]
      simp [Nat.mul_comm]
    _ = 4 * w * Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
          (mckayWormaldDSwitchingReverseY3DiagonalFirstDSupportedSecondSupportResidualMixedSourceGraph z e)) := by
      rfl

/-- The residual second support edge and the other residual second-source link. -/
def mckayWormaldDSwitchingReverseY3DiagonalFirstDSupportedSecondSupportResidualMixedSourceSymmetricGraph
    {n d : ℕ}
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n)) : SimpleGraph (Fin n) :=
  SimpleGraph.edge e.2.1 e.2.2 ⊔ SimpleGraph.edge z.2.1 e.1.2

/-- Containment in this two-edge carrier is exactly its two adjacency conditions. -/
theorem mckayWormaldDSwitchingReverseY3DiagonalFirstDSupportedSecondSupportResidualMixedSourceSymmetricGraph_contains_iff
    {n d : ℕ}
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (S : SimpleGraph (Fin n))
    (hneq : e.2.1 ≠ e.2.2 ∧ z.2.1 ≠ e.1.2) :
    (∀ u v,
      (mckayWormaldDSwitchingReverseY3DiagonalFirstDSupportedSecondSupportResidualMixedSourceSymmetricGraph z e).Adj u v →
        S.Adj u v) ↔
      (S.Adj e.2.1 e.2.2 ∧ S.Adj z.2.1 e.1.2) := by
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
      dsimp [mckayWormaldDSwitchingReverseY3DiagonalFirstDSupportedSecondSupportResidualMixedSourceSymmetricGraph]
      left
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, hneq.1⟩
    have h2 : S.Adj z.2.1 e.1.2 := by
      apply h
      dsimp [mckayWormaldDSwitchingReverseY3DiagonalFirstDSupportedSecondSupportResidualMixedSourceSymmetricGraph]
      right
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, hneq.2⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    have h1' : ∀ u v, (SimpleGraph.edge e.2.1 e.2.2).Adj u v → S.Adj u v :=
      fun u v huv => htransport h1 huv
    have h2' : ∀ u v, (SimpleGraph.edge z.2.1 e.1.2).Adj u v → S.Adj u v :=
      fun u v huv => htransport h2 huv
    intro u v huv
    dsimp [mckayWormaldDSwitchingReverseY3DiagonalFirstDSupportedSecondSupportResidualMixedSourceSymmetricGraph]
      at huv
    exact hsup h1' h2' u v huv

/-- The complementary mixed-source residual-support summand is the indicator of its carrier. -/
theorem mckayWormaldDSwitchingReverseY3DiagonalFirstDSupportedSecondSupportResidualMixedSourceSymmetric_profile_indicator
    {n d : ℕ}
    (D S : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (heq : e.2.1 = e.1.1)
    (hne : e.1.2 ≠ e.2.2)
    (hneq : e.2.1 ≠ e.2.2 ∧ z.2.1 ≠ e.1.2)
    (hD :
      D.Adj e.1.1 e.1.2 ∧ ¬ D.Adj e.2.1 e.2.2 ∧
      D.Adj z.1.1 e.1.1 ∧ ¬ D.Adj z.2.1 e.1.2 ∧
      D.Adj z.2.1 e.2.2) :
    (if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e then
        w *
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2
      else 0) =
      (if ∀ u v,
          (mckayWormaldDSwitchingReverseY3DiagonalFirstDSupportedSecondSupportResidualMixedSourceSymmetricGraph z e).Adj u v →
            S.Adj u v then
        4 * w else 0) := by
  rcases hD with ⟨hDab, hDcd, hDza, hDzb, hDzd⟩
  have hprof1 :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 = 2 := by
    simp [mckayWormaldDSIncidenceTwoEndpointProfile, heq, hDza]
  have hprof2 :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2 =
        if S.Adj z.2.1 e.1.2 then 2 else 0 := by
    by_cases hb : S.Adj z.2.1 e.1.2
    · simp [mckayWormaldDSIncidenceTwoEndpointProfile, hne, hDzb, hDzd, hb]
    · simp [mckayWormaldDSIncidenceTwoEndpointProfile, hne, hDzb, hDzd, hb]
  have hsupp :
      mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e =
        S.Adj e.2.1 e.2.2 := by
    simp [mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported, hDab, hDcd]
  have hcarrier :
      (∀ u v,
        (mckayWormaldDSwitchingReverseY3DiagonalFirstDSupportedSecondSupportResidualMixedSourceSymmetricGraph z e).Adj u v →
          S.Adj u v) ↔
        (S.Adj e.2.1 e.2.2 ∧ S.Adj z.2.1 e.1.2) :=
    mckayWormaldDSwitchingReverseY3DiagonalFirstDSupportedSecondSupportResidualMixedSourceSymmetricGraph_contains_iff
      z e S hneq
  by_cases htwo : S.Adj e.2.1 e.2.2 ∧ S.Adj z.2.1 e.1.2
  · have hP : ∀ u v,
        (mckayWormaldDSwitchingReverseY3DiagonalFirstDSupportedSecondSupportResidualMixedSourceSymmetricGraph z e).Adj u v →
          S.Adj u v := hcarrier.mpr htwo
    rw [ite_eq_left hP, hsupp, hprof1, hprof2]
    simp [htwo, Nat.mul_comm]
    ring
  · have hP : ¬ (∀ u v,
        (mckayWormaldDSwitchingReverseY3DiagonalFirstDSupportedSecondSupportResidualMixedSourceSymmetricGraph z e).Adj u v →
          S.Adj u v) := by
      intro hP
      exact htwo (hcarrier.mp hP)
    rw [ite_eq_right hP, hsupp, hprof1, hprof2]
    by_cases hcd : S.Adj e.2.1 e.2.2 <;>
      by_cases hb : S.Adj z.2.1 e.1.2 <;>
        simp [hcd, hb] at htwo ⊢

/-- Summing the complementary mixed-source residual-support case gives its prescribed carrier. -/
theorem mckayWormaldDSwitchingReverseY3DiagonalFirstDSupportedSecondSupportResidualMixedSourceSymmetric_sum_eq_prescribedGraph_card
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (heq : e.2.1 = e.1.1)
    (hne : e.1.2 ≠ e.2.2)
    (hneq : e.2.1 ≠ e.2.2 ∧ z.2.1 ≠ e.1.2)
    (hD :
      D.Adj e.1.1 e.1.2 ∧ ¬ D.Adj e.2.1 e.2.2 ∧
      D.Adj z.1.1 e.1.1 ∧ ¬ D.Adj z.2.1 e.1.2 ∧
      D.Adj z.2.1 e.2.2) :
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
      if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S.1 e then
        w *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
      else 0) =
      4 * w * Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
          (mckayWormaldDSwitchingReverseY3DiagonalFirstDSupportedSecondSupportResidualMixedSourceSymmetricGraph z e)) := by
  let P : mckayWormaldCleanResidualGraph (d := d) D → Prop :=
    fun S => ∀ u v,
      (mckayWormaldDSwitchingReverseY3DiagonalFirstDSupportedSecondSupportResidualMixedSourceSymmetricGraph z e).Adj u v →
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
      exact mckayWormaldDSwitchingReverseY3DiagonalFirstDSupportedSecondSupportResidualMixedSourceSymmetric_profile_indicator
        D S.1 z e w heq hne hneq hD
    _ = 4 * w * Fintype.card
        {S : mckayWormaldCleanResidualGraph (d := d) D // P S} := by
      rw [Fintype.card_subtype]
      rw [Finset.sum_ite]
      simp [Nat.mul_comm]
    _ = 4 * w * Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
          (mckayWormaldDSwitchingReverseY3DiagonalFirstDSupportedSecondSupportResidualMixedSourceSymmetricGraph z e)) := by
      rfl

/-- The residual second support edge and both residual second-source links. -/
def mckayWormaldDSwitchingReverseY3DiagonalFirstDSupportedSecondSupportResidualBothSourceResidualGraph
    {n d : ℕ}
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n)) : SimpleGraph (Fin n) :=
  (SimpleGraph.edge e.2.1 e.2.2 ⊔ SimpleGraph.edge z.2.1 e.1.2) ⊔
    SimpleGraph.edge z.2.1 e.2.2

/-- Containment in the three residual links is exactly their three adjacency conditions. -/
theorem mckayWormaldDSwitchingReverseY3DiagonalFirstDSupportedSecondSupportResidualBothSourceResidualGraph_contains_iff
    {n d : ℕ}
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (S : SimpleGraph (Fin n))
    (hneq : e.2.1 ≠ e.2.2 ∧ z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2) :
    (∀ u v,
      (mckayWormaldDSwitchingReverseY3DiagonalFirstDSupportedSecondSupportResidualBothSourceResidualGraph z e).Adj u v →
        S.Adj u v) ↔
      (S.Adj e.2.1 e.2.2 ∧ S.Adj z.2.1 e.1.2 ∧ S.Adj z.2.1 e.2.2) := by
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
      dsimp [mckayWormaldDSwitchingReverseY3DiagonalFirstDSupportedSecondSupportResidualBothSourceResidualGraph]
      left
      left
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, hneq.1⟩
    have h2 : S.Adj z.2.1 e.1.2 := by
      apply h
      dsimp [mckayWormaldDSwitchingReverseY3DiagonalFirstDSupportedSecondSupportResidualBothSourceResidualGraph]
      left
      right
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, hneq.2.1⟩
    have h3 : S.Adj z.2.1 e.2.2 := by
      apply h
      dsimp [mckayWormaldDSwitchingReverseY3DiagonalFirstDSupportedSecondSupportResidualBothSourceResidualGraph]
      right
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, hneq.2.2⟩
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    have h1' : ∀ u v, (SimpleGraph.edge e.2.1 e.2.2).Adj u v → S.Adj u v :=
      fun u v huv => htransport h1 huv
    have h2' : ∀ u v, (SimpleGraph.edge z.2.1 e.1.2).Adj u v → S.Adj u v :=
      fun u v huv => htransport h2 huv
    have h3' : ∀ u v, (SimpleGraph.edge z.2.1 e.2.2).Adj u v → S.Adj u v :=
      fun u v huv => htransport h3 huv
    have h12 : ∀ u v,
        (SimpleGraph.edge e.2.1 e.2.2 ⊔ SimpleGraph.edge z.2.1 e.1.2).Adj u v →
          S.Adj u v := hsup h1' h2'
    intro u v huv
    dsimp [mckayWormaldDSwitchingReverseY3DiagonalFirstDSupportedSecondSupportResidualBothSourceResidualGraph]
      at huv
    exact hsup h12 h3' u v huv

/-- The both-source-residual residual-support summand is the indicator of its three-edge carrier. -/
theorem mckayWormaldDSwitchingReverseY3DiagonalFirstDSupportedSecondSupportResidualBothSourceResidual_profile_indicator
    {n d : ℕ}
    (D S : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (heq : e.2.1 = e.1.1)
    (hne : e.1.2 ≠ e.2.2)
    (hneq : e.2.1 ≠ e.2.2 ∧ z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2)
    (hD :
      D.Adj e.1.1 e.1.2 ∧ ¬ D.Adj e.2.1 e.2.2 ∧
      D.Adj z.1.1 e.1.1 ∧ ¬ D.Adj z.2.1 e.1.2 ∧
      ¬ D.Adj z.2.1 e.2.2) :
    (if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e then
        w *
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2
      else 0) =
      (if ∀ u v,
          (mckayWormaldDSwitchingReverseY3DiagonalFirstDSupportedSecondSupportResidualBothSourceResidualGraph z e).Adj u v →
            S.Adj u v then
        2 * w else 0) := by
  rcases hD with ⟨hDab, hDcd, hDza, hDzb, hDzd⟩
  have hprof1 :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 = 2 := by
    simp [mckayWormaldDSIncidenceTwoEndpointProfile, heq, hDza]
  have hprof2 :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2 =
        if S.Adj z.2.1 e.1.2 ∧ S.Adj z.2.1 e.2.2 then 1 else 0 := by
    by_cases hb : S.Adj z.2.1 e.1.2 <;>
      by_cases hd : S.Adj z.2.1 e.2.2 <;>
        simp [mckayWormaldDSIncidenceTwoEndpointProfile, hne, hDzb, hDzd, hb, hd]
  have hsupp :
      mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e =
        S.Adj e.2.1 e.2.2 := by
    simp [mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported, hDab, hDcd]
  have hcarrier :
      (∀ u v,
        (mckayWormaldDSwitchingReverseY3DiagonalFirstDSupportedSecondSupportResidualBothSourceResidualGraph z e).Adj u v →
          S.Adj u v) ↔
        (S.Adj e.2.1 e.2.2 ∧ S.Adj z.2.1 e.1.2 ∧ S.Adj z.2.1 e.2.2) :=
    mckayWormaldDSwitchingReverseY3DiagonalFirstDSupportedSecondSupportResidualBothSourceResidualGraph_contains_iff
      z e S hneq
  by_cases hthree : S.Adj e.2.1 e.2.2 ∧ S.Adj z.2.1 e.1.2 ∧ S.Adj z.2.1 e.2.2
  · have hP : ∀ u v,
        (mckayWormaldDSwitchingReverseY3DiagonalFirstDSupportedSecondSupportResidualBothSourceResidualGraph z e).Adj u v →
          S.Adj u v := hcarrier.mpr hthree
    rw [ite_eq_left hP, hsupp, hprof1, hprof2]
    simp [hthree, Nat.mul_comm]
  · have hP : ¬ (∀ u v,
        (mckayWormaldDSwitchingReverseY3DiagonalFirstDSupportedSecondSupportResidualBothSourceResidualGraph z e).Adj u v →
          S.Adj u v) := by
      intro hP
      exact hthree (hcarrier.mp hP)
    rw [ite_eq_right hP, hsupp, hprof1, hprof2]
    by_cases hcd : S.Adj e.2.1 e.2.2 <;>
      by_cases hb : S.Adj z.2.1 e.1.2 <;>
        by_cases hd : S.Adj z.2.1 e.2.2 <;>
          simp [hcd, hb, hd] at hthree ⊢

/-- Summing the both-source-residual residual-support case gives its prescribed carrier. -/
theorem mckayWormaldDSwitchingReverseY3DiagonalFirstDSupportedSecondSupportResidualBothSourceResidual_sum_eq_prescribedGraph_card
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (heq : e.2.1 = e.1.1)
    (hne : e.1.2 ≠ e.2.2)
    (hneq : e.2.1 ≠ e.2.2 ∧ z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2)
    (hD :
      D.Adj e.1.1 e.1.2 ∧ ¬ D.Adj e.2.1 e.2.2 ∧
      D.Adj z.1.1 e.1.1 ∧ ¬ D.Adj z.2.1 e.1.2 ∧
      ¬ D.Adj z.2.1 e.2.2) :
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
      if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S.1 e then
        w *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
      else 0) =
      2 * w * Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
          (mckayWormaldDSwitchingReverseY3DiagonalFirstDSupportedSecondSupportResidualBothSourceResidualGraph z e)) := by
  let P : mckayWormaldCleanResidualGraph (d := d) D → Prop :=
    fun S => ∀ u v,
      (mckayWormaldDSwitchingReverseY3DiagonalFirstDSupportedSecondSupportResidualBothSourceResidualGraph z e).Adj u v →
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
      exact mckayWormaldDSwitchingReverseY3DiagonalFirstDSupportedSecondSupportResidualBothSourceResidual_profile_indicator
        D S.1 z e w heq hne hneq hD
    _ = 2 * w * Fintype.card
        {S : mckayWormaldCleanResidualGraph (d := d) D // P S} := by
      rw [Fintype.card_subtype]
      rw [Finset.sum_ite]
      simp [Nat.mul_comm]
    _ = 2 * w * Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
          (mckayWormaldDSwitchingReverseY3DiagonalFirstDSupportedSecondSupportResidualBothSourceResidualGraph z e)) := by
      rfl

/-- The two residual support links when both source links are supplied by `D`. -/
def mckayWormaldDSwitchingReverseY3DiagonalBothSupportResidualGraph
    {n : ℕ}
    (e : (Fin n × Fin n) × (Fin n × Fin n)) : SimpleGraph (Fin n) :=
  SimpleGraph.edge e.1.1 e.1.2 ⊔ SimpleGraph.edge e.2.1 e.2.2

/-- Containment in the two residual support links is exactly their two adjacency conditions. -/
theorem mckayWormaldDSwitchingReverseY3DiagonalBothSupportResidualGraph_contains_iff
    {n : ℕ}
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (S : SimpleGraph (Fin n))
    (hneq : e.1.1 ≠ e.1.2 ∧ e.2.1 ≠ e.2.2) :
    (∀ u v,
      (mckayWormaldDSwitchingReverseY3DiagonalBothSupportResidualGraph e).Adj u v →
        S.Adj u v) ↔
      (S.Adj e.1.1 e.1.2 ∧ S.Adj e.2.1 e.2.2) := by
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
  have hsup {A B : SimpleGraph (Fin n)}
      (hA : ∀ u v, A.Adj u v → S.Adj u v)
      (hB : ∀ u v, B.Adj u v → S.Adj u v) :
      ∀ u v, (A ⊔ B).Adj u v → S.Adj u v := by
    intro u v huv
    rw [SimpleGraph.sup_adj] at huv
    exact huv.elim (hA u v) (hB u v)
  constructor
  · intro h
    have h1 : S.Adj e.1.1 e.1.2 := by
      apply h
      dsimp [mckayWormaldDSwitchingReverseY3DiagonalBothSupportResidualGraph]
      left
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, hneq.1⟩
    have h2 : S.Adj e.2.1 e.2.2 := by
      apply h
      dsimp [mckayWormaldDSwitchingReverseY3DiagonalBothSupportResidualGraph]
      right
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, hneq.2⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    have h1' : ∀ u v, (SimpleGraph.edge e.1.1 e.1.2).Adj u v → S.Adj u v :=
      fun u v huv => htransport h1 huv
    have h2' : ∀ u v, (SimpleGraph.edge e.2.1 e.2.2).Adj u v → S.Adj u v :=
      fun u v huv => htransport h2 huv
    intro u v huv
    dsimp [mckayWormaldDSwitchingReverseY3DiagonalBothSupportResidualGraph] at huv
    exact hsup h1' h2' u v huv

/-- The both-support-residual, D-source summand is the indicator of its support carrier. -/
theorem mckayWormaldDSwitchingReverseY3DiagonalBothSupportResidual_profile_indicator
    {n d : ℕ}
    (D S : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (heq : e.2.1 = e.1.1)
    (hne : e.1.2 ≠ e.2.2)
    (hneq : e.1.1 ≠ e.1.2 ∧ e.2.1 ≠ e.2.2)
    (hD :
      ¬ D.Adj e.1.1 e.1.2 ∧ ¬ D.Adj e.2.1 e.2.2 ∧
      D.Adj z.1.1 e.1.1 ∧ D.Adj z.2.1 e.1.2 ∧
      D.Adj z.2.1 e.2.2) :
    (if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e then
        w *
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2
      else 0) =
      (if ∀ u v,
          (mckayWormaldDSwitchingReverseY3DiagonalBothSupportResidualGraph e).Adj u v →
            S.Adj u v then
        8 * w else 0) := by
  rcases hD with ⟨hDab, hDcd, hDza, hDzb, hDzd⟩
  have hprof1 :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 = 2 := by
    simp [mckayWormaldDSIncidenceTwoEndpointProfile, heq, hDza]
  have hprof2 :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2 = 4 := by
    simp [mckayWormaldDSIncidenceTwoEndpointProfile, hne, hDzb, hDzd]
  have hsupp :
      mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e =
        (S.Adj e.1.1 e.1.2 ∧ S.Adj e.2.1 e.2.2) := by
    simp [mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported, hDab, hDcd]
  have hcarrier :
      (∀ u v,
        (mckayWormaldDSwitchingReverseY3DiagonalBothSupportResidualGraph e).Adj u v →
          S.Adj u v) ↔
        (S.Adj e.1.1 e.1.2 ∧ S.Adj e.2.1 e.2.2) :=
    mckayWormaldDSwitchingReverseY3DiagonalBothSupportResidualGraph_contains_iff e S hneq
  by_cases htwo : S.Adj e.1.1 e.1.2 ∧ S.Adj e.2.1 e.2.2
  · have hP : ∀ u v,
        (mckayWormaldDSwitchingReverseY3DiagonalBothSupportResidualGraph e).Adj u v →
          S.Adj u v := hcarrier.mpr htwo
    rw [ite_eq_left hP, hsupp, hprof1, hprof2]
    simp [htwo, Nat.mul_comm]
    ring
  · have hP : ¬ (∀ u v,
        (mckayWormaldDSwitchingReverseY3DiagonalBothSupportResidualGraph e).Adj u v →
          S.Adj u v) := by
      intro hP
      exact htwo (hcarrier.mp hP)
    rw [ite_eq_right hP, hsupp, hprof1, hprof2]
    by_cases hab : S.Adj e.1.1 e.1.2 <;>
      by_cases hcd : S.Adj e.2.1 e.2.2 <;>
        simp [hab, hcd] at htwo ⊢

/-- Summing the both-support-residual, D-source case gives its prescribed carrier. -/
theorem mckayWormaldDSwitchingReverseY3DiagonalBothSupportResidual_sum_eq_prescribedGraph_card
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (heq : e.2.1 = e.1.1)
    (hne : e.1.2 ≠ e.2.2)
    (hneq : e.1.1 ≠ e.1.2 ∧ e.2.1 ≠ e.2.2)
    (hD :
      ¬ D.Adj e.1.1 e.1.2 ∧ ¬ D.Adj e.2.1 e.2.2 ∧
      D.Adj z.1.1 e.1.1 ∧ D.Adj z.2.1 e.1.2 ∧
      D.Adj z.2.1 e.2.2) :
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
      if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S.1 e then
        w *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
      else 0) =
      8 * w * Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
          (mckayWormaldDSwitchingReverseY3DiagonalBothSupportResidualGraph e)) := by
  let P : mckayWormaldCleanResidualGraph (d := d) D → Prop :=
    fun S => ∀ u v,
      (mckayWormaldDSwitchingReverseY3DiagonalBothSupportResidualGraph e).Adj u v →
        S.1.Adj u v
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
      exact mckayWormaldDSwitchingReverseY3DiagonalBothSupportResidual_profile_indicator
        D S.1 z e w heq hne hneq hD
    _ = 8 * w * Fintype.card
        {S : mckayWormaldCleanResidualGraph (d := d) D // P S} := by
      rw [Fintype.card_subtype]
      rw [Finset.sum_ite]
      simp [Nat.mul_comm]
    _ = 8 * w * Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
          (mckayWormaldDSwitchingReverseY3DiagonalBothSupportResidualGraph e)) := by
      rfl

/-- The two residual support links and the residual second-source link. -/
def mckayWormaldDSwitchingReverseY3DiagonalBothSupportResidualMixedSourceGraph
    {n d : ℕ}
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n)) : SimpleGraph (Fin n) :=
  (SimpleGraph.edge e.1.1 e.1.2 ⊔ SimpleGraph.edge e.2.1 e.2.2) ⊔
    SimpleGraph.edge z.2.1 e.2.2

/-- Containment in the three residual links is exactly their three adjacency conditions. -/
theorem mckayWormaldDSwitchingReverseY3DiagonalBothSupportResidualMixedSourceGraph_contains_iff
    {n d : ℕ}
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (S : SimpleGraph (Fin n))
    (hneq : e.1.1 ≠ e.1.2 ∧ e.2.1 ≠ e.2.2 ∧ z.2.1 ≠ e.2.2) :
    (∀ u v,
      (mckayWormaldDSwitchingReverseY3DiagonalBothSupportResidualMixedSourceGraph z e).Adj u v →
        S.Adj u v) ↔
      (S.Adj e.1.1 e.1.2 ∧ S.Adj e.2.1 e.2.2 ∧ S.Adj z.2.1 e.2.2) := by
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
      dsimp [mckayWormaldDSwitchingReverseY3DiagonalBothSupportResidualMixedSourceGraph]
      left
      left
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, hneq.1⟩
    have h2 : S.Adj e.2.1 e.2.2 := by
      apply h
      dsimp [mckayWormaldDSwitchingReverseY3DiagonalBothSupportResidualMixedSourceGraph]
      left
      right
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, hneq.2.1⟩
    have h3 : S.Adj z.2.1 e.2.2 := by
      apply h
      dsimp [mckayWormaldDSwitchingReverseY3DiagonalBothSupportResidualMixedSourceGraph]
      right
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, hneq.2.2⟩
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    have h1' : ∀ u v, (SimpleGraph.edge e.1.1 e.1.2).Adj u v → S.Adj u v :=
      fun u v huv => htransport h1 huv
    have h2' : ∀ u v, (SimpleGraph.edge e.2.1 e.2.2).Adj u v → S.Adj u v :=
      fun u v huv => htransport h2 huv
    have h3' : ∀ u v, (SimpleGraph.edge z.2.1 e.2.2).Adj u v → S.Adj u v :=
      fun u v huv => htransport h3 huv
    have h12 : ∀ u v,
        (SimpleGraph.edge e.1.1 e.1.2 ⊔ SimpleGraph.edge e.2.1 e.2.2).Adj u v →
          S.Adj u v := hsup h1' h2'
    intro u v huv
    dsimp [mckayWormaldDSwitchingReverseY3DiagonalBothSupportResidualMixedSourceGraph] at huv
    exact hsup h12 h3' u v huv

/-- The mixed-source both-support-residual summand is the indicator of its three-edge carrier. -/
theorem mckayWormaldDSwitchingReverseY3DiagonalBothSupportResidualMixedSource_profile_indicator
    {n d : ℕ}
    (D S : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (heq : e.2.1 = e.1.1)
    (hne : e.1.2 ≠ e.2.2)
    (hneq : e.1.1 ≠ e.1.2 ∧ e.2.1 ≠ e.2.2 ∧ z.2.1 ≠ e.2.2)
    (hD :
      ¬ D.Adj e.1.1 e.1.2 ∧ ¬ D.Adj e.2.1 e.2.2 ∧
      D.Adj z.1.1 e.1.1 ∧ D.Adj z.2.1 e.1.2 ∧
      ¬ D.Adj z.2.1 e.2.2) :
    (if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e then
        w *
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2
      else 0) =
      (if ∀ u v,
          (mckayWormaldDSwitchingReverseY3DiagonalBothSupportResidualMixedSourceGraph z e).Adj u v →
            S.Adj u v then
        4 * w else 0) := by
  rcases hD with ⟨hDab, hDcd, hDza, hDzb, hDzd⟩
  have hprof1 :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 = 2 := by
    simp [mckayWormaldDSIncidenceTwoEndpointProfile, heq, hDza]
  have hprof2 :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2 =
        if S.Adj z.2.1 e.2.2 then 2 else 0 := by
    by_cases hd : S.Adj z.2.1 e.2.2
    · simp [mckayWormaldDSIncidenceTwoEndpointProfile, hne, hDzb, hDzd, hd]
    · simp [mckayWormaldDSIncidenceTwoEndpointProfile, hne, hDzb, hDzd, hd]
  have hsupp :
      mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e =
        (S.Adj e.1.1 e.1.2 ∧ S.Adj e.2.1 e.2.2) := by
    simp [mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported, hDab, hDcd]
  have hcarrier :
      (∀ u v,
        (mckayWormaldDSwitchingReverseY3DiagonalBothSupportResidualMixedSourceGraph z e).Adj u v →
          S.Adj u v) ↔
        (S.Adj e.1.1 e.1.2 ∧ S.Adj e.2.1 e.2.2 ∧ S.Adj z.2.1 e.2.2) :=
    mckayWormaldDSwitchingReverseY3DiagonalBothSupportResidualMixedSourceGraph_contains_iff
      z e S hneq
  by_cases hthree : S.Adj e.1.1 e.1.2 ∧ S.Adj e.2.1 e.2.2 ∧ S.Adj z.2.1 e.2.2
  · have hP : ∀ u v,
        (mckayWormaldDSwitchingReverseY3DiagonalBothSupportResidualMixedSourceGraph z e).Adj u v →
          S.Adj u v := hcarrier.mpr hthree
    rw [ite_eq_left hP, hsupp, hprof1, hprof2]
    simp [hthree, Nat.mul_comm]
    ring
  · have hP : ¬ (∀ u v,
        (mckayWormaldDSwitchingReverseY3DiagonalBothSupportResidualMixedSourceGraph z e).Adj u v →
          S.Adj u v) := by
      intro hP
      exact hthree (hcarrier.mp hP)
    rw [ite_eq_right hP, hsupp, hprof1, hprof2]
    by_cases hab : S.Adj e.1.1 e.1.2 <;>
      by_cases hcd : S.Adj e.2.1 e.2.2 <;>
        by_cases hd : S.Adj z.2.1 e.2.2 <;>
          simp [hab, hcd, hd] at hthree ⊢

/-- Summing the mixed-source both-support-residual case gives its prescribed carrier. -/
theorem mckayWormaldDSwitchingReverseY3DiagonalBothSupportResidualMixedSource_sum_eq_prescribedGraph_card
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (heq : e.2.1 = e.1.1)
    (hne : e.1.2 ≠ e.2.2)
    (hneq : e.1.1 ≠ e.1.2 ∧ e.2.1 ≠ e.2.2 ∧ z.2.1 ≠ e.2.2)
    (hD :
      ¬ D.Adj e.1.1 e.1.2 ∧ ¬ D.Adj e.2.1 e.2.2 ∧
      D.Adj z.1.1 e.1.1 ∧ D.Adj z.2.1 e.1.2 ∧
      ¬ D.Adj z.2.1 e.2.2) :
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
      if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S.1 e then
        w *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
      else 0) =
      4 * w * Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
          (mckayWormaldDSwitchingReverseY3DiagonalBothSupportResidualMixedSourceGraph z e)) := by
  let P : mckayWormaldCleanResidualGraph (d := d) D → Prop :=
    fun S => ∀ u v,
      (mckayWormaldDSwitchingReverseY3DiagonalBothSupportResidualMixedSourceGraph z e).Adj u v →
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
      exact mckayWormaldDSwitchingReverseY3DiagonalBothSupportResidualMixedSource_profile_indicator
        D S.1 z e w heq hne hneq hD
    _ = 4 * w * Fintype.card
        {S : mckayWormaldCleanResidualGraph (d := d) D // P S} := by
      rw [Fintype.card_subtype]
      rw [Finset.sum_ite]
      simp [Nat.mul_comm]
    _ = 4 * w * Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
          (mckayWormaldDSwitchingReverseY3DiagonalBothSupportResidualMixedSourceGraph z e)) := by
      rfl

/-- The two residual support links and the other residual second-source link. -/
def mckayWormaldDSwitchingReverseY3DiagonalBothSupportResidualMixedSourceSymmetricGraph
    {n d : ℕ}
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n)) : SimpleGraph (Fin n) :=
  (SimpleGraph.edge e.1.1 e.1.2 ⊔ SimpleGraph.edge e.2.1 e.2.2) ⊔
    SimpleGraph.edge z.2.1 e.1.2

/-- Containment in this three-edge carrier is exactly its three adjacency conditions. -/
theorem mckayWormaldDSwitchingReverseY3DiagonalBothSupportResidualMixedSourceSymmetricGraph_contains_iff
    {n d : ℕ}
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (S : SimpleGraph (Fin n))
    (hneq : e.1.1 ≠ e.1.2 ∧ e.2.1 ≠ e.2.2 ∧ z.2.1 ≠ e.1.2) :
    (∀ u v,
      (mckayWormaldDSwitchingReverseY3DiagonalBothSupportResidualMixedSourceSymmetricGraph z e).Adj u v →
        S.Adj u v) ↔
      (S.Adj e.1.1 e.1.2 ∧ S.Adj e.2.1 e.2.2 ∧ S.Adj z.2.1 e.1.2) := by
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
      dsimp [mckayWormaldDSwitchingReverseY3DiagonalBothSupportResidualMixedSourceSymmetricGraph]
      left
      left
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, hneq.1⟩
    have h2 : S.Adj e.2.1 e.2.2 := by
      apply h
      dsimp [mckayWormaldDSwitchingReverseY3DiagonalBothSupportResidualMixedSourceSymmetricGraph]
      left
      right
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, hneq.2.1⟩
    have h3 : S.Adj z.2.1 e.1.2 := by
      apply h
      dsimp [mckayWormaldDSwitchingReverseY3DiagonalBothSupportResidualMixedSourceSymmetricGraph]
      right
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, hneq.2.2⟩
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    have h1' : ∀ u v, (SimpleGraph.edge e.1.1 e.1.2).Adj u v → S.Adj u v :=
      fun u v huv => htransport h1 huv
    have h2' : ∀ u v, (SimpleGraph.edge e.2.1 e.2.2).Adj u v → S.Adj u v :=
      fun u v huv => htransport h2 huv
    have h3' : ∀ u v, (SimpleGraph.edge z.2.1 e.1.2).Adj u v → S.Adj u v :=
      fun u v huv => htransport h3 huv
    have h12 : ∀ u v,
        (SimpleGraph.edge e.1.1 e.1.2 ⊔ SimpleGraph.edge e.2.1 e.2.2).Adj u v →
          S.Adj u v := hsup h1' h2'
    intro u v huv
    dsimp [mckayWormaldDSwitchingReverseY3DiagonalBothSupportResidualMixedSourceSymmetricGraph]
      at huv
    exact hsup h12 h3' u v huv

/-- The complementary mixed-source both-support-residual summand is the indicator of its carrier. -/
theorem mckayWormaldDSwitchingReverseY3DiagonalBothSupportResidualMixedSourceSymmetric_profile_indicator
    {n d : ℕ}
    (D S : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (heq : e.2.1 = e.1.1)
    (hne : e.1.2 ≠ e.2.2)
    (hneq : e.1.1 ≠ e.1.2 ∧ e.2.1 ≠ e.2.2 ∧ z.2.1 ≠ e.1.2)
    (hD :
      ¬ D.Adj e.1.1 e.1.2 ∧ ¬ D.Adj e.2.1 e.2.2 ∧
      D.Adj z.1.1 e.1.1 ∧ ¬ D.Adj z.2.1 e.1.2 ∧
      D.Adj z.2.1 e.2.2) :
    (if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e then
        w *
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2
      else 0) =
      (if ∀ u v,
          (mckayWormaldDSwitchingReverseY3DiagonalBothSupportResidualMixedSourceSymmetricGraph z e).Adj u v →
            S.Adj u v then
        4 * w else 0) := by
  rcases hD with ⟨hDab, hDcd, hDza, hDzb, hDzd⟩
  have hprof1 :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 = 2 := by
    simp [mckayWormaldDSIncidenceTwoEndpointProfile, heq, hDza]
  have hprof2 :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2 =
        if S.Adj z.2.1 e.1.2 then 2 else 0 := by
    by_cases hb : S.Adj z.2.1 e.1.2
    · simp [mckayWormaldDSIncidenceTwoEndpointProfile, hne, hDzb, hDzd, hb]
    · simp [mckayWormaldDSIncidenceTwoEndpointProfile, hne, hDzb, hDzd, hb]
  have hsupp :
      mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e =
        (S.Adj e.1.1 e.1.2 ∧ S.Adj e.2.1 e.2.2) := by
    simp [mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported, hDab, hDcd]
  have hcarrier :
      (∀ u v,
        (mckayWormaldDSwitchingReverseY3DiagonalBothSupportResidualMixedSourceSymmetricGraph z e).Adj u v →
          S.Adj u v) ↔
        (S.Adj e.1.1 e.1.2 ∧ S.Adj e.2.1 e.2.2 ∧ S.Adj z.2.1 e.1.2) :=
    mckayWormaldDSwitchingReverseY3DiagonalBothSupportResidualMixedSourceSymmetricGraph_contains_iff
      z e S hneq
  by_cases hthree : S.Adj e.1.1 e.1.2 ∧ S.Adj e.2.1 e.2.2 ∧ S.Adj z.2.1 e.1.2
  · have hP : ∀ u v,
        (mckayWormaldDSwitchingReverseY3DiagonalBothSupportResidualMixedSourceSymmetricGraph z e).Adj u v →
          S.Adj u v := hcarrier.mpr hthree
    rw [ite_eq_left hP, hsupp, hprof1, hprof2]
    simp [hthree, Nat.mul_comm]
    ring
  · have hP : ¬ (∀ u v,
        (mckayWormaldDSwitchingReverseY3DiagonalBothSupportResidualMixedSourceSymmetricGraph z e).Adj u v →
          S.Adj u v) := by
      intro hP
      exact hthree (hcarrier.mp hP)
    rw [ite_eq_right hP, hsupp, hprof1, hprof2]
    by_cases hab : S.Adj e.1.1 e.1.2 <;>
      by_cases hcd : S.Adj e.2.1 e.2.2 <;>
        by_cases hb : S.Adj z.2.1 e.1.2 <;>
          simp [hab, hcd, hb] at hthree ⊢

/-- Summing the complementary mixed-source both-support-residual case gives its carrier. -/
theorem mckayWormaldDSwitchingReverseY3DiagonalBothSupportResidualMixedSourceSymmetric_sum_eq_prescribedGraph_card
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (heq : e.2.1 = e.1.1)
    (hne : e.1.2 ≠ e.2.2)
    (hneq : e.1.1 ≠ e.1.2 ∧ e.2.1 ≠ e.2.2 ∧ z.2.1 ≠ e.1.2)
    (hD :
      ¬ D.Adj e.1.1 e.1.2 ∧ ¬ D.Adj e.2.1 e.2.2 ∧
      D.Adj z.1.1 e.1.1 ∧ ¬ D.Adj z.2.1 e.1.2 ∧
      D.Adj z.2.1 e.2.2) :
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
      if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S.1 e then
        w *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
      else 0) =
      4 * w * Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
          (mckayWormaldDSwitchingReverseY3DiagonalBothSupportResidualMixedSourceSymmetricGraph z e)) := by
  let P : mckayWormaldCleanResidualGraph (d := d) D → Prop :=
    fun S => ∀ u v,
      (mckayWormaldDSwitchingReverseY3DiagonalBothSupportResidualMixedSourceSymmetricGraph z e).Adj u v →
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
      exact mckayWormaldDSwitchingReverseY3DiagonalBothSupportResidualMixedSourceSymmetric_profile_indicator
        D S.1 z e w heq hne hneq hD
    _ = 4 * w * Fintype.card
        {S : mckayWormaldCleanResidualGraph (d := d) D // P S} := by
      rw [Fintype.card_subtype]
      rw [Finset.sum_ite]
      simp [Nat.mul_comm]
    _ = 4 * w * Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
          (mckayWormaldDSwitchingReverseY3DiagonalBothSupportResidualMixedSourceSymmetricGraph z e)) := by
      rfl

/-- The two residual support links and both residual second-source links. -/
def mckayWormaldDSwitchingReverseY3DiagonalBothSupportResidualBothSourceResidualGraph
    {n d : ℕ}
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n)) : SimpleGraph (Fin n) :=
  ((SimpleGraph.edge e.1.1 e.1.2 ⊔ SimpleGraph.edge e.2.1 e.2.2) ⊔
      SimpleGraph.edge z.2.1 e.1.2) ⊔
    SimpleGraph.edge z.2.1 e.2.2

/-- Containment in this four-edge carrier is exactly its four adjacency conditions. -/
theorem mckayWormaldDSwitchingReverseY3DiagonalBothSupportResidualBothSourceResidualGraph_contains_iff
    {n d : ℕ}
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (S : SimpleGraph (Fin n))
    (hneq : e.1.1 ≠ e.1.2 ∧ e.2.1 ≠ e.2.2 ∧
      z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2) :
    (∀ u v,
      (mckayWormaldDSwitchingReverseY3DiagonalBothSupportResidualBothSourceResidualGraph z e).Adj u v →
        S.Adj u v) ↔
      (S.Adj e.1.1 e.1.2 ∧ S.Adj e.2.1 e.2.2 ∧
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
    have h1 : S.Adj e.1.1 e.1.2 := by
      apply h
      dsimp [mckayWormaldDSwitchingReverseY3DiagonalBothSupportResidualBothSourceResidualGraph]
      left
      left
      left
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, hneq.1⟩
    have h2 : S.Adj e.2.1 e.2.2 := by
      apply h
      dsimp [mckayWormaldDSwitchingReverseY3DiagonalBothSupportResidualBothSourceResidualGraph]
      left
      left
      right
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, hneq.2.1⟩
    have h3 : S.Adj z.2.1 e.1.2 := by
      apply h
      dsimp [mckayWormaldDSwitchingReverseY3DiagonalBothSupportResidualBothSourceResidualGraph]
      left
      right
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, hneq.2.2.1⟩
    have h4 : S.Adj z.2.1 e.2.2 := by
      apply h
      dsimp [mckayWormaldDSwitchingReverseY3DiagonalBothSupportResidualBothSourceResidualGraph]
      right
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, hneq.2.2.2⟩
    exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    have h1' : ∀ u v, (SimpleGraph.edge e.1.1 e.1.2).Adj u v → S.Adj u v :=
      fun u v huv => htransport h1 huv
    have h2' : ∀ u v, (SimpleGraph.edge e.2.1 e.2.2).Adj u v → S.Adj u v :=
      fun u v huv => htransport h2 huv
    have h3' : ∀ u v, (SimpleGraph.edge z.2.1 e.1.2).Adj u v → S.Adj u v :=
      fun u v huv => htransport h3 huv
    have h4' : ∀ u v, (SimpleGraph.edge z.2.1 e.2.2).Adj u v → S.Adj u v :=
      fun u v huv => htransport h4 huv
    have h12 : ∀ u v,
        (SimpleGraph.edge e.1.1 e.1.2 ⊔ SimpleGraph.edge e.2.1 e.2.2).Adj u v →
          S.Adj u v := hsup h1' h2'
    have h123 : ∀ u v,
        ((SimpleGraph.edge e.1.1 e.1.2 ⊔ SimpleGraph.edge e.2.1 e.2.2) ⊔
          SimpleGraph.edge z.2.1 e.1.2).Adj u v → S.Adj u v :=
      hsup h12 h3'
    intro u v huv
    dsimp [mckayWormaldDSwitchingReverseY3DiagonalBothSupportResidualBothSourceResidualGraph]
      at huv
    exact hsup h123 h4' u v huv

/-- The both-residual-source both-support-residual summand is the indicator of its four-edge
carrier. -/
theorem mckayWormaldDSwitchingReverseY3DiagonalBothSupportResidualBothSourceResidual_profile_indicator
    {n d : ℕ}
    (D S : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (heq : e.2.1 = e.1.1)
    (hne : e.1.2 ≠ e.2.2)
    (hneq : e.1.1 ≠ e.1.2 ∧ e.2.1 ≠ e.2.2 ∧
      z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2)
    (hD :
      ¬ D.Adj e.1.1 e.1.2 ∧ ¬ D.Adj e.2.1 e.2.2 ∧
      D.Adj z.1.1 e.1.1 ∧ ¬ D.Adj z.2.1 e.1.2 ∧
      ¬ D.Adj z.2.1 e.2.2) :
    (if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e then
        w *
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2
      else 0) =
      (if ∀ u v,
          (mckayWormaldDSwitchingReverseY3DiagonalBothSupportResidualBothSourceResidualGraph z e).Adj u v →
            S.Adj u v then
        2 * w else 0) := by
  rcases hD with ⟨hDab, hDcd, hDza, hDzb, hDzd⟩
  have hprof1 :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 = 2 := by
    simp [mckayWormaldDSIncidenceTwoEndpointProfile, heq, hDza]
  have hprof2 :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2 =
        (if S.Adj z.2.1 e.1.2 then 1 else 0) *
          (if S.Adj z.2.1 e.2.2 then 1 else 0) := by
    by_cases hb : S.Adj z.2.1 e.1.2
    · by_cases hd : S.Adj z.2.1 e.2.2
      · simp [mckayWormaldDSIncidenceTwoEndpointProfile, hne, hDzb, hDzd, hb, hd]
      · simp [mckayWormaldDSIncidenceTwoEndpointProfile, hne, hDzb, hDzd, hb, hd]
    · by_cases hd : S.Adj z.2.1 e.2.2
      · simp [mckayWormaldDSIncidenceTwoEndpointProfile, hne, hDzb, hDzd, hb, hd]
      · simp [mckayWormaldDSIncidenceTwoEndpointProfile, hne, hDzb, hDzd, hb, hd]
  have hsupp :
      mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e =
        (S.Adj e.1.1 e.1.2 ∧ S.Adj e.2.1 e.2.2) := by
    simp [mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported, hDab, hDcd]
  have hcarrier :
      (∀ u v,
        (mckayWormaldDSwitchingReverseY3DiagonalBothSupportResidualBothSourceResidualGraph z e).Adj u v →
          S.Adj u v) ↔
        (S.Adj e.1.1 e.1.2 ∧ S.Adj e.2.1 e.2.2 ∧
          S.Adj z.2.1 e.1.2 ∧ S.Adj z.2.1 e.2.2) :=
    mckayWormaldDSwitchingReverseY3DiagonalBothSupportResidualBothSourceResidualGraph_contains_iff
      z e S hneq
  by_cases hfour :
      S.Adj e.1.1 e.1.2 ∧ S.Adj e.2.1 e.2.2 ∧
        S.Adj z.2.1 e.1.2 ∧ S.Adj z.2.1 e.2.2
  · have hP : ∀ u v,
        (mckayWormaldDSwitchingReverseY3DiagonalBothSupportResidualBothSourceResidualGraph z e).Adj u v →
          S.Adj u v := hcarrier.mpr hfour
    rw [ite_eq_left hP, hsupp, hprof1, hprof2]
    simp [hfour, Nat.mul_comm]
  · have hP : ¬ (∀ u v,
        (mckayWormaldDSwitchingReverseY3DiagonalBothSupportResidualBothSourceResidualGraph z e).Adj u v →
          S.Adj u v) := by
      intro hP
      exact hfour (hcarrier.mp hP)
    rw [ite_eq_right hP, hsupp, hprof1, hprof2]
    by_cases hab : S.Adj e.1.1 e.1.2 <;>
      by_cases hcd : S.Adj e.2.1 e.2.2 <;>
        by_cases hb : S.Adj z.2.1 e.1.2 <;>
          by_cases hd : S.Adj z.2.1 e.2.2 <;>
            simp [hab, hcd, hb, hd] at hfour ⊢

/-- Summing the both-residual-source both-support-residual case gives its prescribed carrier. -/
theorem mckayWormaldDSwitchingReverseY3DiagonalBothSupportResidualBothSourceResidual_sum_eq_prescribedGraph_card
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (heq : e.2.1 = e.1.1)
    (hne : e.1.2 ≠ e.2.2)
    (hneq : e.1.1 ≠ e.1.2 ∧ e.2.1 ≠ e.2.2 ∧
      z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2)
    (hD :
      ¬ D.Adj e.1.1 e.1.2 ∧ ¬ D.Adj e.2.1 e.2.2 ∧
      D.Adj z.1.1 e.1.1 ∧ ¬ D.Adj z.2.1 e.1.2 ∧
      ¬ D.Adj z.2.1 e.2.2) :
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
      if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S.1 e then
        w *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
      else 0) =
      2 * w * Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
          (mckayWormaldDSwitchingReverseY3DiagonalBothSupportResidualBothSourceResidualGraph z e)) := by
  let P : mckayWormaldCleanResidualGraph (d := d) D → Prop :=
    fun S => ∀ u v,
      (mckayWormaldDSwitchingReverseY3DiagonalBothSupportResidualBothSourceResidualGraph z e).Adj u v →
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
      exact mckayWormaldDSwitchingReverseY3DiagonalBothSupportResidualBothSourceResidual_profile_indicator
        D S.1 z e w heq hne hneq hD
    _ = 2 * w * Fintype.card
        {S : mckayWormaldCleanResidualGraph (d := d) D // P S} := by
      rw [Fintype.card_subtype]
      rw [Finset.sum_ite]
      simp [Nat.mul_comm]
    _ = 2 * w * Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
          (mckayWormaldDSwitchingReverseY3DiagonalBothSupportResidualBothSourceResidualGraph z e)) := by
      rfl

/-- The second-diagonal, first-non-diagonal D-supported summand is eight times its weight. -/
theorem mckayWormaldDSwitchingReverseY3DiagonalSecondDSupported_profile_indicator
    {n d : ℕ}
    (D S : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (heq : e.2.2 = e.1.2)
    (hne : e.1.1 ≠ e.2.1)
    (hD :
      D.Adj e.1.1 e.1.2 ∧ D.Adj e.2.1 e.2.2 ∧
      D.Adj z.1.1 e.1.1 ∧ D.Adj z.1.1 e.2.1 ∧
      D.Adj z.2.1 e.1.2) :
    (if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e then
        w *
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2
      else 0) =
      8 * w := by
  rcases hD with ⟨hDab, hDcd, hDza, hDzc, hDzb⟩
  have hprof1 :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 = 4 := by
    simp [mckayWormaldDSIncidenceTwoEndpointProfile, hne, hDza, hDzc]
  have hprof2 :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2 = 2 := by
    simp [mckayWormaldDSIncidenceTwoEndpointProfile, heq, hDzb]
  have hsupp :
      mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e := by
    simp [mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported, hDab, hDcd]
  rw [ite_eq_left hsupp]
  rw [hprof1, hprof2]
  ring

/-- Summing the second-diagonal D-supported case gives eight times the clean residual count. -/
theorem mckayWormaldDSwitchingReverseY3DiagonalSecondDSupported_sum_eq_cleanResidual_card
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (heq : e.2.2 = e.1.2)
    (hne : e.1.1 ≠ e.2.1)
    (hD :
      D.Adj e.1.1 e.1.2 ∧ D.Adj e.2.1 e.2.2 ∧
      D.Adj z.1.1 e.1.1 ∧ D.Adj z.1.1 e.2.1 ∧
      D.Adj z.2.1 e.1.2) :
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
      if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S.1 e then
        w *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
      else 0) =
      8 * w * Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) := by
  calc
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S.1 e then
          w *
            mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
            mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
        else 0) =
        ∑ S : mckayWormaldCleanResidualGraph (d := d) D, 8 * w := by
      apply Finset.sum_congr rfl
      intro S hS
      exact mckayWormaldDSwitchingReverseY3DiagonalSecondDSupported_profile_indicator
        D S.1 z e w heq hne hD
    _ = 8 * w * Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) := by
      simp [Nat.mul_comm]

/-- The second-diagonal D-supported count in the empty prescribed-graph carrier. -/
theorem mckayWormaldDSwitchingReverseY3DiagonalSecondDSupported_sum_eq_prescribedGraph_card
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (heq : e.2.2 = e.1.2)
    (hne : e.1.1 ≠ e.2.1)
    (hD :
      D.Adj e.1.1 e.1.2 ∧ D.Adj e.2.1 e.2.2 ∧
      D.Adj z.1.1 e.1.1 ∧ D.Adj z.1.1 e.2.1 ∧
      D.Adj z.2.1 e.1.2) :
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
      if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S.1 e then
        w *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
      else 0) =
      8 * w * Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D (⊥ : SimpleGraph (Fin n))) := by
  have hsum :=
    mckayWormaldDSwitchingReverseY3DiagonalSecondDSupported_sum_eq_cleanResidual_card
      D z e w heq hne hD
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

/-- The residual first support edge in the D-supported source case. -/
def mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedFirstSupportResidualGraph
    {n : ℕ}
    (e : (Fin n × Fin n) × (Fin n × Fin n)) : SimpleGraph (Fin n) :=
  SimpleGraph.edge e.1.1 e.1.2

/-- Containment in the residual first support edge is its adjacency condition. -/
theorem mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedFirstSupportResidualGraph_contains_iff
    {n : ℕ}
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (S : SimpleGraph (Fin n))
    (hneq : e.1.1 ≠ e.1.2) :
    (∀ u v,
      (mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedFirstSupportResidualGraph e).Adj u v →
        S.Adj u v) ↔
      S.Adj e.1.1 e.1.2 := by
  constructor
  · intro h
    apply h
    dsimp [mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedFirstSupportResidualGraph]
    rw [SimpleGraph.edge_adj]
    exact ⟨Or.inl ⟨rfl, rfl⟩, hneq⟩
  · intro h u v huv
    dsimp [mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedFirstSupportResidualGraph] at huv
    rw [SimpleGraph.edge_adj] at huv
    have huv' := huv.1
    rcases huv' with ⟨hua, hvb⟩ | ⟨hub, hva⟩
    · subst u
      subst v
      exact h
    · subst u
      subst v
      exact (S.adj_comm _ _).mp h

/-- The D-supported-source, residual-first-support summand is the indicator of its one-edge
carrier. -/
theorem mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedFirstSupportResidual_profile_indicator
    {n d : ℕ}
    (D S : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (heq : e.2.2 = e.1.2)
    (hne : e.1.1 ≠ e.2.1)
    (hneq : e.1.1 ≠ e.1.2)
    (hD :
      ¬ D.Adj e.1.1 e.1.2 ∧ D.Adj e.2.1 e.2.2 ∧
      D.Adj z.1.1 e.1.1 ∧ D.Adj z.1.1 e.2.1 ∧
      D.Adj z.2.1 e.1.2) :
    (if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e then
        w *
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2
      else 0) =
      (if ∀ u v,
          (mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedFirstSupportResidualGraph e).Adj u v →
            S.Adj u v then
        8 * w else 0) := by
  rcases hD with ⟨hDab, hDcd, hDza, hDzc, hDzb⟩
  have hprof1 :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 = 4 := by
    simp [mckayWormaldDSIncidenceTwoEndpointProfile, hne, hDza, hDzc]
  have hprof2 :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2 = 2 := by
    simp [mckayWormaldDSIncidenceTwoEndpointProfile, heq, hDzb]
  have hsupp :
      mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e =
        S.Adj e.1.1 e.1.2 := by
    simp [mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported, hDab, hDcd]
  have hcarrier :
      (∀ u v,
        (mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedFirstSupportResidualGraph e).Adj u v →
          S.Adj u v) ↔
        S.Adj e.1.1 e.1.2 :=
    mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedFirstSupportResidualGraph_contains_iff
      e S hneq
  by_cases hEdge : S.Adj e.1.1 e.1.2
  · have hP : ∀ u v,
        (mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedFirstSupportResidualGraph e).Adj u v →
          S.Adj u v := hcarrier.mpr hEdge
    rw [ite_eq_left hP, hsupp, hprof1, hprof2]
    simp [hEdge, Nat.mul_comm]
    ring
  · have hP : ¬ (∀ u v,
        (mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedFirstSupportResidualGraph e).Adj u v →
          S.Adj u v) := by
      intro hP
      exact hEdge (hcarrier.mp hP)
    rw [ite_eq_right hP, hsupp, hprof1, hprof2]
    simp [hEdge]

/-- Summing the D-supported-source, residual-first-support case gives its prescribed one-edge
carrier. -/
theorem mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedFirstSupportResidual_sum_eq_prescribedGraph_card
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (heq : e.2.2 = e.1.2)
    (hne : e.1.1 ≠ e.2.1)
    (hneq : e.1.1 ≠ e.1.2)
    (hD :
      ¬ D.Adj e.1.1 e.1.2 ∧ D.Adj e.2.1 e.2.2 ∧
      D.Adj z.1.1 e.1.1 ∧ D.Adj z.1.1 e.2.1 ∧
      D.Adj z.2.1 e.1.2) :
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
      if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S.1 e then
        w *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
      else 0) =
      8 * w * Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
          (mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedFirstSupportResidualGraph e)) := by
  let P : mckayWormaldCleanResidualGraph (d := d) D → Prop :=
    fun S => ∀ u v,
      (mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedFirstSupportResidualGraph e).Adj u v →
        S.1.Adj u v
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
      exact mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedFirstSupportResidual_profile_indicator
        D S.1 z e w heq hne hneq hD
    _ = 8 * w * Fintype.card
        {S : mckayWormaldCleanResidualGraph (d := d) D // P S} := by
      rw [Fintype.card_subtype]
      rw [Finset.sum_ite]
      simp [Nat.mul_comm]
    _ = 8 * w * Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
          (mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedFirstSupportResidualGraph e)) := by
      rfl

/-- The residual first support edge and the residual first-source link. -/
def mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedFirstSupportResidualMixedSourceGraph
    {n d : ℕ}
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n)) : SimpleGraph (Fin n) :=
  SimpleGraph.edge e.1.1 e.1.2 ⊔ SimpleGraph.edge z.1.1 e.1.1

/-- Containment in the two residual links is exactly their two adjacency conditions. -/
theorem mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedFirstSupportResidualMixedSourceGraph_contains_iff
    {n d : ℕ}
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (S : SimpleGraph (Fin n))
    (hneq : e.1.1 ≠ e.1.2 ∧ z.1.1 ≠ e.1.1) :
    (∀ u v,
      (mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedFirstSupportResidualMixedSourceGraph z e).Adj u v →
        S.Adj u v) ↔
      (S.Adj e.1.1 e.1.2 ∧ S.Adj z.1.1 e.1.1) := by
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
      dsimp [mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedFirstSupportResidualMixedSourceGraph]
      left
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, hneq.1⟩
    have h2 : S.Adj z.1.1 e.1.1 := by
      apply h
      dsimp [mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedFirstSupportResidualMixedSourceGraph]
      right
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, hneq.2⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    have h1' : ∀ u v, (SimpleGraph.edge e.1.1 e.1.2).Adj u v → S.Adj u v :=
      fun u v huv => htransport h1 huv
    have h2' : ∀ u v, (SimpleGraph.edge z.1.1 e.1.1).Adj u v → S.Adj u v :=
      fun u v huv => htransport h2 huv
    intro u v huv
    dsimp [mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedFirstSupportResidualMixedSourceGraph]
      at huv
    exact hsup h1' h2' u v huv

/-- The mixed-source residual-first-support summand is the indicator of its two-edge carrier. -/
theorem mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedFirstSupportResidualMixedSource_profile_indicator
    {n d : ℕ}
    (D S : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (heq : e.2.2 = e.1.2)
    (hne : e.1.1 ≠ e.2.1)
    (hneq : e.1.1 ≠ e.1.2 ∧ z.1.1 ≠ e.1.1)
    (hD :
      ¬ D.Adj e.1.1 e.1.2 ∧ D.Adj e.2.1 e.2.2 ∧
      ¬ D.Adj z.1.1 e.1.1 ∧ D.Adj z.1.1 e.2.1 ∧
      D.Adj z.2.1 e.1.2) :
    (if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e then
        w *
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2
      else 0) =
      (if ∀ u v,
          (mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedFirstSupportResidualMixedSourceGraph z e).Adj u v →
            S.Adj u v then
        4 * w else 0) := by
  rcases hD with ⟨hDab, hDcd, hDza, hDzc, hDzb⟩
  have hprof1 :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 =
        if S.Adj z.1.1 e.1.1 then 2 else 0 := by
    by_cases ha : S.Adj z.1.1 e.1.1
    · simp [mckayWormaldDSIncidenceTwoEndpointProfile, hne, hDza, hDzc, ha]
    · simp [mckayWormaldDSIncidenceTwoEndpointProfile, hne, hDza, hDzc, ha]
  have hprof2 :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2 = 2 := by
    simp [mckayWormaldDSIncidenceTwoEndpointProfile, heq, hDzb]
  have hsupp :
      mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e =
        S.Adj e.1.1 e.1.2 := by
    simp [mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported, hDab, hDcd]
  have hcarrier :
      (∀ u v,
        (mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedFirstSupportResidualMixedSourceGraph z e).Adj u v →
          S.Adj u v) ↔
        (S.Adj e.1.1 e.1.2 ∧ S.Adj z.1.1 e.1.1) :=
    mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedFirstSupportResidualMixedSourceGraph_contains_iff
      z e S hneq
  by_cases htwo : S.Adj e.1.1 e.1.2 ∧ S.Adj z.1.1 e.1.1
  · have hP : ∀ u v,
        (mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedFirstSupportResidualMixedSourceGraph z e).Adj u v →
          S.Adj u v := hcarrier.mpr htwo
    rw [ite_eq_left hP, hsupp, hprof1, hprof2]
    simp [htwo, Nat.mul_comm]
    ring
  · have hP : ¬ (∀ u v,
        (mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedFirstSupportResidualMixedSourceGraph z e).Adj u v →
          S.Adj u v) := by
      intro hP
      exact htwo (hcarrier.mp hP)
    rw [ite_eq_right hP, hsupp, hprof1, hprof2]
    by_cases hab : S.Adj e.1.1 e.1.2 <;>
      by_cases ha : S.Adj z.1.1 e.1.1 <;>
        simp [hab, ha] at htwo ⊢

/-- Summing the mixed-source residual-first-support case gives its prescribed two-edge carrier. -/
theorem mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedFirstSupportResidualMixedSource_sum_eq_prescribedGraph_card
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (heq : e.2.2 = e.1.2)
    (hne : e.1.1 ≠ e.2.1)
    (hneq : e.1.1 ≠ e.1.2 ∧ z.1.1 ≠ e.1.1)
    (hD :
      ¬ D.Adj e.1.1 e.1.2 ∧ D.Adj e.2.1 e.2.2 ∧
      ¬ D.Adj z.1.1 e.1.1 ∧ D.Adj z.1.1 e.2.1 ∧
      D.Adj z.2.1 e.1.2) :
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
      if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S.1 e then
        w *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
      else 0) =
      4 * w * Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
          (mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedFirstSupportResidualMixedSourceGraph z e)) := by
  let P : mckayWormaldCleanResidualGraph (d := d) D → Prop :=
    fun S => ∀ u v,
      (mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedFirstSupportResidualMixedSourceGraph z e).Adj u v →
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
      exact mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedFirstSupportResidualMixedSource_profile_indicator
        D S.1 z e w heq hne hneq hD
    _ = 4 * w * Fintype.card
        {S : mckayWormaldCleanResidualGraph (d := d) D // P S} := by
      rw [Fintype.card_subtype]
      rw [Finset.sum_ite]
      simp [Nat.mul_comm]
    _ = 4 * w * Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
          (mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedFirstSupportResidualMixedSourceGraph z e)) := by
      rfl

/-- The residual first support edge and the complementary residual first-source link. -/
def mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedFirstSupportResidualMixedSourceSymmetricGraph
    {n d : ℕ}
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n)) : SimpleGraph (Fin n) :=
  SimpleGraph.edge e.1.1 e.1.2 ⊔ SimpleGraph.edge z.1.1 e.2.1

/-- Containment in the complementary two residual links is exactly their adjacency conditions. -/
theorem mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedFirstSupportResidualMixedSourceSymmetricGraph_contains_iff
    {n d : ℕ}
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (S : SimpleGraph (Fin n))
    (hneq : e.1.1 ≠ e.1.2 ∧ z.1.1 ≠ e.2.1) :
    (∀ u v,
      (mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedFirstSupportResidualMixedSourceSymmetricGraph z e).Adj u v →
        S.Adj u v) ↔
      (S.Adj e.1.1 e.1.2 ∧ S.Adj z.1.1 e.2.1) := by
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
      dsimp [mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedFirstSupportResidualMixedSourceSymmetricGraph]
      left
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, hneq.1⟩
    have h2 : S.Adj z.1.1 e.2.1 := by
      apply h
      dsimp [mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedFirstSupportResidualMixedSourceSymmetricGraph]
      right
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, hneq.2⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    have h1' : ∀ u v, (SimpleGraph.edge e.1.1 e.1.2).Adj u v → S.Adj u v :=
      fun u v huv => htransport h1 huv
    have h2' : ∀ u v, (SimpleGraph.edge z.1.1 e.2.1).Adj u v → S.Adj u v :=
      fun u v huv => htransport h2 huv
    intro u v huv
    dsimp [mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedFirstSupportResidualMixedSourceSymmetricGraph]
      at huv
    exact hsup h1' h2' u v huv

/-- The complementary mixed-source residual-first-support summand is the indicator of its
two-edge carrier. -/
theorem mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedFirstSupportResidualMixedSourceSymmetric_profile_indicator
    {n d : ℕ}
    (D S : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (heq : e.2.2 = e.1.2)
    (hne : e.1.1 ≠ e.2.1)
    (hneq : e.1.1 ≠ e.1.2 ∧ z.1.1 ≠ e.2.1)
    (hD :
      ¬ D.Adj e.1.1 e.1.2 ∧ D.Adj e.2.1 e.2.2 ∧
      D.Adj z.1.1 e.1.1 ∧ ¬ D.Adj z.1.1 e.2.1 ∧
      D.Adj z.2.1 e.1.2) :
    (if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e then
        w *
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2
      else 0) =
      (if ∀ u v,
          (mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedFirstSupportResidualMixedSourceSymmetricGraph z e).Adj u v →
            S.Adj u v then
        4 * w else 0) := by
  rcases hD with ⟨hDab, hDcd, hDza, hDzc, hDzb⟩
  have hprof1 :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 =
        if S.Adj z.1.1 e.2.1 then 2 else 0 := by
    by_cases hc : S.Adj z.1.1 e.2.1
    · simp [mckayWormaldDSIncidenceTwoEndpointProfile, hne, hDza, hDzc, hc]
    · simp [mckayWormaldDSIncidenceTwoEndpointProfile, hne, hDza, hDzc, hc]
  have hprof2 :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2 = 2 := by
    simp [mckayWormaldDSIncidenceTwoEndpointProfile, heq, hDzb]
  have hsupp :
      mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e =
        S.Adj e.1.1 e.1.2 := by
    simp [mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported, hDab, hDcd]
  have hcarrier :
      (∀ u v,
        (mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedFirstSupportResidualMixedSourceSymmetricGraph z e).Adj u v →
          S.Adj u v) ↔
        (S.Adj e.1.1 e.1.2 ∧ S.Adj z.1.1 e.2.1) :=
    mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedFirstSupportResidualMixedSourceSymmetricGraph_contains_iff
      z e S hneq
  by_cases htwo : S.Adj e.1.1 e.1.2 ∧ S.Adj z.1.1 e.2.1
  · have hP : ∀ u v,
        (mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedFirstSupportResidualMixedSourceSymmetricGraph z e).Adj u v →
          S.Adj u v := hcarrier.mpr htwo
    rw [ite_eq_left hP, hsupp, hprof1, hprof2]
    simp [htwo, Nat.mul_comm]
    ring
  · have hP : ¬ (∀ u v,
        (mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedFirstSupportResidualMixedSourceSymmetricGraph z e).Adj u v →
          S.Adj u v) := by
      intro hP
      exact htwo (hcarrier.mp hP)
    rw [ite_eq_right hP, hsupp, hprof1, hprof2]
    by_cases hab : S.Adj e.1.1 e.1.2 <;>
      by_cases hc : S.Adj z.1.1 e.2.1 <;>
        simp [hab, hc] at htwo ⊢

/-- Summing the complementary mixed-source residual-first-support case gives its carrier. -/
theorem mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedFirstSupportResidualMixedSourceSymmetric_sum_eq_prescribedGraph_card
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (heq : e.2.2 = e.1.2)
    (hne : e.1.1 ≠ e.2.1)
    (hneq : e.1.1 ≠ e.1.2 ∧ z.1.1 ≠ e.2.1)
    (hD :
      ¬ D.Adj e.1.1 e.1.2 ∧ D.Adj e.2.1 e.2.2 ∧
      D.Adj z.1.1 e.1.1 ∧ ¬ D.Adj z.1.1 e.2.1 ∧
      D.Adj z.2.1 e.1.2) :
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
      if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S.1 e then
        w *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
      else 0) =
      4 * w * Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
          (mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedFirstSupportResidualMixedSourceSymmetricGraph z e)) := by
  let P : mckayWormaldCleanResidualGraph (d := d) D → Prop :=
    fun S => ∀ u v,
      (mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedFirstSupportResidualMixedSourceSymmetricGraph z e).Adj u v →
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
      exact mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedFirstSupportResidualMixedSourceSymmetric_profile_indicator
        D S.1 z e w heq hne hneq hD
    _ = 4 * w * Fintype.card
        {S : mckayWormaldCleanResidualGraph (d := d) D // P S} := by
      rw [Fintype.card_subtype]
      rw [Finset.sum_ite]
      simp [Nat.mul_comm]
    _ = 4 * w * Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
          (mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedFirstSupportResidualMixedSourceSymmetricGraph z e)) := by
      rfl

/-- The residual first support edge and both residual first-source links. -/
def mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedFirstSupportResidualBothSourceResidualGraph
    {n d : ℕ}
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n)) : SimpleGraph (Fin n) :=
  ((SimpleGraph.edge e.1.1 e.1.2 ⊔ SimpleGraph.edge z.1.1 e.1.1) ⊔
      SimpleGraph.edge z.1.1 e.2.1)

/-- Containment in this three-edge carrier is exactly its three adjacency conditions. -/
theorem mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedFirstSupportResidualBothSourceResidualGraph_contains_iff
    {n d : ℕ}
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (S : SimpleGraph (Fin n))
    (hneq : e.1.1 ≠ e.1.2 ∧ z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1) :
    (∀ u v,
      (mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedFirstSupportResidualBothSourceResidualGraph z e).Adj u v →
        S.Adj u v) ↔
      (S.Adj e.1.1 e.1.2 ∧ S.Adj z.1.1 e.1.1 ∧ S.Adj z.1.1 e.2.1) := by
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
      dsimp [mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedFirstSupportResidualBothSourceResidualGraph]
      left
      left
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, hneq.1⟩
    have h2 : S.Adj z.1.1 e.1.1 := by
      apply h
      dsimp [mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedFirstSupportResidualBothSourceResidualGraph]
      left
      right
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, hneq.2.1⟩
    have h3 : S.Adj z.1.1 e.2.1 := by
      apply h
      dsimp [mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedFirstSupportResidualBothSourceResidualGraph]
      right
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, hneq.2.2⟩
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    have h1' : ∀ u v, (SimpleGraph.edge e.1.1 e.1.2).Adj u v → S.Adj u v :=
      fun u v huv => htransport h1 huv
    have h2' : ∀ u v, (SimpleGraph.edge z.1.1 e.1.1).Adj u v → S.Adj u v :=
      fun u v huv => htransport h2 huv
    have h3' : ∀ u v, (SimpleGraph.edge z.1.1 e.2.1).Adj u v → S.Adj u v :=
      fun u v huv => htransport h3 huv
    have h12 : ∀ u v,
        (SimpleGraph.edge e.1.1 e.1.2 ⊔ SimpleGraph.edge z.1.1 e.1.1).Adj u v →
          S.Adj u v := hsup h1' h2'
    intro u v huv
    dsimp [mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedFirstSupportResidualBothSourceResidualGraph]
      at huv
    exact hsup h12 h3' u v huv

/-- The both-residual-source second-diagonal summand is the indicator of its three-edge carrier. -/
theorem mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedFirstSupportResidualBothSourceResidual_profile_indicator
    {n d : ℕ}
    (D S : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (heq : e.2.2 = e.1.2)
    (hne : e.1.1 ≠ e.2.1)
    (hneq : e.1.1 ≠ e.1.2 ∧ z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1)
    (hD :
      ¬ D.Adj e.1.1 e.1.2 ∧ D.Adj e.2.1 e.2.2 ∧
      ¬ D.Adj z.1.1 e.1.1 ∧ ¬ D.Adj z.1.1 e.2.1 ∧
      D.Adj z.2.1 e.1.2) :
    (if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e then
        w *
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2
      else 0) =
      (if ∀ u v,
          (mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedFirstSupportResidualBothSourceResidualGraph z e).Adj u v →
            S.Adj u v then
        2 * w else 0) := by
  rcases hD with ⟨hDab, hDcd, hDza, hDzc, hDzb⟩
  have hprof1 :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 =
        (if S.Adj z.1.1 e.1.1 then 1 else 0) *
          (if S.Adj z.1.1 e.2.1 then 1 else 0) := by
    by_cases ha : S.Adj z.1.1 e.1.1
    · by_cases hb : S.Adj z.1.1 e.2.1
      · simp [mckayWormaldDSIncidenceTwoEndpointProfile, hne, hDza, hDzc, ha, hb]
      · simp [mckayWormaldDSIncidenceTwoEndpointProfile, hne, hDza, hDzc, ha, hb]
    · by_cases hb : S.Adj z.1.1 e.2.1
      · simp [mckayWormaldDSIncidenceTwoEndpointProfile, hne, hDza, hDzc, ha, hb]
      · simp [mckayWormaldDSIncidenceTwoEndpointProfile, hne, hDza, hDzc, ha, hb]
  have hprof2 :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2 = 2 := by
    simp [mckayWormaldDSIncidenceTwoEndpointProfile, heq, hDzb]
  have hsupp :
      mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e =
        S.Adj e.1.1 e.1.2 := by
    simp [mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported, hDab, hDcd]
  have hcarrier :
      (∀ u v,
        (mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedFirstSupportResidualBothSourceResidualGraph z e).Adj u v →
          S.Adj u v) ↔
        (S.Adj e.1.1 e.1.2 ∧ S.Adj z.1.1 e.1.1 ∧ S.Adj z.1.1 e.2.1) :=
    mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedFirstSupportResidualBothSourceResidualGraph_contains_iff
      z e S hneq
  by_cases hthree :
      S.Adj e.1.1 e.1.2 ∧ S.Adj z.1.1 e.1.1 ∧ S.Adj z.1.1 e.2.1
  · have hP : ∀ u v,
        (mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedFirstSupportResidualBothSourceResidualGraph z e).Adj u v →
          S.Adj u v := hcarrier.mpr hthree
    rw [ite_eq_left hP, hsupp, hprof1, hprof2]
    simp [hthree, Nat.mul_comm]
  · have hP : ¬ (∀ u v,
        (mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedFirstSupportResidualBothSourceResidualGraph z e).Adj u v →
          S.Adj u v) := by
      intro hP
      exact hthree (hcarrier.mp hP)
    rw [ite_eq_right hP, hsupp, hprof1, hprof2]
    by_cases hab : S.Adj e.1.1 e.1.2 <;>
      by_cases ha : S.Adj z.1.1 e.1.1 <;>
        by_cases hb : S.Adj z.1.1 e.2.1 <;>
          simp [hab, ha, hb] at hthree ⊢

/-- Summing the both-residual-source second-diagonal case gives its prescribed carrier. -/
theorem mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedFirstSupportResidualBothSourceResidual_sum_eq_prescribedGraph_card
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (heq : e.2.2 = e.1.2)
    (hne : e.1.1 ≠ e.2.1)
    (hneq : e.1.1 ≠ e.1.2 ∧ z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1)
    (hD :
      ¬ D.Adj e.1.1 e.1.2 ∧ D.Adj e.2.1 e.2.2 ∧
      ¬ D.Adj z.1.1 e.1.1 ∧ ¬ D.Adj z.1.1 e.2.1 ∧
      D.Adj z.2.1 e.1.2) :
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
      if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S.1 e then
        w *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
      else 0) =
      2 * w * Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
          (mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedFirstSupportResidualBothSourceResidualGraph z e)) := by
  let P : mckayWormaldCleanResidualGraph (d := d) D → Prop :=
    fun S => ∀ u v,
      (mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedFirstSupportResidualBothSourceResidualGraph z e).Adj u v →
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
      exact mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedFirstSupportResidualBothSourceResidual_profile_indicator
        D S.1 z e w heq hne hneq hD
    _ = 2 * w * Fintype.card
        {S : mckayWormaldCleanResidualGraph (d := d) D // P S} := by
      rw [Fintype.card_subtype]
      rw [Finset.sum_ite]
      simp [Nat.mul_comm]
    _ = 2 * w * Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
          (mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedFirstSupportResidualBothSourceResidualGraph z e)) := by
      rfl

/-- The second-diagonal, both-support-residual D-source summand is eight times its weight. -/
theorem mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedBothSupportResidual_profile_indicator
    {n d : ℕ}
    (D S : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (heq : e.2.2 = e.1.2)
    (hne : e.1.1 ≠ e.2.1)
    (hneq : e.1.1 ≠ e.1.2 ∧ e.2.1 ≠ e.2.2)
    (hD :
      ¬ D.Adj e.1.1 e.1.2 ∧ ¬ D.Adj e.2.1 e.2.2 ∧
      D.Adj z.1.1 e.1.1 ∧ D.Adj z.1.1 e.2.1 ∧
      D.Adj z.2.1 e.1.2) :
    (if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e then
        w *
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2
      else 0) =
      (if ∀ u v,
          (mckayWormaldDSwitchingReverseY3DiagonalBothSupportResidualGraph e).Adj u v →
            S.Adj u v then
        8 * w else 0) := by
  rcases hD with ⟨hDab, hDcd, hDza, hDzc, hDzb⟩
  have hprof1 :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 = 4 := by
    simp [mckayWormaldDSIncidenceTwoEndpointProfile, hne, hDza, hDzc]
  have hprof2 :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2 = 2 := by
    simp [mckayWormaldDSIncidenceTwoEndpointProfile, heq, hDzb]
  have hsupp :
      mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e =
        (S.Adj e.1.1 e.1.2 ∧ S.Adj e.2.1 e.2.2) := by
    simp [mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported, hDab, hDcd]
  have hcarrier :
      (∀ u v,
        (mckayWormaldDSwitchingReverseY3DiagonalBothSupportResidualGraph e).Adj u v →
          S.Adj u v) ↔
        (S.Adj e.1.1 e.1.2 ∧ S.Adj e.2.1 e.2.2) :=
    mckayWormaldDSwitchingReverseY3DiagonalBothSupportResidualGraph_contains_iff e S hneq
  by_cases htwo : S.Adj e.1.1 e.1.2 ∧ S.Adj e.2.1 e.2.2
  · have hP : ∀ u v,
        (mckayWormaldDSwitchingReverseY3DiagonalBothSupportResidualGraph e).Adj u v →
          S.Adj u v := hcarrier.mpr htwo
    rw [ite_eq_left hP, hsupp, hprof1, hprof2]
    simp [htwo, Nat.mul_comm]
    ring
  · have hP : ¬ (∀ u v,
        (mckayWormaldDSwitchingReverseY3DiagonalBothSupportResidualGraph e).Adj u v →
          S.Adj u v) := by
      intro hP
      exact htwo (hcarrier.mp hP)
    rw [ite_eq_right hP, hsupp, hprof1, hprof2]
    by_cases hab : S.Adj e.1.1 e.1.2 <;>
      by_cases hcd : S.Adj e.2.1 e.2.2 <;>
        simp [hab, hcd] at htwo ⊢

/-- Summing the second-diagonal, both-support-residual D-source case gives its carrier. -/
theorem mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedBothSupportResidual_sum_eq_prescribedGraph_card
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (heq : e.2.2 = e.1.2)
    (hne : e.1.1 ≠ e.2.1)
    (hneq : e.1.1 ≠ e.1.2 ∧ e.2.1 ≠ e.2.2)
    (hD :
      ¬ D.Adj e.1.1 e.1.2 ∧ ¬ D.Adj e.2.1 e.2.2 ∧
      D.Adj z.1.1 e.1.1 ∧ D.Adj z.1.1 e.2.1 ∧
      D.Adj z.2.1 e.1.2) :
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
      if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S.1 e then
        w *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
      else 0) =
      8 * w * Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
          (mckayWormaldDSwitchingReverseY3DiagonalBothSupportResidualGraph e)) := by
  let P : mckayWormaldCleanResidualGraph (d := d) D → Prop :=
    fun S => ∀ u v,
      (mckayWormaldDSwitchingReverseY3DiagonalBothSupportResidualGraph e).Adj u v →
        S.1.Adj u v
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
      exact mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedBothSupportResidual_profile_indicator
        D S.1 z e w heq hne hneq hD
    _ = 8 * w * Fintype.card
        {S : mckayWormaldCleanResidualGraph (d := d) D // P S} := by
      rw [Fintype.card_subtype]
      rw [Finset.sum_ite]
      simp [Nat.mul_comm]
    _ = 8 * w * Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
          (mckayWormaldDSwitchingReverseY3DiagonalBothSupportResidualGraph e)) := by
      rfl

/-- The residual support links and the residual first-source link. -/
def mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedBothSupportResidualFirstSourceResidualGraph
    {n d : ℕ}
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n)) : SimpleGraph (Fin n) :=
  ((SimpleGraph.edge e.1.1 e.1.2 ⊔ SimpleGraph.edge e.2.1 e.2.2) ⊔
    SimpleGraph.edge z.1.1 e.1.1)

/-- Containment in the three residual links is exactly their three adjacency conditions. -/
theorem mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedBothSupportResidualFirstSourceResidualGraph_contains_iff
    {n d : ℕ}
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (S : SimpleGraph (Fin n))
    (hneq : e.1.1 ≠ e.1.2 ∧ e.2.1 ≠ e.2.2 ∧ z.1.1 ≠ e.1.1) :
    (∀ u v,
      (mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedBothSupportResidualFirstSourceResidualGraph z e).Adj u v →
        S.Adj u v) ↔
      (S.Adj e.1.1 e.1.2 ∧ S.Adj e.2.1 e.2.2 ∧ S.Adj z.1.1 e.1.1) := by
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
      dsimp [mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedBothSupportResidualFirstSourceResidualGraph]
      left
      left
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, hneq.1⟩
    have h2 : S.Adj e.2.1 e.2.2 := by
      apply h
      dsimp [mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedBothSupportResidualFirstSourceResidualGraph]
      left
      right
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, hneq.2.1⟩
    have h3 : S.Adj z.1.1 e.1.1 := by
      apply h
      dsimp [mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedBothSupportResidualFirstSourceResidualGraph]
      right
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, hneq.2.2⟩
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    have h1' : ∀ u v, (SimpleGraph.edge e.1.1 e.1.2).Adj u v → S.Adj u v :=
      fun u v huv => htransport h1 huv
    have h2' : ∀ u v, (SimpleGraph.edge e.2.1 e.2.2).Adj u v → S.Adj u v :=
      fun u v huv => htransport h2 huv
    have h3' : ∀ u v, (SimpleGraph.edge z.1.1 e.1.1).Adj u v → S.Adj u v :=
      fun u v huv => htransport h3 huv
    have h12 : ∀ u v,
        (SimpleGraph.edge e.1.1 e.1.2 ⊔ SimpleGraph.edge e.2.1 e.2.2).Adj u v →
          S.Adj u v := hsup h1' h2'
    intro u v huv
    dsimp [mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedBothSupportResidualFirstSourceResidualGraph]
      at huv
    exact hsup h12 h3' u v huv

/-- The first mixed-source, both-support-residual summand is the indicator of its carrier. -/
theorem mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedBothSupportResidualFirstSourceResidual_profile_indicator
    {n d : ℕ}
    (D S : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (heq : e.2.2 = e.1.2)
    (hne : e.1.1 ≠ e.2.1)
    (hneq : e.1.1 ≠ e.1.2 ∧ e.2.1 ≠ e.2.2 ∧ z.1.1 ≠ e.1.1)
    (hD :
      ¬ D.Adj e.1.1 e.1.2 ∧ ¬ D.Adj e.2.1 e.2.2 ∧
      ¬ D.Adj z.1.1 e.1.1 ∧ D.Adj z.1.1 e.2.1 ∧
      D.Adj z.2.1 e.1.2) :
    (if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e then
        w *
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2
      else 0) =
      (if ∀ u v,
          (mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedBothSupportResidualFirstSourceResidualGraph z e).Adj u v →
            S.Adj u v then
        4 * w else 0) := by
  rcases hD with ⟨hDab, hDcd, hDza, hDzc, hDzb⟩
  have hprof1 :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 =
        if S.Adj z.1.1 e.1.1 then 2 else 0 := by
    by_cases ha : S.Adj z.1.1 e.1.1
    · simp [mckayWormaldDSIncidenceTwoEndpointProfile, hne, hDza, hDzc, ha]
    · simp [mckayWormaldDSIncidenceTwoEndpointProfile, hne, hDza, hDzc, ha]
  have hprof2 :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2 = 2 := by
    simp [mckayWormaldDSIncidenceTwoEndpointProfile, heq, hDzb]
  have hsupp :
      mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e =
        (S.Adj e.1.1 e.1.2 ∧ S.Adj e.2.1 e.2.2) := by
    simp [mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported, hDab, hDcd]
  have hcarrier :
      (∀ u v,
        (mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedBothSupportResidualFirstSourceResidualGraph z e).Adj u v →
          S.Adj u v) ↔
        (S.Adj e.1.1 e.1.2 ∧ S.Adj e.2.1 e.2.2 ∧ S.Adj z.1.1 e.1.1) :=
    mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedBothSupportResidualFirstSourceResidualGraph_contains_iff
      z e S hneq
  by_cases hthree :
      S.Adj e.1.1 e.1.2 ∧ S.Adj e.2.1 e.2.2 ∧ S.Adj z.1.1 e.1.1
  · have hP : ∀ u v,
        (mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedBothSupportResidualFirstSourceResidualGraph z e).Adj u v →
          S.Adj u v := hcarrier.mpr hthree
    rw [ite_eq_left hP, hsupp, hprof1, hprof2]
    simp [hthree, Nat.mul_comm]
    ring
  · have hP : ¬ (∀ u v,
        (mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedBothSupportResidualFirstSourceResidualGraph z e).Adj u v →
          S.Adj u v) := by
      intro hP
      exact hthree (hcarrier.mp hP)
    rw [ite_eq_right hP, hsupp, hprof1, hprof2]
    by_cases hab : S.Adj e.1.1 e.1.2 <;>
      by_cases hcd : S.Adj e.2.1 e.2.2 <;>
        by_cases ha : S.Adj z.1.1 e.1.1 <;>
          simp [hab, hcd, ha] at hthree ⊢

/-- Summing the first mixed-source, both-support-residual case gives its carrier. -/
theorem mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedBothSupportResidualFirstSourceResidual_sum_eq_prescribedGraph_card
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (heq : e.2.2 = e.1.2)
    (hne : e.1.1 ≠ e.2.1)
    (hneq : e.1.1 ≠ e.1.2 ∧ e.2.1 ≠ e.2.2 ∧ z.1.1 ≠ e.1.1)
    (hD :
      ¬ D.Adj e.1.1 e.1.2 ∧ ¬ D.Adj e.2.1 e.2.2 ∧
      ¬ D.Adj z.1.1 e.1.1 ∧ D.Adj z.1.1 e.2.1 ∧
      D.Adj z.2.1 e.1.2) :
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
      if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S.1 e then
        w *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
      else 0) =
      4 * w * Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
          (mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedBothSupportResidualFirstSourceResidualGraph z e)) := by
  let P : mckayWormaldCleanResidualGraph (d := d) D → Prop :=
    fun S => ∀ u v,
      (mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedBothSupportResidualFirstSourceResidualGraph z e).Adj u v →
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
      exact mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedBothSupportResidualFirstSourceResidual_profile_indicator
        D S.1 z e w heq hne hneq hD
    _ = 4 * w * Fintype.card
        {S : mckayWormaldCleanResidualGraph (d := d) D // P S} := by
      rw [Fintype.card_subtype]
      rw [Finset.sum_ite]
      simp [Nat.mul_comm]
    _ = 4 * w * Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
          (mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedBothSupportResidualFirstSourceResidualGraph z e)) := by
      rfl

/-- The residual support links and the residual complementary first-source link. -/
def mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedBothSupportResidualSecondSourceResidualGraph
    {n d : ℕ}
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n)) : SimpleGraph (Fin n) :=
  ((SimpleGraph.edge e.1.1 e.1.2 ⊔ SimpleGraph.edge e.2.1 e.2.2) ⊔
    SimpleGraph.edge z.1.1 e.2.1)

/-- Containment in the three residual links is exactly their three adjacency conditions. -/
theorem mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedBothSupportResidualSecondSourceResidualGraph_contains_iff
    {n d : ℕ}
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (S : SimpleGraph (Fin n))
    (hneq : e.1.1 ≠ e.1.2 ∧ e.2.1 ≠ e.2.2 ∧ z.1.1 ≠ e.2.1) :
    (∀ u v,
      (mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedBothSupportResidualSecondSourceResidualGraph z e).Adj u v →
        S.Adj u v) ↔
      (S.Adj e.1.1 e.1.2 ∧ S.Adj e.2.1 e.2.2 ∧ S.Adj z.1.1 e.2.1) := by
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
      dsimp [mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedBothSupportResidualSecondSourceResidualGraph]
      left
      left
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, hneq.1⟩
    have h2 : S.Adj e.2.1 e.2.2 := by
      apply h
      dsimp [mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedBothSupportResidualSecondSourceResidualGraph]
      left
      right
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, hneq.2.1⟩
    have h3 : S.Adj z.1.1 e.2.1 := by
      apply h
      dsimp [mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedBothSupportResidualSecondSourceResidualGraph]
      right
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, hneq.2.2⟩
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    have h1' : ∀ u v, (SimpleGraph.edge e.1.1 e.1.2).Adj u v → S.Adj u v :=
      fun u v huv => htransport h1 huv
    have h2' : ∀ u v, (SimpleGraph.edge e.2.1 e.2.2).Adj u v → S.Adj u v :=
      fun u v huv => htransport h2 huv
    have h3' : ∀ u v, (SimpleGraph.edge z.1.1 e.2.1).Adj u v → S.Adj u v :=
      fun u v huv => htransport h3 huv
    have h12 : ∀ u v,
        (SimpleGraph.edge e.1.1 e.1.2 ⊔ SimpleGraph.edge e.2.1 e.2.2).Adj u v →
          S.Adj u v := hsup h1' h2'
    intro u v huv
    dsimp [mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedBothSupportResidualSecondSourceResidualGraph]
      at huv
    exact hsup h12 h3' u v huv

/-- The complementary mixed-source, both-support-residual summand is the indicator of its
carrier. -/
theorem mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedBothSupportResidualSecondSourceResidual_profile_indicator
    {n d : ℕ}
    (D S : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (heq : e.2.2 = e.1.2)
    (hne : e.1.1 ≠ e.2.1)
    (hneq : e.1.1 ≠ e.1.2 ∧ e.2.1 ≠ e.2.2 ∧ z.1.1 ≠ e.2.1)
    (hD :
      ¬ D.Adj e.1.1 e.1.2 ∧ ¬ D.Adj e.2.1 e.2.2 ∧
      D.Adj z.1.1 e.1.1 ∧ ¬ D.Adj z.1.1 e.2.1 ∧
      D.Adj z.2.1 e.1.2) :
    (if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e then
        w *
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2
      else 0) =
      (if ∀ u v,
          (mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedBothSupportResidualSecondSourceResidualGraph z e).Adj u v →
            S.Adj u v then
        4 * w else 0) := by
  rcases hD with ⟨hDab, hDcd, hDza, hDzc, hDzb⟩
  have hprof1 :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 =
        if S.Adj z.1.1 e.2.1 then 2 else 0 := by
    by_cases hc : S.Adj z.1.1 e.2.1
    · simp [mckayWormaldDSIncidenceTwoEndpointProfile, hne, hDza, hDzc, hc]
    · simp [mckayWormaldDSIncidenceTwoEndpointProfile, hne, hDza, hDzc, hc]
  have hprof2 :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2 = 2 := by
    simp [mckayWormaldDSIncidenceTwoEndpointProfile, heq, hDzb]
  have hsupp :
      mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e =
        (S.Adj e.1.1 e.1.2 ∧ S.Adj e.2.1 e.2.2) := by
    simp [mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported, hDab, hDcd]
  have hcarrier :
      (∀ u v,
        (mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedBothSupportResidualSecondSourceResidualGraph z e).Adj u v →
          S.Adj u v) ↔
        (S.Adj e.1.1 e.1.2 ∧ S.Adj e.2.1 e.2.2 ∧ S.Adj z.1.1 e.2.1) :=
    mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedBothSupportResidualSecondSourceResidualGraph_contains_iff
      z e S hneq
  by_cases hthree :
      S.Adj e.1.1 e.1.2 ∧ S.Adj e.2.1 e.2.2 ∧ S.Adj z.1.1 e.2.1
  · have hP : ∀ u v,
        (mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedBothSupportResidualSecondSourceResidualGraph z e).Adj u v →
          S.Adj u v := hcarrier.mpr hthree
    rw [ite_eq_left hP, hsupp, hprof1, hprof2]
    simp [hthree, Nat.mul_comm]
    ring
  · have hP : ¬ (∀ u v,
        (mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedBothSupportResidualSecondSourceResidualGraph z e).Adj u v →
          S.Adj u v) := by
      intro hP
      exact hthree (hcarrier.mp hP)
    rw [ite_eq_right hP, hsupp, hprof1, hprof2]
    by_cases hab : S.Adj e.1.1 e.1.2 <;>
      by_cases hcd : S.Adj e.2.1 e.2.2 <;>
        by_cases hc : S.Adj z.1.1 e.2.1 <;>
          simp [hab, hcd, hc] at hthree ⊢

/-- Summing the complementary mixed-source, both-support-residual case gives its carrier. -/
theorem mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedBothSupportResidualSecondSourceResidual_sum_eq_prescribedGraph_card
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (heq : e.2.2 = e.1.2)
    (hne : e.1.1 ≠ e.2.1)
    (hneq : e.1.1 ≠ e.1.2 ∧ e.2.1 ≠ e.2.2 ∧ z.1.1 ≠ e.2.1)
    (hD :
      ¬ D.Adj e.1.1 e.1.2 ∧ ¬ D.Adj e.2.1 e.2.2 ∧
      D.Adj z.1.1 e.1.1 ∧ ¬ D.Adj z.1.1 e.2.1 ∧
      D.Adj z.2.1 e.1.2) :
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
      if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S.1 e then
        w *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
      else 0) =
      4 * w * Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
          (mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedBothSupportResidualSecondSourceResidualGraph z e)) := by
  let P : mckayWormaldCleanResidualGraph (d := d) D → Prop :=
    fun S => ∀ u v,
      (mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedBothSupportResidualSecondSourceResidualGraph z e).Adj u v →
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
      exact mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedBothSupportResidualSecondSourceResidual_profile_indicator
        D S.1 z e w heq hne hneq hD
    _ = 4 * w * Fintype.card
        {S : mckayWormaldCleanResidualGraph (d := d) D // P S} := by
      rw [Fintype.card_subtype]
      rw [Finset.sum_ite]
      simp [Nat.mul_comm]
    _ = 4 * w * Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
          (mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedBothSupportResidualSecondSourceResidualGraph z e)) := by
      rfl

/-- The residual support links and both residual first-source links. -/
def mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedBothSupportResidualBothSourceResidualGraph
    {n d : ℕ}
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n)) : SimpleGraph (Fin n) :=
  (((SimpleGraph.edge e.1.1 e.1.2 ⊔ SimpleGraph.edge e.2.1 e.2.2) ⊔
      SimpleGraph.edge z.1.1 e.1.1) ⊔
    SimpleGraph.edge z.1.1 e.2.1)

/-- Containment in the four residual links is exactly their four adjacency conditions. -/
theorem mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedBothSupportResidualBothSourceResidualGraph_contains_iff
    {n d : ℕ}
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (S : SimpleGraph (Fin n))
    (hneq : e.1.1 ≠ e.1.2 ∧ e.2.1 ≠ e.2.2 ∧
      z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1) :
    (∀ u v,
      (mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedBothSupportResidualBothSourceResidualGraph z e).Adj u v →
        S.Adj u v) ↔
      (S.Adj e.1.1 e.1.2 ∧ S.Adj e.2.1 e.2.2 ∧
        S.Adj z.1.1 e.1.1 ∧ S.Adj z.1.1 e.2.1) := by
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
      dsimp [mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedBothSupportResidualBothSourceResidualGraph]
      left
      left
      left
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, hneq.1⟩
    have h2 : S.Adj e.2.1 e.2.2 := by
      apply h
      dsimp [mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedBothSupportResidualBothSourceResidualGraph]
      left
      left
      right
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, hneq.2.1⟩
    have h3 : S.Adj z.1.1 e.1.1 := by
      apply h
      dsimp [mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedBothSupportResidualBothSourceResidualGraph]
      left
      right
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, hneq.2.2.1⟩
    have h4 : S.Adj z.1.1 e.2.1 := by
      apply h
      dsimp [mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedBothSupportResidualBothSourceResidualGraph]
      right
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, hneq.2.2.2⟩
    exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    have h1' : ∀ u v, (SimpleGraph.edge e.1.1 e.1.2).Adj u v → S.Adj u v :=
      fun u v huv => htransport h1 huv
    have h2' : ∀ u v, (SimpleGraph.edge e.2.1 e.2.2).Adj u v → S.Adj u v :=
      fun u v huv => htransport h2 huv
    have h3' : ∀ u v, (SimpleGraph.edge z.1.1 e.1.1).Adj u v → S.Adj u v :=
      fun u v huv => htransport h3 huv
    have h4' : ∀ u v, (SimpleGraph.edge z.1.1 e.2.1).Adj u v → S.Adj u v :=
      fun u v huv => htransport h4 huv
    have h12 : ∀ u v,
        (SimpleGraph.edge e.1.1 e.1.2 ⊔ SimpleGraph.edge e.2.1 e.2.2).Adj u v →
          S.Adj u v := hsup h1' h2'
    have h123 : ∀ u v,
        ((SimpleGraph.edge e.1.1 e.1.2 ⊔ SimpleGraph.edge e.2.1 e.2.2) ⊔
          SimpleGraph.edge z.1.1 e.1.1).Adj u v → S.Adj u v :=
      hsup h12 h3'
    intro u v huv
    dsimp [mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedBothSupportResidualBothSourceResidualGraph]
      at huv
    exact hsup h123 h4' u v huv

/-- The both-residual-source, both-support-residual summand is the indicator of its carrier. -/
theorem mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedBothSupportResidualBothSourceResidual_profile_indicator
    {n d : ℕ}
    (D S : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (heq : e.2.2 = e.1.2)
    (hne : e.1.1 ≠ e.2.1)
    (hneq : e.1.1 ≠ e.1.2 ∧ e.2.1 ≠ e.2.2 ∧
      z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1)
    (hD :
      ¬ D.Adj e.1.1 e.1.2 ∧ ¬ D.Adj e.2.1 e.2.2 ∧
      ¬ D.Adj z.1.1 e.1.1 ∧ ¬ D.Adj z.1.1 e.2.1 ∧
      D.Adj z.2.1 e.1.2) :
    (if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e then
        w *
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2
      else 0) =
      (if ∀ u v,
          (mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedBothSupportResidualBothSourceResidualGraph z e).Adj u v →
            S.Adj u v then
        2 * w else 0) := by
  rcases hD with ⟨hDab, hDcd, hDza, hDzc, hDzb⟩
  have hprof1 :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 =
        (if S.Adj z.1.1 e.1.1 then 1 else 0) *
          (if S.Adj z.1.1 e.2.1 then 1 else 0) := by
    by_cases ha : S.Adj z.1.1 e.1.1
    · by_cases hb : S.Adj z.1.1 e.2.1
      · simp [mckayWormaldDSIncidenceTwoEndpointProfile, hne, hDza, hDzc, ha, hb]
      · simp [mckayWormaldDSIncidenceTwoEndpointProfile, hne, hDza, hDzc, ha, hb]
    · by_cases hb : S.Adj z.1.1 e.2.1
      · simp [mckayWormaldDSIncidenceTwoEndpointProfile, hne, hDza, hDzc, ha, hb]
      · simp [mckayWormaldDSIncidenceTwoEndpointProfile, hne, hDza, hDzc, ha, hb]
  have hprof2 :
      mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2 = 2 := by
    simp [mckayWormaldDSIncidenceTwoEndpointProfile, heq, hDzb]
  have hsupp :
      mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e =
        (S.Adj e.1.1 e.1.2 ∧ S.Adj e.2.1 e.2.2) := by
    simp [mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported, hDab, hDcd]
  have hcarrier :
      (∀ u v,
        (mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedBothSupportResidualBothSourceResidualGraph z e).Adj u v →
          S.Adj u v) ↔
        (S.Adj e.1.1 e.1.2 ∧ S.Adj e.2.1 e.2.2 ∧
          S.Adj z.1.1 e.1.1 ∧ S.Adj z.1.1 e.2.1) :=
    mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedBothSupportResidualBothSourceResidualGraph_contains_iff
      z e S hneq
  by_cases hfour :
      S.Adj e.1.1 e.1.2 ∧ S.Adj e.2.1 e.2.2 ∧
        S.Adj z.1.1 e.1.1 ∧ S.Adj z.1.1 e.2.1
  · have hP : ∀ u v,
        (mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedBothSupportResidualBothSourceResidualGraph z e).Adj u v →
          S.Adj u v := hcarrier.mpr hfour
    rw [ite_eq_left hP, hsupp, hprof1, hprof2]
    simp [hfour, Nat.mul_comm]
  · have hP : ¬ (∀ u v,
        (mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedBothSupportResidualBothSourceResidualGraph z e).Adj u v →
          S.Adj u v) := by
      intro hP
      exact hfour (hcarrier.mp hP)
    rw [ite_eq_right hP, hsupp, hprof1, hprof2]
    by_cases hab : S.Adj e.1.1 e.1.2 <;>
      by_cases hcd : S.Adj e.2.1 e.2.2 <;>
        by_cases ha : S.Adj z.1.1 e.1.1 <;>
          by_cases hb : S.Adj z.1.1 e.2.1 <;>
            simp [hab, hcd, ha, hb] at hfour ⊢

/-- Summing the both-residual-source, both-support-residual case gives its carrier. -/
theorem mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedBothSupportResidualBothSourceResidual_sum_eq_prescribedGraph_card
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (heq : e.2.2 = e.1.2)
    (hne : e.1.1 ≠ e.2.1)
    (hneq : e.1.1 ≠ e.1.2 ∧ e.2.1 ≠ e.2.2 ∧
      z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1)
    (hD :
      ¬ D.Adj e.1.1 e.1.2 ∧ ¬ D.Adj e.2.1 e.2.2 ∧
      ¬ D.Adj z.1.1 e.1.1 ∧ ¬ D.Adj z.1.1 e.2.1 ∧
      D.Adj z.2.1 e.1.2) :
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
      if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S.1 e then
        w *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
      else 0) =
      2 * w * Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
          (mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedBothSupportResidualBothSourceResidualGraph z e)) := by
  let P : mckayWormaldCleanResidualGraph (d := d) D → Prop :=
    fun S => ∀ u v,
      (mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedBothSupportResidualBothSourceResidualGraph z e).Adj u v →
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
      exact mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedBothSupportResidualBothSourceResidual_profile_indicator
        D S.1 z e w heq hne hneq hD
    _ = 2 * w * Fintype.card
        {S : mckayWormaldCleanResidualGraph (d := d) D // P S} := by
      rw [Fintype.card_subtype]
      rw [Finset.sum_ite]
      simp [Nat.mul_comm]
    _ = 2 * w * Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
          (mckayWormaldDSwitchingReverseY3DiagonalSecondDSupportedBothSupportResidualBothSourceResidualGraph z e)) := by
      rfl

end
end
end Games.FeigeKilian
