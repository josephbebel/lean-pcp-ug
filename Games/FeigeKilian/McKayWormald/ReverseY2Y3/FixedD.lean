import Games.FeigeKilian.McKayWormald.ReverseY3.FixedD
import Games.FeigeKilian.McKayWormald.FixedD.Residual

/-!
# McKay--Wormald: the `Y₂ ∩ Y₃` class aggregate by double-link and residual graphs

This file reindexes the class sum of the reverse choices in `Y₂` and in one case of raw `Y₃`
(`{p1,p5}` or `{p4,p8}`) of the double-link switching of McKay--Wormald Lemma 4.4.  The class is
split by the double-link graph `D` and the residual single-link graph `S` of each pairing, and
the pairings with given `D`, `S` are counted through port assignments.  The `Y₂ ∩ Y₃` conditions
become adjacency conditions in `D ∪ S`, and the count is bounded by a weighted sum of local
incidence profiles with factorial weight `(d-2)!² d!^(n-2)`.  The class aggregate is kept intact
throughout; it is not replaced by a bound for one fixed pairing.

## Main results
* `mckayWormaldDSwitchingReverseY2Y3P1P5_classAggregate_mul_color_le_cleanProfileAggregate` and
  `mckayWormaldDSwitchingReverseY2Y3P4P8_classAggregate_mul_color_le_cleanProfileAggregate`: the
  class aggregate, multiplied by `2^δ`, is at most the profile sum over clean residual graphs.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

/-- The class aggregate of `Y₂` intersected with the `{p1,p5}` case of raw `Y₃` equals the sum, over
double-link graphs `D` and residual graphs `S`, of the same count over the pairings of the class
with these graphs. -/
theorem mckayWormaldDSwitchingReverseY2Y3P1P5_classAggregate_eq_fixedDResidualFiberSum
    {n d : ℕ} (i : mckayWormaldClassIndex n d) :
    (∑ q : mckayWormaldConfigurationClass i,
      Fintype.card {u : mckayWormaldDSwitchingReverseInitialChoice n d //
        mckayWormaldDSwitchingReverseY2 q.1.1 u ∧
          mckayWormaldDSwitchingReverseY3P1P5Raw q.1.1 u}) =
      ∑ D : SimpleGraph (Fin n),
        ∑ S : SimpleGraph (Fin n),
          ∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
            Fintype.card {u : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY2 p.1.1.1.1 u ∧
                mckayWormaldDSwitchingReverseY3P1P5Raw p.1.1.1.1 u} := by
  let fD : mckayWormaldConfigurationClass i → SimpleGraph (Fin n) :=
    fun q => mckayWormaldDoubleLinkGraph q.1.1
  let eD : mckayWormaldConfigurationClass i ≃
      Σ D : SimpleGraph (Fin n), mckayWormaldDoubleLinkFiber i D :=
    (Equiv.sigmaFiberEquiv fD).symm
  let w : mckayWormaldConfigurationClass i → ℕ := fun q =>
    Fintype.card {u : mckayWormaldDSwitchingReverseInitialChoice n d //
      mckayWormaldDSwitchingReverseY2 q.1.1 u ∧
        mckayWormaldDSwitchingReverseY3P1P5Raw q.1.1 u}
  let v : (Σ D : SimpleGraph (Fin n), mckayWormaldDoubleLinkFiber i D) → ℕ :=
    fun z => Fintype.card {u : mckayWormaldDSwitchingReverseInitialChoice n d //
      mckayWormaldDSwitchingReverseY2 z.2.1.1.1 u ∧
        mckayWormaldDSwitchingReverseY3P1P5Raw z.2.1.1.1 u}
  have hev : ∀ q, w q = v (eD q) := by
    intro q
    dsimp [w, v, eD, fD]
    congr 1
  have hD :
      (∑ q : mckayWormaldConfigurationClass i, w q) =
        ∑ z : (Σ D : SimpleGraph (Fin n), mckayWormaldDoubleLinkFiber i D), v z :=
    Fintype.sum_equiv eD w v hev
  have hSone (D : SimpleGraph (Fin n)) :
      (∑ p : mckayWormaldDoubleLinkFiber i D, v ⟨D, p⟩) =
        ∑ S : SimpleGraph (Fin n),
          ∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
            Fintype.card {u : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY2 p.1.1.1.1 u ∧
                mckayWormaldDSwitchingReverseY3P1P5Raw p.1.1.1.1 u} := by
    let fS : mckayWormaldDoubleLinkFiber i D → SimpleGraph (Fin n) :=
      fun p => mckayWormaldSingleLinkGraph p.1.1.1
    let eS : mckayWormaldDoubleLinkFiber i D ≃
        Σ S : SimpleGraph (Fin n),
          mckayWormaldDoubleLinkSingleLinkFiber i D S :=
      (Equiv.sigmaFiberEquiv fS).symm
    let a : mckayWormaldDoubleLinkFiber i D → ℕ := fun p => v ⟨D, p⟩
    let b :
        (Σ S : SimpleGraph (Fin n),
          mckayWormaldDoubleLinkSingleLinkFiber i D S) → ℕ :=
      fun z => Fintype.card {u : mckayWormaldDSwitchingReverseInitialChoice n d //
        mckayWormaldDSwitchingReverseY2 z.2.1.1.1.1 u ∧
          mckayWormaldDSwitchingReverseY3P1P5Raw z.2.1.1.1.1 u}
    have hab : ∀ p, a p = b (eS p) := by
      intro p
      dsimp [a, b, eS, fS, v]
      congr 1
    calc
      (∑ p : mckayWormaldDoubleLinkFiber i D, v ⟨D, p⟩) =
          ∑ p : mckayWormaldDoubleLinkFiber i D, a p := by
            rfl
      _ = ∑ z : (Σ S : SimpleGraph (Fin n),
          mckayWormaldDoubleLinkSingleLinkFiber i D S), b z :=
        Fintype.sum_equiv eS a b hab
      _ = ∑ S : SimpleGraph (Fin n),
          ∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
            Fintype.card {u : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY2 p.1.1.1.1 u ∧
                mckayWormaldDSwitchingReverseY3P1P5Raw p.1.1.1.1 u} := by
        rw [Fintype.sum_sigma]
  calc
    (∑ q : mckayWormaldConfigurationClass i,
        Fintype.card {u : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY2 q.1.1 u ∧
            mckayWormaldDSwitchingReverseY3P1P5Raw q.1.1 u}) =
        ∑ q : mckayWormaldConfigurationClass i, w q := by
          rfl
    _ = ∑ z : (Σ D : SimpleGraph (Fin n), mckayWormaldDoubleLinkFiber i D), v z := hD
    _ = ∑ D : SimpleGraph (Fin n),
        ∑ p : mckayWormaldDoubleLinkFiber i D, v ⟨D, p⟩ := by
      rw [Fintype.sum_sigma]
    _ = ∑ D : SimpleGraph (Fin n),
        ∑ S : SimpleGraph (Fin n),
          ∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
            Fintype.card {u : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY2 p.1.1.1.1 u ∧
                mckayWormaldDSwitchingReverseY3P1P5Raw p.1.1.1.1 u} := by
      apply Finset.sum_congr rfl
      intro D hD'
      exact hSone D

/-- The same reindexing of the class aggregate for the `{p4,p8}` case of raw `Y₃`. -/
theorem mckayWormaldDSwitchingReverseY2Y3P4P8_classAggregate_eq_fixedDResidualFiberSum
    {n d : ℕ} (i : mckayWormaldClassIndex n d) :
    (∑ q : mckayWormaldConfigurationClass i,
      Fintype.card {u : mckayWormaldDSwitchingReverseInitialChoice n d //
        mckayWormaldDSwitchingReverseY2 q.1.1 u ∧
          mckayWormaldDSwitchingReverseY3P4P8Raw q.1.1 u}) =
      ∑ D : SimpleGraph (Fin n),
        ∑ S : SimpleGraph (Fin n),
          ∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
            Fintype.card {u : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY2 p.1.1.1.1 u ∧
                mckayWormaldDSwitchingReverseY3P4P8Raw p.1.1.1.1 u} := by
  let fD : mckayWormaldConfigurationClass i → SimpleGraph (Fin n) :=
    fun q => mckayWormaldDoubleLinkGraph q.1.1
  let eD : mckayWormaldConfigurationClass i ≃
      Σ D : SimpleGraph (Fin n), mckayWormaldDoubleLinkFiber i D :=
    (Equiv.sigmaFiberEquiv fD).symm
  let w : mckayWormaldConfigurationClass i → ℕ := fun q =>
    Fintype.card {u : mckayWormaldDSwitchingReverseInitialChoice n d //
      mckayWormaldDSwitchingReverseY2 q.1.1 u ∧
        mckayWormaldDSwitchingReverseY3P4P8Raw q.1.1 u}
  let v : (Σ D : SimpleGraph (Fin n), mckayWormaldDoubleLinkFiber i D) → ℕ :=
    fun z => Fintype.card {u : mckayWormaldDSwitchingReverseInitialChoice n d //
      mckayWormaldDSwitchingReverseY2 z.2.1.1.1 u ∧
        mckayWormaldDSwitchingReverseY3P4P8Raw z.2.1.1.1 u}
  have hev : ∀ q, w q = v (eD q) := by
    intro q
    dsimp [w, v, eD, fD]
    congr 1
  have hD :
      (∑ q : mckayWormaldConfigurationClass i, w q) =
        ∑ z : (Σ D : SimpleGraph (Fin n), mckayWormaldDoubleLinkFiber i D), v z :=
    Fintype.sum_equiv eD w v hev
  have hSone (D : SimpleGraph (Fin n)) :
      (∑ p : mckayWormaldDoubleLinkFiber i D, v ⟨D, p⟩) =
        ∑ S : SimpleGraph (Fin n),
          ∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
            Fintype.card {u : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY2 p.1.1.1.1 u ∧
                mckayWormaldDSwitchingReverseY3P4P8Raw p.1.1.1.1 u} := by
    let fS : mckayWormaldDoubleLinkFiber i D → SimpleGraph (Fin n) :=
      fun p => mckayWormaldSingleLinkGraph p.1.1.1
    let eS : mckayWormaldDoubleLinkFiber i D ≃
        Σ S : SimpleGraph (Fin n),
          mckayWormaldDoubleLinkSingleLinkFiber i D S :=
      (Equiv.sigmaFiberEquiv fS).symm
    let a : mckayWormaldDoubleLinkFiber i D → ℕ := fun p => v ⟨D, p⟩
    let b :
        (Σ S : SimpleGraph (Fin n),
          mckayWormaldDoubleLinkSingleLinkFiber i D S) → ℕ :=
      fun z => Fintype.card {u : mckayWormaldDSwitchingReverseInitialChoice n d //
        mckayWormaldDSwitchingReverseY2 z.2.1.1.1.1 u ∧
          mckayWormaldDSwitchingReverseY3P4P8Raw z.2.1.1.1.1 u}
    have hab : ∀ p, a p = b (eS p) := by
      intro p
      dsimp [a, b, eS, fS, v]
      congr 1
    calc
      (∑ p : mckayWormaldDoubleLinkFiber i D, v ⟨D, p⟩) =
          ∑ p : mckayWormaldDoubleLinkFiber i D, a p := by
            rfl
      _ = ∑ z : (Σ S : SimpleGraph (Fin n),
          mckayWormaldDoubleLinkSingleLinkFiber i D S), b z :=
        Fintype.sum_equiv eS a b hab
      _ = ∑ S : SimpleGraph (Fin n),
          ∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
            Fintype.card {u : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY2 p.1.1.1.1 u ∧
                mckayWormaldDSwitchingReverseY3P4P8Raw p.1.1.1.1 u} := by
        rw [Fintype.sum_sigma]
  calc
    (∑ q : mckayWormaldConfigurationClass i,
        Fintype.card {u : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY2 q.1.1 u ∧
            mckayWormaldDSwitchingReverseY3P4P8Raw q.1.1 u}) =
        ∑ q : mckayWormaldConfigurationClass i, w q := by
          rfl
    _ = ∑ z : (Σ D : SimpleGraph (Fin n), mckayWormaldDoubleLinkFiber i D), v z := hD
    _ = ∑ D : SimpleGraph (Fin n),
        ∑ p : mckayWormaldDoubleLinkFiber i D, v ⟨D, p⟩ := by
      rw [Fintype.sum_sigma]
    _ = ∑ D : SimpleGraph (Fin n),
        ∑ S : SimpleGraph (Fin n),
          ∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
            Fintype.card {u : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY2 p.1.1.1.1 u ∧
                mckayWormaldDSwitchingReverseY3P4P8Raw p.1.1.1.1 u} := by
      apply Finset.sum_congr rfl
      intro D hD'
      exact hSone D

/-- For a pairing with no loops, no triple links, double-link graph `D` and residual graph `S`,
the raw `Y₂` predicate holds exactly when the two selected cells are adjacent in `D` or in `S`. -/
theorem mckayWormaldDSwitchingReverseY2Raw_iff_fixedDResidualAdjacency
    {n d : ℕ} {i : mckayWormaldClassIndex n d}
    {D S : SimpleGraph (Fin n)}
    (hiell : i.1.1 = 0) (hit : i.2.2.1 = 0)
    (p : mckayWormaldDoubleLinkSingleLinkFiber i D S)
    (z : mckayWormaldDSwitchingReverseInitialChoice n d) :
    mckayWormaldDSwitchingReverseY2Raw p.1.1.1.1 z ↔
      D.Adj z.1.1 z.2.1 ∨ S.Adj z.1.1 z.2.1 := by
  have hprofile :=
    mckayWormaldDoubleLinkSingleLinkFiber_cellMultiplicity_eq_profile
      i D S hiell hit p
  simp [mckayWormaldDSwitchingReverseY2Raw,
    mckayWormaldDSwitchingReverseLabelOfInitialChoice, hprofile]
  by_cases hD : D.Adj z.1.1 z.2.1 <;>
    by_cases hS : S.Adj z.1.1 z.2.1 <;>
      simp [hD, hS]

/-- For such a pairing, the `{p1,p5}` case of raw `Y₃` holds exactly when the cells of the mates of
the first ports of the two same-cell pairs are adjacent in `D` or in `S`. -/
theorem mckayWormaldDSwitchingReverseY3P1P5Raw_iff_fixedDResidualAdjacency
    {n d : ℕ} {i : mckayWormaldClassIndex n d}
    {D S : SimpleGraph (Fin n)}
    (hiell : i.1.1 = 0) (hit : i.2.2.1 = 0)
    (p : mckayWormaldDoubleLinkSingleLinkFiber i D S)
    (z : mckayWormaldDSwitchingReverseInitialChoice n d) :
    mckayWormaldDSwitchingReverseY3P1P5Raw p.1.1.1.1 z ↔
      D.Adj ((p.1.1.1.1).1 (z.1.1, z.1.2.1.1)).1
          ((p.1.1.1.1).1 (z.2.1, z.2.2.1.1)).1 ∨
        S.Adj ((p.1.1.1.1).1 (z.1.1, z.1.2.1.1)).1
          ((p.1.1.1.1).1 (z.2.1, z.2.2.1.1)).1 := by
  have hprofile :=
    mckayWormaldDoubleLinkSingleLinkFiber_cellMultiplicity_eq_profile
      i D S hiell hit p
  simp [mckayWormaldDSwitchingReverseY3P1P5Raw, hprofile]
  by_cases hD :
      D.Adj ((p.1.1.1.1).1 (z.1.1, z.1.2.1.1)).1
        ((p.1.1.1.1).1 (z.2.1, z.2.2.1.1)).1 <;>
    by_cases hS :
        S.Adj ((p.1.1.1.1).1 (z.1.1, z.1.2.1.1)).1
          ((p.1.1.1.1).1 (z.2.1, z.2.2.1.1)).1 <;>
      simp [hD, hS]

/-- The `{p4,p8}` case of raw `Y₃` has the same adjacency form, for the second ports. -/
theorem mckayWormaldDSwitchingReverseY3P4P8Raw_iff_fixedDResidualAdjacency
    {n d : ℕ} {i : mckayWormaldClassIndex n d}
    {D S : SimpleGraph (Fin n)}
    (hiell : i.1.1 = 0) (hit : i.2.2.1 = 0)
    (p : mckayWormaldDoubleLinkSingleLinkFiber i D S)
    (z : mckayWormaldDSwitchingReverseInitialChoice n d) :
    mckayWormaldDSwitchingReverseY3P4P8Raw p.1.1.1.1 z ↔
      D.Adj ((p.1.1.1.1).1 (z.1.1, z.1.2.1.2)).1
          ((p.1.1.1.1).1 (z.2.1, z.2.2.1.2)).1 ∨
        S.Adj ((p.1.1.1.1).1 (z.1.1, z.1.2.1.2)).1
          ((p.1.1.1.1).1 (z.2.1, z.2.2.1.2)).1 := by
  have hprofile :=
    mckayWormaldDoubleLinkSingleLinkFiber_cellMultiplicity_eq_profile
      i D S hiell hit p
  simp [mckayWormaldDSwitchingReverseY3P4P8Raw, hprofile]
  by_cases hD :
      D.Adj ((p.1.1.1.1).1 (z.1.1, z.1.2.1.2)).1
        ((p.1.1.1.1).1 (z.2.1, z.2.2.1.2)).1 <;>
    by_cases hS :
        S.Adj ((p.1.1.1.1).1 (z.1.1, z.1.2.1.2)).1
          ((p.1.1.1.1).1 (z.2.1, z.2.2.1.2)).1 <;>
      simp [hD, hS]

/-- For the pairing given by a port assignment, the reverse choice lies in `Y₂` and in the
`{p1,p5}` case of raw `Y₃` exactly when it is not in `Y₁`, its two cells are adjacent in `D ∪ S`,
and its first endpoint pair is adjacent in `D ∪ S`. -/
theorem mckayWormaldDSwitchingReverseY2Y3P1P5_iff_portAssignmentSupport
    {n d : ℕ}
    (D S : SimpleGraph (Fin n))
    (hdisjoint : Disjoint D S)
    (A : mckayWormaldDSPortAssignment (d := d) D S)
    (z : mckayWormaldDSwitchingReverseInitialChoice n d) :
    mckayWormaldDSwitchingReverseY2
        (mckayWormaldDSPortAssignmentPairing D S A) z ∧
      mckayWormaldDSwitchingReverseY3P1P5Raw
        (mckayWormaldDSPortAssignmentPairing D S A) z ↔
    ¬ mckayWormaldDSwitchingReverseY1
        (mckayWormaldDSPortAssignmentPairing D S A) z ∧
      (D.Adj z.1.1 z.2.1 ∨ S.Adj z.1.1 z.2.1) ∧
      (D.Adj
          (mckayWormaldDSwitchingReverseY3P1P5PortSupportPair D S A z).1
          (mckayWormaldDSwitchingReverseY3P1P5PortSupportPair D S A z).2 ∨
        S.Adj
          (mckayWormaldDSwitchingReverseY3P1P5PortSupportPair D S A z).1
          (mckayWormaldDSwitchingReverseY3P1P5PortSupportPair D S A z).2) := by
  have hprofile : ∀ u v : Fin n,
      pairingCellMultiplicity
          (mckayWormaldDSPortAssignmentPairing D S A) u v =
        if D.Adj u v then 2 else if S.Adj u v then 1 else 0 := by
    intro u v
    exact mckayWormaldDSPortAssignmentPairing_cellMultiplicity_eq_profile
      D S hdisjoint A u v
  have hsupport : ∀ u v : Fin n,
      pairingCellMultiplicity
          (mckayWormaldDSPortAssignmentPairing D S A) u v ≠ 0 ↔
        D.Adj u v ∨ S.Adj u v := by
    intro u v
    rw [hprofile]
    by_cases hD : D.Adj u v <;> by_cases hS : S.Adj u v <;>
      simp [hD, hS]
  change
    (¬ mckayWormaldDSwitchingReverseY1
        (mckayWormaldDSPortAssignmentPairing D S A) z ∧
      pairingCellMultiplicity (mckayWormaldDSPortAssignmentPairing D S A)
        z.1.1 z.2.1 ≠ 0) ∧
      pairingCellMultiplicity (mckayWormaldDSPortAssignmentPairing D S A)
        (mckayWormaldDSIncidenceEndpoint (A z.1.1 z.1.2.1.1))
        (mckayWormaldDSIncidenceEndpoint (A z.2.1 z.2.2.1.1)) ≠ 0 ↔ _
  rw [hsupport, hsupport]
  simp [mckayWormaldDSwitchingReverseY3P1P5PortSupportPair, and_assoc]

/-- The same characterization for the `{p4,p8}` case, with the second endpoint pair. -/
theorem mckayWormaldDSwitchingReverseY2Y3P4P8_iff_portAssignmentSupport
    {n d : ℕ}
    (D S : SimpleGraph (Fin n))
    (hdisjoint : Disjoint D S)
    (A : mckayWormaldDSPortAssignment (d := d) D S)
    (z : mckayWormaldDSwitchingReverseInitialChoice n d) :
    mckayWormaldDSwitchingReverseY2
        (mckayWormaldDSPortAssignmentPairing D S A) z ∧
      mckayWormaldDSwitchingReverseY3P4P8Raw
        (mckayWormaldDSPortAssignmentPairing D S A) z ↔
    ¬ mckayWormaldDSwitchingReverseY1
        (mckayWormaldDSPortAssignmentPairing D S A) z ∧
      (D.Adj z.1.1 z.2.1 ∨ S.Adj z.1.1 z.2.1) ∧
      (D.Adj
          (mckayWormaldDSwitchingReverseY3P4P8PortSupportPair D S A z).1
          (mckayWormaldDSwitchingReverseY3P4P8PortSupportPair D S A z).2 ∨
        S.Adj
          (mckayWormaldDSwitchingReverseY3P4P8PortSupportPair D S A z).1
          (mckayWormaldDSwitchingReverseY3P4P8PortSupportPair D S A z).2) := by
  have hprofile : ∀ u v : Fin n,
      pairingCellMultiplicity
          (mckayWormaldDSPortAssignmentPairing D S A) u v =
        if D.Adj u v then 2 else if S.Adj u v then 1 else 0 := by
    intro u v
    exact mckayWormaldDSPortAssignmentPairing_cellMultiplicity_eq_profile
      D S hdisjoint A u v
  have hsupport : ∀ u v : Fin n,
      pairingCellMultiplicity
          (mckayWormaldDSPortAssignmentPairing D S A) u v ≠ 0 ↔
        D.Adj u v ∨ S.Adj u v := by
    intro u v
    rw [hprofile]
    by_cases hD : D.Adj u v <;> by_cases hS : S.Adj u v <;>
      simp [hD, hS]
  change
    (¬ mckayWormaldDSwitchingReverseY1
        (mckayWormaldDSPortAssignmentPairing D S A) z ∧
      pairingCellMultiplicity (mckayWormaldDSPortAssignmentPairing D S A)
        z.1.1 z.2.1 ≠ 0) ∧
      pairingCellMultiplicity (mckayWormaldDSPortAssignmentPairing D S A)
        (mckayWormaldDSIncidenceEndpoint (A z.1.1 z.1.2.1.2))
        (mckayWormaldDSIncidenceEndpoint (A z.2.1 z.2.2.1.2)) ≠ 0 ↔ _
  rw [hsupport, hsupport]
  simp [mckayWormaldDSwitchingReverseY3P4P8PortSupportPair, and_assoc]

/-- For an endpoint tuple of the `{p1,p5}` case: the two cells of `z` are adjacent in `D ∪ S`, and
so are the endpoints of the first endpoint pair.  The second endpoint pair is unconstrained. -/
def mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointSupported
    {n d : ℕ} (D S : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (x : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z) : Prop :=
  (D.Adj z.1.1 z.2.1 ∨ S.Adj z.1.1 z.2.1) ∧
    (D.Adj (mckayWormaldDSIncidenceEndpoint x.1.1)
        (mckayWormaldDSIncidenceEndpoint x.2.1) ∨
      S.Adj (mckayWormaldDSIncidenceEndpoint x.1.1)
        (mckayWormaldDSIncidenceEndpoint x.2.1))

/-- For an endpoint tuple of the `{p4,p8}` case: the two cells of `z` are adjacent in `D ∪ S`, and
so are the endpoints of the second endpoint pair.  The first endpoint pair is unconstrained. -/
def mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointSupported
    {n d : ℕ} (D S : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (x : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z) : Prop :=
  (D.Adj z.1.1 z.2.1 ∨ S.Adj z.1.1 z.2.1) ∧
    (D.Adj (mckayWormaldDSIncidenceEndpoint x.1.2)
        (mckayWormaldDSIncidenceEndpoint x.2.2) ∨
      S.Adj (mckayWormaldDSIncidenceEndpoint x.1.2)
        (mckayWormaldDSIncidenceEndpoint x.2.2))

/-- Exact reindexing of the port-assignment count for the `Y₂`/`{p1,p5}` case by endpoint fibers.
The `¬Y₁` condition is kept in the endpoint fiber. -/
theorem mckayWormaldDSwitchingReverseY2Y3P1P5_portAssignment_eq_endpointFiberSum
    {n d : ℕ} (D S : SimpleGraph (Fin n))
    (hdisjoint : Disjoint D S) :
    (∑ A : mckayWormaldDSPortAssignment (d := d) D S,
      Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
        mckayWormaldDSwitchingReverseY2
            (mckayWormaldDSPortAssignmentPairing D S A) z ∧
          mckayWormaldDSwitchingReverseY3P1P5Raw
            (mckayWormaldDSPortAssignmentPairing D S A) z}) =
      ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
        ∑ x : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z,
          if mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointSupported D S z x then
            Fintype.card {A : mckayWormaldDSPortAssignment (d := d) D S //
              mckayWormaldDSwitchingReverseY3PortEndpointTuple D S A z = x ∧
                ¬ mckayWormaldDSwitchingReverseY1
                  (mckayWormaldDSPortAssignmentPairing D S A) z}
          else 0 := by
  calc
    (∑ A : mckayWormaldDSPortAssignment (d := d) D S,
        Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY2
              (mckayWormaldDSPortAssignmentPairing D S A) z ∧
            mckayWormaldDSwitchingReverseY3P1P5Raw
              (mckayWormaldDSPortAssignmentPairing D S A) z}) =
        ∑ A : mckayWormaldDSPortAssignment (d := d) D S,
          ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
            if
              (mckayWormaldDSwitchingReverseY2
                  (mckayWormaldDSPortAssignmentPairing D S A) z ∧
                mckayWormaldDSwitchingReverseY3P1P5Raw
                  (mckayWormaldDSPortAssignmentPairing D S A) z)
            then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro A hA
      rw [Fintype.card_subtype, Finset.card_filter]
    _ = ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
          ∑ A : mckayWormaldDSPortAssignment (d := d) D S,
            if
              (mckayWormaldDSwitchingReverseY2
                  (mckayWormaldDSPortAssignmentPairing D S A) z ∧
                mckayWormaldDSwitchingReverseY3P1P5Raw
                  (mckayWormaldDSPortAssignmentPairing D S A) z)
            then 1 else 0 := by
      rw [Finset.sum_comm]
    _ = ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
          ∑ x : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z,
            if mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointSupported D S z x then
              Fintype.card {A : mckayWormaldDSPortAssignment (d := d) D S //
                mckayWormaldDSwitchingReverseY3PortEndpointTuple D S A z = x ∧
                  ¬ mckayWormaldDSwitchingReverseY1
                    (mckayWormaldDSPortAssignmentPairing D S A) z}
            else 0 := by
      apply Finset.sum_congr rfl
      intro z hz
      let f :
          mckayWormaldDSPortAssignment (d := d) D S →
            mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z :=
        fun A => mckayWormaldDSwitchingReverseY3PortEndpointTuple D S A z
      let e :
          (Σ x : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z,
            {A : mckayWormaldDSPortAssignment (d := d) D S // f A = x}) ≃
            mckayWormaldDSPortAssignment (d := d) D S :=
        Equiv.sigmaFiberEquiv f
      have hReindex :
          (∑ A : mckayWormaldDSPortAssignment (d := d) D S,
              if
                (mckayWormaldDSwitchingReverseY2
                    (mckayWormaldDSPortAssignmentPairing D S A) z ∧
                  mckayWormaldDSwitchingReverseY3P1P5Raw
                    (mckayWormaldDSPortAssignmentPairing D S A) z)
              then 1 else 0) =
            ∑ y : (Σ x : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z,
              {A : mckayWormaldDSPortAssignment (d := d) D S // f A = x}),
              if
                (mckayWormaldDSwitchingReverseY2
                    (mckayWormaldDSPortAssignmentPairing D S y.2.1) z ∧
                  mckayWormaldDSwitchingReverseY3P1P5Raw
                    (mckayWormaldDSPortAssignmentPairing D S y.2.1) z)
              then 1 else 0 := by
        apply Fintype.sum_equiv e.symm
        intro A
        rfl
      rw [hReindex, Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro x hx
      have hevent :
          ∀ a : {A : mckayWormaldDSPortAssignment (d := d) D S // f A = x},
            (mckayWormaldDSwitchingReverseY2
                (mckayWormaldDSPortAssignmentPairing D S a.1) z ∧
              mckayWormaldDSwitchingReverseY3P1P5Raw
                (mckayWormaldDSPortAssignmentPairing D S a.1) z) ↔
              mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointSupported D S z x ∧
                ¬ mckayWormaldDSwitchingReverseY1
                  (mckayWormaldDSPortAssignmentPairing D S a.1) z := by
        intro a
        have hbridge :=
          mckayWormaldDSwitchingReverseY2Y3P1P5_iff_portAssignmentSupport
            D S hdisjoint a.1 z
        have hax :
            mckayWormaldDSwitchingReverseY3PortEndpointTuple D S a.1 z = x := a.2
        calc
          (mckayWormaldDSwitchingReverseY2
              (mckayWormaldDSPortAssignmentPairing D S a.1) z ∧
            mckayWormaldDSwitchingReverseY3P1P5Raw
              (mckayWormaldDSPortAssignmentPairing D S a.1) z) ↔
              ¬ mckayWormaldDSwitchingReverseY1
                  (mckayWormaldDSPortAssignmentPairing D S a.1) z ∧
                mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointSupported
                  D S z
                    (mckayWormaldDSwitchingReverseY3PortEndpointTuple D S a.1 z) := by
                simpa [mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointSupported,
                  mckayWormaldDSwitchingReverseY3PortEndpointTuple,
                  mckayWormaldDSwitchingReverseY3P1P5PortSupportPair] using hbridge
          _ ↔ mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointSupported D S z x ∧
                ¬ mckayWormaldDSwitchingReverseY1
                  (mckayWormaldDSPortAssignmentPairing D S a.1) z := by
            rw [hax]
            constructor
            · intro h
              exact ⟨h.2, h.1⟩
            · intro h
              exact ⟨h.2, h.1⟩
      have hcard :
          (∑ a : {A : mckayWormaldDSPortAssignment (d := d) D S // f A = x},
              if
                (mckayWormaldDSwitchingReverseY2
                    (mckayWormaldDSPortAssignmentPairing D S a.1) z ∧
                  mckayWormaldDSwitchingReverseY3P1P5Raw
                    (mckayWormaldDSPortAssignmentPairing D S a.1) z)
              then 1 else 0) =
            if mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointSupported D S z x then
              Fintype.card {A : mckayWormaldDSPortAssignment (d := d) D S //
                f A = x ∧
                  ¬ mckayWormaldDSwitchingReverseY1
                    (mckayWormaldDSPortAssignmentPairing D S A) z}
            else 0 := by
        by_cases hs : mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointSupported D S z x
        · have hsum :
              (∑ a : {A : mckayWormaldDSPortAssignment (d := d) D S // f A = x},
                  if
                    (mckayWormaldDSwitchingReverseY2
                        (mckayWormaldDSPortAssignmentPairing D S a.1) z ∧
                      mckayWormaldDSwitchingReverseY3P1P5Raw
                        (mckayWormaldDSPortAssignmentPairing D S a.1) z)
                  then 1 else 0) =
                Fintype.card {a : {A : mckayWormaldDSPortAssignment (d := d) D S //
                  f A = x} //
                  ¬ mckayWormaldDSwitchingReverseY1
                    (mckayWormaldDSPortAssignmentPairing D S a.1) z} := by
            have heval : ∀ a : {A : mckayWormaldDSPortAssignment (d := d) D S //
                f A = x},
                (if
                    (mckayWormaldDSwitchingReverseY2
                        (mckayWormaldDSPortAssignmentPairing D S a.1) z ∧
                      mckayWormaldDSwitchingReverseY3P1P5Raw
                        (mckayWormaldDSPortAssignmentPairing D S a.1) z)
                  then 1 else 0) =
                  if ¬ mckayWormaldDSwitchingReverseY1
                    (mckayWormaldDSPortAssignmentPairing D S a.1) z then 1 else 0 := by
              intro a
              by_cases hE :
                  mckayWormaldDSwitchingReverseY2
                      (mckayWormaldDSPortAssignmentPairing D S a.1) z ∧
                    mckayWormaldDSwitchingReverseY3P1P5Raw
                      (mckayWormaldDSPortAssignmentPairing D S a.1) z
              · have hN := (hevent a).mp hE
                simp [hE, hN.2]
              · have hnotN : ¬¬ mckayWormaldDSwitchingReverseY1
                    (mckayWormaldDSPortAssignmentPairing D S a.1) z := by
                  intro hN
                  exact hE ((hevent a).mpr ⟨hs, hN⟩)
                simp [hE, hnotN]
            simp_rw [heval]
            rw [Fintype.card_subtype, Finset.card_filter]
          have heq :
              {a : {A : mckayWormaldDSPortAssignment (d := d) D S // f A = x} //
                ¬ mckayWormaldDSwitchingReverseY1
                  (mckayWormaldDSPortAssignmentPairing D S a.1) z} ≃
                {A : mckayWormaldDSPortAssignment (d := d) D S //
                  f A = x ∧
                    ¬ mckayWormaldDSwitchingReverseY1
                      (mckayWormaldDSPortAssignmentPairing D S A) z} :=
            { toFun := fun a => ⟨a.1.1, a.1.2, a.2⟩
              invFun := fun a => ⟨⟨a.1, a.2.1⟩, a.2.2⟩
              left_inv := by intro a; rfl
              right_inv := by intro a; rfl }
          rw [ite_eq_left hs, hsum, Fintype.card_congr heq]
        · have hnot : ∀ a : {A : mckayWormaldDSPortAssignment (d := d) D S // f A = x},
              ¬ (mckayWormaldDSwitchingReverseY2
                  (mckayWormaldDSPortAssignmentPairing D S a.1) z ∧
                mckayWormaldDSwitchingReverseY3P1P5Raw
                  (mckayWormaldDSPortAssignmentPairing D S a.1) z) := by
            intro a h
            exact hs (hevent a |>.mp h).1
          calc
            (∑ a : {A : mckayWormaldDSPortAssignment (d := d) D S // f A = x},
                if
                  (mckayWormaldDSwitchingReverseY2
                      (mckayWormaldDSPortAssignmentPairing D S a.1) z ∧
                    mckayWormaldDSwitchingReverseY3P1P5Raw
                      (mckayWormaldDSPortAssignmentPairing D S a.1) z)
                then 1 else 0) =
              ∑ _a : {A : mckayWormaldDSPortAssignment (d := d) D S // f A = x}, 0 := by
                apply Finset.sum_congr rfl
                intro a ha
                exact ite_eq_right (hnot a)
            _ = 0 := by simp
            _ = if mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointSupported D S z x then
                  Fintype.card {A : mckayWormaldDSPortAssignment (d := d) D S //
                    f A = x ∧
                      ¬ mckayWormaldDSwitchingReverseY1
                        (mckayWormaldDSPortAssignmentPairing D S A) z}
                else 0 := by simp [hs]
      exact hcard

/-- Exact reindexing of the port-assignment count for the `Y₂`/`{p4,p8}` case by endpoint fibers. -/
theorem mckayWormaldDSwitchingReverseY2Y3P4P8_portAssignment_eq_endpointFiberSum
    {n d : ℕ} (D S : SimpleGraph (Fin n))
    (hdisjoint : Disjoint D S) :
    (∑ A : mckayWormaldDSPortAssignment (d := d) D S,
      Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
        mckayWormaldDSwitchingReverseY2
            (mckayWormaldDSPortAssignmentPairing D S A) z ∧
          mckayWormaldDSwitchingReverseY3P4P8Raw
            (mckayWormaldDSPortAssignmentPairing D S A) z}) =
      ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
        ∑ x : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z,
          if mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointSupported D S z x then
            Fintype.card {A : mckayWormaldDSPortAssignment (d := d) D S //
              mckayWormaldDSwitchingReverseY3PortEndpointTuple D S A z = x ∧
                ¬ mckayWormaldDSwitchingReverseY1
                  (mckayWormaldDSPortAssignmentPairing D S A) z}
          else 0 := by
  calc
    (∑ A : mckayWormaldDSPortAssignment (d := d) D S,
        Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY2
              (mckayWormaldDSPortAssignmentPairing D S A) z ∧
            mckayWormaldDSwitchingReverseY3P4P8Raw
              (mckayWormaldDSPortAssignmentPairing D S A) z}) =
        ∑ A : mckayWormaldDSPortAssignment (d := d) D S,
          ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
            if
              (mckayWormaldDSwitchingReverseY2
                  (mckayWormaldDSPortAssignmentPairing D S A) z ∧
                mckayWormaldDSwitchingReverseY3P4P8Raw
                  (mckayWormaldDSPortAssignmentPairing D S A) z)
            then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro A hA
      rw [Fintype.card_subtype, Finset.card_filter]
    _ = ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
          ∑ A : mckayWormaldDSPortAssignment (d := d) D S,
            if
              (mckayWormaldDSwitchingReverseY2
                  (mckayWormaldDSPortAssignmentPairing D S A) z ∧
                mckayWormaldDSwitchingReverseY3P4P8Raw
                  (mckayWormaldDSPortAssignmentPairing D S A) z)
            then 1 else 0 := by
      rw [Finset.sum_comm]
    _ = ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
          ∑ x : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z,
            if mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointSupported D S z x then
              Fintype.card {A : mckayWormaldDSPortAssignment (d := d) D S //
                mckayWormaldDSwitchingReverseY3PortEndpointTuple D S A z = x ∧
                  ¬ mckayWormaldDSwitchingReverseY1
                    (mckayWormaldDSPortAssignmentPairing D S A) z}
            else 0 := by
      apply Finset.sum_congr rfl
      intro z hz
      let f :
          mckayWormaldDSPortAssignment (d := d) D S →
            mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z :=
        fun A => mckayWormaldDSwitchingReverseY3PortEndpointTuple D S A z
      let e :
          (Σ x : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z,
            {A : mckayWormaldDSPortAssignment (d := d) D S // f A = x}) ≃
            mckayWormaldDSPortAssignment (d := d) D S :=
        Equiv.sigmaFiberEquiv f
      have hReindex :
          (∑ A : mckayWormaldDSPortAssignment (d := d) D S,
              if
                (mckayWormaldDSwitchingReverseY2
                    (mckayWormaldDSPortAssignmentPairing D S A) z ∧
                  mckayWormaldDSwitchingReverseY3P4P8Raw
                    (mckayWormaldDSPortAssignmentPairing D S A) z)
              then 1 else 0) =
            ∑ y : (Σ x : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z,
              {A : mckayWormaldDSPortAssignment (d := d) D S // f A = x}),
              if
                (mckayWormaldDSwitchingReverseY2
                    (mckayWormaldDSPortAssignmentPairing D S y.2.1) z ∧
                  mckayWormaldDSwitchingReverseY3P4P8Raw
                    (mckayWormaldDSPortAssignmentPairing D S y.2.1) z)
              then 1 else 0 := by
        apply Fintype.sum_equiv e.symm
        intro A
        rfl
      rw [hReindex, Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro x hx
      have hevent :
          ∀ a : {A : mckayWormaldDSPortAssignment (d := d) D S // f A = x},
            (mckayWormaldDSwitchingReverseY2
                (mckayWormaldDSPortAssignmentPairing D S a.1) z ∧
              mckayWormaldDSwitchingReverseY3P4P8Raw
                (mckayWormaldDSPortAssignmentPairing D S a.1) z) ↔
              mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointSupported D S z x ∧
                ¬ mckayWormaldDSwitchingReverseY1
                  (mckayWormaldDSPortAssignmentPairing D S a.1) z := by
        intro a
        have hbridge :=
          mckayWormaldDSwitchingReverseY2Y3P4P8_iff_portAssignmentSupport
            D S hdisjoint a.1 z
        have hax :
            mckayWormaldDSwitchingReverseY3PortEndpointTuple D S a.1 z = x := a.2
        calc
          (mckayWormaldDSwitchingReverseY2
              (mckayWormaldDSPortAssignmentPairing D S a.1) z ∧
            mckayWormaldDSwitchingReverseY3P4P8Raw
              (mckayWormaldDSPortAssignmentPairing D S a.1) z) ↔
              ¬ mckayWormaldDSwitchingReverseY1
                  (mckayWormaldDSPortAssignmentPairing D S a.1) z ∧
                mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointSupported
                  D S z
                    (mckayWormaldDSwitchingReverseY3PortEndpointTuple D S a.1 z) := by
                simpa [mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointSupported,
                  mckayWormaldDSwitchingReverseY3PortEndpointTuple,
                  mckayWormaldDSwitchingReverseY3P4P8PortSupportPair] using hbridge
          _ ↔ mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointSupported D S z x ∧
                ¬ mckayWormaldDSwitchingReverseY1
                  (mckayWormaldDSPortAssignmentPairing D S a.1) z := by
            rw [hax]
            constructor
            · intro h
              exact ⟨h.2, h.1⟩
            · intro h
              exact ⟨h.2, h.1⟩
      have hcard :
          (∑ a : {A : mckayWormaldDSPortAssignment (d := d) D S // f A = x},
              if
                (mckayWormaldDSwitchingReverseY2
                    (mckayWormaldDSPortAssignmentPairing D S a.1) z ∧
                  mckayWormaldDSwitchingReverseY3P4P8Raw
                    (mckayWormaldDSPortAssignmentPairing D S a.1) z)
              then 1 else 0) =
            if mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointSupported D S z x then
              Fintype.card {A : mckayWormaldDSPortAssignment (d := d) D S //
                f A = x ∧
                  ¬ mckayWormaldDSwitchingReverseY1
                    (mckayWormaldDSPortAssignmentPairing D S A) z}
            else 0 := by
        by_cases hs : mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointSupported D S z x
        · have hsum :
              (∑ a : {A : mckayWormaldDSPortAssignment (d := d) D S // f A = x},
                  if
                    (mckayWormaldDSwitchingReverseY2
                        (mckayWormaldDSPortAssignmentPairing D S a.1) z ∧
                      mckayWormaldDSwitchingReverseY3P4P8Raw
                        (mckayWormaldDSPortAssignmentPairing D S a.1) z)
                  then 1 else 0) =
                Fintype.card {a : {A : mckayWormaldDSPortAssignment (d := d) D S //
                  f A = x} //
                  ¬ mckayWormaldDSwitchingReverseY1
                    (mckayWormaldDSPortAssignmentPairing D S a.1) z} := by
            have heval : ∀ a : {A : mckayWormaldDSPortAssignment (d := d) D S // f A = x},
                (if
                    (mckayWormaldDSwitchingReverseY2
                        (mckayWormaldDSPortAssignmentPairing D S a.1) z ∧
                      mckayWormaldDSwitchingReverseY3P4P8Raw
                        (mckayWormaldDSPortAssignmentPairing D S a.1) z)
                  then 1 else 0) =
                  if ¬ mckayWormaldDSwitchingReverseY1
                    (mckayWormaldDSPortAssignmentPairing D S a.1) z then 1 else 0 := by
              intro a
              by_cases hE :
                  mckayWormaldDSwitchingReverseY2
                      (mckayWormaldDSPortAssignmentPairing D S a.1) z ∧
                    mckayWormaldDSwitchingReverseY3P4P8Raw
                      (mckayWormaldDSPortAssignmentPairing D S a.1) z
              · have hN := (hevent a).mp hE
                simp [hE, hN.2]
              · have hnotN : ¬¬ mckayWormaldDSwitchingReverseY1
                    (mckayWormaldDSPortAssignmentPairing D S a.1) z := by
                  intro hN
                  exact hE ((hevent a).mpr ⟨hs, hN⟩)
                simp [hE, hnotN]
            simp_rw [heval]
            rw [Fintype.card_subtype, Finset.card_filter]
          have heq :
              {a : {A : mckayWormaldDSPortAssignment (d := d) D S // f A = x} //
                ¬ mckayWormaldDSwitchingReverseY1
                  (mckayWormaldDSPortAssignmentPairing D S a.1) z} ≃
                {A : mckayWormaldDSPortAssignment (d := d) D S //
                  f A = x ∧
                    ¬ mckayWormaldDSwitchingReverseY1
                      (mckayWormaldDSPortAssignmentPairing D S A) z} :=
            { toFun := fun a => ⟨a.1.1, a.1.2, a.2⟩
              invFun := fun a => ⟨⟨a.1, a.2.1⟩, a.2.2⟩
              left_inv := by intro a; rfl
              right_inv := by intro a; rfl }
          rw [ite_eq_left hs, hsum, Fintype.card_congr heq]
        · have hnot : ∀ a : {A : mckayWormaldDSPortAssignment (d := d) D S // f A = x},
              ¬ (mckayWormaldDSwitchingReverseY2
                  (mckayWormaldDSPortAssignmentPairing D S a.1) z ∧
                mckayWormaldDSwitchingReverseY3P4P8Raw
                  (mckayWormaldDSPortAssignmentPairing D S a.1) z) := by
            intro a h
            exact hs (hevent a |>.mp h).1
          calc
            (∑ a : {A : mckayWormaldDSPortAssignment (d := d) D S // f A = x},
                if
                  (mckayWormaldDSwitchingReverseY2
                      (mckayWormaldDSPortAssignmentPairing D S a.1) z ∧
                    mckayWormaldDSwitchingReverseY3P4P8Raw
                      (mckayWormaldDSPortAssignmentPairing D S a.1) z)
                then 1 else 0) =
              ∑ _a : {A : mckayWormaldDSPortAssignment (d := d) D S // f A = x}, 0 := by
                apply Finset.sum_congr rfl
                intro a ha
                exact ite_eq_right (hnot a)
            _ = 0 := by simp
            _ = if mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointSupported D S z x then
                  Fintype.card {A : mckayWormaldDSPortAssignment (d := d) D S //
                    f A = x ∧
                      ¬ mckayWormaldDSwitchingReverseY1
                        (mckayWormaldDSPortAssignmentPairing D S A) z}
                else 0 := by simp [hs]
      exact hcard

/-- The endpoint fibers of the `{p1,p5}` case are bounded by the unrestricted factorial fiber.  The
adjacency of the two source cells gives the distinct-cell hypothesis of the factorial count, and
endpoint collisions contribute zero. -/
theorem mckayWormaldDSwitchingReverseY2Y3P1P5_portAssignment_le_endpointFiberSum
    {n d : ℕ} (D S : SimpleGraph (Fin n))
    (hprofile : ∀ r : Fin n, S.degree r + 2 * D.degree r = d)
    (hdisjoint : Disjoint D S) :
    (∑ A : mckayWormaldDSPortAssignment (d := d) D S,
      Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
        mckayWormaldDSwitchingReverseY2
            (mckayWormaldDSPortAssignmentPairing D S A) z ∧
          mckayWormaldDSwitchingReverseY3P1P5Raw
            (mckayWormaldDSPortAssignmentPairing D S A) z}) ≤
      ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
        ∑ x : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z,
          if
            mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointSupported D S z x ∧
              x.1.1 ≠ x.1.2 ∧ x.2.1 ≠ x.2.2
          then
            (d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2)
          else 0 := by
  have hexact :=
    mckayWormaldDSwitchingReverseY2Y3P1P5_portAssignment_eq_endpointFiberSum
      (d := d) D S hdisjoint
  let K : ℕ := (d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2)
  calc
    (∑ A : mckayWormaldDSPortAssignment (d := d) D S,
        Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY2
              (mckayWormaldDSPortAssignmentPairing D S A) z ∧
            mckayWormaldDSwitchingReverseY3P1P5Raw
              (mckayWormaldDSPortAssignmentPairing D S A) z}) =
        ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
          ∑ x : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z,
            if mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointSupported D S z x then
              Fintype.card {A : mckayWormaldDSPortAssignment (d := d) D S //
                mckayWormaldDSwitchingReverseY3PortEndpointTuple D S A z = x ∧
                  ¬ mckayWormaldDSwitchingReverseY1
                    (mckayWormaldDSPortAssignmentPairing D S A) z}
            else 0 := hexact
    _ ≤ ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
          ∑ x : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z,
            if
              mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointSupported D S z x ∧
                x.1.1 ≠ x.1.2 ∧ x.2.1 ≠ x.2.2
            then K else 0 := by
      apply Finset.sum_le_sum
      intro z hz
      apply Finset.sum_le_sum
      intro x hx
      let E := {A : mckayWormaldDSPortAssignment (d := d) D S //
        mckayWormaldDSwitchingReverseY3PortEndpointTuple D S A z = x ∧
          ¬ mckayWormaldDSwitchingReverseY1
            (mckayWormaldDSPortAssignmentPairing D S A) z}
      let F := {A : mckayWormaldDSPortAssignment (d := d) D S //
        mckayWormaldDSwitchingReverseY3PortEndpointTuple D S A z = x}
      have hEF : Fintype.card E ≤ Fintype.card F := by
        let f : E → F := fun A => ⟨A.1, A.2.1⟩
        exact Fintype.card_le_of_injective f (by
          intro A B hAB
          apply Subtype.ext
          exact congrArg (fun C : F => C.1) hAB)
      by_cases hs : mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointSupported D S z x
      · have hcell : z.1.1 ≠ z.2.1 := by
          intro hcell
          rcases hs.1 with hD | hS
          · rw [← hcell] at hD
            exact D.irrefl hD
          · rw [← hcell] at hS
            exact S.irrefl hS
        by_cases hfirst : x.1.1 = x.1.2
        · have hzero :=
            mckayWormaldDSwitchingReverseY3EndpointFiber_card_eq_zero_of_firstPair_collision
              D S z x hfirst
          have htarget : ¬ (mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointSupported
              D S z x ∧ x.1.1 ≠ x.1.2 ∧ x.2.1 ≠ x.2.2) := by
            simp [hfirst]
          rw [ite_eq_left hs, ite_eq_right htarget]
          simpa [F, hzero] using hEF
        · by_cases hsecond : x.2.1 = x.2.2
          · have hzero :=
              mckayWormaldDSwitchingReverseY3EndpointFiber_card_eq_zero_of_secondPair_collision
                D S z x hsecond
            have htarget : ¬ (mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointSupported
                D S z x ∧ x.1.1 ≠ x.1.2 ∧ x.2.1 ≠ x.2.2) := by
              simp [hsecond]
            rw [ite_eq_left hs, ite_eq_right htarget]
            simpa [F, hzero] using hEF
          · have htarget :=
              mckayWormaldDSwitchingReverseY3EndpointFiber_card_eq_factorial
                D S z x hprofile hcell hfirst hsecond
            rw [ite_eq_left hs, ite_eq_left ⟨hs, hfirst, hsecond⟩]
            calc
              Fintype.card E ≤ Fintype.card F := hEF
              _ = K := by simpa [F, K] using htarget
      · have htarget : ¬ (mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointSupported
            D S z x ∧ x.1.1 ≠ x.1.2 ∧ x.2.1 ≠ x.2.2) := by
          intro h
          exact hs h.1
        rw [ite_eq_right hs, ite_eq_right htarget]
    _ = ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
          ∑ x : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z,
            if
              mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointSupported D S z x ∧
                x.1.1 ≠ x.1.2 ∧ x.2.1 ≠ x.2.2
            then K else 0 := by
      rfl
    _ = ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
          ∑ x : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z,
            if
              mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointSupported D S z x ∧
                x.1.1 ≠ x.1.2 ∧ x.2.1 ≠ x.2.2
            then (d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2)
            else 0 := by
      simp [K]


/-- The endpoint fibers of the `{p4,p8}` case are bounded by the unrestricted factorial fiber. -/
theorem mckayWormaldDSwitchingReverseY2Y3P4P8_portAssignment_le_endpointFiberSum
    {n d : ℕ} (D S : SimpleGraph (Fin n))
    (hprofile : ∀ r : Fin n, S.degree r + 2 * D.degree r = d)
    (hdisjoint : Disjoint D S) :
    (∑ A : mckayWormaldDSPortAssignment (d := d) D S,
      Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
        mckayWormaldDSwitchingReverseY2
            (mckayWormaldDSPortAssignmentPairing D S A) z ∧
          mckayWormaldDSwitchingReverseY3P4P8Raw
            (mckayWormaldDSPortAssignmentPairing D S A) z}) ≤
      ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
        ∑ x : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z,
          if
            mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointSupported D S z x ∧
              x.1.1 ≠ x.1.2 ∧ x.2.1 ≠ x.2.2
          then
            (d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2)
          else 0 := by
  have hexact :=
    mckayWormaldDSwitchingReverseY2Y3P4P8_portAssignment_eq_endpointFiberSum
      (d := d) D S hdisjoint
  let K : ℕ := (d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2)
  calc
    (∑ A : mckayWormaldDSPortAssignment (d := d) D S,
        Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY2
              (mckayWormaldDSPortAssignmentPairing D S A) z ∧
            mckayWormaldDSwitchingReverseY3P4P8Raw
              (mckayWormaldDSPortAssignmentPairing D S A) z}) =
        ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
          ∑ x : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z,
            if mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointSupported D S z x then
              Fintype.card {A : mckayWormaldDSPortAssignment (d := d) D S //
                mckayWormaldDSwitchingReverseY3PortEndpointTuple D S A z = x ∧
                  ¬ mckayWormaldDSwitchingReverseY1
                    (mckayWormaldDSPortAssignmentPairing D S A) z}
            else 0 := hexact
    _ ≤ ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
          ∑ x : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z,
            if
              mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointSupported D S z x ∧
                x.1.1 ≠ x.1.2 ∧ x.2.1 ≠ x.2.2
            then K else 0 := by
      apply Finset.sum_le_sum
      intro z hz
      apply Finset.sum_le_sum
      intro x hx
      let E := {A : mckayWormaldDSPortAssignment (d := d) D S //
        mckayWormaldDSwitchingReverseY3PortEndpointTuple D S A z = x ∧
          ¬ mckayWormaldDSwitchingReverseY1
            (mckayWormaldDSPortAssignmentPairing D S A) z}
      let F := {A : mckayWormaldDSPortAssignment (d := d) D S //
        mckayWormaldDSwitchingReverseY3PortEndpointTuple D S A z = x}
      have hEF : Fintype.card E ≤ Fintype.card F := by
        let f : E → F := fun A => ⟨A.1, A.2.1⟩
        exact Fintype.card_le_of_injective f (by
          intro A B hAB
          apply Subtype.ext
          exact congrArg (fun C : F => C.1) hAB)
      by_cases hs : mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointSupported D S z x
      · have hcell : z.1.1 ≠ z.2.1 := by
          intro hcell
          rcases hs.1 with hD | hS
          · rw [← hcell] at hD
            exact D.irrefl hD
          · rw [← hcell] at hS
            exact S.irrefl hS
        by_cases hfirst : x.1.1 = x.1.2
        · have hzero :=
            mckayWormaldDSwitchingReverseY3EndpointFiber_card_eq_zero_of_firstPair_collision
              D S z x hfirst
          have htarget : ¬ (mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointSupported
              D S z x ∧ x.1.1 ≠ x.1.2 ∧ x.2.1 ≠ x.2.2) := by
            simp [hfirst]
          rw [ite_eq_left hs, ite_eq_right htarget]
          simpa [F, hzero] using hEF
        · by_cases hsecond : x.2.1 = x.2.2
          · have hzero :=
              mckayWormaldDSwitchingReverseY3EndpointFiber_card_eq_zero_of_secondPair_collision
                D S z x hsecond
            have htarget : ¬ (mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointSupported
                D S z x ∧ x.1.1 ≠ x.1.2 ∧ x.2.1 ≠ x.2.2) := by
              simp [hsecond]
            rw [ite_eq_left hs, ite_eq_right htarget]
            simpa [F, hzero] using hEF
          · have htarget :=
              mckayWormaldDSwitchingReverseY3EndpointFiber_card_eq_factorial
                D S z x hprofile hcell hfirst hsecond
            rw [ite_eq_left hs, ite_eq_left ⟨hs, hfirst, hsecond⟩]
            calc
              Fintype.card E ≤ Fintype.card F := hEF
              _ = K := by simpa [F, K] using htarget
      · have htarget : ¬ (mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointSupported
            D S z x ∧ x.1.1 ≠ x.1.2 ∧ x.2.1 ≠ x.2.2) := by
          intro h
          exact hs h.1
        rw [ite_eq_right hs, ite_eq_right htarget]
    _ = ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
          ∑ x : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z,
            if
              mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointSupported D S z x ∧
                x.1.1 ≠ x.1.2 ∧ x.2.1 ≠ x.2.2
            then K else 0 := by
      rfl
    _ = ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
          ∑ x : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z,
            if
              mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointSupported D S z x ∧
                x.1.1 ≠ x.1.2 ∧ x.2.1 ≠ x.2.2
            then (d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2)
            else 0 := by
      simp [K]

/-- Cell-level support condition for the `{p1,p5}` case: the two cells of `z` are adjacent in
`D ∪ S`, and so is the first endpoint-cell pair of `e`. -/
def mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported
    {n : ℕ} (D S : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n)) : Prop :=
  (D.Adj z.1.1 z.2.1 ∨ S.Adj z.1.1 z.2.1) ∧
    (D.Adj e.1.1 e.1.2 ∨ S.Adj e.1.1 e.1.2)

/-- The count of a fixed endpoint-cell fiber of the `{p1,p5}` case is a product of local factors.
The second endpoint pair has no support condition; its only constraint is the port
noncollision already in the factorial fiber. -/
theorem mckayWormaldDSwitchingReverseY2Y3P1P5EndpointCellFiber_card_eq_localProduct
    {n d : ℕ} (D S : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n)) :
    Fintype.card {x : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z //
      (mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointSupported D S z x ∧
        x.1.1 ≠ x.1.2 ∧ x.2.1 ≠ x.2.2) ∧
        mckayWormaldDSwitchingReverseY3PortEndpointCellTuple D S z x = e} =
      if mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported D S z e then
        Fintype.card {x : (mckayWormaldDSIncidence D S z.1.1 ×
            mckayWormaldDSIncidence D S z.1.1) //
          mckayWormaldDSIncidenceEndpoint x.1 = e.1.1 ∧
            mckayWormaldDSIncidenceEndpoint x.2 = e.2.1 ∧ x.1 ≠ x.2} *
        Fintype.card {x : (mckayWormaldDSIncidence D S z.2.1 ×
            mckayWormaldDSIncidence D S z.2.1) //
          mckayWormaldDSIncidenceEndpoint x.1 = e.1.2 ∧
            mckayWormaldDSIncidenceEndpoint x.2 = e.2.2 ∧ x.1 ≠ x.2}
      else 0 := by
  let G :=
    {x : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z //
      (mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointSupported D S z x ∧
        x.1.1 ≠ x.1.2 ∧ x.2.1 ≠ x.2.2) ∧
        mckayWormaldDSwitchingReverseY3PortEndpointCellTuple D S z x = e}
  let Fv :=
    {x : (mckayWormaldDSIncidence D S z.1.1 ×
        mckayWormaldDSIncidence D S z.1.1) //
      mckayWormaldDSIncidenceEndpoint x.1 = e.1.1 ∧
        mckayWormaldDSIncidenceEndpoint x.2 = e.2.1 ∧ x.1 ≠ x.2}
  let Fw :=
    {x : (mckayWormaldDSIncidence D S z.2.1 ×
        mckayWormaldDSIncidence D S z.2.1) //
      mckayWormaldDSIncidenceEndpoint x.1 = e.1.2 ∧
        mckayWormaldDSIncidenceEndpoint x.2 = e.2.2 ∧ x.1 ≠ x.2}
  have hsupport_map (x :
      mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z)
      (hxe :
        mckayWormaldDSwitchingReverseY3PortEndpointCellTuple D S z x = e) :
      mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointSupported D S z x ↔
        mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported D S z e := by
    rw [← hxe]
    simp only [mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointSupported,
      mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported,
      mckayWormaldDSwitchingReverseY3PortEndpointCellTuple]
  by_cases hs :
      mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported D S z e
  · let eqv : G ≃ Fv × Fw :=
      { toFun := fun x =>
          ⟨⟨(x.1.1.1, x.1.1.2), by
              have hcell := x.2.2
              have hfirst :
                  mckayWormaldDSIncidenceEndpoint x.1.1.1 = e.1.1 := by
                simpa [mckayWormaldDSwitchingReverseY3PortEndpointCellTuple] using
                  congrArg (fun q : (Fin n × Fin n) × (Fin n × Fin n) => q.1.1) hcell
              have hsecond :
                  mckayWormaldDSIncidenceEndpoint x.1.1.2 = e.2.1 := by
                simpa [mckayWormaldDSwitchingReverseY3PortEndpointCellTuple] using
                  congrArg (fun q : (Fin n × Fin n) × (Fin n × Fin n) => q.2.1) hcell
              exact ⟨hfirst, hsecond, x.2.1.2.1⟩⟩,
            ⟨(x.1.2.1, x.1.2.2), by
              have hcell := x.2.2
              have hfirst :
                  mckayWormaldDSIncidenceEndpoint x.1.2.1 = e.1.2 := by
                simpa [mckayWormaldDSwitchingReverseY3PortEndpointCellTuple] using
                  congrArg (fun q : (Fin n × Fin n) × (Fin n × Fin n) => q.1.2) hcell
              have hsecond :
                  mckayWormaldDSIncidenceEndpoint x.1.2.2 = e.2.2 := by
                simpa [mckayWormaldDSwitchingReverseY3PortEndpointCellTuple] using
                  congrArg (fun q : (Fin n × Fin n) × (Fin n × Fin n) => q.2.2) hcell
              exact ⟨hfirst, hsecond, x.2.1.2.2⟩⟩⟩
        invFun := fun y =>
          ⟨((y.1.1.1, y.1.1.2), (y.2.1.1, y.2.1.2)), by
            have hcell :
                mckayWormaldDSwitchingReverseY3PortEndpointCellTuple D S z
                    ((y.1.1.1, y.1.1.2), (y.2.1.1, y.2.1.2)) = e := by
              apply Prod.ext
              · apply Prod.ext
                · exact y.1.2.1
                · exact y.2.2.1
              · apply Prod.ext
                · exact y.1.2.2.1
                · exact y.2.2.2.1
            refine ⟨?_, hcell⟩
            have hsupport := (hsupport_map _ hcell).mpr hs
            exact ⟨hsupport, y.1.2.2.2, y.2.2.2.2⟩⟩
        left_inv := by
          intro x
          rfl
        right_inv := by
          intro y
          rfl }
    calc
      Fintype.card G = Fintype.card (Fv × Fw) :=
        Fintype.card_congr eqv
      _ = Fintype.card Fv * Fintype.card Fw := by
        rw [Fintype.card_prod]
      _ = if mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported
          D S z e then
          Fintype.card Fv * Fintype.card Fw else 0 := by
        simp [hs]
  · have hEmpty : IsEmpty G := by
      constructor
      intro x
      exact hs ((hsupport_map x.1 x.2.2).mp x.2.1.1)
    have hzero : Fintype.card G = 0 :=
      Fintype.card_eq_zero_iff.mpr hEmpty
    calc
      Fintype.card G = 0 := hzero
      _ = if mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported
          D S z e then
          Fintype.card Fv * Fintype.card Fw else 0 := by
        simp [hs]

/-- The endpoint aggregate of the `{p1,p5}` case, written through the two local incidence profiles.
Only the first endpoint-cell pair is required to be adjacent in `D ∪ S`. -/
theorem mckayWormaldDSwitchingReverseY2Y3P1P5EndpointCellWeightedNoncollision_eq_profile
    {n d : ℕ} (D S : SimpleGraph (Fin n))
    (hdisjoint : Disjoint D S)
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (w : ((Fin n × Fin n) × (Fin n × Fin n)) → ℕ) :
    (∑ x : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z,
      if
        (mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointSupported D S z x ∧
          x.1.1 ≠ x.1.2 ∧ x.2.1 ≠ x.2.2)
        then
          w (mckayWormaldDSwitchingReverseY3PortEndpointCellTuple D S z x)
        else 0) =
      ∑ e : ((Fin n × Fin n) × (Fin n × Fin n)),
        if mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported D S z e then
          w e *
              mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 *
              mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2
        else 0 := by
  let f :
      mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z →
        ((Fin n × Fin n) × (Fin n × Fin n)) :=
    fun x => mckayWormaldDSwitchingReverseY3PortEndpointCellTuple D S z x
  let P : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z → Prop :=
    fun x =>
      mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointSupported D S z x ∧
        x.1.1 ≠ x.1.2 ∧ x.2.1 ≠ x.2.2
  let F : Fintype {
      x : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z // P x} :=
    Fintype.subtype (Finset.univ.filter P) (by
      intro x
      simp)
  let C := {
    x : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z // P x}
  let g : C → ((Fin n × Fin n) × (Fin n × Fin n)) := fun x => f x.1
  let e :
      (Σ y : ((Fin n × Fin n) × (Fin n × Fin n)), {x : C // g x = y}) ≃ C :=
    Equiv.sigmaFiberEquiv g
  have hsource :
      (∑ x : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z,
        if P x then w (f x) else 0) =
        ∑ x : C, w (g x) := by
    rw [Finset.sum_ite]
    simp only [Finset.sum_const_zero, add_zero]
    have hsub := Finset.sum_subtype
      (F := F)
      (p := P) (s := Finset.univ.filter P)
      (h := by
        intro x
        simp)
      (f := fun x => w (f x))
    simpa [g] using hsub
  have heval (s :
      (Σ y : ((Fin n × Fin n) × (Fin n × Fin n)), {x : C // g x = y})) :
      g (e s) = s.1 := by
    change g s.2.1 = s.1
    exact s.2.2
  calc
    (∑ x : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z,
        if
          (mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointSupported D S z x ∧
            x.1.1 ≠ x.1.2 ∧ x.2.1 ≠ x.2.2)
          then
            w (mckayWormaldDSwitchingReverseY3PortEndpointCellTuple D S z x)
          else 0) =
        ∑ x : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z,
          if P x then w (f x) else 0 := by
      rfl
    _ = ∑ x : C, w (g x) := hsource
    _ = ∑ s :
        (Σ y : ((Fin n × Fin n) × (Fin n × Fin n)), {x : C // g x = y}), w s.1 := by
      symm
      apply Fintype.sum_equiv e
      intro s
      rw [heval s]
    _ = ∑ y : ((Fin n × Fin n) × (Fin n × Fin n)),
        ∑ x : {x : C // g x = y}, w y := by
      rw [Fintype.sum_sigma]
    _ = ∑ y : ((Fin n × Fin n) × (Fin n × Fin n)), w y *
        Fintype.card {
          x : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z //
            P x ∧ f x = y} := by
      apply Finset.sum_congr rfl
      intro y hy
      let ef :
          {x : C // g x = y} ≃
            {x : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z //
              P x ∧ f x = y} :=
        { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
          invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
          left_inv := by
            intro x
            rfl
          right_inv := by
            intro x
            rfl }
      have hcard := Fintype.card_congr ef
      rw [← hcard]
      simp [Nat.mul_comm]
    _ = ∑ e : ((Fin n × Fin n) × (Fin n × Fin n)),
        if mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported D S z e then
          w e *
              mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 *
              mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2
        else 0 := by
      apply Finset.sum_congr rfl
      intro e he
      by_cases hs :
          mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported D S z e
      · rw [mckayWormaldDSwitchingReverseY2Y3P1P5EndpointCellFiber_card_eq_localProduct
          D S z e]
        simp only [hs, ite_true]
        rw [mckayWormaldDSIncidence_twoEndpointFiber_card_eq_profile
              D S hdisjoint z.1.1 e.1.1 e.2.1,
          mckayWormaldDSIncidence_twoEndpointFiber_card_eq_profile
              D S hdisjoint z.2.1 e.1.2 e.2.2]
        simp [mckayWormaldDSIncidenceTwoEndpointProfile]
        ring_nf
      · rw [mckayWormaldDSwitchingReverseY2Y3P1P5EndpointCellFiber_card_eq_localProduct
          D S z e]
        simp [hs]


/-- Cell-level support condition for the `{p4,p8}` case: the two cells of `z` are adjacent in
`D ∪ S`, and so is the second endpoint-cell pair of `e`. -/
def mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointCellSupported
    {n : ℕ} (D S : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n)) : Prop :=
  (D.Adj z.1.1 z.2.1 ∨ S.Adj z.1.1 z.2.1) ∧
    (D.Adj e.2.1 e.2.2 ∨ S.Adj e.2.1 e.2.2)

/-- The count of a fixed endpoint-cell fiber of the `{p4,p8}` case is a product of local factors. -/
theorem mckayWormaldDSwitchingReverseY2Y3P4P8EndpointCellFiber_card_eq_localProduct
    {n d : ℕ} (D S : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n)) :
    Fintype.card {x : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z //
      (mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointSupported D S z x ∧
        x.1.1 ≠ x.1.2 ∧ x.2.1 ≠ x.2.2) ∧
        mckayWormaldDSwitchingReverseY3PortEndpointCellTuple D S z x = e} =
      if mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointCellSupported D S z e then
        Fintype.card {x : (mckayWormaldDSIncidence D S z.1.1 ×
            mckayWormaldDSIncidence D S z.1.1) //
          mckayWormaldDSIncidenceEndpoint x.1 = e.1.1 ∧
            mckayWormaldDSIncidenceEndpoint x.2 = e.2.1 ∧ x.1 ≠ x.2} *
        Fintype.card {x : (mckayWormaldDSIncidence D S z.2.1 ×
            mckayWormaldDSIncidence D S z.2.1) //
          mckayWormaldDSIncidenceEndpoint x.1 = e.1.2 ∧
            mckayWormaldDSIncidenceEndpoint x.2 = e.2.2 ∧ x.1 ≠ x.2}
      else 0 := by
  let G :=
    {x : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z //
      (mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointSupported D S z x ∧
        x.1.1 ≠ x.1.2 ∧ x.2.1 ≠ x.2.2) ∧
        mckayWormaldDSwitchingReverseY3PortEndpointCellTuple D S z x = e}
  let Fv :=
    {x : (mckayWormaldDSIncidence D S z.1.1 ×
        mckayWormaldDSIncidence D S z.1.1) //
      mckayWormaldDSIncidenceEndpoint x.1 = e.1.1 ∧
        mckayWormaldDSIncidenceEndpoint x.2 = e.2.1 ∧ x.1 ≠ x.2}
  let Fw :=
    {x : (mckayWormaldDSIncidence D S z.2.1 ×
        mckayWormaldDSIncidence D S z.2.1) //
      mckayWormaldDSIncidenceEndpoint x.1 = e.1.2 ∧
        mckayWormaldDSIncidenceEndpoint x.2 = e.2.2 ∧ x.1 ≠ x.2}
  have hsupport_map (x :
      mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z)
      (hxe :
        mckayWormaldDSwitchingReverseY3PortEndpointCellTuple D S z x = e) :
      mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointSupported D S z x ↔
        mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointCellSupported D S z e := by
    rw [← hxe]
    simp only [mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointSupported,
      mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointCellSupported,
      mckayWormaldDSwitchingReverseY3PortEndpointCellTuple]
  by_cases hs :
      mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointCellSupported D S z e
  · let eqv : G ≃ Fv × Fw :=
      { toFun := fun x =>
          ⟨⟨(x.1.1.1, x.1.1.2), by
              have hcell := x.2.2
              have hfirst :
                  mckayWormaldDSIncidenceEndpoint x.1.1.1 = e.1.1 := by
                simpa [mckayWormaldDSwitchingReverseY3PortEndpointCellTuple] using
                  congrArg (fun q : (Fin n × Fin n) × (Fin n × Fin n) => q.1.1) hcell
              have hsecond :
                  mckayWormaldDSIncidenceEndpoint x.1.1.2 = e.2.1 := by
                simpa [mckayWormaldDSwitchingReverseY3PortEndpointCellTuple] using
                  congrArg (fun q : (Fin n × Fin n) × (Fin n × Fin n) => q.2.1) hcell
              exact ⟨hfirst, hsecond, x.2.1.2.1⟩⟩,
            ⟨(x.1.2.1, x.1.2.2), by
              have hcell := x.2.2
              have hfirst :
                  mckayWormaldDSIncidenceEndpoint x.1.2.1 = e.1.2 := by
                simpa [mckayWormaldDSwitchingReverseY3PortEndpointCellTuple] using
                  congrArg (fun q : (Fin n × Fin n) × (Fin n × Fin n) => q.1.2) hcell
              have hsecond :
                  mckayWormaldDSIncidenceEndpoint x.1.2.2 = e.2.2 := by
                simpa [mckayWormaldDSwitchingReverseY3PortEndpointCellTuple] using
                  congrArg (fun q : (Fin n × Fin n) × (Fin n × Fin n) => q.2.2) hcell
              exact ⟨hfirst, hsecond, x.2.1.2.2⟩⟩⟩
        invFun := fun y =>
          ⟨((y.1.1.1, y.1.1.2), (y.2.1.1, y.2.1.2)), by
            have hcell :
                mckayWormaldDSwitchingReverseY3PortEndpointCellTuple D S z
                    ((y.1.1.1, y.1.1.2), (y.2.1.1, y.2.1.2)) = e := by
              apply Prod.ext
              · apply Prod.ext
                · exact y.1.2.1
                · exact y.2.2.1
              · apply Prod.ext
                · exact y.1.2.2.1
                · exact y.2.2.2.1
            refine ⟨?_, hcell⟩
            have hsupport := (hsupport_map _ hcell).mpr hs
            exact ⟨hsupport, y.1.2.2.2, y.2.2.2.2⟩⟩
        left_inv := by
          intro x
          rfl
        right_inv := by
          intro y
          rfl }
    calc
      Fintype.card G = Fintype.card (Fv × Fw) :=
        Fintype.card_congr eqv
      _ = Fintype.card Fv * Fintype.card Fw := by
        rw [Fintype.card_prod]
      _ = if mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointCellSupported
          D S z e then
          Fintype.card Fv * Fintype.card Fw else 0 := by
        simp [hs]
  · have hEmpty : IsEmpty G := by
      constructor
      intro x
      exact hs ((hsupport_map x.1 x.2.2).mp x.2.1.1)
    have hzero : Fintype.card G = 0 :=
      Fintype.card_eq_zero_iff.mpr hEmpty
    calc
      Fintype.card G = 0 := hzero
      _ = if mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointCellSupported
          D S z e then
          Fintype.card Fv * Fintype.card Fw else 0 := by
        simp [hs]

/-- The endpoint aggregate of the `{p4,p8}` case, written through the two local incidence
profiles. -/
theorem mckayWormaldDSwitchingReverseY2Y3P4P8EndpointCellWeightedNoncollision_eq_profile
    {n d : ℕ} (D S : SimpleGraph (Fin n))
    (hdisjoint : Disjoint D S)
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (w : ((Fin n × Fin n) × (Fin n × Fin n)) → ℕ) :
    (∑ x : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z,
      if
        (mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointSupported D S z x ∧
          x.1.1 ≠ x.1.2 ∧ x.2.1 ≠ x.2.2)
        then
          w (mckayWormaldDSwitchingReverseY3PortEndpointCellTuple D S z x)
        else 0) =
      ∑ e : ((Fin n × Fin n) × (Fin n × Fin n)),
        if mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointCellSupported D S z e then
          w e *
              mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 *
              mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2
        else 0 := by
  let f :
      mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z →
        ((Fin n × Fin n) × (Fin n × Fin n)) :=
    fun x => mckayWormaldDSwitchingReverseY3PortEndpointCellTuple D S z x
  let P : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z → Prop :=
    fun x =>
      mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointSupported D S z x ∧
        x.1.1 ≠ x.1.2 ∧ x.2.1 ≠ x.2.2
  let F : Fintype {
      x : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z // P x} :=
    Fintype.subtype (Finset.univ.filter P) (by
      intro x
      simp)
  let C := {
    x : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z // P x}
  let g : C → ((Fin n × Fin n) × (Fin n × Fin n)) := fun x => f x.1
  let e :
      (Σ y : ((Fin n × Fin n) × (Fin n × Fin n)), {x : C // g x = y}) ≃ C :=
    Equiv.sigmaFiberEquiv g
  have hsource :
      (∑ x : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z,
        if P x then w (f x) else 0) =
        ∑ x : C, w (g x) := by
    rw [Finset.sum_ite]
    simp only [Finset.sum_const_zero, add_zero]
    have hsub := Finset.sum_subtype
      (F := F)
      (p := P) (s := Finset.univ.filter P)
      (h := by
        intro x
        simp)
      (f := fun x => w (f x))
    simpa [g] using hsub
  have heval (s :
      (Σ y : ((Fin n × Fin n) × (Fin n × Fin n)), {x : C // g x = y})) :
      g (e s) = s.1 := by
    change g s.2.1 = s.1
    exact s.2.2
  calc
    (∑ x : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z,
        if
          (mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointSupported D S z x ∧
            x.1.1 ≠ x.1.2 ∧ x.2.1 ≠ x.2.2)
          then
            w (mckayWormaldDSwitchingReverseY3PortEndpointCellTuple D S z x)
          else 0) =
        ∑ x : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z,
          if P x then w (f x) else 0 := by
      rfl
    _ = ∑ x : C, w (g x) := hsource
    _ = ∑ s :
        (Σ y : ((Fin n × Fin n) × (Fin n × Fin n)), {x : C // g x = y}), w s.1 := by
      symm
      apply Fintype.sum_equiv e
      intro s
      rw [heval s]
    _ = ∑ y : ((Fin n × Fin n) × (Fin n × Fin n)),
        ∑ x : {x : C // g x = y}, w y := by
      rw [Fintype.sum_sigma]
    _ = ∑ y : ((Fin n × Fin n) × (Fin n × Fin n)), w y *
        Fintype.card {
          x : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z //
            P x ∧ f x = y} := by
      apply Finset.sum_congr rfl
      intro y hy
      let ef :
          {x : C // g x = y} ≃
            {x : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z //
              P x ∧ f x = y} :=
        { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
          invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
          left_inv := by
            intro x
            rfl
          right_inv := by
            intro x
            rfl }
      have hcard := Fintype.card_congr ef
      rw [← hcard]
      simp [Nat.mul_comm]
    _ = ∑ e : ((Fin n × Fin n) × (Fin n × Fin n)),
        if mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointCellSupported D S z e then
          w e *
              mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 *
              mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2
        else 0 := by
      apply Finset.sum_congr rfl
      intro e he
      by_cases hs :
          mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointCellSupported D S z e
      · rw [mckayWormaldDSwitchingReverseY2Y3P4P8EndpointCellFiber_card_eq_localProduct
          D S z e]
        simp only [hs, ite_true]
        rw [mckayWormaldDSIncidence_twoEndpointFiber_card_eq_profile
              D S hdisjoint z.1.1 e.1.1 e.2.1,
          mckayWormaldDSIncidence_twoEndpointFiber_card_eq_profile
              D S hdisjoint z.2.1 e.1.2 e.2.2]
        simp [mckayWormaldDSIncidenceTwoEndpointProfile]
        ring_nf
      · rw [mckayWormaldDSwitchingReverseY2Y3P4P8EndpointCellFiber_card_eq_localProduct
          D S z e]
        simp [hs]

/-- For fixed `D` and `S`, the port-assignment count of the `{p1,p5}` case is at most the sum over
reverse choices and endpoint-cell pairs of the factorial weight `(d-2)!² d!^(n-2)` times the two
incidence profiles, restricted to supported choices. -/
theorem mckayWormaldDSwitchingReverseY2Y3P1P5_portAssignment_le_profileAggregate
    {n d : ℕ} (D S : SimpleGraph (Fin n))
    (hprofile : ∀ r : Fin n, S.degree r + 2 * D.degree r = d)
    (hdisjoint : Disjoint D S) :
    (∑ A : mckayWormaldDSPortAssignment (d := d) D S,
      Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
        mckayWormaldDSwitchingReverseY2
            (mckayWormaldDSPortAssignmentPairing D S A) z ∧
          mckayWormaldDSwitchingReverseY3P1P5Raw
            (mckayWormaldDSPortAssignmentPairing D S A) z}) ≤
      ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
        ∑ e : ((Fin n × Fin n) × (Fin n × Fin n)),
          if mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported D S z e then
            (d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2) *
                mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 *
                mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2
          else 0 := by
  let K : ℕ := (d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2)
  calc
    (∑ A : mckayWormaldDSPortAssignment (d := d) D S,
        Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY2
              (mckayWormaldDSPortAssignmentPairing D S A) z ∧
            mckayWormaldDSwitchingReverseY3P1P5Raw
              (mckayWormaldDSPortAssignmentPairing D S A) z}) ≤
        ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
          ∑ x : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z,
            if
              mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointSupported D S z x ∧
                x.1.1 ≠ x.1.2 ∧ x.2.1 ≠ x.2.2
            then K else 0 := by
      simpa [K] using
        (mckayWormaldDSwitchingReverseY2Y3P1P5_portAssignment_le_endpointFiberSum
          D S hprofile hdisjoint)
    _ = ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
          ∑ e : ((Fin n × Fin n) × (Fin n × Fin n)),
            if mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported D S z e then
              K * mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 *
                mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2
            else 0 := by
      apply Finset.sum_congr rfl
      intro z hz
      simpa [K] using
        (mckayWormaldDSwitchingReverseY2Y3P1P5EndpointCellWeightedNoncollision_eq_profile
          D S hdisjoint z (fun _ => K))
    _ = ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
          ∑ e : ((Fin n × Fin n) × (Fin n × Fin n)),
            if mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported D S z e then
              (d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2) *
                  mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 *
                  mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2
            else 0 := by
      rfl

/-- The same profile bound for the `{p4,p8}` case. -/
theorem mckayWormaldDSwitchingReverseY2Y3P4P8_portAssignment_le_profileAggregate
    {n d : ℕ} (D S : SimpleGraph (Fin n))
    (hprofile : ∀ r : Fin n, S.degree r + 2 * D.degree r = d)
    (hdisjoint : Disjoint D S) :
    (∑ A : mckayWormaldDSPortAssignment (d := d) D S,
      Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
        mckayWormaldDSwitchingReverseY2
            (mckayWormaldDSPortAssignmentPairing D S A) z ∧
          mckayWormaldDSwitchingReverseY3P4P8Raw
            (mckayWormaldDSPortAssignmentPairing D S A) z}) ≤
      ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
        ∑ e : ((Fin n × Fin n) × (Fin n × Fin n)),
          if mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointCellSupported D S z e then
            (d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2) *
                mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 *
                mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2
          else 0 := by
  let K : ℕ := (d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2)
  calc
    (∑ A : mckayWormaldDSPortAssignment (d := d) D S,
        Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY2
              (mckayWormaldDSPortAssignmentPairing D S A) z ∧
            mckayWormaldDSwitchingReverseY3P4P8Raw
              (mckayWormaldDSPortAssignmentPairing D S A) z}) ≤
        ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
          ∑ x : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z,
            if
              mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointSupported D S z x ∧
                x.1.1 ≠ x.1.2 ∧ x.2.1 ≠ x.2.2
            then K else 0 := by
      simpa [K] using
        (mckayWormaldDSwitchingReverseY2Y3P4P8_portAssignment_le_endpointFiberSum
          D S hprofile hdisjoint)
    _ = ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
          ∑ e : ((Fin n × Fin n) × (Fin n × Fin n)),
            if mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointCellSupported D S z e then
              K * mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 *
                mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2
            else 0 := by
      apply Finset.sum_congr rfl
      intro z hz
      simpa [K] using
        (mckayWormaldDSwitchingReverseY2Y3P4P8EndpointCellWeightedNoncollision_eq_profile
          D S hdisjoint z (fun _ => K))
    _ = ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
          ∑ e : ((Fin n × Fin n) × (Fin n × Fin n)),
            if mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointCellSupported D S z e then
              (d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2) *
                  mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 *
                  mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2
            else 0 := by
      rfl

set_option linter.constructorNameAsVariable false in
/-- The count over the fiber of pairings with graphs `D`, `S` equals the corresponding count over
port assignments, for the `{p1,p5}` case. -/
theorem mckayWormaldDSwitchingReverseY2Y3P1P5_fixedDResidualFiber_eq_portAssignment
    {n d : ℕ} {i : mckayWormaldClassIndex n d}
    {D S : SimpleGraph (Fin n)}
    (hiell : (i.1.1 : ℕ) = 0)
    (hidouble : (i.2.1.1 : ℕ) = D.edgeFinset.card)
    (hit : (i.2.2.1 : ℕ) = 0)
    (hdisjoint : Disjoint D S) :
    (∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
      Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
        mckayWormaldDSwitchingReverseY2 p.1.1.1.1 z ∧
          mckayWormaldDSwitchingReverseY3P1P5Raw p.1.1.1.1 z}) *
        2 ^ D.edgeFinset.card =
      ∑ A : mckayWormaldDSPortAssignment (d := d) D S,
        Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY2
              (mckayWormaldDSPortAssignmentPairing D S A) z ∧
            mckayWormaldDSwitchingReverseY3P1P5Raw
              (mckayWormaldDSPortAssignmentPairing D S A) z} := by
  calc
    (∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
        Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY2 p.1.1.1.1 z ∧
            mckayWormaldDSwitchingReverseY3P1P5Raw p.1.1.1.1 z}) *
        2 ^ D.edgeFinset.card =
        ∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
          Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY2 p.1.1.1.1 z ∧
              mckayWormaldDSwitchingReverseY3P1P5Raw p.1.1.1.1 z} *
            2 ^ D.edgeFinset.card := by
      rw [Finset.sum_mul]
    _ = ∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
          ∑ c : mckayWormaldDoubleLinkColoring p.1.1.1.1,
            Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY2 p.1.1.1.1 z ∧
                mckayWormaldDSwitchingReverseY3P1P5Raw p.1.1.1.1 z} := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      rw [mckayWormaldDoubleLinkColoring_card_fixed i D S p]
      simp [Nat.mul_comm]
    _ = ∑ z : (Σ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
          mckayWormaldDoubleLinkColoring p.1.1.1.1),
          Fintype.card {u : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY2 z.1.1.1.1.1 u ∧
              mckayWormaldDSwitchingReverseY3P1P5Raw z.1.1.1.1.1 u} := by
      rw [Fintype.sum_sigma]
    _ = ∑ A : mckayWormaldDSPortAssignment (d := d) D S,
          Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY2
                (mckayWormaldDSPortAssignmentPairing D S A) z ∧
              mckayWormaldDSwitchingReverseY3P1P5Raw
                (mckayWormaldDSPortAssignmentPairing D S A) z} := by
      let e :
          (Σ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
            mckayWormaldDoubleLinkColoring p.1.1.1.1) ≃
            mckayWormaldDSPortAssignment (d := d) D S :=
        (mckayWormaldDSPortAssignmentColoredFiberEquiv
          i D S hiell hidouble hit hdisjoint).symm
      apply Fintype.sum_equiv e
      intro z
      have he :
          e z = mckayWormaldDSColoredFiberPortAssignment i D S hiell hit z := by
        rfl
      have hpair :
          mckayWormaldDSPortAssignmentPairing D S (e z) = z.1.1.1.1.1 := by
        rw [he]
        simpa [mckayWormaldDSColoredFiber] using
          (mckayWormaldDSPortAssignmentPairing_coloredFiberPortAssignment
            i D S hiell hit z.1 z.2)
      rw [hpair]

set_option linter.constructorNameAsVariable false in
/-- The same identity between the fiber count and the port-assignment count, for the `{p4,p8}`
case. -/
theorem mckayWormaldDSwitchingReverseY2Y3P4P8_fixedDResidualFiber_eq_portAssignment
    {n d : ℕ} {i : mckayWormaldClassIndex n d}
    {D S : SimpleGraph (Fin n)}
    (hiell : (i.1.1 : ℕ) = 0)
    (hidouble : (i.2.1.1 : ℕ) = D.edgeFinset.card)
    (hit : (i.2.2.1 : ℕ) = 0)
    (hdisjoint : Disjoint D S) :
    (∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
      Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
        mckayWormaldDSwitchingReverseY2 p.1.1.1.1 z ∧
          mckayWormaldDSwitchingReverseY3P4P8Raw p.1.1.1.1 z}) *
        2 ^ D.edgeFinset.card =
      ∑ A : mckayWormaldDSPortAssignment (d := d) D S,
        Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY2
              (mckayWormaldDSPortAssignmentPairing D S A) z ∧
            mckayWormaldDSwitchingReverseY3P4P8Raw
              (mckayWormaldDSPortAssignmentPairing D S A) z} := by
  calc
    (∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
        Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY2 p.1.1.1.1 z ∧
            mckayWormaldDSwitchingReverseY3P4P8Raw p.1.1.1.1 z}) *
        2 ^ D.edgeFinset.card =
        ∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
          Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY2 p.1.1.1.1 z ∧
              mckayWormaldDSwitchingReverseY3P4P8Raw p.1.1.1.1 z} *
            2 ^ D.edgeFinset.card := by
      rw [Finset.sum_mul]
    _ = ∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
          ∑ c : mckayWormaldDoubleLinkColoring p.1.1.1.1,
            Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY2 p.1.1.1.1 z ∧
                mckayWormaldDSwitchingReverseY3P4P8Raw p.1.1.1.1 z} := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      rw [mckayWormaldDoubleLinkColoring_card_fixed i D S p]
      simp [Nat.mul_comm]
    _ = ∑ z : (Σ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
          mckayWormaldDoubleLinkColoring p.1.1.1.1),
          Fintype.card {u : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY2 z.1.1.1.1.1 u ∧
              mckayWormaldDSwitchingReverseY3P4P8Raw z.1.1.1.1.1 u} := by
      rw [Fintype.sum_sigma]
    _ = ∑ A : mckayWormaldDSPortAssignment (d := d) D S,
          Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY2
                (mckayWormaldDSPortAssignmentPairing D S A) z ∧
              mckayWormaldDSwitchingReverseY3P4P8Raw
                (mckayWormaldDSPortAssignmentPairing D S A) z} := by
      let e :
          (Σ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
            mckayWormaldDoubleLinkColoring p.1.1.1.1) ≃
            mckayWormaldDSPortAssignment (d := d) D S :=
        (mckayWormaldDSPortAssignmentColoredFiberEquiv
          i D S hiell hidouble hit hdisjoint).symm
      apply Fintype.sum_equiv e
      intro z
      have he :
          e z = mckayWormaldDSColoredFiberPortAssignment i D S hiell hit z := by
        rfl
      have hpair :
          mckayWormaldDSPortAssignmentPairing D S (e z) = z.1.1.1.1.1 := by
        rw [he]
        simpa [mckayWormaldDSColoredFiber] using
          (mckayWormaldDSPortAssignmentPairing_coloredFiberPortAssignment
            i D S hiell hit z.1 z.2)
      rw [hpair]

/-- For fixed `D` and `S`, the fiber count of the `{p1,p5}` case times the number `2^|E(D)|` of
colourings is at most the profile aggregate. -/
theorem mckayWormaldDSwitchingReverseY2Y3P1P5_fixedDResidualFiber_mul_color_le_profileAggregate
    {n d : ℕ} {i : mckayWormaldClassIndex n d}
    {D S : SimpleGraph (Fin n)}
    (hiell : (i.1.1 : ℕ) = 0)
    (hidouble : (i.2.1.1 : ℕ) = D.edgeFinset.card)
    (hit : (i.2.2.1 : ℕ) = 0)
    (hprofile : ∀ r : Fin n, S.degree r + 2 * D.degree r = d)
    (hdisjoint : Disjoint D S) :
    (∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
      Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
        mckayWormaldDSwitchingReverseY2 p.1.1.1.1 z ∧
          mckayWormaldDSwitchingReverseY3P1P5Raw p.1.1.1.1 z}) *
        2 ^ D.edgeFinset.card ≤
      ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
        ∑ e : ((Fin n × Fin n) × (Fin n × Fin n)),
          if mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported D S z e then
            (d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2) *
                mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 *
                mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2
          else 0 := by
  calc
    (∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
        Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY2 p.1.1.1.1 z ∧
            mckayWormaldDSwitchingReverseY3P1P5Raw p.1.1.1.1 z}) *
        2 ^ D.edgeFinset.card =
        ∑ A : mckayWormaldDSPortAssignment (d := d) D S,
          Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY2
                (mckayWormaldDSPortAssignmentPairing D S A) z ∧
              mckayWormaldDSwitchingReverseY3P1P5Raw
                (mckayWormaldDSPortAssignmentPairing D S A) z} :=
      mckayWormaldDSwitchingReverseY2Y3P1P5_fixedDResidualFiber_eq_portAssignment
        hiell hidouble hit hdisjoint
    _ ≤
        ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
          ∑ e : ((Fin n × Fin n) × (Fin n × Fin n)),
            if mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported D S z e then
              (d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2) *
                  mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 *
                  mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2
            else 0 :=
      mckayWormaldDSwitchingReverseY2Y3P1P5_portAssignment_le_profileAggregate
        D S hprofile hdisjoint

theorem mckayWormaldDSwitchingReverseY2Y3P4P8_fixedDResidualFiber_mul_color_le_profileAggregate
    {n d : ℕ} {i : mckayWormaldClassIndex n d}
    {D S : SimpleGraph (Fin n)}
    (hiell : (i.1.1 : ℕ) = 0)
    (hidouble : (i.2.1.1 : ℕ) = D.edgeFinset.card)
    (hit : (i.2.2.1 : ℕ) = 0)
    (hprofile : ∀ r : Fin n, S.degree r + 2 * D.degree r = d)
    (hdisjoint : Disjoint D S) :
    (∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
      Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
        mckayWormaldDSwitchingReverseY2 p.1.1.1.1 z ∧
          mckayWormaldDSwitchingReverseY3P4P8Raw p.1.1.1.1 z}) *
        2 ^ D.edgeFinset.card ≤
      ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
        ∑ e : ((Fin n × Fin n) × (Fin n × Fin n)),
          if mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointCellSupported D S z e then
            (d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2) *
                mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 *
                mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2
          else 0 := by
  calc
    (∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
        Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY2 p.1.1.1.1 z ∧
            mckayWormaldDSwitchingReverseY3P4P8Raw p.1.1.1.1 z}) *
        2 ^ D.edgeFinset.card =
        ∑ A : mckayWormaldDSPortAssignment (d := d) D S,
          Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY2
                (mckayWormaldDSPortAssignmentPairing D S A) z ∧
              mckayWormaldDSwitchingReverseY3P4P8Raw
                (mckayWormaldDSPortAssignmentPairing D S A) z} :=
      mckayWormaldDSwitchingReverseY2Y3P4P8_fixedDResidualFiber_eq_portAssignment
        hiell hidouble hit hdisjoint
    _ ≤
        ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
          ∑ e : ((Fin n × Fin n) × (Fin n × Fin n)),
            if mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointCellSupported D S z e then
              (d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2) *
                  mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 *
                  mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2
            else 0 :=
      mckayWormaldDSwitchingReverseY2Y3P4P8_portAssignment_le_profileAggregate
        D S hprofile hdisjoint

set_option linter.constructorNameAsVariable false in
/-- The same bound with its side conditions (double-link count, residual degree profile,
disjointness of `D` and `S`) derived from the nonemptiness of the fiber; an empty fiber
contributes zero. -/
theorem mckayWormaldDSwitchingReverseY2Y3P1P5_fixedDResidualFiber_mul_color_le_profileAggregate_of_fiber
    {n d : ℕ} {i : mckayWormaldClassIndex n d}
    {D S : SimpleGraph (Fin n)}
    (hiell : (i.1.1 : ℕ) = 0)
    (hit : (i.2.2.1 : ℕ) = 0) :
    (∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
      Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
        mckayWormaldDSwitchingReverseY2 p.1.1.1.1 z ∧
          mckayWormaldDSwitchingReverseY3P1P5Raw p.1.1.1.1 z}) *
        2 ^ D.edgeFinset.card ≤
      ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
        ∑ e : ((Fin n × Fin n) × (Fin n × Fin n)),
          if mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported D S z e then
            (d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2) *
                mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 *
                mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2
          else 0 := by
  by_cases hfiber : Nonempty (mckayWormaldDoubleLinkSingleLinkFiber i D S)
  · obtain ⟨p⟩ := hfiber
    have hdisjoint :=
      mckayWormaldDoubleLinkSingleLinkFiber_disjoint i D S p
    have hprofile : ∀ r : Fin n, S.degree r + 2 * D.degree r = d := by
      intro r
      exact mckayWormaldDoubleLinkSingleLinkFiber_degree_profile i D S hiell hit p r
    have hcountGraph :
        D.edgeFinset.card = mckayWormaldDoubleLinkCount p.1.1.1.1 := by
      rw [← mckayWormaldDoubleLinkGraph_edgeFinset_card_eq_count]
      rw [p.1.2]
    have hcountClass :
        mckayWormaldDoubleLinkCount p.1.1.1.1 = i.2.1.1 :=
      mckayWormaldConfigurationClass_doubleLinkCount_eq i p.1.1
    have hidouble : (i.2.1.1 : ℕ) = D.edgeFinset.card :=
      hcountClass.symm.trans hcountGraph.symm
    exact
      mckayWormaldDSwitchingReverseY2Y3P1P5_fixedDResidualFiber_mul_color_le_profileAggregate
        hiell hidouble hit hprofile hdisjoint
  · have hsum :
        (∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
          Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY2 p.1.1.1.1 z ∧
              mckayWormaldDSwitchingReverseY3P1P5Raw p.1.1.1.1 z}) = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      exact (hfiber ⟨p⟩).elim
    simpa only [hsum, zero_mul] using
      (Nat.zero_le
        (∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
          ∑ e : ((Fin n × Fin n) × (Fin n × Fin n)),
            if mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported D S z e then
              (d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2) *
                  mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 *
                  mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2
            else 0))

set_option linter.constructorNameAsVariable false in
theorem mckayWormaldDSwitchingReverseY2Y3P4P8_fixedDResidualFiber_mul_color_le_profileAggregate_of_fiber
    {n d : ℕ} {i : mckayWormaldClassIndex n d}
    {D S : SimpleGraph (Fin n)}
    (hiell : (i.1.1 : ℕ) = 0)
    (hit : (i.2.2.1 : ℕ) = 0) :
    (∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
      Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
        mckayWormaldDSwitchingReverseY2 p.1.1.1.1 z ∧
          mckayWormaldDSwitchingReverseY3P4P8Raw p.1.1.1.1 z}) *
        2 ^ D.edgeFinset.card ≤
      ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
        ∑ e : ((Fin n × Fin n) × (Fin n × Fin n)),
          if mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointCellSupported D S z e then
            (d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2) *
                mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 *
                mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2
          else 0 := by
  by_cases hfiber : Nonempty (mckayWormaldDoubleLinkSingleLinkFiber i D S)
  · obtain ⟨p⟩ := hfiber
    have hdisjoint :=
      mckayWormaldDoubleLinkSingleLinkFiber_disjoint i D S p
    have hprofile : ∀ r : Fin n, S.degree r + 2 * D.degree r = d := by
      intro r
      exact mckayWormaldDoubleLinkSingleLinkFiber_degree_profile i D S hiell hit p r
    have hcountGraph :
        D.edgeFinset.card = mckayWormaldDoubleLinkCount p.1.1.1.1 := by
      rw [← mckayWormaldDoubleLinkGraph_edgeFinset_card_eq_count]
      rw [p.1.2]
    have hcountClass :
        mckayWormaldDoubleLinkCount p.1.1.1.1 = i.2.1.1 :=
      mckayWormaldConfigurationClass_doubleLinkCount_eq i p.1.1
    have hidouble : (i.2.1.1 : ℕ) = D.edgeFinset.card :=
      hcountClass.symm.trans hcountGraph.symm
    exact
      mckayWormaldDSwitchingReverseY2Y3P4P8_fixedDResidualFiber_mul_color_le_profileAggregate
        hiell hidouble hit hprofile hdisjoint
  · have hsum :
        (∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
          Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY2 p.1.1.1.1 z ∧
              mckayWormaldDSwitchingReverseY3P4P8Raw p.1.1.1.1 z}) = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      exact (hfiber ⟨p⟩).elim
    simpa only [hsum, zero_mul] using
      (Nat.zero_le
        (∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
          ∑ e : ((Fin n × Fin n) × (Fin n × Fin n)),
            if mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointCellSupported D S z e then
              (d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2) *
                  mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 *
                  mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2
            else 0))


set_option linter.constructorNameAsVariable false in
theorem mckayWormaldDSwitchingReverseY2Y3P1P5_fixedDResidualFiber_mul_color_sum_le_profileAggregate
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hiell : (i.1.1 : ℕ) = 0)
    (hit : (i.2.2.1 : ℕ) = 0) :
    (∑ D : SimpleGraph (Fin n),
      ∑ S : SimpleGraph (Fin n),
        (∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
          Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY2 p.1.1.1.1 z ∧
              mckayWormaldDSwitchingReverseY3P1P5Raw p.1.1.1.1 z}) *
          2 ^ D.edgeFinset.card) ≤
      ∑ D : SimpleGraph (Fin n),
        ∑ S : SimpleGraph (Fin n),
          ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
            ∑ e : ((Fin n × Fin n) × (Fin n × Fin n)),
              if mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported D S z e then
                (d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2) *
                    mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 *
                    mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2
              else 0 := by
  apply Finset.sum_le_sum
  intro D hD
  apply Finset.sum_le_sum
  intro S hS
  exact
    mckayWormaldDSwitchingReverseY2Y3P1P5_fixedDResidualFiber_mul_color_le_profileAggregate_of_fiber
      hiell hit

set_option linter.constructorNameAsVariable false in
theorem mckayWormaldDSwitchingReverseY2Y3P4P8_fixedDResidualFiber_mul_color_sum_le_profileAggregate
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hiell : (i.1.1 : ℕ) = 0)
    (hit : (i.2.2.1 : ℕ) = 0) :
    (∑ D : SimpleGraph (Fin n),
      ∑ S : SimpleGraph (Fin n),
        (∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
          Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY2 p.1.1.1.1 z ∧
              mckayWormaldDSwitchingReverseY3P4P8Raw p.1.1.1.1 z}) *
          2 ^ D.edgeFinset.card) ≤
      ∑ D : SimpleGraph (Fin n),
        ∑ S : SimpleGraph (Fin n),
          ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
            ∑ e : ((Fin n × Fin n) × (Fin n × Fin n)),
              if mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointCellSupported D S z e then
                (d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2) *
                    mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 *
                    mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2
              else 0 := by
  apply Finset.sum_le_sum
  intro D hD
  apply Finset.sum_le_sum
  intro S hS
  exact
    mckayWormaldDSwitchingReverseY2Y3P4P8_fixedDResidualFiber_mul_color_le_profileAggregate_of_fiber
      hiell hit

set_option linter.constructorNameAsVariable false in
theorem mckayWormaldDSwitchingReverseY2Y3P1P5_classAggregate_mul_color_eq_fixedDResidualFiber_mul_color_sum
    {n d : ℕ} (i : mckayWormaldClassIndex n d) :
    (∑ q : mckayWormaldConfigurationClass i,
      Fintype.card {u : mckayWormaldDSwitchingReverseInitialChoice n d //
        mckayWormaldDSwitchingReverseY2 q.1.1 u ∧
          mckayWormaldDSwitchingReverseY3P1P5Raw q.1.1 u} *
        2 ^ (i.2.1.1 : ℕ)) =
      ∑ D : SimpleGraph (Fin n),
        ∑ S : SimpleGraph (Fin n),
          (∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
            Fintype.card {u : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY2 p.1.1.1.1 u ∧
                mckayWormaldDSwitchingReverseY3P1P5Raw p.1.1.1.1 u}) *
            2 ^ D.edgeFinset.card := by
  let fD : mckayWormaldConfigurationClass i → SimpleGraph (Fin n) :=
    fun q => mckayWormaldDoubleLinkGraph q.1.1
  let eD : mckayWormaldConfigurationClass i ≃
      Σ D : SimpleGraph (Fin n), mckayWormaldDoubleLinkFiber i D :=
    (Equiv.sigmaFiberEquiv fD).symm
  let w : mckayWormaldConfigurationClass i → ℕ := fun q =>
    Fintype.card {u : mckayWormaldDSwitchingReverseInitialChoice n d //
      mckayWormaldDSwitchingReverseY2 q.1.1 u ∧
        mckayWormaldDSwitchingReverseY3P1P5Raw q.1.1 u} *
      2 ^ (i.2.1.1 : ℕ)
  let v : (Σ D : SimpleGraph (Fin n), mckayWormaldDoubleLinkFiber i D) → ℕ := fun z =>
    Fintype.card {u : mckayWormaldDSwitchingReverseInitialChoice n d //
      mckayWormaldDSwitchingReverseY2 z.2.1.1.1 u ∧
        mckayWormaldDSwitchingReverseY3P1P5Raw z.2.1.1.1 u} *
      2 ^ z.1.edgeFinset.card
  have hev : ∀ q, w q = v (eD q) := by
    intro q
    have hDq : (eD q).1 = mckayWormaldDoubleLinkGraph q.1.1 := by
      rfl
    have hcount := mckayWormaldConfigurationClass_doubleLinkCount_eq i q
    have hgraph := mckayWormaldDoubleLinkGraph_edgeFinset_card_eq_count q.1.1
    have hpow : 2 ^ (eD q).1.edgeFinset.card = 2 ^ (i.2.1.1 : ℕ) := by
      rw [hDq, hgraph, hcount]
    dsimp [w, v]
    rw [hpow]
    congr 1
  have hD :
      (∑ q : mckayWormaldConfigurationClass i, w q) =
        ∑ z : (Σ D : SimpleGraph (Fin n), mckayWormaldDoubleLinkFiber i D), v z :=
    Fintype.sum_equiv eD w v hev
  have hSone (D : SimpleGraph (Fin n)) :
      (∑ p : mckayWormaldDoubleLinkFiber i D,
        v ⟨D, p⟩) =
      ∑ S : SimpleGraph (Fin n),
        (∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
          Fintype.card {u : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY2 p.1.1.1.1 u ∧
              mckayWormaldDSwitchingReverseY3P1P5Raw p.1.1.1.1 u}) *
          2 ^ D.edgeFinset.card := by
    let fS : mckayWormaldDoubleLinkFiber i D → SimpleGraph (Fin n) :=
      fun p => mckayWormaldSingleLinkGraph p.1.1.1
    let eS : mckayWormaldDoubleLinkFiber i D ≃
        Σ S : SimpleGraph (Fin n),
          mckayWormaldDoubleLinkSingleLinkFiber i D S :=
      (Equiv.sigmaFiberEquiv fS).symm
    let a : mckayWormaldDoubleLinkFiber i D → ℕ := fun p => v ⟨D, p⟩
    let b :
        (Σ S : SimpleGraph (Fin n),
          mckayWormaldDoubleLinkSingleLinkFiber i D S) → ℕ :=
      fun z =>
        Fintype.card {u : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY2 z.2.1.1.1.1 u ∧
            mckayWormaldDSwitchingReverseY3P1P5Raw z.2.1.1.1.1 u} *
          2 ^ D.edgeFinset.card
    have hab : ∀ p, a p = b (eS p) := by
      intro p
      dsimp [a, b, eS, fS, v]
      congr 1
    calc
      (∑ p : mckayWormaldDoubleLinkFiber i D, v ⟨D, p⟩) =
          ∑ p : mckayWormaldDoubleLinkFiber i D, a p := by
            rfl
      _ = ∑ z : (Σ S : SimpleGraph (Fin n),
          mckayWormaldDoubleLinkSingleLinkFiber i D S), b z :=
        Fintype.sum_equiv eS a b hab
      _ = ∑ S : SimpleGraph (Fin n),
          ∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
            b ⟨S, p⟩ := by
        rw [Fintype.sum_sigma]
      _ = ∑ S : SimpleGraph (Fin n),
          (∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
            Fintype.card {u : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY2 p.1.1.1.1 u ∧
                mckayWormaldDSwitchingReverseY3P1P5Raw p.1.1.1.1 u}) *
            2 ^ D.edgeFinset.card := by
        apply Finset.sum_congr rfl
        intro S hS
        rw [Finset.sum_mul]
  calc
    (∑ q : mckayWormaldConfigurationClass i,
        Fintype.card {u : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY2 q.1.1 u ∧
            mckayWormaldDSwitchingReverseY3P1P5Raw q.1.1 u} *
          2 ^ (i.2.1.1 : ℕ)) =
        ∑ q : mckayWormaldConfigurationClass i, w q := by
          rfl
    _ = ∑ z : (Σ D : SimpleGraph (Fin n), mckayWormaldDoubleLinkFiber i D), v z := hD
    _ = ∑ D : SimpleGraph (Fin n),
        ∑ p : mckayWormaldDoubleLinkFiber i D, v ⟨D, p⟩ := by
      rw [Fintype.sum_sigma]
    _ = ∑ D : SimpleGraph (Fin n),
        ∑ S : SimpleGraph (Fin n),
          (∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
            Fintype.card {u : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY2 p.1.1.1.1 u ∧
                mckayWormaldDSwitchingReverseY3P1P5Raw p.1.1.1.1 u}) *
            2 ^ D.edgeFinset.card := by
      apply Finset.sum_congr rfl
      intro D hD'
      exact hSone D

set_option linter.constructorNameAsVariable false in
theorem mckayWormaldDSwitchingReverseY2Y3P4P8_classAggregate_mul_color_eq_fixedDResidualFiber_mul_color_sum
    {n d : ℕ} (i : mckayWormaldClassIndex n d) :
    (∑ q : mckayWormaldConfigurationClass i,
      Fintype.card {u : mckayWormaldDSwitchingReverseInitialChoice n d //
        mckayWormaldDSwitchingReverseY2 q.1.1 u ∧
          mckayWormaldDSwitchingReverseY3P4P8Raw q.1.1 u} *
        2 ^ (i.2.1.1 : ℕ)) =
      ∑ D : SimpleGraph (Fin n),
        ∑ S : SimpleGraph (Fin n),
          (∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
            Fintype.card {u : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY2 p.1.1.1.1 u ∧
                mckayWormaldDSwitchingReverseY3P4P8Raw p.1.1.1.1 u}) *
            2 ^ D.edgeFinset.card := by
  let fD : mckayWormaldConfigurationClass i → SimpleGraph (Fin n) :=
    fun q => mckayWormaldDoubleLinkGraph q.1.1
  let eD : mckayWormaldConfigurationClass i ≃
      Σ D : SimpleGraph (Fin n), mckayWormaldDoubleLinkFiber i D :=
    (Equiv.sigmaFiberEquiv fD).symm
  let w : mckayWormaldConfigurationClass i → ℕ := fun q =>
    Fintype.card {u : mckayWormaldDSwitchingReverseInitialChoice n d //
      mckayWormaldDSwitchingReverseY2 q.1.1 u ∧
        mckayWormaldDSwitchingReverseY3P4P8Raw q.1.1 u} *
      2 ^ (i.2.1.1 : ℕ)
  let v : (Σ D : SimpleGraph (Fin n), mckayWormaldDoubleLinkFiber i D) → ℕ := fun z =>
    Fintype.card {u : mckayWormaldDSwitchingReverseInitialChoice n d //
      mckayWormaldDSwitchingReverseY2 z.2.1.1.1 u ∧
        mckayWormaldDSwitchingReverseY3P4P8Raw z.2.1.1.1 u} *
      2 ^ z.1.edgeFinset.card
  have hev : ∀ q, w q = v (eD q) := by
    intro q
    have hDq : (eD q).1 = mckayWormaldDoubleLinkGraph q.1.1 := by
      rfl
    have hcount := mckayWormaldConfigurationClass_doubleLinkCount_eq i q
    have hgraph := mckayWormaldDoubleLinkGraph_edgeFinset_card_eq_count q.1.1
    have hpow : 2 ^ (eD q).1.edgeFinset.card = 2 ^ (i.2.1.1 : ℕ) := by
      rw [hDq, hgraph, hcount]
    dsimp [w, v]
    rw [hpow]
    congr 1
  have hD :
      (∑ q : mckayWormaldConfigurationClass i, w q) =
        ∑ z : (Σ D : SimpleGraph (Fin n), mckayWormaldDoubleLinkFiber i D), v z :=
    Fintype.sum_equiv eD w v hev
  have hSone (D : SimpleGraph (Fin n)) :
      (∑ p : mckayWormaldDoubleLinkFiber i D,
        v ⟨D, p⟩) =
      ∑ S : SimpleGraph (Fin n),
        (∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
          Fintype.card {u : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY2 p.1.1.1.1 u ∧
              mckayWormaldDSwitchingReverseY3P4P8Raw p.1.1.1.1 u}) *
          2 ^ D.edgeFinset.card := by
    let fS : mckayWormaldDoubleLinkFiber i D → SimpleGraph (Fin n) :=
      fun p => mckayWormaldSingleLinkGraph p.1.1.1
    let eS : mckayWormaldDoubleLinkFiber i D ≃
        Σ S : SimpleGraph (Fin n),
          mckayWormaldDoubleLinkSingleLinkFiber i D S :=
      (Equiv.sigmaFiberEquiv fS).symm
    let a : mckayWormaldDoubleLinkFiber i D → ℕ := fun p => v ⟨D, p⟩
    let b :
        (Σ S : SimpleGraph (Fin n),
          mckayWormaldDoubleLinkSingleLinkFiber i D S) → ℕ :=
      fun z =>
        Fintype.card {u : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY2 z.2.1.1.1.1 u ∧
            mckayWormaldDSwitchingReverseY3P4P8Raw z.2.1.1.1.1 u} *
          2 ^ D.edgeFinset.card
    have hab : ∀ p, a p = b (eS p) := by
      intro p
      dsimp [a, b, eS, fS, v]
      congr 1
    calc
      (∑ p : mckayWormaldDoubleLinkFiber i D, v ⟨D, p⟩) =
          ∑ p : mckayWormaldDoubleLinkFiber i D, a p := by
            rfl
      _ = ∑ z : (Σ S : SimpleGraph (Fin n),
          mckayWormaldDoubleLinkSingleLinkFiber i D S), b z :=
        Fintype.sum_equiv eS a b hab
      _ = ∑ S : SimpleGraph (Fin n),
          ∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
            b ⟨S, p⟩ := by
        rw [Fintype.sum_sigma]
      _ = ∑ S : SimpleGraph (Fin n),
          (∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
            Fintype.card {u : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY2 p.1.1.1.1 u ∧
                mckayWormaldDSwitchingReverseY3P4P8Raw p.1.1.1.1 u}) *
            2 ^ D.edgeFinset.card := by
        apply Finset.sum_congr rfl
        intro S hS
        rw [Finset.sum_mul]
  calc
    (∑ q : mckayWormaldConfigurationClass i,
        Fintype.card {u : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY2 q.1.1 u ∧
            mckayWormaldDSwitchingReverseY3P4P8Raw q.1.1 u} *
          2 ^ (i.2.1.1 : ℕ)) =
        ∑ q : mckayWormaldConfigurationClass i, w q := by
          rfl
    _ = ∑ z : (Σ D : SimpleGraph (Fin n), mckayWormaldDoubleLinkFiber i D), v z := hD
    _ = ∑ D : SimpleGraph (Fin n),
        ∑ p : mckayWormaldDoubleLinkFiber i D, v ⟨D, p⟩ := by
      rw [Fintype.sum_sigma]
    _ = ∑ D : SimpleGraph (Fin n),
        ∑ S : SimpleGraph (Fin n),
          (∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
            Fintype.card {u : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY2 p.1.1.1.1 u ∧
                mckayWormaldDSwitchingReverseY3P4P8Raw p.1.1.1.1 u}) *
            2 ^ D.edgeFinset.card := by
      apply Finset.sum_congr rfl
      intro D hD'
      exact hSone D

set_option linter.constructorNameAsVariable false in
/-- For a class with no loops and no triple links and a fixed double-link graph `D`, a weighted
sum over all residual graphs `S` equals the same sum over clean residual graphs only, so residual
graphs outside the clean profile have empty fibers.  The factor `2^|E(D)|` counts the
colourings. -/
theorem mckayWormaldDSColoredFiber_cleanResidual_weighted_sum_eq
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (D : SimpleGraph (Fin n))
    (hiell : (i.1.1 : ℕ) = 0)
    (hit : (i.2.2.1 : ℕ) = 0)
    (B : (S : SimpleGraph (Fin n)) →
      mckayWormaldDoubleLinkSingleLinkFiber i D S → ℕ) :
    (∑ S : SimpleGraph (Fin n),
      (∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S, B S p) *
        2 ^ D.edgeFinset.card) =
      ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        (∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S.1, B S.1 p) *
          2 ^ D.edgeFinset.card := by
  let Eall :=
    Σ S : SimpleGraph (Fin n), mckayWormaldDSColoredFiber i D S
  let Eres :=
    Σ S : mckayWormaldCleanResidualGraph (d := d) D,
      mckayWormaldDSColoredFiber i D S.1
  let f : Eall → ℕ := fun z => B z.1 z.2.1
  let g : Eres → ℕ := fun z => B z.1.1 z.2.1
  have hEall :
      (∑ z : Eall, f z) =
        ∑ S : SimpleGraph (Fin n),
          ∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
            ∑ c : mckayWormaldDoubleLinkColoring p.1.1.1.1, B S p := by
    unfold Eall f mckayWormaldDSColoredFiber
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro S hS
    rw [Fintype.sum_sigma]
  have hEres :
      (∑ z : Eres, g z) =
        ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
          ∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S.1,
            ∑ c : mckayWormaldDoubleLinkColoring p.1.1.1.1, B S.1 p := by
    unfold Eres g mckayWormaldDSColoredFiber
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro S hS
    rw [Fintype.sum_sigma]
  let e := mckayWormaldDSColoredFiberResidualEquiv i D hiell hit
  have hfg : ∀ z, f z = g (e z) := by
    intro z
    dsimp [f, g, e, mckayWormaldDSColoredFiberResidualEquiv]
  have hleft :
      (∑ S : SimpleGraph (Fin n),
        (∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S, B S p) *
          2 ^ D.edgeFinset.card) =
        ∑ z : Eall, f z := by
    calc
      (∑ S : SimpleGraph (Fin n),
          (∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S, B S p) *
            2 ^ D.edgeFinset.card) =
          ∑ S : SimpleGraph (Fin n),
            ∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
              ∑ c : mckayWormaldDoubleLinkColoring p.1.1.1.1, B S p := by
            apply Finset.sum_congr rfl
            intro S hS
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro p hp
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
            rw [mckayWormaldDoubleLinkColoring_card_fixed i D S p]
            simp [Nat.mul_comm]
      _ = ∑ z : Eall, f z := hEall.symm
  have hright :
      (∑ z : Eres, g z) =
        ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
          (∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S.1, B S.1 p) *
            2 ^ D.edgeFinset.card := by
    calc
      (∑ z : Eres, g z) =
          ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
            ∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S.1,
              ∑ c : mckayWormaldDoubleLinkColoring p.1.1.1.1, B S.1 p := hEres
      _ = ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
            (∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S.1, B S.1 p) *
              2 ^ D.edgeFinset.card := by
            apply Finset.sum_congr rfl
            intro S hS
            symm
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro p hp
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
            rw [mckayWormaldDoubleLinkColoring_card_fixed i D S.1 p]
            simp [Nat.mul_comm]
  calc
    (∑ S : SimpleGraph (Fin n),
        (∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S, B S p) *
          2 ^ D.edgeFinset.card) = ∑ z : Eall, f z := hleft
    _ = ∑ z : Eres, g z := Fintype.sum_equiv e f g hfg
    _ = ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        (∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S.1, B S.1 p) *
          2 ^ D.edgeFinset.card := hright

set_option linter.constructorNameAsVariable false in
theorem mckayWormaldDSwitchingReverseY2Y3P1P5_classAggregate_mul_color_eq_cleanResidualFiber_mul_color_sum
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hiell : (i.1.1 : ℕ) = 0)
    (hit : (i.2.2.1 : ℕ) = 0) :
    (∑ q : mckayWormaldConfigurationClass i,
      Fintype.card {u : mckayWormaldDSwitchingReverseInitialChoice n d //
        mckayWormaldDSwitchingReverseY2 q.1.1 u ∧
          mckayWormaldDSwitchingReverseY3P1P5Raw q.1.1 u} *
        2 ^ (i.2.1.1 : ℕ)) =
      ∑ D : SimpleGraph (Fin n),
        ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
          (∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S.1,
            Fintype.card {u : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY2 p.1.1.1.1 u ∧
                mckayWormaldDSwitchingReverseY3P1P5Raw p.1.1.1.1 u}) *
            2 ^ D.edgeFinset.card := by
  calc
    (∑ q : mckayWormaldConfigurationClass i,
        Fintype.card {u : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY2 q.1.1 u ∧
            mckayWormaldDSwitchingReverseY3P1P5Raw q.1.1 u} *
          2 ^ (i.2.1.1 : ℕ)) =
        ∑ D : SimpleGraph (Fin n),
          ∑ S : SimpleGraph (Fin n),
            (∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
              Fintype.card {u : mckayWormaldDSwitchingReverseInitialChoice n d //
                mckayWormaldDSwitchingReverseY2 p.1.1.1.1 u ∧
                  mckayWormaldDSwitchingReverseY3P1P5Raw p.1.1.1.1 u}) *
              2 ^ D.edgeFinset.card :=
      mckayWormaldDSwitchingReverseY2Y3P1P5_classAggregate_mul_color_eq_fixedDResidualFiber_mul_color_sum i
    _ = ∑ D : SimpleGraph (Fin n),
          ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
            (∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S.1,
              Fintype.card {u : mckayWormaldDSwitchingReverseInitialChoice n d //
                mckayWormaldDSwitchingReverseY2 p.1.1.1.1 u ∧
                  mckayWormaldDSwitchingReverseY3P1P5Raw p.1.1.1.1 u}) *
                2 ^ D.edgeFinset.card := by
      apply Finset.sum_congr rfl
      intro D hD
      exact mckayWormaldDSColoredFiber_cleanResidual_weighted_sum_eq i D hiell hit
        (fun S p => Fintype.card {u : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY2 p.1.1.1.1 u ∧
            mckayWormaldDSwitchingReverseY3P1P5Raw p.1.1.1.1 u})

set_option linter.constructorNameAsVariable false in
theorem mckayWormaldDSwitchingReverseY2Y3P4P8_classAggregate_mul_color_eq_cleanResidualFiber_mul_color_sum
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hiell : (i.1.1 : ℕ) = 0)
    (hit : (i.2.2.1 : ℕ) = 0) :
    (∑ q : mckayWormaldConfigurationClass i,
      Fintype.card {u : mckayWormaldDSwitchingReverseInitialChoice n d //
        mckayWormaldDSwitchingReverseY2 q.1.1 u ∧
          mckayWormaldDSwitchingReverseY3P4P8Raw q.1.1 u} *
        2 ^ (i.2.1.1 : ℕ)) =
      ∑ D : SimpleGraph (Fin n),
        ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
          (∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S.1,
            Fintype.card {u : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY2 p.1.1.1.1 u ∧
                mckayWormaldDSwitchingReverseY3P4P8Raw p.1.1.1.1 u}) *
            2 ^ D.edgeFinset.card := by
  calc
    (∑ q : mckayWormaldConfigurationClass i,
        Fintype.card {u : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY2 q.1.1 u ∧
            mckayWormaldDSwitchingReverseY3P4P8Raw q.1.1 u} *
          2 ^ (i.2.1.1 : ℕ)) =
        ∑ D : SimpleGraph (Fin n),
          ∑ S : SimpleGraph (Fin n),
            (∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
              Fintype.card {u : mckayWormaldDSwitchingReverseInitialChoice n d //
                mckayWormaldDSwitchingReverseY2 p.1.1.1.1 u ∧
                  mckayWormaldDSwitchingReverseY3P4P8Raw p.1.1.1.1 u}) *
              2 ^ D.edgeFinset.card :=
      mckayWormaldDSwitchingReverseY2Y3P4P8_classAggregate_mul_color_eq_fixedDResidualFiber_mul_color_sum i
    _ = ∑ D : SimpleGraph (Fin n),
          ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
            (∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S.1,
              Fintype.card {u : mckayWormaldDSwitchingReverseInitialChoice n d //
                mckayWormaldDSwitchingReverseY2 p.1.1.1.1 u ∧
                  mckayWormaldDSwitchingReverseY3P4P8Raw p.1.1.1.1 u}) *
                2 ^ D.edgeFinset.card := by
      apply Finset.sum_congr rfl
      intro D hD
      exact mckayWormaldDSColoredFiber_cleanResidual_weighted_sum_eq i D hiell hit
        (fun S p => Fintype.card {u : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY2 p.1.1.1.1 u ∧
            mckayWormaldDSwitchingReverseY3P4P8Raw p.1.1.1.1 u})

set_option linter.constructorNameAsVariable false in
theorem mckayWormaldDSwitchingReverseY2Y3P1P5_cleanResidual_fixedD_sum_le_profileAggregate
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hiell : (i.1.1 : ℕ) = 0)
    (hit : (i.2.2.1 : ℕ) = 0) :
    (∑ D : SimpleGraph (Fin n),
      ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        (∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S.1,
          Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY2 p.1.1.1.1 z ∧
              mckayWormaldDSwitchingReverseY3P1P5Raw p.1.1.1.1 z}) *
          2 ^ D.edgeFinset.card) ≤
      ∑ D : SimpleGraph (Fin n),
        ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
          ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
            ∑ e : ((Fin n × Fin n) × (Fin n × Fin n)),
              if mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported
                  D S.1 z e then
                (d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2) *
                    mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
                    mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
              else 0 := by
  apply Finset.sum_le_sum
  intro D hD
  apply Finset.sum_le_sum
  intro S hS
  by_cases hfiber : Nonempty (mckayWormaldDoubleLinkSingleLinkFiber i D S.1)
  · obtain ⟨p⟩ := hfiber
    have hcountGraph :
        D.edgeFinset.card = mckayWormaldDoubleLinkCount p.1.1.1.1 := by
      rw [← mckayWormaldDoubleLinkGraph_edgeFinset_card_eq_count]
      rw [p.1.2]
    have hcountClass :
        mckayWormaldDoubleLinkCount p.1.1.1.1 = i.2.1.1 :=
      mckayWormaldConfigurationClass_doubleLinkCount_eq i p.1.1
    have hidouble : (i.2.1.1 : ℕ) = D.edgeFinset.card :=
      hcountClass.symm.trans hcountGraph.symm
    exact
      mckayWormaldDSwitchingReverseY2Y3P1P5_fixedDResidualFiber_mul_color_le_profileAggregate
        hiell hidouble hit S.2.2 S.2.1
  · have hsum :
        (∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S.1,
          Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY2 p.1.1.1.1 z ∧
              mckayWormaldDSwitchingReverseY3P1P5Raw p.1.1.1.1 z}) = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      exact (hfiber ⟨p⟩).elim
    simpa only [hsum, zero_mul] using
      (Nat.zero_le
        (∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
          ∑ e : ((Fin n × Fin n) × (Fin n × Fin n)),
            if mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported
                D S.1 z e then
              (d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2) *
                  mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
                  mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
            else 0))

set_option linter.constructorNameAsVariable false in
theorem mckayWormaldDSwitchingReverseY2Y3P4P8_cleanResidual_fixedD_sum_le_profileAggregate
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hiell : (i.1.1 : ℕ) = 0)
    (hit : (i.2.2.1 : ℕ) = 0) :
    (∑ D : SimpleGraph (Fin n),
      ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        (∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S.1,
          Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY2 p.1.1.1.1 z ∧
              mckayWormaldDSwitchingReverseY3P4P8Raw p.1.1.1.1 z}) *
          2 ^ D.edgeFinset.card) ≤
      ∑ D : SimpleGraph (Fin n),
        ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
          ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
            ∑ e : ((Fin n × Fin n) × (Fin n × Fin n)),
              if mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointCellSupported
                  D S.1 z e then
                (d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2) *
                    mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
                    mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
              else 0 := by
  apply Finset.sum_le_sum
  intro D hD
  apply Finset.sum_le_sum
  intro S hS
  by_cases hfiber : Nonempty (mckayWormaldDoubleLinkSingleLinkFiber i D S.1)
  · obtain ⟨p⟩ := hfiber
    have hcountGraph :
        D.edgeFinset.card = mckayWormaldDoubleLinkCount p.1.1.1.1 := by
      rw [← mckayWormaldDoubleLinkGraph_edgeFinset_card_eq_count]
      rw [p.1.2]
    have hcountClass :
        mckayWormaldDoubleLinkCount p.1.1.1.1 = i.2.1.1 :=
      mckayWormaldConfigurationClass_doubleLinkCount_eq i p.1.1
    have hidouble : (i.2.1.1 : ℕ) = D.edgeFinset.card :=
      hcountClass.symm.trans hcountGraph.symm
    exact
      mckayWormaldDSwitchingReverseY2Y3P4P8_fixedDResidualFiber_mul_color_le_profileAggregate
        hiell hidouble hit S.2.2 S.2.1
  · have hsum :
        (∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S.1,
          Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY2 p.1.1.1.1 z ∧
              mckayWormaldDSwitchingReverseY3P4P8Raw p.1.1.1.1 z}) = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      exact (hfiber ⟨p⟩).elim
    simpa only [hsum, zero_mul] using
      (Nat.zero_le
        (∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
          ∑ e : ((Fin n × Fin n) × (Fin n × Fin n)),
            if mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointCellSupported
                D S.1 z e then
              (d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2) *
                  mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
                  mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
            else 0))

set_option linter.constructorNameAsVariable false in
/-- The class aggregate of `Y₂` intersected with the `{p1,p5}` case of raw `Y₃`, multiplied by
`2^δ`, is at most the sum over double-link graphs `D`, clean residual graphs `S`, reverse choices and
supported endpoint-cell pairs of `(d-2)!² d!^(n-2)` times the two local incidence profiles. -/
theorem mckayWormaldDSwitchingReverseY2Y3P1P5_classAggregate_mul_color_le_cleanProfileAggregate
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hiell : (i.1.1 : ℕ) = 0)
    (hit : (i.2.2.1 : ℕ) = 0) :
    (∑ q : mckayWormaldConfigurationClass i,
      Fintype.card {u : mckayWormaldDSwitchingReverseInitialChoice n d //
        mckayWormaldDSwitchingReverseY2 q.1.1 u ∧
          mckayWormaldDSwitchingReverseY3P1P5Raw q.1.1 u} *
        2 ^ (i.2.1.1 : ℕ)) ≤
      ∑ D : SimpleGraph (Fin n),
        ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
          ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
            ∑ e : ((Fin n × Fin n) × (Fin n × Fin n)),
              if mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported
                  D S.1 z e then
                (d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2) *
                    mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
                    mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
              else 0 := by
  calc
    (∑ q : mckayWormaldConfigurationClass i,
        Fintype.card {u : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY2 q.1.1 u ∧
            mckayWormaldDSwitchingReverseY3P1P5Raw q.1.1 u} *
          2 ^ (i.2.1.1 : ℕ)) =
        ∑ D : SimpleGraph (Fin n),
          ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
            (∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S.1,
              Fintype.card {u : mckayWormaldDSwitchingReverseInitialChoice n d //
                mckayWormaldDSwitchingReverseY2 p.1.1.1.1 u ∧
                  mckayWormaldDSwitchingReverseY3P1P5Raw p.1.1.1.1 u}) *
                2 ^ D.edgeFinset.card :=
      mckayWormaldDSwitchingReverseY2Y3P1P5_classAggregate_mul_color_eq_cleanResidualFiber_mul_color_sum
        i hiell hit
    _ ≤ ∑ D : SimpleGraph (Fin n),
          ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
            ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
              ∑ e : ((Fin n × Fin n) × (Fin n × Fin n)),
                if mckayWormaldDSwitchingReverseY2Y3P1P5PortEndpointCellSupported
                    D S.1 z e then
                  (d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2) *
                      mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
                      mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
                else 0 := by
      apply Finset.sum_le_sum
      intro D hD
      apply Finset.sum_le_sum
      intro S hS
      exact
        mckayWormaldDSwitchingReverseY2Y3P1P5_fixedDResidualFiber_mul_color_le_profileAggregate_of_fiber
          hiell hit

set_option linter.constructorNameAsVariable false in
/-- The same bound for the `{p4,p8}` case of raw `Y₃`. -/
theorem mckayWormaldDSwitchingReverseY2Y3P4P8_classAggregate_mul_color_le_cleanProfileAggregate
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hiell : (i.1.1 : ℕ) = 0)
    (hit : (i.2.2.1 : ℕ) = 0) :
    (∑ q : mckayWormaldConfigurationClass i,
      Fintype.card {u : mckayWormaldDSwitchingReverseInitialChoice n d //
        mckayWormaldDSwitchingReverseY2 q.1.1 u ∧
          mckayWormaldDSwitchingReverseY3P4P8Raw q.1.1 u} *
        2 ^ (i.2.1.1 : ℕ)) ≤
      ∑ D : SimpleGraph (Fin n),
        ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
          ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
            ∑ e : ((Fin n × Fin n) × (Fin n × Fin n)),
              if mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointCellSupported
                  D S.1 z e then
                (d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2) *
                    mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
                    mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
              else 0 := by
  calc
    (∑ q : mckayWormaldConfigurationClass i,
        Fintype.card {u : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY2 q.1.1 u ∧
            mckayWormaldDSwitchingReverseY3P4P8Raw q.1.1 u} *
          2 ^ (i.2.1.1 : ℕ)) =
        ∑ D : SimpleGraph (Fin n),
          ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
            (∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S.1,
              Fintype.card {u : mckayWormaldDSwitchingReverseInitialChoice n d //
                mckayWormaldDSwitchingReverseY2 p.1.1.1.1 u ∧
                  mckayWormaldDSwitchingReverseY3P4P8Raw p.1.1.1.1 u}) *
                2 ^ D.edgeFinset.card :=
      mckayWormaldDSwitchingReverseY2Y3P4P8_classAggregate_mul_color_eq_cleanResidualFiber_mul_color_sum
        i hiell hit
    _ ≤ ∑ D : SimpleGraph (Fin n),
          ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
            ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
              ∑ e : ((Fin n × Fin n) × (Fin n × Fin n)),
                if mckayWormaldDSwitchingReverseY2Y3P4P8PortEndpointCellSupported
                    D S.1 z e then
                  (d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2) *
                      mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
                      mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
                else 0 := by
      apply Finset.sum_le_sum
      intro D hD
      apply Finset.sum_le_sum
      intro S hS
      exact
        mckayWormaldDSwitchingReverseY2Y3P4P8_fixedDResidualFiber_mul_color_le_profileAggregate_of_fiber
          hiell hit

end
end
end Games.FeigeKilian
