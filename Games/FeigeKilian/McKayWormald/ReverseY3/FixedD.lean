import Games.FeigeKilian.McKayWormald.ReverseY3.PointCellReindex
import Games.FeigeKilian.McKayWormald.FixedD.Fiber

/-!
# McKay–Wormald: the reverse `Y₃` overlap conditioned on `D` and `S`

Case `Y₃` of the inverse `d`-switching count in Lemma 4.4 of McKay–Wormald, *Asymptotic
enumeration by degree sequence of graphs with degrees `o(n^(1/2))`*, has two alternatives (a link
between the cells of the mates of the first chosen ports, or of the second chosen ports). This
file treats the overlap, where both hold. It partitions the configuration class by the
double-link graph `D(P)` and each fibre by the residual simple-link graph `S(P)`, moves the
fixed-`D`, fixed-`S` sum to local port assignments, and evaluates it exactly as a factorial
constant times a local incidence profile
(`mckayWormaldDSwitchingReverseY3Overlap_fixedDResidual_noncollisionAggregate_eq_profile`).
The probability estimate for the resulting fixed-`D`, fixed-`S` sums is a separate step.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

/-- The overlap of the two alternatives of case `Y₃`: both raw conditions
`mckayWormaldDSwitchingReverseY3P1P5Raw` and `mckayWormaldDSwitchingReverseY3P4P8Raw` hold. -/
def mckayWormaldDSwitchingReverseY3Overlap
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d) : Prop :=
  mckayWormaldDSwitchingReverseY3P1P5Raw q z ∧
    mckayWormaldDSwitchingReverseY3P4P8Raw q z

/-- The pair of cells containing the mates of the first chosen ports in the two cells of `z`.
The first raw `Y₃` condition asks that this pair of cells be joined by a link. -/
def mckayWormaldDSwitchingReverseY3P1P5SupportPair
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d) : Fin n × Fin n :=
  ((q.1 (z.1.1, z.1.2.1.1)).1,
    (q.1 (z.2.1, z.2.2.1.1)).1)

/-- The pair of cells containing the mates of the second chosen ports in the two cells of `z`.
The second raw `Y₃` condition asks that this pair of cells be joined by a link. -/
def mckayWormaldDSwitchingReverseY3P4P8SupportPair
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d) : Fin n × Fin n :=
  ((q.1 (z.1.1, z.1.2.1.2)).1,
    (q.1 (z.2.1, z.2.2.1.2)).1)

/-- In a fixed clean `(D,S)` fiber, overlap is exactly simultaneous support in `D ∪ S`. -/
theorem mckayWormaldDSwitchingReverseY3Overlap_iff_fixedDResidualSupport
    {n d : ℕ} {i : mckayWormaldClassIndex n d}
    {D S : SimpleGraph (Fin n)}
    (hloop : i.1.1 = 0) (htriple : i.2.2.1 = 0)
    (p : mckayWormaldDoubleLinkSingleLinkFiber i D S)
    (z : mckayWormaldDSwitchingReverseInitialChoice n d) :
    mckayWormaldDSwitchingReverseY3Overlap p.1.1.1.1 z ↔
      ((D.Adj
          (mckayWormaldDSwitchingReverseY3P1P5SupportPair
            p.1.1.1.1 z).1
          (mckayWormaldDSwitchingReverseY3P1P5SupportPair
            p.1.1.1.1 z).2 ∨
        S.Adj
          (mckayWormaldDSwitchingReverseY3P1P5SupportPair
            p.1.1.1.1 z).1
          (mckayWormaldDSwitchingReverseY3P1P5SupportPair
            p.1.1.1.1 z).2) ∧
      (D.Adj
          (mckayWormaldDSwitchingReverseY3P4P8SupportPair
            p.1.1.1.1 z).1
          (mckayWormaldDSwitchingReverseY3P4P8SupportPair
            p.1.1.1.1 z).2 ∨
        S.Adj
          (mckayWormaldDSwitchingReverseY3P4P8SupportPair
            p.1.1.1.1 z).1
          (mckayWormaldDSwitchingReverseY3P4P8SupportPair
            p.1.1.1.1 z).2)) := by
  have hsupport : ∀ u v : Fin n,
      pairingCellMultiplicity p.1.1.1.1 u v ≠ 0 ↔ D.Adj u v ∨ S.Adj u v := by
    intro u v
    have hprofile :=
      mckayWormaldDoubleLinkSingleLinkFiber_cellMultiplicity_eq_profile
        i D S hloop htriple p u v
    rw [hprofile]
    by_cases hD : D.Adj u v <;> by_cases hS : S.Adj u v <;>
      simp [hD, hS]
  unfold mckayWormaldDSwitchingReverseY3Overlap
  change
    (pairingCellMultiplicity p.1.1.1.1
        (p.1.1.1.1.1 (z.1.1, z.1.2.1.1)).1
        (p.1.1.1.1.1 (z.2.1, z.2.2.1.1)).1 ≠ 0 ∧
      pairingCellMultiplicity p.1.1.1.1
        (p.1.1.1.1.1 (z.1.1, z.1.2.1.2)).1
        (p.1.1.1.1.1 (z.2.1, z.2.2.1.2)).1 ≠ 0) ↔ _
  rw [hsupport, hsupport]
  rfl

/-- Exact class-to-`D(P)`-to-`S(P)` reindexing for the overlap carrier. -/
theorem mckayWormaldDSwitchingReverseY3Overlap_classAggregate_eq_fixedDResidualFiberSum
    {n d : ℕ} (i : mckayWormaldClassIndex n d) :
    (∑ q : mckayWormaldConfigurationClass i,
      Fintype.card {u : mckayWormaldDSwitchingReverseInitialChoice n d //
        mckayWormaldDSwitchingReverseY3Overlap q.1.1 u}) =
      ∑ D : SimpleGraph (Fin n),
        ∑ S : SimpleGraph (Fin n),
          ∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
            Fintype.card {u : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY3Overlap p.1.1.1.1 u} := by
  let fD : mckayWormaldConfigurationClass i → SimpleGraph (Fin n) :=
    fun q => mckayWormaldDoubleLinkGraph q.1.1
  let eD : mckayWormaldConfigurationClass i ≃
      Σ D : SimpleGraph (Fin n), mckayWormaldDoubleLinkFiber i D :=
    (Equiv.sigmaFiberEquiv fD).symm
  let w : mckayWormaldConfigurationClass i → ℕ := fun q =>
    Fintype.card {u : mckayWormaldDSwitchingReverseInitialChoice n d //
      mckayWormaldDSwitchingReverseY3Overlap q.1.1 u}
  let v : (Σ D : SimpleGraph (Fin n), mckayWormaldDoubleLinkFiber i D) → ℕ :=
    fun z => Fintype.card {u : mckayWormaldDSwitchingReverseInitialChoice n d //
      mckayWormaldDSwitchingReverseY3Overlap z.2.1.1.1 u}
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
              mckayWormaldDSwitchingReverseY3Overlap p.1.1.1.1 u} := by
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
        mckayWormaldDSwitchingReverseY3Overlap z.2.1.1.1.1 u}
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
              mckayWormaldDSwitchingReverseY3Overlap p.1.1.1.1 u} := by
        rw [Fintype.sum_sigma]
  calc
    (∑ q : mckayWormaldConfigurationClass i,
        Fintype.card {u : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY3Overlap q.1.1 u}) =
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
              mckayWormaldDSwitchingReverseY3Overlap p.1.1.1.1 u} := by
      apply Finset.sum_congr rfl
      intro D hD'
      exact hSone D

set_option linter.constructorNameAsVariable false in
/-- The fixed-profile overlap sum can be moved from labelled pairings to local port assignments,
with the double-link colouring factor written explicitly. -/
theorem mckayWormaldDSwitchingReverseY3Overlap_fixedDResidualFiber_eq_portAssignment
    {n d : ℕ} {i : mckayWormaldClassIndex n d}
    {D S : SimpleGraph (Fin n)}
    (hiell : (i.1.1 : ℕ) = 0)
    (hidouble : (i.2.1.1 : ℕ) = D.edgeFinset.card)
    (hit : (i.2.2.1 : ℕ) = 0)
    (hdisjoint : Disjoint D S) :
    (∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
      Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
        mckayWormaldDSwitchingReverseY3Overlap p.1.1.1.1 z}) *
        2 ^ D.edgeFinset.card =
      ∑ A : mckayWormaldDSPortAssignment (d := d) D S,
        Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY3Overlap
            (mckayWormaldDSPortAssignmentPairing D S A) z} := by
  calc
    (∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
        Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY3Overlap p.1.1.1.1 z}) *
        2 ^ D.edgeFinset.card =
        ∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
          Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY3Overlap p.1.1.1.1 z} *
            2 ^ D.edgeFinset.card := by
      rw [Finset.sum_mul]
    _ = ∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
          ∑ c : mckayWormaldDoubleLinkColoring p.1.1.1.1,
            Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY3Overlap p.1.1.1.1 z} := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      rw [mckayWormaldDoubleLinkColoring_card_fixed i D S p]
      simp [Nat.mul_comm]
    _ = ∑ z : (Σ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
          mckayWormaldDoubleLinkColoring p.1.1.1.1),
          Fintype.card {u : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY3Overlap z.1.1.1.1.1 u} := by
      rw [Fintype.sum_sigma]
    _ = ∑ A : mckayWormaldDSPortAssignment (d := d) D S,
          Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY3Overlap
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

/-- The pair `mckayWormaldDSwitchingReverseY3P1P5SupportPair` in the local port model: the
endpoints of the incidences that `A` assigns to the first chosen ports of `z`. -/
def mckayWormaldDSwitchingReverseY3P1P5PortSupportPair
    {n d : ℕ} (D S : SimpleGraph (Fin n))
    (A : mckayWormaldDSPortAssignment (d := d) D S)
    (z : mckayWormaldDSwitchingReverseInitialChoice n d) : Fin n × Fin n :=
  (mckayWormaldDSIncidenceEndpoint (A z.1.1 z.1.2.1.1),
    mckayWormaldDSIncidenceEndpoint (A z.2.1 z.2.2.1.1))

/-- The pair `mckayWormaldDSwitchingReverseY3P4P8SupportPair` in the local port model: the
endpoints of the incidences that `A` assigns to the second chosen ports of `z`. -/
def mckayWormaldDSwitchingReverseY3P4P8PortSupportPair
    {n d : ℕ} (D S : SimpleGraph (Fin n))
    (A : mckayWormaldDSPortAssignment (d := d) D S)
    (z : mckayWormaldDSwitchingReverseInitialChoice n d) : Fin n × Fin n :=
  (mckayWormaldDSIncidenceEndpoint (A z.1.1 z.1.2.1.2),
    mckayWormaldDSIncidenceEndpoint (A z.2.1 z.2.2.1.2))

/-- In the port model, the raw multiplicity tests are exactly support tests in `D ∪ S`. -/
theorem mckayWormaldDSwitchingReverseY3Overlap_iff_portAssignmentSupport
    {n d : ℕ} (D S : SimpleGraph (Fin n))
    (hdisjoint : Disjoint D S)
    (A : mckayWormaldDSPortAssignment (d := d) D S)
    (z : mckayWormaldDSwitchingReverseInitialChoice n d) :
    mckayWormaldDSwitchingReverseY3Overlap
        (mckayWormaldDSPortAssignmentPairing D S A) z ↔
      ((D.Adj
          (mckayWormaldDSwitchingReverseY3P1P5PortSupportPair D S A z).1
          (mckayWormaldDSwitchingReverseY3P1P5PortSupportPair D S A z).2 ∨
        S.Adj
          (mckayWormaldDSwitchingReverseY3P1P5PortSupportPair D S A z).1
          (mckayWormaldDSwitchingReverseY3P1P5PortSupportPair D S A z).2) ∧
      (D.Adj
          (mckayWormaldDSwitchingReverseY3P4P8PortSupportPair D S A z).1
          (mckayWormaldDSwitchingReverseY3P4P8PortSupportPair D S A z).2 ∨
        S.Adj
          (mckayWormaldDSwitchingReverseY3P4P8PortSupportPair D S A z).1
          (mckayWormaldDSwitchingReverseY3P4P8PortSupportPair D S A z).2)) := by
  have hprofile : ∀ u v : Fin n,
      pairingCellMultiplicity (mckayWormaldDSPortAssignmentPairing D S A) u v =
        if D.Adj u v then 2 else if S.Adj u v then 1 else 0 := by
    intro u v
    exact mckayWormaldDSPortAssignmentPairing_cellMultiplicity_eq_profile
      D S hdisjoint A u v
  have hsupport : ∀ u v : Fin n,
      pairingCellMultiplicity (mckayWormaldDSPortAssignmentPairing D S A) u v ≠ 0 ↔
        D.Adj u v ∨ S.Adj u v := by
    intro u v
    rw [hprofile]
    by_cases hD : D.Adj u v <;> by_cases hS : S.Adj u v <;>
      simp [hD, hS]
  unfold mckayWormaldDSwitchingReverseY3Overlap
  change
    (pairingCellMultiplicity (mckayWormaldDSPortAssignmentPairing D S A)
        (mckayWormaldDSIncidenceEndpoint (A z.1.1 z.1.2.1.1))
        (mckayWormaldDSIncidenceEndpoint (A z.2.1 z.2.2.1.1)) ≠ 0 ∧
      pairingCellMultiplicity (mckayWormaldDSPortAssignmentPairing D S A)
        (mckayWormaldDSIncidenceEndpoint (A z.1.1 z.1.2.1.2))
        (mckayWormaldDSIncidenceEndpoint (A z.2.1 z.2.2.1.2)) ≠ 0) ↔ _
  rw [hsupport, hsupport]
  rfl

/-- The type of the four local incidences selected by a reverse `Y₃` choice `z`: two at the
first cell of `z` and two at the second. -/
abbrev mckayWormaldDSwitchingReverseY3PortEndpointTupleType
    {n d : ℕ} (D S : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d) :=
  (mckayWormaldDSIncidence D S z.1.1 × mckayWormaldDSIncidence D S z.1.1) ×
    (mckayWormaldDSIncidence D S z.2.1 × mckayWormaldDSIncidence D S z.2.1)

/-- The four incidences that the port assignment `A` gives to the chosen ports of `z`. -/
def mckayWormaldDSwitchingReverseY3PortEndpointTuple
    {n d : ℕ} (D S : SimpleGraph (Fin n))
    (A : mckayWormaldDSPortAssignment (d := d) D S)
    (z : mckayWormaldDSwitchingReverseInitialChoice n d) :
    mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z :=
  ((A z.1.1 z.1.2.1.1, A z.1.1 z.1.2.1.2),
    (A z.2.1 z.2.2.1.1, A z.2.1 z.2.2.1.2))

/-- An endpoint tuple is supported when the endpoints of the two first incidences are joined in
`D ∪ S`, and so are the endpoints of the two second incidences. -/
def mckayWormaldDSwitchingReverseY3PortEndpointTupleSupported
    {n d : ℕ} (D S : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (x : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z) : Prop :=
  ((D.Adj (mckayWormaldDSIncidenceEndpoint x.1.1)
      (mckayWormaldDSIncidenceEndpoint x.2.1) ∨
    S.Adj (mckayWormaldDSIncidenceEndpoint x.1.1)
      (mckayWormaldDSIncidenceEndpoint x.2.1)) ∧
      (D.Adj (mckayWormaldDSIncidenceEndpoint x.1.2)
          (mckayWormaldDSIncidenceEndpoint x.2.2) ∨
        S.Adj (mckayWormaldDSIncidenceEndpoint x.1.2)
          (mckayWormaldDSIncidenceEndpoint x.2.2)))

/-- The two endpoint-cell pairs exposed by a reverse `Y₃` endpoint tuple. -/
def mckayWormaldDSwitchingReverseY3PortEndpointCellTuple
    {n d : ℕ} (D S : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (x : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z) :
    (Fin n × Fin n) × (Fin n × Fin n) :=
  ((mckayWormaldDSIncidenceEndpoint x.1.1,
      mckayWormaldDSIncidenceEndpoint x.2.1),
    (mckayWormaldDSIncidenceEndpoint x.1.2,
      mckayWormaldDSIncidenceEndpoint x.2.2))

/-- Both endpoint-cell pairs of `e` are joined by an edge of `D` or of `S`. -/
def mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported
    {n : ℕ} (D S : SimpleGraph (Fin n))
    (e : (Fin n × Fin n) × (Fin n × Fin n)) : Prop :=
  (D.Adj e.1.1 e.1.2 ∨ S.Adj e.1.1 e.1.2) ∧
    (D.Adj e.2.1 e.2.2 ∨ S.Adj e.2.1 e.2.2)

/-- Exact endpoint-fiber reindexing of the reverse `Y₃` overlap aggregate. -/
theorem mckayWormaldDSwitchingReverseY3Overlap_portAssignment_eq_endpointFiberSum
    {n d : ℕ} (D S : SimpleGraph (Fin n))
    (hdisjoint : Disjoint D S) :
    (∑ A : mckayWormaldDSPortAssignment (d := d) D S,
      Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
        mckayWormaldDSwitchingReverseY3Overlap
          (mckayWormaldDSPortAssignmentPairing D S A) z}) =
      ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
        ∑ x : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z,
          if mckayWormaldDSwitchingReverseY3PortEndpointTupleSupported D S z x then
            Fintype.card {A : mckayWormaldDSPortAssignment (d := d) D S //
              mckayWormaldDSwitchingReverseY3PortEndpointTuple D S A z = x}
          else 0 := by
  calc
    (∑ A : mckayWormaldDSPortAssignment (d := d) D S,
        Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY3Overlap
            (mckayWormaldDSPortAssignmentPairing D S A) z}) =
        ∑ A : mckayWormaldDSPortAssignment (d := d) D S,
          ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
            if mckayWormaldDSwitchingReverseY3Overlap
                (mckayWormaldDSPortAssignmentPairing D S A) z then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro A hA
      rw [Fintype.card_subtype, Finset.card_filter]
    _ = ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
          ∑ A : mckayWormaldDSPortAssignment (d := d) D S,
            if mckayWormaldDSwitchingReverseY3Overlap
                (mckayWormaldDSPortAssignmentPairing D S A) z then 1 else 0 := by
      rw [Finset.sum_comm]
    _ = ∑ z : mckayWormaldDSwitchingReverseInitialChoice n d,
          ∑ x : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z,
            if mckayWormaldDSwitchingReverseY3PortEndpointTupleSupported D S z x then
              Fintype.card {A : mckayWormaldDSPortAssignment (d := d) D S //
                mckayWormaldDSwitchingReverseY3PortEndpointTuple D S A z = x}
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
              if mckayWormaldDSwitchingReverseY3Overlap
                  (mckayWormaldDSPortAssignmentPairing D S A) z then 1 else 0) =
            ∑ y : (Σ x : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z,
              {A : mckayWormaldDSPortAssignment (d := d) D S // f A = x}),
              if mckayWormaldDSwitchingReverseY3Overlap
                  (mckayWormaldDSPortAssignmentPairing D S y.2.1) z then 1 else 0 := by
        apply Fintype.sum_equiv e.symm
        intro A
        rfl
      rw [hReindex, Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro x hx
      have hevent :
          ∀ a : {A : mckayWormaldDSPortAssignment (d := d) D S // f A = x},
            mckayWormaldDSwitchingReverseY3Overlap
                (mckayWormaldDSPortAssignmentPairing D S a.1) z ↔
              mckayWormaldDSwitchingReverseY3PortEndpointTupleSupported D S z x := by
        intro a
        have hbridge :=
          mckayWormaldDSwitchingReverseY3Overlap_iff_portAssignmentSupport
            D S hdisjoint a.1 z
        have hax : mckayWormaldDSwitchingReverseY3PortEndpointTuple D S a.1 z = x := a.2
        calc
          mckayWormaldDSwitchingReverseY3Overlap
              (mckayWormaldDSPortAssignmentPairing D S a.1) z ↔
              mckayWormaldDSwitchingReverseY3PortEndpointTupleSupported D S z
                (mckayWormaldDSwitchingReverseY3PortEndpointTuple D S a.1 z) := by
                simpa [mckayWormaldDSwitchingReverseY3PortEndpointTupleSupported,
                  mckayWormaldDSwitchingReverseY3PortEndpointTuple,
                  mckayWormaldDSwitchingReverseY3P1P5PortSupportPair,
                  mckayWormaldDSwitchingReverseY3P4P8PortSupportPair] using hbridge
          _ ↔ mckayWormaldDSwitchingReverseY3PortEndpointTupleSupported D S z x := by
            rw [hax]
      by_cases hs : mckayWormaldDSwitchingReverseY3PortEndpointTupleSupported D S z x
      · simp [hevent, hs, f]
      · simp [hevent, hs]

/-- A first `Y₁` collision makes the endpoint fiber empty. -/
theorem mckayWormaldDSwitchingReverseY3EndpointFiber_card_eq_zero_of_firstPair_collision
    {n d : ℕ} (D S : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (x : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z)
    (hcollision : x.1.1 = x.1.2) :
    Fintype.card {A : mckayWormaldDSPortAssignment (d := d) D S //
      mckayWormaldDSwitchingReverseY3PortEndpointTuple D S A z = x} = 0 :=
  Fintype.card_eq_zero_iff.mpr
    ⟨fun A => by
      have htuple := A.2
      have hleft :
          A.1 z.1.1 z.1.2.1.1 = x.1.1 := by
        simpa [mckayWormaldDSwitchingReverseY3PortEndpointTuple] using
          congrArg (fun y => y.1.1) htuple
      have hright :
          A.1 z.1.1 z.1.2.1.2 = x.1.2 := by
        simpa [mckayWormaldDSwitchingReverseY3PortEndpointTuple] using
          congrArg (fun y => y.1.2) htuple
      have hAeqlocal :
          A.1 z.1.1 z.1.2.1.1 =
            A.1 z.1.1 z.1.2.1.2 := by
        calc
          A.1 z.1.1 z.1.2.1.1 = x.1.1 := hleft
          _ = x.1.2 := hcollision
          _ = A.1 z.1.1 z.1.2.1.2 := hright.symm
      have hports : z.1.2.1.1 = z.1.2.1.2 :=
        (A.1 z.1.1).injective hAeqlocal
      exact z.1.2.2 hports⟩

/-- A second `Y₁` collision also makes the endpoint fiber empty. -/
theorem mckayWormaldDSwitchingReverseY3EndpointFiber_card_eq_zero_of_secondPair_collision
    {n d : ℕ} (D S : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (x : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z)
    (hcollision : x.2.1 = x.2.2) :
    Fintype.card {A : mckayWormaldDSPortAssignment (d := d) D S //
      mckayWormaldDSwitchingReverseY3PortEndpointTuple D S A z = x} = 0 :=
  Fintype.card_eq_zero_iff.mpr
    ⟨fun A => by
      have htuple := A.2
      have hleft :
          A.1 z.2.1 z.2.2.1.1 = x.2.1 := by
        simpa [mckayWormaldDSwitchingReverseY3PortEndpointTuple] using
          congrArg (fun y => y.2.1) htuple
      have hright :
          A.1 z.2.1 z.2.2.1.2 = x.2.2 := by
        simpa [mckayWormaldDSwitchingReverseY3PortEndpointTuple] using
          congrArg (fun y => y.2.2) htuple
      have hAeqlocal :
          A.1 z.2.1 z.2.2.1.1 =
            A.1 z.2.1 z.2.2.1.2 := by
        calc
          A.1 z.2.1 z.2.2.1.1 = x.2.1 := hleft
          _ = x.2.2 := hcollision
          _ = A.1 z.2.1 z.2.2.1.2 := hright.symm
      have hports : z.2.2.1.1 = z.2.2.1.2 :=
        (A.1 z.2.1).injective hAeqlocal
      exact z.2.2.2 hports⟩

/-- The bijection `{i, j} ≃ {a, b}` sending `i ↦ a` and `j ↦ b`, for `i ≠ j` and `a ≠ b`. -/
noncomputable def mckayWormaldDSwitchingReverseY3TwoPointEquiv
    {d : ℕ} {i j a b : Fin d}
    (hij : i ≠ j) (hab : a ≠ b) :
    {k : Fin d // k = i ∨ k = j} ≃ {x : Fin d // x = a ∨ x = b} where
  toFun z := if z.1 = i then ⟨a, Or.inl rfl⟩ else ⟨b, Or.inr rfl⟩
  invFun z := if z.1 = a then ⟨i, Or.inl rfl⟩ else ⟨j, Or.inr rfl⟩
  left_inv z := by
    apply Subtype.ext
    by_cases hz : z.1 = i
    · simp [hz]
    · have hzj : z.1 = j := by
        rcases z.2 with hzi | hzj
        · exact (hz hzi).elim
        · exact hzj
      simp [hzj, Ne.symm hij, Ne.symm hab]
  right_inv z := by
    apply Subtype.ext
    by_cases hz : z.1 = a
    · simp [hz]
    · have hzb : z.1 = b := by
        rcases z.2 with hza | hzb
        · exact (hz hza).elim
        · exact hzb
      simp [hzb, Ne.symm hij, Ne.symm hab]

lemma mckayWormaldDSwitchingReverseY3TwoPointEquiv_apply_i
    {d : ℕ} {i j a b : Fin d}
    (hij : i ≠ j) (hab : a ≠ b) :
    (mckayWormaldDSwitchingReverseY3TwoPointEquiv hij hab
        ⟨i, Or.inl rfl⟩ : {x : Fin d // x = a ∨ x = b}) =
      ⟨a, Or.inl rfl⟩ := by
  apply Subtype.ext
  simp [mckayWormaldDSwitchingReverseY3TwoPointEquiv]

lemma mckayWormaldDSwitchingReverseY3TwoPointEquiv_apply_j
    {d : ℕ} {i j a b : Fin d}
    (hij : i ≠ j) (hab : a ≠ b) :
    (mckayWormaldDSwitchingReverseY3TwoPointEquiv hij hab
        ⟨j, Or.inr rfl⟩ : {x : Fin d // x = a ∨ x = b}) =
      ⟨b, Or.inr rfl⟩ := by
  apply Subtype.ext
  simp [mckayWormaldDSwitchingReverseY3TwoPointEquiv, Ne.symm hij]

/-- Permutations `σ` of `Fin d` with `σ i = a` and `σ j = b`, identified with the permutations
that agree with `mckayWormaldDSwitchingReverseY3TwoPointEquiv` on `{i, j}`. -/
noncomputable def mckayWormaldDSwitchingReverseY3ConstrainedPermutationEquiv
    {d : ℕ} {i j a b : Fin d}
    (hij : i ≠ j) (hab : a ≠ b) :
    {σ : Equiv.Perm (Fin d) // σ i = a ∧ σ j = b} ≃
      {σ : Equiv.Perm (Fin d) //
        ∀ x : {x : Fin d // x = i ∨ x = j},
          σ x = mckayWormaldDSwitchingReverseY3TwoPointEquiv hij hab x} where
  toFun σ := ⟨σ.1, by
    intro x
    rcases x.2 with hi | hj
    · have hx : x = ⟨i, Or.inl rfl⟩ := by
        apply Subtype.ext
        exact hi
      rw [hx, mckayWormaldDSwitchingReverseY3TwoPointEquiv_apply_i hij hab]
      exact σ.2.1
    · have hx : x = ⟨j, Or.inr rfl⟩ := by
        apply Subtype.ext
        exact hj
      rw [hx, mckayWormaldDSwitchingReverseY3TwoPointEquiv_apply_j hij hab]
      exact σ.2.2⟩
  invFun σ := ⟨σ.1, by
    constructor
    · have h := σ.2 ⟨i, Or.inl rfl⟩
      rw [mckayWormaldDSwitchingReverseY3TwoPointEquiv_apply_i hij hab] at h
      exact h
    · have h := σ.2 ⟨j, Or.inr rfl⟩
      rw [mckayWormaldDSwitchingReverseY3TwoPointEquiv_apply_j hij hab] at h
      exact h⟩
  left_inv σ := rfl
  right_inv σ := rfl

/-- The exact factorial count for two distinct prescribed permutation values. -/
theorem mckayWormaldDSwitchingReverseY3PermTwoEval_card
    {d : ℕ} {i j a b : Fin d}
    (hij : i ≠ j) (hab : a ≠ b) :
    Fintype.card {σ : Equiv.Perm (Fin d) // σ i = a ∧ σ j = b} =
      (d - 2).factorial := by
  let p : Fin d → Prop := fun k => k = i ∨ k = j
  let q : Fin d → Prop := fun k => k = a ∨ k = b
  let e : {x : Fin d | p x} ≃ {x : Fin d | q x} :=
    mckayWormaldDSwitchingReverseY3TwoPointEquiv hij hab
  have hp : Fintype.card {x : Fin d // p x} = 2 := by
    exact Fintype.card_subtype_eq_or_eq_of_ne hij
  have hnpPred : Fintype.card {x : Fin d // ¬p x} = d - 2 := by
    have hcomp := Fintype.card_subtype_compl p
    simpa only [Fintype.card_fin, hp] using hcomp
  let predSetEquiv : {x : Fin d // ¬p x} ≃ {x : Fin d | ¬p x} :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := by intro x; rfl
      right_inv := by intro x; rfl }
  have hnp : Fintype.card ({x : Fin d | ¬p x}) = d - 2 := by
    calc
      Fintype.card ({x : Fin d | ¬p x}) =
          Fintype.card {x : Fin d // ¬p x} :=
        (Fintype.card_congr predSetEquiv).symm
      _ = d - 2 := hnpPred
  have heval := Fintype.card_congr
    (mckayWormaldDSwitchingReverseY3ConstrainedPermutationEquiv hij hab)
  have hcompl :
      Fintype.card {σ : Equiv.Perm (Fin d) //
          ∀ x : {x : Fin d | p x}, σ x = e x} =
        Fintype.card ({x : Fin d | ¬p x} ≃ {x : Fin d | ¬q x}) := by
    exact Fintype.card_congr
      (Equiv.Set.compl (s := {x : Fin d | p x}) (t := {x : Fin d | q x}) e)
  calc
    Fintype.card {σ : Equiv.Perm (Fin d) // σ i = a ∧ σ j = b} =
        Fintype.card {σ : Equiv.Perm (Fin d) //
          ∀ x : {x : Fin d | p x}, σ x = e x} := by
            exact heval
    _ = Fintype.card ({x : Fin d | ¬p x} ≃ {x : Fin d | ¬q x}) := hcompl
    _ = (Fintype.card ({x : Fin d | ¬p x})).factorial :=
      Fintype.card_equiv (Equiv.toCompl e)
    _ = (d - 2).factorial := by rw [hnp]

/-- Transport the preceding count to a fixed incidence type. -/
theorem mckayWormaldDSwitchingReverseY3LocalTwoPortFiber_card
    {n d : ℕ} (D S : SimpleGraph (Fin n)) (v : Fin n)
    (i j : Fin d)
    (x y : mckayWormaldDSIncidence D S v)
    (hprofile : ∀ w : Fin n, S.degree w + 2 * D.degree w = d)
    (hij : i ≠ j) (hxy : x ≠ y) :
    Fintype.card {e : Fin d ≃ mckayWormaldDSIncidence D S v //
      e i = x ∧ e j = y} = (d - 2).factorial := by
  have hcard : Fintype.card (mckayWormaldDSIncidence D S v) = d := by
    have hvprofile := hprofile v
    simp only [mckayWormaldDSIncidence, Fintype.card_sum, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_coe,
      SimpleGraph.card_neighborFinset_eq_degree] at hvprofile ⊢
    omega
  let base : Fin d ≃ mckayWormaldDSIncidence D S v :=
    (Fintype.equivFinOfCardEq (by simpa [Fintype.card_fin] using hcard)).symm
  let c : Fin d := base.symm x
  let e : Fin d := base.symm y
  have hce : c ≠ e := by
    intro h
    apply hxy
    exact base.symm.injective (by simpa [c, e] using h)
  let E :
      {σ : Fin d ≃ mckayWormaldDSIncidence D S v // σ i = x ∧ σ j = y} ≃
        {τ : Equiv.Perm (Fin d) // τ i = c ∧ τ j = e} :=
    { toFun := fun σ =>
        ⟨σ.1.trans base.symm, by
          constructor
          · change base.symm (σ.1 i) = c
            rw [σ.2.1]
          · change base.symm (σ.1 j) = e
            rw [σ.2.2]⟩
      invFun := fun τ =>
        ⟨τ.1.trans base, by
          constructor
          · change base (τ.1 i) = x
            rw [τ.2.1]
            exact base.apply_symm_apply x
          · change base (τ.1 j) = y
            rw [τ.2.2]
            exact base.apply_symm_apply y⟩
      left_inv := by
        intro σ
        apply Subtype.ext
        ext k
        simp
      right_inv := by
        intro τ
        apply Subtype.ext
        ext k
        simp }
  calc
    Fintype.card {e : Fin d ≃ mckayWormaldDSIncidence D S v //
        e i = x ∧ e j = y} =
        Fintype.card {τ : Equiv.Perm (Fin d) // τ i = c ∧ τ j = e} :=
      Fintype.card_congr E
    _ = (d - 2).factorial :=
      mckayWormaldDSwitchingReverseY3PermTwoEval_card hij hce

/-- The number of port assignments `A` with `A v i = x` and `A v j = y` (for `i ≠ j`, `x ≠ y`) is
`(d - 2)! · (d!) ^ (n - 1)`: the other local bijections are unconstrained. -/
theorem mckayWormaldDSwitchingReverseY3PortAssignment_oneCellTwoPortFiber_card
    {n d : ℕ} (D S : SimpleGraph (Fin n)) (v : Fin n)
    (i j : Fin d)
    (x y : mckayWormaldDSIncidence D S v)
    (hprofile : ∀ w : Fin n, S.degree w + 2 * D.degree w = d)
    (hij : i ≠ j) (hxy : x ≠ y) :
    Fintype.card {A : mckayWormaldDSPortAssignment (d := d) D S //
      A v i = x ∧ A v j = y} =
      (d - 2).factorial * (Nat.factorial d) ^ (n - 1) := by
  let E : Fin n → Type :=
    fun w => Fin d ≃ mckayWormaldDSIncidence D S w
  let rest : Type :=
    ∀ w : {w : Fin n // w ≠ v}, E w
  have hEcard : ∀ w : Fin n, Fintype.card (E w) = Nat.factorial d := by
    intro w
    have hvprofile := hprofile w
    have hcard : Fintype.card (mckayWormaldDSIncidence D S w) = d := by
      simp only [mckayWormaldDSIncidence, Fintype.card_sum, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_coe,
        SimpleGraph.card_neighborFinset_eq_degree] at hvprofile ⊢
      omega
    let base : Fin d ≃ mckayWormaldDSIncidence D S w :=
      (Fintype.equivFinOfCardEq (by simpa [Fintype.card_fin] using hcard)).symm
    dsimp [E]
    rw [Fintype.card_equiv base, Fintype.card_fin]
  have hvcard : Fintype.card {w : Fin n // w ≠ v} = n - 1 := by
    have hone : Fintype.card {w : Fin n // w = v} = 1 :=
      Fintype.card_subtype_eq v
    have hcomp := Fintype.card_subtype_compl (fun w : Fin n => w = v)
    simpa only [Fintype.card_fin, hone] using hcomp
  have hrest : Fintype.card rest = (Nat.factorial d) ^ (n - 1) := by
    unfold rest
    rw [Fintype.card_pi]
    calc
      (∏ w : {w : Fin n // w ≠ v}, Fintype.card (E w)) =
          ∏ _w : {w : Fin n // w ≠ v}, Nat.factorial d := by
            apply Finset.prod_congr rfl
            intro w hw
            exact hEcard w.1
      _ = (Nat.factorial d) ^ Fintype.card {w : Fin n // w ≠ v} := by
            simp
      _ = (Nat.factorial d) ^ (n - 1) := by rw [hvcard]
  let split := Equiv.piSplitAt v E
  let fiberEquiv :
      {A : mckayWormaldDSPortAssignment (d := d) D S //
          A v i = x ∧ A v j = y} ≃
        ({e : E v // e i = x ∧ e j = y} × rest) :=
    { toFun := fun A =>
        ⟨⟨(split A.1).1, by
            simpa [split, Equiv.piSplitAt] using A.2⟩,
          (split A.1).2⟩
      invFun := fun A =>
        ⟨split.symm (A.1, A.2), by
          simpa [split, Equiv.piSplitAt] using A.1.2⟩
      left_inv := by
        intro A
        apply Subtype.ext
        change split.symm (split A.1) = A.1
        exact split.left_inv A.1
      right_inv := by
        intro A
        apply Prod.ext
        · apply Subtype.ext
          exact congrArg Prod.fst (split.right_inv (A.1.1, A.2))
        · funext w
          exact congrArg (fun z => z.2 w) (split.right_inv (A.1.1, A.2)) }
  have hlocal :=
    mckayWormaldDSwitchingReverseY3LocalTwoPortFiber_card
      D S v i j x y hprofile hij hxy
  calc
    Fintype.card {A : mckayWormaldDSPortAssignment (d := d) D S //
        A v i = x ∧ A v j = y} =
        Fintype.card ({e : E v // e i = x ∧ e j = y} × rest) :=
      Fintype.card_congr fiberEquiv
    _ = Fintype.card {e : E v // e i = x ∧ e j = y} * Fintype.card rest := by
      rw [Fintype.card_prod]
    _ = (d - 2).factorial * (Nat.factorial d) ^ (n - 1) := by
      rw [hlocal, hrest]

/-- At two distinct source cells `v ≠ w`, the number of port assignments with two prescribed
values at each cell is `((d - 2)!) ^ 2 · (d!) ^ (n - 2)`. -/
theorem mckayWormaldDSwitchingReverseY3PortAssignment_twoCellTwoPortFiber_card
    {n d : ℕ} (D S : SimpleGraph (Fin n)) (v w : Fin n)
    (i j k l : Fin d)
    (x₁ x₂ : mckayWormaldDSIncidence D S v)
    (u₁ u₂ : mckayWormaldDSIncidence D S w)
    (hprofile : ∀ r : Fin n, S.degree r + 2 * D.degree r = d)
    (hvw : v ≠ w) (hij : i ≠ j) (hkl : k ≠ l)
    (hxx : x₁ ≠ x₂) (huu : u₁ ≠ u₂) :
    Fintype.card {A : mckayWormaldDSPortAssignment (d := d) D S //
      A v i = x₁ ∧ A v j = x₂ ∧ A w k = u₁ ∧ A w l = u₂} =
      (d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2) := by
  let E : Fin n → Type := fun r => Fin d ≃ mckayWormaldDSIncidence D S r
  let I := {r : Fin n // r ≠ v}
  let wv : I := ⟨w, hvw.symm⟩
  let J := {r : I // r ≠ wv}
  let rest : Type := ∀ r : J, E r.1.1
  have hEcard : ∀ r : Fin n, Fintype.card (E r) = Nat.factorial d := by
    intro r
    have hrprofile := hprofile r
    have hcard : Fintype.card (mckayWormaldDSIncidence D S r) = d := by
      simp only [mckayWormaldDSIncidence, Fintype.card_sum, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_coe,
        SimpleGraph.card_neighborFinset_eq_degree] at hrprofile ⊢
      omega
    let base : Fin d ≃ mckayWormaldDSIncidence D S r :=
      (Fintype.equivFinOfCardEq (by simpa [Fintype.card_fin] using hcard)).symm
    dsimp [E]
    rw [Fintype.card_equiv base, Fintype.card_fin]
  have hvcard : Fintype.card I = n - 1 := by
    have hone : Fintype.card {r : Fin n // r = v} = 1 :=
      Fintype.card_subtype_eq v
    have hcomp := Fintype.card_subtype_compl (fun r : Fin n => r = v)
    simpa only [I, Fintype.card_fin, hone] using hcomp
  have hJcard : Fintype.card J = n - 2 := by
    have hone : Fintype.card {r : I // r = wv} = 1 :=
      Fintype.card_subtype_eq wv
    have hcomp := Fintype.card_subtype_compl (fun r : I => r = wv)
    change Fintype.card {r : I // ¬ r = wv} = n - 2
    rw [hcomp, hone, hvcard]
    omega
  have hrest : Fintype.card rest = (Nat.factorial d) ^ (n - 2) := by
    unfold rest
    rw [Fintype.card_pi]
    calc
      (∏ r : J, Fintype.card (E r.1.1)) =
          ∏ _r : J, Nat.factorial d := by
            apply Finset.prod_congr rfl
            intro r hr
            exact hEcard r.1.1
      _ = (Nat.factorial d) ^ Fintype.card J := by simp
      _ = (Nat.factorial d) ^ (n - 2) := by rw [hJcard]
  let splitV := Equiv.piSplitAt v E
  let splitW := Equiv.piSplitAt wv (fun r : I => E r.1)
  let fiberEquiv :
      {A : mckayWormaldDSPortAssignment (d := d) D S //
          A v i = x₁ ∧ A v j = x₂ ∧ A w k = u₁ ∧ A w l = u₂} ≃
        (({e : E v // e i = x₁ ∧ e j = x₂} ×
          {e : E w // e k = u₁ ∧ e l = u₂}) × rest) :=
    { toFun := fun A =>
        let pV := splitV A.1
        let pW := splitW pV.2
        have hpV : pV.1 = A.1 v := by
          rfl
        have hpW : pW.1 = A.1 w := by
          rfl
        have hV : pV.1 i = x₁ ∧ pV.1 j = x₂ := by
          rw [hpV]
          exact ⟨A.2.1, A.2.2.1⟩
        have hW : pW.1 k = u₁ ∧ pW.1 l = u₂ := by
          rw [hpW]
          exact ⟨A.2.2.2.1, A.2.2.2.2⟩
        ⟨⟨⟨pV.1, hV⟩, ⟨pW.1, hW⟩⟩, pW.2⟩
      invFun := fun A =>
        let pW := splitW.symm (A.1.2.1, A.2)
        let pV := splitV.symm (A.1.1.1, pW)
        have hpVv : pV v = A.1.1.1 := by
          simp [pV, splitV, Equiv.piSplitAt]
        have hpWw : pW wv = A.1.2.1 := by
          simp [pW, splitW, Equiv.piSplitAt]
        have hpVw : pV w = A.1.2.1 := by
          simp [pV, splitV, Equiv.piSplitAt, hpWw, wv, Ne.symm hvw]
        ⟨pV, by
          constructor
          · change pV v i = x₁
            rw [hpVv]
            exact A.1.1.2.1
          · constructor
            · change pV v j = x₂
              rw [hpVv]
              exact A.1.1.2.2
            · constructor
              · change pV w k = u₁
                rw [hpVw]
                exact A.1.2.2.1
              · change pV w l = u₂
                rw [hpVw]
                exact A.1.2.2.2⟩
      left_inv := by
        intro A
        apply Subtype.ext
        have hW :
            splitW.symm ((splitW (splitV A.1).2).1,
              (splitW (splitV A.1).2).2) = (splitV A.1).2 := by
          simpa [splitW, Equiv.piSplitAt] using
            splitW.left_inv ((splitV A.1).2)
        change splitV.symm ((splitV A.1).1,
          splitW.symm ((splitW (splitV A.1).2).1,
            (splitW (splitV A.1).2).2)) = A.1
        rw [hW]
        exact splitV.left_inv A.1
      right_inv := by
        intro A
        let pW := splitW.symm (A.1.2.1, A.2)
        let pV := splitV.symm (A.1.1.1, pW)
        have hV : splitV pV = (A.1.1.1, pW) := by
          exact splitV.right_inv _
        have hW : splitW pW = (A.1.2.1, A.2) := by
          exact splitW.right_inv _
        apply Prod.ext
        · apply Prod.ext
          · apply Subtype.ext
            change (splitV pV).1 = A.1.1.1
            rw [hV]
          · apply Subtype.ext
            change (splitW (splitV pV).2).1 = A.1.2.1
            rw [hV, hW]
        · funext r
          change (splitW (splitV pV).2).2 r = A.2 r
          rw [hV, hW]
      }
  have hlocalV :=
    mckayWormaldDSwitchingReverseY3LocalTwoPortFiber_card
      D S v i j x₁ x₂ hprofile hij hxx
  have hlocalW :=
    mckayWormaldDSwitchingReverseY3LocalTwoPortFiber_card
      D S w k l u₁ u₂ hprofile hkl huu
  calc
    Fintype.card {A : mckayWormaldDSPortAssignment (d := d) D S //
        A v i = x₁ ∧ A v j = x₂ ∧ A w k = u₁ ∧ A w l = u₂} =
        Fintype.card (({e : E v // e i = x₁ ∧ e j = x₂} ×
          {e : E w // e k = u₁ ∧ e l = u₂}) × rest) :=
      Fintype.card_congr fiberEquiv
    _ = Fintype.card {e : E v // e i = x₁ ∧ e j = x₂} *
        Fintype.card {e : E w // e k = u₁ ∧ e l = u₂} *
        Fintype.card rest := by
      rw [Fintype.card_prod, Fintype.card_prod]
    _ = (d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2) := by
      rw [hlocalV, hlocalW, hrest]
      ring

/-- The generic two-source count specialized to one reverse `Y₃` endpoint tuple. -/
theorem mckayWormaldDSwitchingReverseY3EndpointFiber_card_eq_factorial
    {n d : ℕ} (D S : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (x : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z)
    (hprofile : ∀ r : Fin n, S.degree r + 2 * D.degree r = d)
    (hcell : z.1.1 ≠ z.2.1)
    (hfirst : x.1.1 ≠ x.1.2)
    (hsecond : x.2.1 ≠ x.2.2) :
    Fintype.card {A : mckayWormaldDSPortAssignment (d := d) D S //
      mckayWormaldDSwitchingReverseY3PortEndpointTuple D S A z = x} =
      (d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2) := by
  simpa [mckayWormaldDSwitchingReverseY3PortEndpointTuple, Prod.ext_iff, and_assoc] using
    (mckayWormaldDSwitchingReverseY3PortAssignment_twoCellTwoPortFiber_card
      D S z.1.1 z.2.1 z.1.2.1.1 z.1.2.1.2 z.2.2.1.1 z.2.2.1.2
      x.1.1 x.1.2 x.2.1 x.2.2 hprofile hcell z.1.2.2 z.2.2.2 hfirst hsecond)

/-- Collapse the fixed-choice endpoint-fiber sum, keeping the support condition. -/
theorem mckayWormaldDSwitchingReverseY3EndpointFiberSum_eq_noncollision_card
    {n d : ℕ} (D S : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (hprofile : ∀ r : Fin n, S.degree r + 2 * D.degree r = d)
    (hcell : z.1.1 ≠ z.2.1) :
    (∑ x : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z,
      if mckayWormaldDSwitchingReverseY3PortEndpointTupleSupported D S z x then
        Fintype.card {A : mckayWormaldDSPortAssignment (d := d) D S //
          mckayWormaldDSwitchingReverseY3PortEndpointTuple D S A z = x}
      else 0) =
      (d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2) *
        Fintype.card {x : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z //
          mckayWormaldDSwitchingReverseY3PortEndpointTupleSupported D S z x ∧
            x.1.1 ≠ x.1.2 ∧ x.2.1 ≠ x.2.2} := by
  let K : ℕ := (d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2)
  let P : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z → Prop :=
    fun x =>
      mckayWormaldDSwitchingReverseY3PortEndpointTupleSupported D S z x ∧
        x.1.1 ≠ x.1.2 ∧ x.2.1 ≠ x.2.2
  have hpoint :
      ∀ x : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z,
        (if mckayWormaldDSwitchingReverseY3PortEndpointTupleSupported D S z x then
            Fintype.card {A : mckayWormaldDSPortAssignment (d := d) D S //
              mckayWormaldDSwitchingReverseY3PortEndpointTuple D S A z = x}
          else 0) =
          (if P x then K else 0) := by
    intro x
    by_cases hs :
        mckayWormaldDSwitchingReverseY3PortEndpointTupleSupported D S z x
    · by_cases hfirst : x.1.1 = x.1.2
      · rw [mckayWormaldDSwitchingReverseY3EndpointFiber_card_eq_zero_of_firstPair_collision
          D S z x hfirst]
        simp [P, hs, hfirst]
      · by_cases hsecond : x.2.1 = x.2.2
        · rw [mckayWormaldDSwitchingReverseY3EndpointFiber_card_eq_zero_of_secondPair_collision
            D S z x hsecond]
          simp [P, hs, hfirst, hsecond]
        · rw [mckayWormaldDSwitchingReverseY3EndpointFiber_card_eq_factorial
            D S z x hprofile hcell hfirst hsecond]
          simp [P, hs, hfirst, hsecond, K]
    · simp [hs, P]
  calc
    (∑ x : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z,
        if mckayWormaldDSwitchingReverseY3PortEndpointTupleSupported D S z x then
          Fintype.card {A : mckayWormaldDSPortAssignment (d := d) D S //
            mckayWormaldDSwitchingReverseY3PortEndpointTuple D S A z = x}
        else 0) =
        ∑ x : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z,
          if P x then K else 0 := by
      apply Finset.sum_congr rfl
      intro x hx
      exact hpoint x
    _ = K * Fintype.card {x : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z //
          P x} := by
      rw [Fintype.card_subtype]
      rw [Finset.sum_ite]
      simp [Nat.mul_comm]

/-- Exact reindexing of the supported noncollision rectangle by endpoint cells. -/
theorem mckayWormaldDSwitchingReverseY3EndpointCellWeightedNoncollisionReindex
    {n d : ℕ} (D S : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (w : ((Fin n × Fin n) × (Fin n × Fin n)) → ℕ) :
    (∑ x : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z,
      if
        (mckayWormaldDSwitchingReverseY3PortEndpointTupleSupported D S z x ∧
          x.1.1 ≠ x.1.2 ∧ x.2.1 ≠ x.2.2)
        then
          w (mckayWormaldDSwitchingReverseY3PortEndpointCellTuple D S z x)
        else 0) =
      ∑ e : ((Fin n × Fin n) × (Fin n × Fin n)), w e *
        Fintype.card {x : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z //
          (mckayWormaldDSwitchingReverseY3PortEndpointTupleSupported D S z x ∧
            x.1.1 ≠ x.1.2 ∧ x.2.1 ≠ x.2.2) ∧
            mckayWormaldDSwitchingReverseY3PortEndpointCellTuple D S z x = e} := by
  let f :
      mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z →
        ((Fin n × Fin n) × (Fin n × Fin n)) :=
    fun x => mckayWormaldDSwitchingReverseY3PortEndpointCellTuple D S z x
  let P :
      mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z → Prop :=
    fun x =>
      mckayWormaldDSwitchingReverseY3PortEndpointTupleSupported D S z x ∧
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
        if P x then w (f x) else 0) =
        ∑ x : C, w (g x) := hsource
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

/-- Count two labelled incidences at one source cell after fixing their endpoint cells. -/
theorem mckayWormaldDSIncidence_twoEndpointFiber_card_eq_profile
    {n : ℕ} (D S : SimpleGraph (Fin n))
    (hdisjoint : Disjoint D S) (v a b : Fin n) :
    Fintype.card {x : (mckayWormaldDSIncidence D S v ×
      mckayWormaldDSIncidence D S v) //
        mckayWormaldDSIncidenceEndpoint x.1 = a ∧
          mckayWormaldDSIncidenceEndpoint x.2 = b ∧ x.1 ≠ x.2} =
      if a = b then
        if D.Adj v a then 2 else 0
      else
        (if D.Adj v a then 2 else if S.Adj v a then 1 else 0) *
          (if D.Adj v b then 2 else if S.Adj v b then 1 else 0) := by
  have hcard (t : Fin n) :
      Fintype.card {x : mckayWormaldDSIncidence D S v //
        mckayWormaldDSIncidenceEndpoint x = t} =
        if D.Adj v t then 2 else if S.Adj v t then 1 else 0 := by
    by_cases hD : D.Adj v t
    · have hS : ¬ S.Adj v t := by
        intro hSt
        have hdisjointEdge : Disjoint D.edgeSet S.edgeSet :=
          SimpleGraph.disjoint_edgeSet.mpr hdisjoint
        have hDmem : s(v, t) ∈ D.edgeSet :=
          (SimpleGraph.mem_edgeSet D).mpr hD
        have hSmem : s(v, t) ∈ S.edgeSet :=
          (SimpleGraph.mem_edgeSet S).mpr hSt
        exact (Set.disjoint_left.mp hdisjointEdge hDmem) hSmem
      rw [Fintype.card_congr
        (mckayWormaldDSIncidenceEndpointFiberEquivFin2 D S hD hS)]
      simp [hD]
    · by_cases hS : S.Adj v t
      · rw [Fintype.card_congr
          (mckayWormaldDSIncidenceEndpointFiberEquivFin1 D S hD hS)]
        simp [hD, hS]
      · rw [Fintype.card_congr
          (mckayWormaldDSIncidenceEndpointFiberEquivFin0 D S hD hS)]
        simp [hD, hS]
  have hpairEq {k : ℕ}
      (ef : {x : mckayWormaldDSIncidence D S v //
        mckayWormaldDSIncidenceEndpoint x = a} ≃ Fin k) :
      Fintype.card {x : (mckayWormaldDSIncidence D S v ×
        mckayWormaldDSIncidence D S v) //
          mckayWormaldDSIncidenceEndpoint x.1 = a ∧
            mckayWormaldDSIncidenceEndpoint x.2 = a ∧ x.1 ≠ x.2} =
        Fintype.card {q : Fin k × Fin k // q.1 ≠ q.2} := by
    let e :
        {x : (mckayWormaldDSIncidence D S v ×
          mckayWormaldDSIncidence D S v) //
            mckayWormaldDSIncidenceEndpoint x.1 = a ∧
              mckayWormaldDSIncidenceEndpoint x.2 = a ∧ x.1 ≠ x.2} ≃
          {q : Fin k × Fin k // q.1 ≠ q.2} :=
      { toFun := fun x =>
          ⟨(ef ⟨x.1.1, x.2.1⟩, ef ⟨x.1.2, x.2.2.1⟩), by
            intro h
            apply x.2.2.2
            have hs :
                (⟨x.1.1, x.2.1⟩ :
                  {y : mckayWormaldDSIncidence D S v //
                    mckayWormaldDSIncidenceEndpoint y = a}) =
                  ⟨x.1.2, x.2.2.1⟩ :=
              ef.injective h
            exact congrArg Subtype.val hs⟩
        invFun := fun q =>
          ⟨((ef.symm q.1.1).1, (ef.symm q.1.2).1), by
            refine ⟨(ef.symm q.1.1).2, (ef.symm q.1.2).2, ?_⟩
            intro h
            apply q.2
            have hs :
                ef.symm q.1.1 = ef.symm q.1.2 :=
              Subtype.ext h
            simpa using congrArg ef hs⟩
        left_inv := by
          intro x
          apply Subtype.ext
          apply Prod.ext
          · exact congrArg Subtype.val (ef.symm_apply_apply
              ⟨x.1.1, x.2.1⟩)
          · exact congrArg Subtype.val (ef.symm_apply_apply
              ⟨x.1.2, x.2.2.1⟩)
        right_inv := by
          intro q
          apply Subtype.ext
          apply Prod.ext
          · exact ef.apply_symm_apply q.1.1
          · exact ef.apply_symm_apply q.1.2 }
    exact Fintype.card_congr e
  by_cases hab : a = b
  · subst b
    by_cases hD : D.Adj v a
    · have hS : ¬ S.Adj v a := by
        intro hSa
        have hdisjointEdge : Disjoint D.edgeSet S.edgeSet :=
          SimpleGraph.disjoint_edgeSet.mpr hdisjoint
        have hDmem : s(v, a) ∈ D.edgeSet :=
          (SimpleGraph.mem_edgeSet D).mpr hD
        have hSmem : s(v, a) ∈ S.edgeSet :=
          (SimpleGraph.mem_edgeSet S).mpr hSa
        exact (Set.disjoint_left.mp hdisjointEdge hDmem) hSmem
      have hfin :
          Fintype.card {q : Fin 2 × Fin 2 // q.1 ≠ q.2} = 2 := by
        decide
      rw [hpairEq (mckayWormaldDSIncidenceEndpointFiberEquivFin2 D S hD hS),
        hfin]
      simp [hD]
    · by_cases hS : S.Adj v a
      · have hfin :
            Fintype.card {q : Fin 1 × Fin 1 // q.1 ≠ q.2} = 0 := by
          decide
        rw [hpairEq (mckayWormaldDSIncidenceEndpointFiberEquivFin1 D S hD hS),
          hfin]
        simp [hD]
      · have hfin :
            Fintype.card {q : Fin 0 × Fin 0 // q.1 ≠ q.2} = 0 := by
          decide
        rw [hpairEq (mckayWormaldDSIncidenceEndpointFiberEquivFin0 D S hD hS),
          hfin]
        simp [hD]
  · simp only [ite_eq_right hab]
    have hpairNe :
        Fintype.card {x : (mckayWormaldDSIncidence D S v ×
          mckayWormaldDSIncidence D S v) //
            mckayWormaldDSIncidenceEndpoint x.1 = a ∧
              mckayWormaldDSIncidenceEndpoint x.2 = b ∧ x.1 ≠ x.2} =
          Fintype.card
            ({x : mckayWormaldDSIncidence D S v //
              mckayWormaldDSIncidenceEndpoint x = a} ×
             {x : mckayWormaldDSIncidence D S v //
              mckayWormaldDSIncidenceEndpoint x = b}) := by
      let e :
          {x : (mckayWormaldDSIncidence D S v ×
            mckayWormaldDSIncidence D S v) //
              mckayWormaldDSIncidenceEndpoint x.1 = a ∧
                mckayWormaldDSIncidenceEndpoint x.2 = b ∧ x.1 ≠ x.2} ≃
            ({x : mckayWormaldDSIncidence D S v //
              mckayWormaldDSIncidenceEndpoint x = a} ×
             {x : mckayWormaldDSIncidence D S v //
              mckayWormaldDSIncidenceEndpoint x = b}) :=
        { toFun := fun x =>
            ⟨⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2.1⟩⟩
          invFun := fun q =>
            ⟨(q.1.1, q.2.1), by
              refine ⟨q.1.2, q.2.2, ?_⟩
              intro h
              apply hab
              calc
                a = mckayWormaldDSIncidenceEndpoint q.1.1 := q.1.2.symm
                _ = mckayWormaldDSIncidenceEndpoint q.2.1 :=
                  congrArg mckayWormaldDSIncidenceEndpoint h
                _ = b := q.2.2⟩
          left_inv := by
            intro x
            rfl
          right_inv := by
            intro q
            rfl }
      exact Fintype.card_congr e
    rw [hpairNe, Fintype.card_prod, hcard, hcard]

/-- Factor a fixed endpoint-cell fiber into its two source-cell fibers. -/
theorem mckayWormaldDSwitchingReverseY3EndpointCellFiber_card_eq_localProduct
    {n d : ℕ} (D S : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n)) :
    Fintype.card {x : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z //
      (mckayWormaldDSwitchingReverseY3PortEndpointTupleSupported D S z x ∧
        x.1.1 ≠ x.1.2 ∧ x.2.1 ≠ x.2.2) ∧
        mckayWormaldDSwitchingReverseY3PortEndpointCellTuple D S z x = e} =
      if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e then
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
      (mckayWormaldDSwitchingReverseY3PortEndpointTupleSupported D S z x ∧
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
      mckayWormaldDSwitchingReverseY3PortEndpointTupleSupported D S z x ↔
        mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e := by
    rw [← hxe]
    simp only [mckayWormaldDSwitchingReverseY3PortEndpointTupleSupported,
      mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported,
      mckayWormaldDSwitchingReverseY3PortEndpointCellTuple]
  by_cases hs : mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e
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
            have hsupport :
                mckayWormaldDSwitchingReverseY3PortEndpointTupleSupported D S z
                    ((y.1.1.1, y.1.1.2), (y.2.1.1, y.2.1.2)) := by
              exact (hsupport_map _ hcell).mpr hs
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
      _ = if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e then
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
      _ = if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e then
          Fintype.card Fv * Fintype.card Fw else 0 := by
        simp [hs]

/-- The number of ways two labelled incidences at the source cell `v` can end at the cells `a`
and `b`. For `a = b` it is `2` if `v a` is a double link of `D` and `0` otherwise; for `a ≠ b` it
is the product of the local multiplicities, `2` for an edge of `D`, `1` for an edge of `S` and
`0` otherwise. -/
def mckayWormaldDSIncidenceTwoEndpointProfile
    {n : ℕ} (D S : SimpleGraph (Fin n)) (v a b : Fin n) : ℕ :=
  if a = b then
    if D.Adj v a then 2 else 0
  else
    (if D.Adj v a then 2 else if S.Adj v a then 1 else 0) *
      (if D.Adj v b then 2 else if S.Adj v b then 1 else 0)

/-- Rewrite the fixed-choice endpoint aggregate by the exact local incidence profile. -/
theorem mckayWormaldDSwitchingReverseY3EndpointCellWeightedNoncollision_eq_profile
    {n d : ℕ} (D S : SimpleGraph (Fin n))
    (hdisjoint : Disjoint D S)
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (w : ((Fin n × Fin n) × (Fin n × Fin n)) → ℕ) :
    (∑ x : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z,
      if
        (mckayWormaldDSwitchingReverseY3PortEndpointTupleSupported D S z x ∧
          x.1.1 ≠ x.1.2 ∧ x.2.1 ≠ x.2.2)
        then
          w (mckayWormaldDSwitchingReverseY3PortEndpointCellTuple D S z x)
        else 0) =
      ∑ e : ((Fin n × Fin n) × (Fin n × Fin n)),
        if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e then
          w e *
              mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 *
              mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2
        else 0 := by
  calc
    (∑ x : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z,
        if
          (mckayWormaldDSwitchingReverseY3PortEndpointTupleSupported D S z x ∧
            x.1.1 ≠ x.1.2 ∧ x.2.1 ≠ x.2.2)
          then
            w (mckayWormaldDSwitchingReverseY3PortEndpointCellTuple D S z x)
          else 0) =
        ∑ e : ((Fin n × Fin n) × (Fin n × Fin n)), w e *
          Fintype.card {x : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z //
            (mckayWormaldDSwitchingReverseY3PortEndpointTupleSupported D S z x ∧
              x.1.1 ≠ x.1.2 ∧ x.2.1 ≠ x.2.2) ∧
              mckayWormaldDSwitchingReverseY3PortEndpointCellTuple D S z x = e} :=
      mckayWormaldDSwitchingReverseY3EndpointCellWeightedNoncollisionReindex D S z w
    _ = ∑ e : ((Fin n × Fin n) × (Fin n × Fin n)),
        if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e then
          w e *
              mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 *
              mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2
        else 0 := by
      apply Finset.sum_congr rfl
      intro e he
      by_cases hs :
          mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e
      · rw [mckayWormaldDSwitchingReverseY3EndpointCellFiber_card_eq_localProduct
          D S z e]
        simp only [hs, ite_true]
        rw [mckayWormaldDSIncidence_twoEndpointFiber_card_eq_profile
              D S hdisjoint z.1.1 e.1.1 e.2.1,
          mckayWormaldDSIncidence_twoEndpointFiber_card_eq_profile
              D S hdisjoint z.2.1 e.1.2 e.2.2]
        simp [mckayWormaldDSIncidenceTwoEndpointProfile]
        ring_nf
      · rw [mckayWormaldDSwitchingReverseY3EndpointCellFiber_card_eq_localProduct
          D S z e]
        simp [hs]

/-- The fixed-choice port-assignment aggregate is the factorial constant times the local
incidence profile, summed over the supported endpoint-cell tuples. -/
theorem mckayWormaldDSwitchingReverseY3EndpointFiberSum_eq_profile
    {n d : ℕ} (D S : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (hprofile : ∀ r : Fin n, S.degree r + 2 * D.degree r = d)
    (hdisjoint : Disjoint D S)
    (hcell : z.1.1 ≠ z.2.1) :
    (∑ x : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z,
      if mckayWormaldDSwitchingReverseY3PortEndpointTupleSupported D S z x then
        Fintype.card {A : mckayWormaldDSPortAssignment (d := d) D S //
          mckayWormaldDSwitchingReverseY3PortEndpointTuple D S A z = x}
      else 0) =
      (d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2) *
        ∑ e : ((Fin n × Fin n) × (Fin n × Fin n)),
          if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e then
            mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 *
              mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2
          else 0 := by
  let K : ℕ := (d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2)
  let P : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z → Prop :=
    fun x =>
      mckayWormaldDSwitchingReverseY3PortEndpointTupleSupported D S z x ∧
        x.1.1 ≠ x.1.2 ∧ x.2.1 ≠ x.2.2
  have hfiber :=
    mckayWormaldDSwitchingReverseY3EndpointFiberSum_eq_noncollision_card
      D S z hprofile hcell
  have hcard :
      Fintype.card {x : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z //
        P x} =
        ∑ x : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z,
          if P x then 1 else 0 := by
    rw [Fintype.card_subtype, Finset.sum_ite]
    simp
  have hcells :=
    mckayWormaldDSwitchingReverseY3EndpointCellWeightedNoncollision_eq_profile
      D S hdisjoint z (fun _ => 1)
  calc
    (∑ x : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z,
        if mckayWormaldDSwitchingReverseY3PortEndpointTupleSupported D S z x then
          Fintype.card {A : mckayWormaldDSPortAssignment (d := d) D S //
            mckayWormaldDSwitchingReverseY3PortEndpointTuple D S A z = x}
        else 0) =
        K * Fintype.card {x : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z //
          P x} := by
      simpa [K, P] using hfiber
    _ = K * (∑ x : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z,
        if P x then 1 else 0) := by rw [hcard]
    _ = K * (∑ e : ((Fin n × Fin n) × (Fin n × Fin n)),
        if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e then
          1 *
              mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 *
              mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2
        else 0) := by
      rw [← hcells]
    _ = (d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2) *
        ∑ e : ((Fin n × Fin n) × (Fin n × Fin n)),
          if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e then
            mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 *
              mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2
          else 0 := by
      simp [K]

/-- Summed over port assignments, the number of reverse choices with distinct cells that lie in
the overlap equals `((d - 2)!) ^ 2 · (d!) ^ (n - 2)` times the sum, over such choices and supported
endpoint-cell tuples `e`, of the product of the two local incidence profiles. -/
theorem mckayWormaldDSwitchingReverseY3Overlap_fixedDResidual_noncollisionAggregate_eq_profile
    {n d : ℕ} (D S : SimpleGraph (Fin n))
    (hprofile : ∀ r : Fin n, S.degree r + 2 * D.degree r = d)
    (hdisjoint : Disjoint D S) :
    (∑ A : mckayWormaldDSPortAssignment (d := d) D S,
      Fintype.card
        {z : {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            z.1.1 ≠ z.2.1} //
          mckayWormaldDSwitchingReverseY3Overlap
            (mckayWormaldDSPortAssignmentPairing D S A) z.1}) =
      (d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2) *
        ∑ z : {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          z.1.1 ≠ z.2.1},
          ∑ e : ((Fin n × Fin n) × (Fin n × Fin n)),
            if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e then
              mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1.1 e.1.1 e.2.1 *
                mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.2.1 e.1.2 e.2.2
            else 0 := by
  let K : ℕ := (d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2)
  let Z := {z : mckayWormaldDSwitchingReverseInitialChoice n d // z.1.1 ≠ z.2.1}
  have hpoint :
      ∀ z : Z,
        (∑ A : mckayWormaldDSPortAssignment (d := d) D S,
          if mckayWormaldDSwitchingReverseY3Overlap
              (mckayWormaldDSPortAssignmentPairing D S A) z.1 then 1 else 0) =
          ∑ x : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z.1,
            if mckayWormaldDSwitchingReverseY3PortEndpointTupleSupported D S z.1 x then
              Fintype.card {A : mckayWormaldDSPortAssignment (d := d) D S //
                mckayWormaldDSwitchingReverseY3PortEndpointTuple D S A z.1 = x}
            else 0 := by
    intro z
    let f :
        mckayWormaldDSPortAssignment (d := d) D S →
          mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z.1 :=
      fun A => mckayWormaldDSwitchingReverseY3PortEndpointTuple D S A z.1
    let e :
        (Σ x : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z.1,
          {A : mckayWormaldDSPortAssignment (d := d) D S // f A = x}) ≃
          mckayWormaldDSPortAssignment (d := d) D S :=
      Equiv.sigmaFiberEquiv f
    have hReindex :
        (∑ A : mckayWormaldDSPortAssignment (d := d) D S,
            if mckayWormaldDSwitchingReverseY3Overlap
                (mckayWormaldDSPortAssignmentPairing D S A) z.1 then 1 else 0) =
          ∑ y : (Σ x : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z.1,
            {A : mckayWormaldDSPortAssignment (d := d) D S // f A = x}),
            if mckayWormaldDSwitchingReverseY3Overlap
                (mckayWormaldDSPortAssignmentPairing D S y.2.1) z.1 then 1 else 0 := by
      apply Fintype.sum_equiv e.symm
      intro A
      rfl
    rw [hReindex, Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro x hx
    have hevent :
        ∀ a : {A : mckayWormaldDSPortAssignment (d := d) D S // f A = x},
          mckayWormaldDSwitchingReverseY3Overlap
              (mckayWormaldDSPortAssignmentPairing D S a.1) z.1 ↔
            mckayWormaldDSwitchingReverseY3PortEndpointTupleSupported D S z.1 x := by
      intro a
      have hbridge :=
        mckayWormaldDSwitchingReverseY3Overlap_iff_portAssignmentSupport
          D S hdisjoint a.1 z.1
      have hax : mckayWormaldDSwitchingReverseY3PortEndpointTuple D S a.1 z.1 = x := a.2
      calc
        mckayWormaldDSwitchingReverseY3Overlap
            (mckayWormaldDSPortAssignmentPairing D S a.1) z.1 ↔
            mckayWormaldDSwitchingReverseY3PortEndpointTupleSupported D S z.1
              (mckayWormaldDSwitchingReverseY3PortEndpointTuple D S a.1 z.1) := by
                simpa [mckayWormaldDSwitchingReverseY3PortEndpointTupleSupported,
                  mckayWormaldDSwitchingReverseY3PortEndpointTuple,
                  mckayWormaldDSwitchingReverseY3P1P5PortSupportPair,
                  mckayWormaldDSwitchingReverseY3P4P8PortSupportPair] using hbridge
        _ ↔ mckayWormaldDSwitchingReverseY3PortEndpointTupleSupported D S z.1 x := by
          rw [hax]
    by_cases hs : mckayWormaldDSwitchingReverseY3PortEndpointTupleSupported D S z.1 x
    · simp [hevent, hs, f]
    · simp [hevent, hs]
  calc
    (∑ A : mckayWormaldDSPortAssignment (d := d) D S,
        Fintype.card
          {z : Z //
            mckayWormaldDSwitchingReverseY3Overlap
              (mckayWormaldDSPortAssignmentPairing D S A) z.1}) =
        ∑ A : mckayWormaldDSPortAssignment (d := d) D S,
          ∑ z : Z,
            if mckayWormaldDSwitchingReverseY3Overlap
                (mckayWormaldDSPortAssignmentPairing D S A) z.1 then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro A hA
      rw [Fintype.card_subtype, Finset.sum_ite]
      simp
    _ = ∑ z : Z,
          ∑ A : mckayWormaldDSPortAssignment (d := d) D S,
            if mckayWormaldDSwitchingReverseY3Overlap
                (mckayWormaldDSPortAssignmentPairing D S A) z.1 then 1 else 0 := by
      rw [Finset.sum_comm]
    _ = ∑ z : Z,
          ∑ x : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z.1,
            if mckayWormaldDSwitchingReverseY3PortEndpointTupleSupported D S z.1 x then
              Fintype.card {A : mckayWormaldDSPortAssignment (d := d) D S //
                mckayWormaldDSwitchingReverseY3PortEndpointTuple D S A z.1 = x}
            else 0 := by
      apply Finset.sum_congr rfl
      intro z hz
      exact hpoint z
    _ = ∑ z : Z, K *
          (∑ e : ((Fin n × Fin n) × (Fin n × Fin n)),
            if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e then
              mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1.1 e.1.1 e.2.1 *
                mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.2.1 e.1.2 e.2.2
            else 0) := by
      apply Finset.sum_congr rfl
      intro z hz
      exact mckayWormaldDSwitchingReverseY3EndpointFiberSum_eq_profile
        D S z.1 hprofile hdisjoint z.2
    _ = K *
          ∑ z : Z,
            ∑ e : ((Fin n × Fin n) × (Fin n × Fin n)),
              if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e then
                mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1.1 e.1.1 e.2.1 *
                  mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.2.1 e.1.2 e.2.2
              else 0 := by
      rw [Finset.mul_sum]
    _ = (d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2) *
        ∑ z : {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          z.1.1 ≠ z.2.1},
          ∑ e : ((Fin n × Fin n) × (Fin n × Fin n)),
            if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e then
              mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1.1 e.1.1 e.2.1 *
                mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.2.1 e.1.2 e.2.2
            else 0 := by
      rfl

end
end
end Games.FeigeKilian
