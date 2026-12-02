import Games.FeigeKilian.McKayWormald.ReverseY3.NonDiagonalCarrier
import Games.FeigeKilian.McKayWormald.ReverseY3.CleanFixedD

/-!
# McKay--Wormald: fixed-`D` clean reverse `Y₃` aggregate

This file carries out the finite sum-level steps that follow the clean port-assignment/profile
bound for the clean `Y₃` case of the reverse switching (McKay--Wormald, Lemma 4.4). It keeps the
full clean six-cell guard, folds the sum over residual graphs into the prescribed-carrier count,
expands the carrier probability with the fixed-`D` Lemma 3.4 relative error, bounds the main-term
aggregate by source moments stratified by the number of endpoint edges already in `D`, and lifts
the result through the exact class partition. No asymptotic estimate is used here.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

/-- The fixed-`D` clean `Y₃` port-assignment count (summed over clean residual graphs and port
assignments) is at most `(d-2)!² · d!^(n-2)` times the prescribed-carrier aggregate over
initial choices with distinct sources and six-cell-distinct endpoint pairs. -/
theorem mckayWormaldDSwitchingReverseY3CleanOverlap_fixedD_total_portAssignment_card_le_prescribedCarrierAggregate
    {n d : ℕ} (D : SimpleGraph (Fin n)) :
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
      ∑ A : mckayWormaldDSPortAssignment (d := d) D S.1,
        Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY3CleanOverlap
            (mckayWormaldDSPortAssignmentPairing D S.1 A) z}) ≤
      (d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2) *
        ∑ z : {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            z.1.1 ≠ z.2.1},
          ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
            if mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
                z.1.1.1 z.1.2.1 e then
              2 ^ mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount D z.1 e *
                Fintype.card
                  (mckayWormaldCleanResidualGraphWithPrescribedGraph
                    (d := d) D
                    (mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier D z.1 e))
            else 0 := by
  let K : ℕ := (d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2)
  have hpoint : ∀ S : mckayWormaldCleanResidualGraph (d := d) D,
      (∑ A : mckayWormaldDSPortAssignment (d := d) D S.1,
        Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY3CleanOverlap
            (mckayWormaldDSPortAssignmentPairing D S.1 A) z}) ≤
        K *
          ∑ z : {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              z.1.1 ≠ z.2.1},
            ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
              if
                mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
                    z.1.1.1 z.1.2.1 e ∧
                    mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported
                      D S.1 e then
                mckayWormaldDSIncidenceTwoEndpointProfile
                    D S.1 z.1.1.1 e.1.1 e.2.1 *
                  mckayWormaldDSIncidenceTwoEndpointProfile
                    D S.1 z.1.2.1 e.1.2 e.2.2
              else 0 := by
    intro S
    simpa [K] using
      (mckayWormaldDSwitchingReverseY3CleanOverlap_portAssignment_card_le_profileAggregate
        D S.1 S.2.1 S.2.2)
  have hprofileSum :
      (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        ∑ z : {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            z.1.1 ≠ z.2.1},
          ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
            if
              mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
                  z.1.1.1 z.1.2.1 e ∧
                  mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported
                    D S.1 e then
              mckayWormaldDSIncidenceTwoEndpointProfile
                  D S.1 z.1.1.1 e.1.1 e.2.1 *
                mckayWormaldDSIncidenceTwoEndpointProfile
                  D S.1 z.1.2.1 e.1.2 e.2.2
            else 0) =
        ∑ z : {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            z.1.1 ≠ z.2.1},
          ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
            if mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
                z.1.1.1 z.1.2.1 e then
              ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
                if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported
                    D S.1 e then
                  mckayWormaldDSIncidenceTwoEndpointProfile
                    D S.1 z.1.1.1 e.1.1 e.2.1 *
                    mckayWormaldDSIncidenceTwoEndpointProfile
                      D S.1 z.1.2.1 e.1.2 e.2.2
                else 0
            else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z hz
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e he
    by_cases hguard :
        mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
          z.1.1.1 z.1.2.1 e
    · rw [ite_eq_left hguard]
      apply Finset.sum_congr rfl
      intro S hS
      by_cases hsupport :
          mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S.1 e
      · simp [hguard, hsupport]
      · simp [hguard, hsupport]
    · rw [ite_eq_right hguard]
      apply Finset.sum_eq_zero
      intro S hS
      simp [hguard]
  have hcarrier :=
    mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier_sixCellsDistinct_aggregate_sum_eq_prescribedGraph_card_sum
      (d := d) D (fun _ => 1)
  calc
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        ∑ A : mckayWormaldDSPortAssignment (d := d) D S.1,
          Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY3CleanOverlap
              (mckayWormaldDSPortAssignmentPairing D S.1 A) z}) ≤
        ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
          K *
            ∑ z : {z : mckayWormaldDSwitchingReverseInitialChoice n d //
                z.1.1 ≠ z.2.1},
              ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
                if
                  mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
                      z.1.1.1 z.1.2.1 e ∧
                      mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported
                        D S.1 e then
                  mckayWormaldDSIncidenceTwoEndpointProfile
                      D S.1 z.1.1.1 e.1.1 e.2.1 *
                    mckayWormaldDSIncidenceTwoEndpointProfile
                      D S.1 z.1.2.1 e.1.2 e.2.2
                else 0 := by
      apply Finset.sum_le_sum
      intro S hS
      exact hpoint S
    _ = K *
        ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
          ∑ z : {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              z.1.1 ≠ z.2.1},
            ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
                if
                  mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
                      z.1.1.1 z.1.2.1 e ∧
                    mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported
                      D S.1 e then
                mckayWormaldDSIncidenceTwoEndpointProfile
                    D S.1 z.1.1.1 e.1.1 e.2.1 *
                  mckayWormaldDSIncidenceTwoEndpointProfile
                    D S.1 z.1.2.1 e.1.2 e.2.2
              else 0 := by
      rw [Finset.mul_sum]
    _ = K *
        ∑ z : {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            z.1.1 ≠ z.2.1},
          ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
            if mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
                z.1.1.1 z.1.2.1 e then
              ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
                if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported
                    D S.1 e then
                  mckayWormaldDSIncidenceTwoEndpointProfile
                    D S.1 z.1.1.1 e.1.1 e.2.1 *
                    mckayWormaldDSIncidenceTwoEndpointProfile
                      D S.1 z.1.2.1 e.1.2 e.2.2
                else 0
            else 0 := by
      rw [hprofileSum]
    _ = K *
        ∑ z : {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            z.1.1 ≠ z.2.1},
          ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
            if
              mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
                  z.1.1.1 z.1.2.1 e then
              2 ^ mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount D z.1 e *
                Fintype.card
                  (mckayWormaldCleanResidualGraphWithPrescribedGraph
                    (d := d) D
                    (mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier D z.1 e))
            else 0 := by
      simpa [K, Nat.one_mul] using congrArg (fun x => K * x) hcarrier

/-- With no loops and no triple edges in the class index and `|E(D)|` double edges, the clean
class fiber times the coloring factor `2 ^ |E(D)|` is at most `(d-2)!² · d!^(n-2)` times the
prescribed-carrier aggregate. -/
theorem mckayWormaldDSwitchingReverseY3CleanOverlap_fixedD_classFiber_card_mul_colorFactor_le_prescribedCarrierAggregate
    {n d : ℕ} {i : mckayWormaldClassIndex n d} (D : SimpleGraph (Fin n))
    (hiell : (i.1.1 : ℕ) = 0)
    (hidouble : (i.2.1.1 : ℕ) = D.edgeFinset.card)
    (hit : (i.2.2.1 : ℕ) = 0) :
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
      ∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S.1,
        Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY3CleanOverlap
            (p.1.1.1.1) z}) * 2 ^ D.edgeFinset.card ≤
      (d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2) *
        ∑ z : {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            z.1.1 ≠ z.2.1},
          ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
            if
              mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
                  z.1.1.1 z.1.2.1 e then
              2 ^ mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount D z.1 e *
                Fintype.card
                  (mckayWormaldCleanResidualGraphWithPrescribedGraph
                    (d := d) D
                    (mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier D z.1 e))
            else 0 := by
  calc
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        ∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S.1,
          Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY3CleanOverlap
              (p.1.1.1.1) z}) * 2 ^ D.edgeFinset.card =
        ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
          (∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S.1,
            Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY3CleanOverlap
                (p.1.1.1.1) z}) * 2 ^ D.edgeFinset.card := by
      rw [Finset.sum_mul]
    _ = ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
          ∑ A : mckayWormaldDSPortAssignment (d := d) D S.1,
            Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY3CleanOverlap
                (mckayWormaldDSPortAssignmentPairing D S.1 A) z} := by
      apply Finset.sum_congr rfl
      intro S hS
      exact mckayWormaldDSwitchingReverseY3CleanOverlap_fixedDResidualFiber_eq_portAssignment
        (i := i) (D := D) (S := S.1) hiell hidouble hit S.2.1
    _ ≤ _ :=
        mckayWormaldDSwitchingReverseY3CleanOverlap_fixedD_total_portAssignment_card_le_prescribedCarrierAggregate
        D

/-- The clean class-fiber count with its double-link coloring factor: the number of pairs
(clean residual graph `S`, double-link/single-link fiber element `p`) together with an initial
choice in clean overlap with `p`, multiplied by `2 ^ |E(D)|`. -/
def mckayWormaldDSwitchingReverseY3CleanClassFiberCardMulColorFactor
    {n d : ℕ} (i : mckayWormaldClassIndex n d) (D : SimpleGraph (Fin n)) : ℕ :=
  (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
    ∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S.1,
      Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
        mckayWormaldDSwitchingReverseY3CleanOverlap (p.1.1.1.1) z}) *
    2 ^ D.edgeFinset.card

/-- The natural-valued prescribed-carrier aggregate of the clean `Y₃` bound: over initial
choices with distinct sources and six-cell-distinct endpoint pairs `e`, the sum of
`2 ^ (source double-link count)` times the number of clean residual graphs containing the
non-diagonal `Y₃` carrier. -/
def mckayWormaldDSwitchingReverseY3CleanCarrierCardAggregate
    {n d : ℕ} (D : SimpleGraph (Fin n)) : ℕ :=
  ∑ z : {z : mckayWormaldDSwitchingReverseInitialChoice n d // z.1.1 ≠ z.2.1},
    ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
      if
              mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
                  z.1.1.1 z.1.2.1 e then
        2 ^ mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount D z.1 e *
          Fintype.card
            (mckayWormaldCleanResidualGraphWithPrescribedGraph
              (d := d) D
              (mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier D z.1 e))
      else 0

/-- The real-valued version of `mckayWormaldDSwitchingReverseY3CleanCarrierCardAggregate`, used
in the probability expansion. -/
def mckayWormaldDSwitchingReverseY3CleanCarrierCardRealAggregate
    {n d : ℕ} (D : SimpleGraph (Fin n)) : ℝ :=
  ∑ z : {z : mckayWormaldDSwitchingReverseInitialChoice n d // z.1.1 ≠ z.2.1},
    ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
      if
              mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
                  z.1.1.1 z.1.2.1 e then
        ((2 ^ mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount D z.1 e : ℕ) : ℝ) *
          (Fintype.card
            (mckayWormaldCleanResidualGraphWithPrescribedGraph
              (d := d) D
              (mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier D z.1 e)) : ℝ)
      else 0

/-- The fixed-`D` Lemma 3.4 main-term aggregate for the clean `Y₃` carrier: the carrier count in
`mckayWormaldDSwitchingReverseY3CleanCarrierCardAggregate` with each prescribed-graph count
replaced by the graph-class main term (or `0` when no clean residual graph contains the carrier). -/
def mckayWormaldDSwitchingReverseY3CleanCarrierMainTermAggregate
    {n d : ℕ} (D : SimpleGraph (Fin n)) : ℝ :=
  ∑ z : {z : mckayWormaldDSwitchingReverseInitialChoice n d // z.1.1 ≠ z.2.1},
    ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
      if mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
          z.1.1.1 z.1.2.1 e then
        ((2 ^ mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount D z.1 e : ℕ) : ℝ) *
          (if 0 < Fintype.card
              (mckayWormaldCleanResidualGraphWithPrescribedGraph
                (d := d) D
                (mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier D z.1 e)) then
            mckayWormaldGraphClassRatioMainTerm
              (mckayWormaldDoubleProfileMultigraph D)
              (mckayWormaldSimpleGraphMultigraph
                (mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier D z.1 e))
              (fun _ : Fin n => d)
          else 0)
      else 0

/-- The six-edge `Y₃` carrier for source vertices `a`, `b` and endpoint pairs
`e = ((a₁, a₂), (b₁, b₂))`: the edges `a₁a₂`, `b₁b₂`, `a a₁`, `a b₁`, `b a₂`, `b b₂`, each
omitted when it is already an edge of `D`. -/
def mckayWormaldDSwitchingReverseY3CellResidualCarrier
    {n : ℕ} (D : SimpleGraph (Fin n)) (a b : Fin n)
    (e : (Fin n × Fin n) × (Fin n × Fin n)) : SimpleGraph (Fin n) :=
  (if D.Adj e.1.1 e.1.2 then (⊥ : SimpleGraph (Fin n))
    else SimpleGraph.edge e.1.1 e.1.2) ⊔
  ((if D.Adj e.2.1 e.2.2 then (⊥ : SimpleGraph (Fin n))
    else SimpleGraph.edge e.2.1 e.2.2) ⊔
  ((if D.Adj a e.1.1 then (⊥ : SimpleGraph (Fin n))
    else SimpleGraph.edge a e.1.1) ⊔
  ((if D.Adj a e.2.1 then (⊥ : SimpleGraph (Fin n))
    else SimpleGraph.edge a e.2.1) ⊔
  ((if D.Adj b e.1.2 then (⊥ : SimpleGraph (Fin n))
    else SimpleGraph.edge b e.1.2) ⊔
    (if D.Adj b e.2.2 then (⊥ : SimpleGraph (Fin n))
      else SimpleGraph.edge b e.2.2)))))

/-- The number of the four source-to-endpoint links `a a₁`, `a b₁`, `b a₂`, `b b₂` that lie in
`D`. -/
def mckayWormaldDSwitchingReverseY3CellSourceDoubleLinkCount
    {n : ℕ} (D : SimpleGraph (Fin n)) (a b : Fin n)
    (e : (Fin n × Fin n) × (Fin n × Fin n)) : ℕ :=
  (if D.Adj a e.1.1 then 1 else 0) +
  (if D.Adj a e.2.1 then 1 else 0) +
  (if D.Adj b e.1.2 then 1 else 0) +
  (if D.Adj b e.2.2 then 1 else 0)

/-- The source-cell main-term summand: under the six-cell guard, `2 ^ (source double-link
count)` times the graph-class main term of the cell carrier (or `0` if no clean residual graph
contains it). -/
def mckayWormaldDSwitchingReverseY3CleanCellMainTermSummand
    {n d : ℕ} (D : SimpleGraph (Fin n)) (a b : Fin n)
    (e : (Fin n × Fin n) × (Fin n × Fin n)) : ℝ :=
  if mckayWormaldDSwitchingReverseY3CellSixCellsDistinct a b e then
    ((2 ^ mckayWormaldDSwitchingReverseY3CellSourceDoubleLinkCount
      D a b e : ℕ) : ℝ) *
      (if 0 < Fintype.card
          (mckayWormaldCleanResidualGraphWithPrescribedGraph
            (d := d) D
            (mckayWormaldDSwitchingReverseY3CellResidualCarrier D a b e)) then
        mckayWormaldGraphClassRatioMainTerm
          (mckayWormaldDoubleProfileMultigraph D)
          (mckayWormaldSimpleGraphMultigraph
            (mckayWormaldDSwitchingReverseY3CellResidualCarrier D a b e))
          (fun _ : Fin n => d)
      else 0)
  else 0

/-- The number of the two endpoint edges `a₁a₂`, `b₁b₂` that already lie in `D`. -/
def mckayWormaldDSwitchingReverseY3CellEndpointDoubleLinkCount
    {n : ℕ} (D : SimpleGraph (Fin n))
    (e : (Fin n × Fin n) × (Fin n × Fin n)) : ℕ :=
  (if D.Adj e.1.1 e.1.2 then 1 else 0) +
    (if D.Adj e.2.1 e.2.2 then 1 else 0)

/-- The full six-cell guard makes the six possible residual edges distinct. -/
theorem mckayWormaldDSwitchingReverseY3CellResidualCarrier_edgeFinset_card_eq_six_sub_endpoint_and_sourceDoubleLinkCount
    {n : ℕ} (D : SimpleGraph (Fin n)) (a b : Fin n)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (hcells : mckayWormaldDSwitchingReverseY3CellSixCellsDistinct a b e) :
    (mckayWormaldDSwitchingReverseY3CellResidualCarrier D a b e).edgeFinset.card =
      6 - mckayWormaldDSwitchingReverseY3CellEndpointDoubleLinkCount D e -
        mckayWormaldDSwitchingReverseY3CellSourceDoubleLinkCount D a b e := by
  let x : Fin 6 → Fin n :=
    (![e.1.1, a, e.2.1, e.1.2, b, e.2.2] : Fin 6 → Fin n)
  have hx : Function.Injective x := by
    simpa [x, mckayWormaldDSwitchingReverseY3CellSixCellsDistinct] using hcells
  have xNe {i j : Fin 6} (hij : i ≠ j) : x i ≠ x j := by
    intro h
    exact hij (hx h)
  have edgeNe {i j k l : Fin 6}
      (h₁ : i ≠ k ∨ j ≠ l) (h₂ : i ≠ l ∨ j ≠ k) :
      s(x i, x j) ≠ s(x k, x l) := by
    intro h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨hik, hjl⟩ | ⟨hil, hjk⟩
    · rcases h₁ with h₁ | h₁
      · exact h₁ (hx hik)
      · exact h₁ (hx hjl)
    · rcases h₂ with h₂ | h₂
      · exact h₂ (hx hil)
      · exact h₂ (hx hjk)
  have hABedge : s(e.1.1, e.1.2) ≠ s(e.2.1, e.2.2) := by
    simpa [x] using
      (edgeNe (i := (0 : Fin 6)) (j := (3 : Fin 6))
        (k := (2 : Fin 6)) (l := (5 : Fin 6)) (by decide) (by decide))
  have hACedge : s(e.1.1, e.1.2) ≠ s(a, e.1.1) := by
    simpa [x] using
      (edgeNe (i := (0 : Fin 6)) (j := (3 : Fin 6))
        (k := (1 : Fin 6)) (l := (0 : Fin 6)) (by decide) (by decide))
  have hAEedge : s(e.1.1, e.1.2) ≠ s(a, e.2.1) := by
    simpa [x] using
      (edgeNe (i := (0 : Fin 6)) (j := (3 : Fin 6))
        (k := (1 : Fin 6)) (l := (2 : Fin 6)) (by decide) (by decide))
  have hAFedge : s(e.1.1, e.1.2) ≠ s(b, e.1.2) := by
    simpa [x] using
      (edgeNe (i := (0 : Fin 6)) (j := (3 : Fin 6))
        (k := (4 : Fin 6)) (l := (3 : Fin 6)) (by decide) (by decide))
  have hAGedge : s(e.1.1, e.1.2) ≠ s(b, e.2.2) := by
    simpa [x] using
      (edgeNe (i := (0 : Fin 6)) (j := (3 : Fin 6))
        (k := (4 : Fin 6)) (l := (5 : Fin 6)) (by decide) (by decide))
  have hBCedge : s(e.2.1, e.2.2) ≠ s(a, e.1.1) := by
    simpa [x] using
      (edgeNe (i := (2 : Fin 6)) (j := (5 : Fin 6))
        (k := (1 : Fin 6)) (l := (0 : Fin 6)) (by decide) (by decide))
  have hBEedge : s(e.2.1, e.2.2) ≠ s(a, e.2.1) := by
    simpa [x] using
      (edgeNe (i := (2 : Fin 6)) (j := (5 : Fin 6))
        (k := (1 : Fin 6)) (l := (2 : Fin 6)) (by decide) (by decide))
  have hBFedge : s(e.2.1, e.2.2) ≠ s(b, e.1.2) := by
    simpa [x] using
      (edgeNe (i := (2 : Fin 6)) (j := (5 : Fin 6))
        (k := (4 : Fin 6)) (l := (3 : Fin 6)) (by decide) (by decide))
  have hBGedge : s(e.2.1, e.2.2) ≠ s(b, e.2.2) := by
    simpa [x] using
      (edgeNe (i := (2 : Fin 6)) (j := (5 : Fin 6))
        (k := (4 : Fin 6)) (l := (5 : Fin 6)) (by decide) (by decide))
  have hCEedge : s(a, e.1.1) ≠ s(a, e.2.1) := by
    simpa [x] using
      (edgeNe (i := (1 : Fin 6)) (j := (0 : Fin 6))
        (k := (1 : Fin 6)) (l := (2 : Fin 6)) (by decide) (by decide))
  have hCFedge : s(a, e.1.1) ≠ s(b, e.1.2) := by
    simpa [x] using
      (edgeNe (i := (1 : Fin 6)) (j := (0 : Fin 6))
        (k := (4 : Fin 6)) (l := (3 : Fin 6)) (by decide) (by decide))
  have hCGedge : s(a, e.1.1) ≠ s(b, e.2.2) := by
    simpa [x] using
      (edgeNe (i := (1 : Fin 6)) (j := (0 : Fin 6))
        (k := (4 : Fin 6)) (l := (5 : Fin 6)) (by decide) (by decide))
  have hEFedge : s(a, e.2.1) ≠ s(b, e.1.2) := by
    simpa [x] using
      (edgeNe (i := (1 : Fin 6)) (j := (2 : Fin 6))
        (k := (4 : Fin 6)) (l := (3 : Fin 6)) (by decide) (by decide))
  have hEGedge : s(a, e.2.1) ≠ s(b, e.2.2) := by
    simpa [x] using
      (edgeNe (i := (1 : Fin 6)) (j := (2 : Fin 6))
        (k := (4 : Fin 6)) (l := (5 : Fin 6)) (by decide) (by decide))
  have hFGedge : s(b, e.1.2) ≠ s(b, e.2.2) := by
    simpa [x] using
      (edgeNe (i := (4 : Fin 6)) (j := (3 : Fin 6))
        (k := (4 : Fin 6)) (l := (5 : Fin 6)) (by decide) (by decide))
  have conditionalEdgeFinset_eq {p : Prop} (u v : Fin n) (huv : u ≠ v) :
      (if p then (⊥ : SimpleGraph (Fin n)) else SimpleGraph.edge u v).edgeFinset =
        if p then ∅ else {s(u, v)} := by
    by_cases hp : p
    · ext q
      rw [SimpleGraph.mem_edgeFinset]
      simp [hp]
    · ext q
      rw [SimpleGraph.mem_edgeFinset]
      simp [hp, SimpleGraph.edgeSet_edge_of_ne huv]
  let A : Finset (Sym2 (Fin n)) :=
    if D.Adj e.1.1 e.1.2 then ∅ else {s(e.1.1, e.1.2)}
  let B : Finset (Sym2 (Fin n)) :=
    if D.Adj e.2.1 e.2.2 then ∅ else {s(e.2.1, e.2.2)}
  let C : Finset (Sym2 (Fin n)) :=
    if D.Adj a e.1.1 then ∅ else {s(a, e.1.1)}
  let E : Finset (Sym2 (Fin n)) :=
    if D.Adj a e.2.1 then ∅ else {s(a, e.2.1)}
  let F : Finset (Sym2 (Fin n)) :=
    if D.Adj b e.1.2 then ∅ else {s(b, e.1.2)}
  let G : Finset (Sym2 (Fin n)) :=
    if D.Adj b e.2.2 then ∅ else {s(b, e.2.2)}
  have hA :
      (if D.Adj e.1.1 e.1.2 then (⊥ : SimpleGraph (Fin n))
        else SimpleGraph.edge e.1.1 e.1.2).edgeFinset = A := by
    dsimp [A]
    exact conditionalEdgeFinset_eq _ _ (by
      simpa [x] using (xNe (i := (0 : Fin 6)) (j := (3 : Fin 6)) (by decide)))
  have hB :
      (if D.Adj e.2.1 e.2.2 then (⊥ : SimpleGraph (Fin n))
        else SimpleGraph.edge e.2.1 e.2.2).edgeFinset = B := by
    dsimp [B]
    exact conditionalEdgeFinset_eq _ _ (by
      simpa [x] using (xNe (i := (2 : Fin 6)) (j := (5 : Fin 6)) (by decide)))
  have hC :
      (if D.Adj a e.1.1 then (⊥ : SimpleGraph (Fin n))
        else SimpleGraph.edge a e.1.1).edgeFinset = C := by
    dsimp [C]
    exact conditionalEdgeFinset_eq _ _ (by
      simpa [x] using (xNe (i := (1 : Fin 6)) (j := (0 : Fin 6)) (by decide)))
  have hE :
      (if D.Adj a e.2.1 then (⊥ : SimpleGraph (Fin n))
        else SimpleGraph.edge a e.2.1).edgeFinset = E := by
    dsimp [E]
    exact conditionalEdgeFinset_eq _ _ (by
      simpa [x] using (xNe (i := (1 : Fin 6)) (j := (2 : Fin 6)) (by decide)))
  have hF :
      (if D.Adj b e.1.2 then (⊥ : SimpleGraph (Fin n))
        else SimpleGraph.edge b e.1.2).edgeFinset = F := by
    dsimp [F]
    exact conditionalEdgeFinset_eq _ _ (by
      simpa [x] using (xNe (i := (4 : Fin 6)) (j := (3 : Fin 6)) (by decide)))
  have hG :
      (if D.Adj b e.2.2 then (⊥ : SimpleGraph (Fin n))
        else SimpleGraph.edge b e.2.2).edgeFinset = G := by
    dsimp [G]
    exact conditionalEdgeFinset_eq _ _ (by
      simpa [x] using (xNe (i := (4 : Fin 6)) (j := (5 : Fin 6)) (by decide)))
  have hcarrier :
      (mckayWormaldDSwitchingReverseY3CellResidualCarrier D a b e).edgeFinset =
        A ∪ (B ∪ (C ∪ (E ∪ (F ∪ G)))) := by
    rw [mckayWormaldDSwitchingReverseY3CellResidualCarrier]
    simp only [SimpleGraph.edgeFinset_sup]
    rw [hA, hB, hC, hE, hF, hG]
  have optionalDisjoint (p q : Prop) (u v : Sym2 (Fin n)) (huv : u ≠ v) :
      Disjoint (if p then (∅ : Finset (Sym2 (Fin n))) else {u})
        (if q then (∅ : Finset (Sym2 (Fin n))) else {v}) := by
    by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq, huv]
  have hAB : Disjoint A B := by
    dsimp [A, B]
    exact optionalDisjoint (D.Adj e.1.1 e.1.2) (D.Adj e.2.1 e.2.2)
      s(e.1.1, e.1.2) s(e.2.1, e.2.2) hABedge
  have hAC : Disjoint A C := by
    dsimp [A, C]
    exact optionalDisjoint (D.Adj e.1.1 e.1.2) (D.Adj a e.1.1)
      s(e.1.1, e.1.2) s(a, e.1.1) hACedge
  have hAE : Disjoint A E := by
    dsimp [A, E]
    exact optionalDisjoint (D.Adj e.1.1 e.1.2) (D.Adj a e.2.1)
      s(e.1.1, e.1.2) s(a, e.2.1) hAEedge
  have hAF : Disjoint A F := by
    dsimp [A, F]
    exact optionalDisjoint (D.Adj e.1.1 e.1.2) (D.Adj b e.1.2)
      s(e.1.1, e.1.2) s(b, e.1.2) hAFedge
  have hAG : Disjoint A G := by
    dsimp [A, G]
    exact optionalDisjoint (D.Adj e.1.1 e.1.2) (D.Adj b e.2.2)
      s(e.1.1, e.1.2) s(b, e.2.2) hAGedge
  have hBC : Disjoint B C := by
    dsimp [B, C]
    exact optionalDisjoint (D.Adj e.2.1 e.2.2) (D.Adj a e.1.1)
      s(e.2.1, e.2.2) s(a, e.1.1) hBCedge
  have hBE : Disjoint B E := by
    dsimp [B, E]
    exact optionalDisjoint (D.Adj e.2.1 e.2.2) (D.Adj a e.2.1)
      s(e.2.1, e.2.2) s(a, e.2.1) hBEedge
  have hBF : Disjoint B F := by
    dsimp [B, F]
    exact optionalDisjoint (D.Adj e.2.1 e.2.2) (D.Adj b e.1.2)
      s(e.2.1, e.2.2) s(b, e.1.2) hBFedge
  have hBG : Disjoint B G := by
    dsimp [B, G]
    exact optionalDisjoint (D.Adj e.2.1 e.2.2) (D.Adj b e.2.2)
      s(e.2.1, e.2.2) s(b, e.2.2) hBGedge
  have hCE : Disjoint C E := by
    dsimp [C, E]
    exact optionalDisjoint (D.Adj a e.1.1) (D.Adj a e.2.1)
      s(a, e.1.1) s(a, e.2.1) hCEedge
  have hCF : Disjoint C F := by
    dsimp [C, F]
    exact optionalDisjoint (D.Adj a e.1.1) (D.Adj b e.1.2)
      s(a, e.1.1) s(b, e.1.2) hCFedge
  have hCG : Disjoint C G := by
    dsimp [C, G]
    exact optionalDisjoint (D.Adj a e.1.1) (D.Adj b e.2.2)
      s(a, e.1.1) s(b, e.2.2) hCGedge
  have hEF : Disjoint E F := by
    dsimp [E, F]
    exact optionalDisjoint (D.Adj a e.2.1) (D.Adj b e.1.2)
      s(a, e.2.1) s(b, e.1.2) hEFedge
  have hEG : Disjoint E G := by
    dsimp [E, G]
    exact optionalDisjoint (D.Adj a e.2.1) (D.Adj b e.2.2)
      s(a, e.2.1) s(b, e.2.2) hEGedge
  have hFG : Disjoint F G := by
    dsimp [F, G]
    exact optionalDisjoint (D.Adj b e.1.2) (D.Adj b e.2.2)
      s(b, e.1.2) s(b, e.2.2) hFGedge
  have hAall : Disjoint A (B ∪ (C ∪ (E ∪ (F ∪ G)))) :=
    (Finset.disjoint_union_right).2 ⟨hAB, (Finset.disjoint_union_right).2
      ⟨hAC, (Finset.disjoint_union_right).2
        ⟨hAE, (Finset.disjoint_union_right).2 ⟨hAF, hAG⟩⟩⟩⟩
  have hBall : Disjoint B (C ∪ (E ∪ (F ∪ G))) :=
    (Finset.disjoint_union_right).2 ⟨hBC, (Finset.disjoint_union_right).2
      ⟨hBE, (Finset.disjoint_union_right).2 ⟨hBF, hBG⟩⟩⟩
  have hCall : Disjoint C (E ∪ (F ∪ G)) :=
    (Finset.disjoint_union_right).2 ⟨hCE, (Finset.disjoint_union_right).2
      ⟨hCF, hCG⟩⟩
  have hEall : Disjoint E (F ∪ G) :=
    (Finset.disjoint_union_right).2 ⟨hEF, hEG⟩
  have hAcard : A.card = if D.Adj e.1.1 e.1.2 then 0 else 1 := by
    by_cases hp : D.Adj e.1.1 e.1.2 <;> simp [A, hp]
  have hBcard : B.card = if D.Adj e.2.1 e.2.2 then 0 else 1 := by
    by_cases hp : D.Adj e.2.1 e.2.2 <;> simp [B, hp]
  have hCcard : C.card = if D.Adj a e.1.1 then 0 else 1 := by
    by_cases hp : D.Adj a e.1.1 <;> simp [C, hp]
  have hEcard : E.card = if D.Adj a e.2.1 then 0 else 1 := by
    by_cases hp : D.Adj a e.2.1 <;> simp [E, hp]
  have hFcard : F.card = if D.Adj b e.1.2 then 0 else 1 := by
    by_cases hp : D.Adj b e.1.2 <;> simp [F, hp]
  have hGcard : G.card = if D.Adj b e.2.2 then 0 else 1 := by
    by_cases hp : D.Adj b e.2.2 <;> simp [G, hp]
  calc
    (mckayWormaldDSwitchingReverseY3CellResidualCarrier D a b e).edgeFinset.card =
        (A ∪ (B ∪ (C ∪ (E ∪ (F ∪ G))))).card := by rw [hcarrier]
    _ = A.card + (B ∪ (C ∪ (E ∪ (F ∪ G)))).card :=
      Finset.card_union_of_disjoint hAall
    _ = A.card + (B.card + (C ∪ (E ∪ (F ∪ G))).card) := by
      rw [Finset.card_union_of_disjoint hBall]
    _ = A.card + (B.card + (C.card + (E ∪ (F ∪ G)).card)) := by
      rw [Finset.card_union_of_disjoint hCall]
    _ = A.card + (B.card + (C.card + (E.card + (F ∪ G).card))) := by
      rw [Finset.card_union_of_disjoint hEall]
    _ = A.card + (B.card + (C.card + (E.card + (F.card + G.card)))) := by
      rw [Finset.card_union_of_disjoint hFG]
    _ = 6 - mckayWormaldDSwitchingReverseY3CellEndpointDoubleLinkCount D e -
        mckayWormaldDSwitchingReverseY3CellSourceDoubleLinkCount D a b e := by
      rw [hAcard, hBcard, hCcard, hEcard, hFcard, hGcard]
      by_cases hA' : D.Adj e.1.1 e.1.2 <;>
        by_cases hB' : D.Adj e.2.1 e.2.2 <;>
          by_cases hC' : D.Adj a e.1.1 <;>
            by_cases hE' : D.Adj a e.2.1 <;>
              by_cases hF' : D.Adj b e.1.2 <;>
                by_cases hG' : D.Adj b e.2.2 <;>
                  simp [hA', hB', hC', hE', hF', hG',
                    mckayWormaldDSwitchingReverseY3CellEndpointDoubleLinkCount,
                    mckayWormaldDSwitchingReverseY3CellSourceDoubleLinkCount]

/-- The conditional clean carrier is disjoint from the fixed double-link graph. -/
theorem mckayWormaldDSwitchingReverseY3CellResidualCarrier_disjoint
    {n : ℕ} (D : SimpleGraph (Fin n)) (a b : Fin n)
    (e : (Fin n × Fin n) × (Fin n × Fin n)) :
    Disjoint D (mckayWormaldDSwitchingReverseY3CellResidualCarrier D a b e) := by
  have hlink (u v : Fin n) :
      Disjoint D
        (if D.Adj u v then (⊥ : SimpleGraph (Fin n)) else SimpleGraph.edge u v) := by
    by_cases h : D.Adj u v
    · simp [h]
    · rw [ite_eq_right h]
      exact (SimpleGraph.disjoint_edge D).2 h
  dsimp [mckayWormaldDSwitchingReverseY3CellResidualCarrier]
  exact disjoint_sup_right.mpr ⟨
    hlink e.1.1 e.1.2,
    disjoint_sup_right.mpr ⟨
      hlink e.2.1 e.2.2,
      disjoint_sup_right.mpr ⟨
        hlink a e.1.1,
        disjoint_sup_right.mpr ⟨
          hlink a e.2.1,
          disjoint_sup_right.mpr ⟨
            hlink b e.1.2,
            hlink b e.2.2⟩⟩⟩⟩⟩

/-- The clean carrier's main term is the exact disjoint simple-residual formula. -/
theorem mckayWormaldDSwitchingReverseY3CellResidualCarrier_mainTerm_eq
    {n d : ℕ} (D : SimpleGraph (Fin n)) (a b : Fin n)
    (e : (Fin n × Fin n) × (Fin n × Fin n)) :
    mckayWormaldGraphClassRatioMainTerm
        (mckayWormaldDoubleProfileMultigraph D)
        (mckayWormaldSimpleGraphMultigraph
          (mckayWormaldDSwitchingReverseY3CellResidualCarrier D a b e))
        (fun _ : Fin n => d) =
      (∏ v : Fin n,
        (Nat.descFactorial
          (d - 2 * D.degree v)
          ((mckayWormaldDSwitchingReverseY3CellResidualCarrier D a b e).degree v) : ℝ)) /
        ((2 : ℝ) ^
            (mckayWormaldDSwitchingReverseY3CellResidualCarrier D a b e).edgeFinset.card *
          (Nat.descFactorial
            ((∑ _v : Fin n, d) / 2 - 2 * D.edgeFinset.card)
            (mckayWormaldDSwitchingReverseY3CellResidualCarrier D a b e).edgeFinset.card : ℝ)) := by
  exact mckayWormaldGraphClassRatioMainTerm_doubleProfile_simpleGraph_eq D
    (mckayWormaldDSwitchingReverseY3CellResidualCarrier D a b e)
    (mckayWormaldDSwitchingReverseY3CellResidualCarrier_disjoint D a b e)

/-- Under the six-cell guard, the graph-class main term of the cell carrier has the explicit
factorial form whose length `6 - r - s` is the number of carrier edges; this is the denominator
used in Lemma 4.4. -/
theorem mckayWormaldDSwitchingReverseY3CellResidualCarrier_mainTerm_eq_of_sixCellsDistinct
    {n d : ℕ} (D : SimpleGraph (Fin n)) (a b : Fin n)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (hcells : mckayWormaldDSwitchingReverseY3CellSixCellsDistinct a b e) :
    mckayWormaldGraphClassRatioMainTerm
        (mckayWormaldDoubleProfileMultigraph D)
        (mckayWormaldSimpleGraphMultigraph
          (mckayWormaldDSwitchingReverseY3CellResidualCarrier D a b e))
        (fun _ : Fin n => d) =
      (∏ v : Fin n,
        (Nat.descFactorial
          (d - 2 * D.degree v)
          ((mckayWormaldDSwitchingReverseY3CellResidualCarrier D a b e).degree v) : ℝ)) /
        ((2 : ℝ) ^
            (6 - mckayWormaldDSwitchingReverseY3CellEndpointDoubleLinkCount D e -
              mckayWormaldDSwitchingReverseY3CellSourceDoubleLinkCount D a b e) *
          (Nat.descFactorial
            ((∑ _v : Fin n, d) / 2 - 2 * D.edgeFinset.card)
            (6 - mckayWormaldDSwitchingReverseY3CellEndpointDoubleLinkCount D e -
              mckayWormaldDSwitchingReverseY3CellSourceDoubleLinkCount D a b e) : ℝ)) := by
  rw [mckayWormaldDSwitchingReverseY3CellResidualCarrier_mainTerm_eq D a b e,
    mckayWormaldDSwitchingReverseY3CellResidualCarrier_edgeFinset_card_eq_six_sub_endpoint_and_sourceDoubleLinkCount
      D a b e hcells]

/-- The clean `Y₃` main-term aggregate reindexed by pairs of distinct source vertices. -/
def mckayWormaldDSwitchingReverseY3CleanCellMainTermAggregate
    {n d : ℕ} (D : SimpleGraph (Fin n)) : ℝ :=
  ∑ ab : {ab : Fin n × Fin n // ab.1 ≠ ab.2},
    ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
      if mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
          ab.1.1 ab.1.2 e then
        ((2 ^ mckayWormaldDSwitchingReverseY3CellSourceDoubleLinkCount
          D ab.1.1 ab.1.2 e : ℕ) : ℝ) *
          (if 0 < Fintype.card
              (mckayWormaldCleanResidualGraphWithPrescribedGraph
                (d := d) D
                (mckayWormaldDSwitchingReverseY3CellResidualCarrier
                  D ab.1.1 ab.1.2 e)) then
            mckayWormaldGraphClassRatioMainTerm
              (mckayWormaldDoubleProfileMultigraph D)
              (mckayWormaldSimpleGraphMultigraph
                (mckayWormaldDSwitchingReverseY3CellResidualCarrier
                  D ab.1.1 ab.1.2 e))
              (fun _ : Fin n => d)
          else 0)
      else 0

/-- The part of the source-cell main-term aggregate whose endpoint double-link count equals
`r ∈ {0, 1, 2}`. -/
def mckayWormaldDSwitchingReverseY3CleanCellMainTermAggregateByEndpointDoubleLinkCount
    {n d : ℕ} (D : SimpleGraph (Fin n)) (r : Fin 3) : ℝ :=
  ∑ ab : {ab : Fin n × Fin n // ab.1 ≠ ab.2},
    ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
      if mckayWormaldDSwitchingReverseY3CellEndpointDoubleLinkCount D e = r.1 then
        mckayWormaldDSwitchingReverseY3CleanCellMainTermSummand
          (d := d) D ab.1.1 ab.1.2 e
      else 0

/-- The source-cell aggregate is exactly the disjoint `0/1/2` endpoint-support partition. -/
theorem mckayWormaldDSwitchingReverseY3CleanCellMainTermAggregate_eq_endpointDoubleLinkCount_sum
    {n d : ℕ} (D : SimpleGraph (Fin n)) :
    mckayWormaldDSwitchingReverseY3CleanCellMainTermAggregate (d := d) D =
      ∑ r : Fin 3,
        mckayWormaldDSwitchingReverseY3CleanCellMainTermAggregateByEndpointDoubleLinkCount
          (d := d) D r := by
  have hsplit (m : ℕ) (hm : m ≤ 2) (w : ℝ) :
      (∑ r : Fin 3, if m = r.1 then w else 0) = w := by
    have hcases : m = 0 ∨ m = 1 ∨ m = 2 := by omega
    rcases hcases with h0 | h12
    · subst m
      simp [Fin.sum_univ_succ]
    · rcases h12 with h1 | h2
      · subst m
        simp [Fin.sum_univ_succ]
      · subst m
        simp [Fin.sum_univ_succ]
  have hcount (e : (Fin n × Fin n) × (Fin n × Fin n)) :
      mckayWormaldDSwitchingReverseY3CellEndpointDoubleLinkCount D e ≤ 2 := by
    dsimp [mckayWormaldDSwitchingReverseY3CellEndpointDoubleLinkCount]
    split <;> split <;> omega
  unfold mckayWormaldDSwitchingReverseY3CleanCellMainTermAggregate
    mckayWormaldDSwitchingReverseY3CleanCellMainTermAggregateByEndpointDoubleLinkCount
    mckayWormaldDSwitchingReverseY3CleanCellMainTermSummand
  calc
    (∑ ab : {ab : Fin n × Fin n // ab.1 ≠ ab.2},
        ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
          mckayWormaldDSwitchingReverseY3CleanCellMainTermSummand
            D ab.1.1 ab.1.2 e) =
        ∑ ab : {ab : Fin n × Fin n // ab.1 ≠ ab.2},
          ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
            ∑ r : Fin 3,
              if mckayWormaldDSwitchingReverseY3CellEndpointDoubleLinkCount D e = r.1 then
                mckayWormaldDSwitchingReverseY3CleanCellMainTermSummand
                  (d := d) D ab.1.1 ab.1.2 e
              else 0 := by
      apply Finset.sum_congr rfl
      intro ab hab
      apply Finset.sum_congr rfl
      intro e he
      rw [hsplit
        (mckayWormaldDSwitchingReverseY3CellEndpointDoubleLinkCount D e)
        (hcount e)
        (mckayWormaldDSwitchingReverseY3CleanCellMainTermSummand
          (d := d) D ab.1.1 ab.1.2 e)]
    _ = ∑ ab : {ab : Fin n × Fin n // ab.1 ≠ ab.2},
          ∑ r : Fin 3,
            ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
              if mckayWormaldDSwitchingReverseY3CellEndpointDoubleLinkCount D e = r.1 then
                mckayWormaldDSwitchingReverseY3CleanCellMainTermSummand
                  (d := d) D ab.1.1 ab.1.2 e
              else 0 := by
      apply Finset.sum_congr rfl
      intro ab hab
      rw [Finset.sum_comm]
    _ = ∑ r : Fin 3,
          ∑ ab : {ab : Fin n × Fin n // ab.1 ≠ ab.2},
            ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
              if mckayWormaldDSwitchingReverseY3CellEndpointDoubleLinkCount D e = r.1 then
                mckayWormaldDSwitchingReverseY3CleanCellMainTermSummand
                  (d := d) D ab.1.1 ab.1.2 e
              else 0 := by
      rw [Finset.sum_comm]

/-- Each endpoint-support stratum of the source-cell main-term aggregate, written with the
explicit Lemma 3.4 main term: `2 ^ s` times a product of descending factorials over vertices,
divided by `2 ^ k` times a descending factorial of length `k = 6 - r - s`. -/
theorem mckayWormaldDSwitchingReverseY3CleanCellMainTermAggregateByEndpointDoubleLinkCount_eq_explicit
    {n d : ℕ} (D : SimpleGraph (Fin n)) (r : Fin 3) :
    mckayWormaldDSwitchingReverseY3CleanCellMainTermAggregateByEndpointDoubleLinkCount
        (d := d) D r =
      ∑ ab : {ab : Fin n × Fin n // ab.1 ≠ ab.2},
        ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
          if mckayWormaldDSwitchingReverseY3CellEndpointDoubleLinkCount D e = r.1 ∧
              mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
                ab.1.1 ab.1.2 e ∧
              0 < Fintype.card
                (mckayWormaldCleanResidualGraphWithPrescribedGraph
                  (d := d) D
                  (mckayWormaldDSwitchingReverseY3CellResidualCarrier
                    D ab.1.1 ab.1.2 e)) then
            ((2 ^ mckayWormaldDSwitchingReverseY3CellSourceDoubleLinkCount
              D ab.1.1 ab.1.2 e : ℕ) : ℝ) *
              ((∏ v : Fin n,
                  (Nat.descFactorial
                    (d - 2 * D.degree v)
                    ((mckayWormaldDSwitchingReverseY3CellResidualCarrier
                      D ab.1.1 ab.1.2 e).degree v) : ℝ)) /
                ((2 : ℝ) ^
                    (6 - mckayWormaldDSwitchingReverseY3CellEndpointDoubleLinkCount
                        D e -
                      mckayWormaldDSwitchingReverseY3CellSourceDoubleLinkCount
                        D ab.1.1 ab.1.2 e) *
                  (Nat.descFactorial
                    ((∑ _v : Fin n, d) / 2 - 2 * D.edgeFinset.card)
                    (6 - mckayWormaldDSwitchingReverseY3CellEndpointDoubleLinkCount
                        D e -
                      mckayWormaldDSwitchingReverseY3CellSourceDoubleLinkCount
                        D ab.1.1 ab.1.2 e) : ℝ)))
          else 0 := by
  unfold mckayWormaldDSwitchingReverseY3CleanCellMainTermAggregateByEndpointDoubleLinkCount
    mckayWormaldDSwitchingReverseY3CleanCellMainTermSummand
  apply Finset.sum_congr rfl
  intro ab hab
  apply Finset.sum_congr rfl
  intro e he
  by_cases hr :
      mckayWormaldDSwitchingReverseY3CellEndpointDoubleLinkCount D e = r.1
  · by_cases hcells :
      mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
        ab.1.1 ab.1.2 e
    · by_cases hcard : 0 < Fintype.card
          (mckayWormaldCleanResidualGraphWithPrescribedGraph
            (d := d) D
            (mckayWormaldDSwitchingReverseY3CellResidualCarrier
              D ab.1.1 ab.1.2 e))
      · have hall :
          mckayWormaldDSwitchingReverseY3CellEndpointDoubleLinkCount D e = r.1 ∧
            mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
              ab.1.1 ab.1.2 e ∧
            0 < Fintype.card
              (mckayWormaldCleanResidualGraphWithPrescribedGraph
                (d := d) D
                (mckayWormaldDSwitchingReverseY3CellResidualCarrier
                  D ab.1.1 ab.1.2 e)) := ⟨hr, hcells, hcard⟩
        simp [hr, hall]
        rw [mckayWormaldDSwitchingReverseY3CellResidualCarrier_mainTerm_eq_of_sixCellsDistinct
          D ab.1.1 ab.1.2 e hcells]
        rw [hr]
        simp
      · simp [hcard]
    · simp [hcells]
  · simp [hr]

/-- The fixed-`D` geometric majorant of Lemma 3.4 on each endpoint-support stratum: the part of
the source-cell main-term aggregate with endpoint count `r` is at most the sum of
`2 ^ s · (Γ/M) ^ (6 - r - s)`, where `s` is the source double-link count. -/
theorem mckayWormaldDSwitchingReverseY3CleanCellMainTermAggregateByEndpointDoubleLinkCount_le_geometric
    {n d Gamma : ℕ} (D : SimpleGraph (Fin n)) (r : Fin 3)
    (hM : 0 < (∑ _v : Fin n, d) / 2)
    (hGamma :
      mckayWormaldDegreeMaximum (fun _ : Fin n => d) ^ 2 ≤ Gamma)
    (hmass :
      ∀ (a b : Fin n) (e : (Fin n × Fin n) × (Fin n × Fin n)),
        mckayWormaldDSwitchingReverseY3CellSixCellsDistinct a b e →
          2 * (2 * D.edgeFinset.card + Gamma +
            (mckayWormaldDSwitchingReverseY3CellResidualCarrier D a b e).edgeFinset.card) ≤
            (∑ _v : Fin n, d) / 2) :
    mckayWormaldDSwitchingReverseY3CleanCellMainTermAggregateByEndpointDoubleLinkCount
        (d := d) D r ≤
      ∑ ab : {ab : Fin n × Fin n // ab.1 ≠ ab.2},
        ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
          if mckayWormaldDSwitchingReverseY3CellEndpointDoubleLinkCount D e = r.1 ∧
              mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
                ab.1.1 ab.1.2 e then
            ((2 ^ mckayWormaldDSwitchingReverseY3CellSourceDoubleLinkCount
              D ab.1.1 ab.1.2 e : ℕ) : ℝ) *
              ((Gamma : ℝ) /
                (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ)) ^
                (6 - mckayWormaldDSwitchingReverseY3CellEndpointDoubleLinkCount D e -
                  mckayWormaldDSwitchingReverseY3CellSourceDoubleLinkCount
                    D ab.1.1 ab.1.2 e)
          else 0 := by
  have hMreal : (0 : ℝ) < (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ) := by
    exact_mod_cast hM
  unfold mckayWormaldDSwitchingReverseY3CleanCellMainTermAggregateByEndpointDoubleLinkCount
    mckayWormaldDSwitchingReverseY3CleanCellMainTermSummand
  apply Finset.sum_le_sum
  intro ab hab
  apply Finset.sum_le_sum
  intro e he
  by_cases hr :
      mckayWormaldDSwitchingReverseY3CellEndpointDoubleLinkCount D e = r.1
  · by_cases hcells :
      mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
        ab.1.1 ab.1.2 e
    · have hmass' :=
        hmass ab.1.1 ab.1.2 e hcells
      have hmain :=
        mckayWormaldGraphClassRatioMainTerm_doubleProfile_simpleGraph_le_pow
          D
          (mckayWormaldDSwitchingReverseY3CellResidualCarrier
            D ab.1.1 ab.1.2 e)
          (mckayWormaldDSwitchingReverseY3CellResidualCarrier_disjoint
            D ab.1.1 ab.1.2 e)
          hM hmass' hGamma
      have hcard :=
        mckayWormaldDSwitchingReverseY3CellResidualCarrier_edgeFinset_card_eq_six_sub_endpoint_and_sourceDoubleLinkCount
          D ab.1.1 ab.1.2 e hcells
      rw [hcard] at hmain
      by_cases hfiber : 0 < Fintype.card
          (mckayWormaldCleanResidualGraphWithPrescribedGraph
            (d := d) D
            (mckayWormaldDSwitchingReverseY3CellResidualCarrier
              D ab.1.1 ab.1.2 e))
      · have hweight :
            0 ≤ ((2 ^ mckayWormaldDSwitchingReverseY3CellSourceDoubleLinkCount
              D ab.1.1 ab.1.2 e : ℕ) : ℝ) := by positivity
        have hmul := mul_le_mul_of_nonneg_left hmain hweight
        simpa [hr, hcells, hfiber] using hmul
      · simp [hr, hcells, hfiber]
        positivity
    · simp [hr, hcells]
  · simp [hr]

/-- The source-link weight: `2` on edges of `D` and the geometric base `x` otherwise. It is the
weight used when the denominator exponent is `6 - s`: a source-to-endpoint link already in `D`
contributes `2` to the carrier, any other link contributes `x`. -/
def mckayWormaldDSwitchingReverseY3CellSourceWeight
    {n : ℕ} (D : SimpleGraph (Fin n)) (x : ℝ)
    (u v : Fin n) : ℝ :=
  if D.Adj u v then 2 else x

/-- The row moment of one source vertex. -/
theorem mckayWormaldDSwitchingReverseY3CellSourceWeight_rowAggregate_le
    {n g : ℕ} (D : SimpleGraph (Fin n)) (x : ℝ)
    (hx : 0 ≤ x)
    (hdeg : ∀ v : Fin n, D.degree v ≤ g)
    (a : Fin n) :
    ∑ u : Fin n, mckayWormaldDSwitchingReverseY3CellSourceWeight D x a u ≤
      (n : ℝ) * x + 2 * (g : ℝ) := by
  have hpoint (u : Fin n) :
      mckayWormaldDSwitchingReverseY3CellSourceWeight D x a u ≤
        x + 2 * (if D.Adj a u then (1 : ℝ) else 0) := by
    by_cases h : D.Adj a u
    · simp [mckayWormaldDSwitchingReverseY3CellSourceWeight, h, hx]
    · simp [mckayWormaldDSwitchingReverseY3CellSourceWeight, h]
  calc
    ∑ u : Fin n, mckayWormaldDSwitchingReverseY3CellSourceWeight D x a u ≤
        ∑ u : Fin n, (x + 2 * (if D.Adj a u then (1 : ℝ) else 0)) := by
      apply Finset.sum_le_sum
      intro u hu
      exact hpoint u
    _ = (n : ℝ) * x + 2 * (D.degree a : ℝ) := by
      rw [Finset.sum_add_distrib]
      have hconst : (∑ _u : Fin n, x) = (n : ℝ) * x := by simp
      rw [hconst, ← Finset.mul_sum, D.degree_eq_sum_if_adj]
    _ ≤ (n : ℝ) * x + 2 * (g : ℝ) := by
      have hdeg' : (D.degree a : ℝ) ≤ (g : ℝ) := by
        exact_mod_cast hdeg a
      nlinarith

/-- The finite degree-moment bound for one source cell.  This is the sum-level operation from
McKay--Wormald Lemma 4.4 Case `Y₃`, before the endpoint-support guard is reintroduced. -/
theorem mckayWormaldDSwitchingReverseY3CellSourceWeight_pairAggregate_le
    {n g : ℕ} (D : SimpleGraph (Fin n)) (x : ℝ)
    (hx : 0 ≤ x)
    (hdeg : ∀ v : Fin n, D.degree v ≤ g) :
    (∑ a : Fin n, ∑ u : Fin n, ∑ v : Fin n,
      mckayWormaldDSwitchingReverseY3CellSourceWeight D x a u *
        mckayWormaldDSwitchingReverseY3CellSourceWeight D x a v) ≤
      (n : ℝ) * ((n : ℝ) * x + 2 * (g : ℝ)) ^ 2 := by
  have hsum (a : Fin n) :=
    mckayWormaldDSwitchingReverseY3CellSourceWeight_rowAggregate_le D x hx hdeg a
  have hsum_nonneg (a : Fin n) :
      0 ≤ ∑ u : Fin n,
        mckayWormaldDSwitchingReverseY3CellSourceWeight D x a u := by
    apply Finset.sum_nonneg
    intro u hu
    by_cases h : D.Adj a u
    · simp [mckayWormaldDSwitchingReverseY3CellSourceWeight, h]
    · simp [mckayWormaldDSwitchingReverseY3CellSourceWeight, h, hx]
  have hpair (a : Fin n) :
      (∑ u : Fin n, ∑ v : Fin n,
        mckayWormaldDSwitchingReverseY3CellSourceWeight D x a u *
          mckayWormaldDSwitchingReverseY3CellSourceWeight D x a v) ≤
        ((n : ℝ) * x + 2 * (g : ℝ)) ^ 2 := by
    have hfactor :
        (∑ u : Fin n, ∑ v : Fin n,
          mckayWormaldDSwitchingReverseY3CellSourceWeight D x a u *
            mckayWormaldDSwitchingReverseY3CellSourceWeight D x a v) =
          (∑ u : Fin n,
            mckayWormaldDSwitchingReverseY3CellSourceWeight D x a u) *
            (∑ v : Fin n,
              mckayWormaldDSwitchingReverseY3CellSourceWeight D x a v) := by
      calc
        _ = ∑ u : Fin n,
            mckayWormaldDSwitchingReverseY3CellSourceWeight D x a u *
              (∑ v : Fin n,
                mckayWormaldDSwitchingReverseY3CellSourceWeight D x a v) := by
          apply Finset.sum_congr rfl
          intro u hu
          rw [Finset.mul_sum]
        _ = _ := by rw [Finset.sum_mul]
    rw [hfactor]
    have hmul := mul_self_le_mul_self (hsum_nonneg a) (hsum a)
    have hsum_eq :
        (∑ v : Fin n,
          mckayWormaldDSwitchingReverseY3CellSourceWeight D x a v) =
          ∑ u : Fin n,
            mckayWormaldDSwitchingReverseY3CellSourceWeight D x a u := rfl
    rw [hsum_eq]
    simpa [pow_two] using hmul
  calc
    _ ≤ ∑ a : Fin n, ((n : ℝ) * x + 2 * (g : ℝ)) ^ 2 := by
      apply Finset.sum_le_sum
      intro a ha
      exact hpair a
    _ = _ := by simp

/-- The two independent source-cell pairs give the full six-port source moment. -/
theorem mckayWormaldDSwitchingReverseY3CellSourceWeight_fullAggregate_le
    {n g : ℕ} (D : SimpleGraph (Fin n)) (x : ℝ)
    (hx : 0 ≤ x)
    (hdeg : ∀ v : Fin n, D.degree v ≤ g) :
    (∑ a : Fin n, ∑ b : Fin n, ∑ u : Fin n, ∑ v : Fin n,
      ∑ w : Fin n, ∑ z : Fin n,
        mckayWormaldDSwitchingReverseY3CellSourceWeight D x a u *
          mckayWormaldDSwitchingReverseY3CellSourceWeight D x a v *
          mckayWormaldDSwitchingReverseY3CellSourceWeight D x b w *
          mckayWormaldDSwitchingReverseY3CellSourceWeight D x b z) ≤
      ((n : ℝ) * ((n : ℝ) * x + 2 * (g : ℝ)) ^ 2) ^ 2 := by
  have hfactor :
      (∑ a : Fin n, ∑ b : Fin n, ∑ u : Fin n, ∑ v : Fin n,
        ∑ w : Fin n, ∑ z : Fin n,
          mckayWormaldDSwitchingReverseY3CellSourceWeight D x a u *
            mckayWormaldDSwitchingReverseY3CellSourceWeight D x a v *
            mckayWormaldDSwitchingReverseY3CellSourceWeight D x b w *
            mckayWormaldDSwitchingReverseY3CellSourceWeight D x b z) =
        (∑ a : Fin n, ∑ u : Fin n, ∑ v : Fin n,
          mckayWormaldDSwitchingReverseY3CellSourceWeight D x a u *
            mckayWormaldDSwitchingReverseY3CellSourceWeight D x a v) *
          (∑ b : Fin n, ∑ w : Fin n, ∑ z : Fin n,
            mckayWormaldDSwitchingReverseY3CellSourceWeight D x b w *
              mckayWormaldDSwitchingReverseY3CellSourceWeight D x b z) := by
    calc
      _ = ∑ a : Fin n, ∑ b : Fin n, ∑ u : Fin n, ∑ v : Fin n,
          ∑ w : Fin n, ∑ z : Fin n,
            (mckayWormaldDSwitchingReverseY3CellSourceWeight D x a u *
              mckayWormaldDSwitchingReverseY3CellSourceWeight D x a v) *
              (mckayWormaldDSwitchingReverseY3CellSourceWeight D x b w *
                mckayWormaldDSwitchingReverseY3CellSourceWeight D x b z) := by
        simp [mul_assoc]
      _ = _ := by
        rw [Finset.sum_mul_sum]
        simp_rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum]
  rw [hfactor]
  have hpairSum :=
    mckayWormaldDSwitchingReverseY3CellSourceWeight_pairAggregate_le D x hx hdeg
  have hpairNonneg :
      0 ≤ ∑ a : Fin n, ∑ u : Fin n, ∑ v : Fin n,
        mckayWormaldDSwitchingReverseY3CellSourceWeight D x a u *
          mckayWormaldDSwitchingReverseY3CellSourceWeight D x a v := by
    apply Finset.sum_nonneg
    intro a ha
    apply Finset.sum_nonneg
    intro u hu
    apply Finset.sum_nonneg
    intro v hv
    by_cases h₁ : D.Adj a u <;> by_cases h₂ : D.Adj a v
    all_goals
      simp [mckayWormaldDSwitchingReverseY3CellSourceWeight, h₁, h₂]
    all_goals nlinarith [sq_nonneg x]
  have hself := mul_self_le_mul_self hpairNonneg hpairSum
  have hsame :
      (∑ b : Fin n, ∑ w : Fin n, ∑ z : Fin n,
        mckayWormaldDSwitchingReverseY3CellSourceWeight D x b w *
          mckayWormaldDSwitchingReverseY3CellSourceWeight D x b z) =
      ∑ a : Fin n, ∑ u : Fin n, ∑ v : Fin n,
        mckayWormaldDSwitchingReverseY3CellSourceWeight D x a u *
          mckayWormaldDSwitchingReverseY3CellSourceWeight D x a v := rfl
  rw [hsame]
  simpa [pow_two] using hself

/-- A fixed endpoint pair leaves four source links, whose aggregate is bounded by `C^4`. -/
theorem mckayWormaldDSwitchingReverseY3CellSourceWeight_fixedEndpointPairAggregate_le
    {n g : ℕ} (D : SimpleGraph (Fin n)) (x : ℝ)
    (hx : 0 ≤ x)
    (hdeg : ∀ v : Fin n, D.degree v ≤ g)
    (u w : Fin n) :
    (∑ a : Fin n, ∑ b : Fin n, ∑ v : Fin n, ∑ z : Fin n,
      mckayWormaldDSwitchingReverseY3CellSourceWeight D x a u *
        mckayWormaldDSwitchingReverseY3CellSourceWeight D x a v *
        mckayWormaldDSwitchingReverseY3CellSourceWeight D x b w *
        mckayWormaldDSwitchingReverseY3CellSourceWeight D x b z) ≤
      ((n : ℝ) * x + 2 * (g : ℝ)) ^ 4 := by
  have hsum (a : Fin n) :=
    mckayWormaldDSwitchingReverseY3CellSourceWeight_rowAggregate_le D x hx hdeg a
  have hweight (a v : Fin n) :
      0 ≤ mckayWormaldDSwitchingReverseY3CellSourceWeight D x a v := by
    by_cases h : D.Adj a v
    · simp [mckayWormaldDSwitchingReverseY3CellSourceWeight, h]
    · simp [mckayWormaldDSwitchingReverseY3CellSourceWeight, h, hx]
  have hcol (u : Fin n) :
      ∑ a : Fin n, mckayWormaldDSwitchingReverseY3CellSourceWeight D x a u ≤
        (n : ℝ) * x + 2 * (g : ℝ) := by
    calc
      _ = ∑ a : Fin n,
          mckayWormaldDSwitchingReverseY3CellSourceWeight D x u a := by
        apply Finset.sum_congr rfl
        intro a ha
        simp [mckayWormaldDSwitchingReverseY3CellSourceWeight, D.adj_comm]
      _ ≤ _ := hsum u
  have hA (u : Fin n) :
      0 ≤ ∑ a : Fin n, ∑ v : Fin n,
        mckayWormaldDSwitchingReverseY3CellSourceWeight D x a u *
          mckayWormaldDSwitchingReverseY3CellSourceWeight D x a v := by
    apply Finset.sum_nonneg
    intro a ha
    apply Finset.sum_nonneg
    intro v hv
    exact mul_nonneg (hweight a u) (hweight a v)
  have hA_le (u : Fin n) :
      (∑ a : Fin n, ∑ v : Fin n,
        mckayWormaldDSwitchingReverseY3CellSourceWeight D x a u *
          mckayWormaldDSwitchingReverseY3CellSourceWeight D x a v) ≤
        ((n : ℝ) * x + 2 * (g : ℝ)) ^ 2 := by
    have hC : 0 ≤ (n : ℝ) * x + 2 * (g : ℝ) := by positivity
    calc
      _ = ∑ a : Fin n,
          mckayWormaldDSwitchingReverseY3CellSourceWeight D x a u *
            (∑ v : Fin n,
              mckayWormaldDSwitchingReverseY3CellSourceWeight D x a v) := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [Finset.mul_sum]
      _ ≤ ∑ a : Fin n,
          mckayWormaldDSwitchingReverseY3CellSourceWeight D x a u *
            ((n : ℝ) * x + 2 * (g : ℝ)) := by
        apply Finset.sum_le_sum
        intro a ha
        exact mul_le_mul_of_nonneg_left (hsum a) (hweight a u)
      _ = ((n : ℝ) * x + 2 * (g : ℝ)) *
          (∑ a : Fin n,
            mckayWormaldDSwitchingReverseY3CellSourceWeight D x a u) := by
        rw [← Finset.sum_mul]
        ring
      _ ≤ ((n : ℝ) * x + 2 * (g : ℝ)) ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left (hcol u) hC
        simpa [pow_two] using hmul
  have hfactor :
      (∑ a : Fin n, ∑ b : Fin n, ∑ v : Fin n, ∑ z : Fin n,
        mckayWormaldDSwitchingReverseY3CellSourceWeight D x a u *
          mckayWormaldDSwitchingReverseY3CellSourceWeight D x a v *
          mckayWormaldDSwitchingReverseY3CellSourceWeight D x b w *
          mckayWormaldDSwitchingReverseY3CellSourceWeight D x b z) =
      (∑ a : Fin n, ∑ v : Fin n,
        mckayWormaldDSwitchingReverseY3CellSourceWeight D x a u *
          mckayWormaldDSwitchingReverseY3CellSourceWeight D x a v) *
        (∑ b : Fin n, ∑ z : Fin n,
          mckayWormaldDSwitchingReverseY3CellSourceWeight D x b w *
            mckayWormaldDSwitchingReverseY3CellSourceWeight D x b z) := by
    calc
      _ = ∑ a : Fin n, ∑ b : Fin n, ∑ v : Fin n, ∑ z : Fin n,
          (mckayWormaldDSwitchingReverseY3CellSourceWeight D x a u *
            mckayWormaldDSwitchingReverseY3CellSourceWeight D x a v) *
            (mckayWormaldDSwitchingReverseY3CellSourceWeight D x b w *
              mckayWormaldDSwitchingReverseY3CellSourceWeight D x b z) := by
        apply Finset.sum_congr rfl
        intro a ha
        apply Finset.sum_congr rfl
        intro b hb
        apply Finset.sum_congr rfl
        intro v hv
        apply Finset.sum_congr rfl
        intro z hz
        ring
      _ = _ := by
        rw [Finset.sum_mul_sum]
        simp_rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum]
  rw [hfactor]
  have hC : 0 ≤ (n : ℝ) * x + 2 * (g : ℝ) := by positivity
  have hmul := mul_le_mul (hA_le u) (hA_le w) (hA w) (by positivity)
  simpa [pow_succ, pow_two, mul_assoc] using hmul

/-- Summing over one prescribed endpoint adjacency retains the edge-count factor. -/
theorem mckayWormaldDSwitchingReverseY3CellSourceWeight_oneEndpointAggregate_le
    {n g : ℕ} (D : SimpleGraph (Fin n)) (x : ℝ)
    (hx : 0 ≤ x)
    (hdeg : ∀ v : Fin n, D.degree v ≤ g) :
    (∑ a : Fin n, ∑ b : Fin n,
      ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
        if D.Adj e.1.1 e.1.2 then
          mckayWormaldDSwitchingReverseY3CellSourceWeight D x a e.1.1 *
            mckayWormaldDSwitchingReverseY3CellSourceWeight D x a e.2.1 *
            mckayWormaldDSwitchingReverseY3CellSourceWeight D x b e.1.2 *
            mckayWormaldDSwitchingReverseY3CellSourceWeight D x b e.2.2
        else 0) ≤
      2 * (D.edgeFinset.card : ℝ) *
        ((n : ℝ) * x + 2 * (g : ℝ)) ^ 4 := by
  let F : Fin n → Fin n → ℝ := fun u w =>
    ∑ a : Fin n, ∑ b : Fin n, ∑ v : Fin n, ∑ z : Fin n,
      mckayWormaldDSwitchingReverseY3CellSourceWeight D x a u *
        mckayWormaldDSwitchingReverseY3CellSourceWeight D x a v *
        mckayWormaldDSwitchingReverseY3CellSourceWeight D x b w *
        mckayWormaldDSwitchingReverseY3CellSourceWeight D x b z
  have hF_le (u w : Fin n) :
      F u w ≤ ((n : ℝ) * x + 2 * (g : ℝ)) ^ 4 := by
    dsimp [F]
    exact mckayWormaldDSwitchingReverseY3CellSourceWeight_fixedEndpointPairAggregate_le
      D x hx hdeg u w
  have hfactor :
      (∑ a : Fin n, ∑ b : Fin n,
        ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
          if D.Adj e.1.1 e.1.2 then
            mckayWormaldDSwitchingReverseY3CellSourceWeight D x a e.1.1 *
              mckayWormaldDSwitchingReverseY3CellSourceWeight D x a e.2.1 *
              mckayWormaldDSwitchingReverseY3CellSourceWeight D x b e.1.2 *
              mckayWormaldDSwitchingReverseY3CellSourceWeight D x b e.2.2
          else 0) =
        ∑ u : Fin n, ∑ w : Fin n, if D.Adj u w then F u w else 0 := by
    simp only [Fintype.sum_prod_type]
    calc
      _ = ∑ a : Fin n, ∑ u : Fin n, ∑ b : Fin n, ∑ w : Fin n,
          ∑ v : Fin n, ∑ z : Fin n,
            if D.Adj u w then
              mckayWormaldDSwitchingReverseY3CellSourceWeight D x a u *
                mckayWormaldDSwitchingReverseY3CellSourceWeight D x a v *
                mckayWormaldDSwitchingReverseY3CellSourceWeight D x b w *
                mckayWormaldDSwitchingReverseY3CellSourceWeight D x b z
            else 0 := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [Finset.sum_comm]
      _ = ∑ u : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ w : Fin n,
          ∑ v : Fin n, ∑ z : Fin n,
            if D.Adj u w then
              mckayWormaldDSwitchingReverseY3CellSourceWeight D x a u *
                mckayWormaldDSwitchingReverseY3CellSourceWeight D x a v *
                mckayWormaldDSwitchingReverseY3CellSourceWeight D x b w *
                mckayWormaldDSwitchingReverseY3CellSourceWeight D x b z
            else 0 := by
        rw [Finset.sum_comm]
      _ = ∑ u : Fin n, ∑ a : Fin n, ∑ w : Fin n, ∑ b : Fin n,
          ∑ v : Fin n, ∑ z : Fin n,
            if D.Adj u w then
              mckayWormaldDSwitchingReverseY3CellSourceWeight D x a u *
                mckayWormaldDSwitchingReverseY3CellSourceWeight D x a v *
                mckayWormaldDSwitchingReverseY3CellSourceWeight D x b w *
                mckayWormaldDSwitchingReverseY3CellSourceWeight D x b z
            else 0 := by
        apply Finset.sum_congr rfl
        intro u hu
        apply Finset.sum_congr rfl
        intro a ha
        rw [Finset.sum_comm]
      _ = ∑ u : Fin n, ∑ w : Fin n, ∑ a : Fin n, ∑ b : Fin n,
          ∑ v : Fin n, ∑ z : Fin n,
            if D.Adj u w then
              mckayWormaldDSwitchingReverseY3CellSourceWeight D x a u *
                mckayWormaldDSwitchingReverseY3CellSourceWeight D x a v *
                mckayWormaldDSwitchingReverseY3CellSourceWeight D x b w *
                mckayWormaldDSwitchingReverseY3CellSourceWeight D x b z
            else 0 := by
        apply Finset.sum_congr rfl
        intro u hu
        rw [Finset.sum_comm]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro u hu
        apply Finset.sum_congr rfl
        intro w hw
        by_cases h : D.Adj u w
        · simp [h, F]
        · simp [h]
  have hbound :
      (∑ u : Fin n, ∑ w : Fin n, if D.Adj u w then F u w else 0) ≤
        ∑ u : Fin n, ∑ w : Fin n,
          if D.Adj u w then ((n : ℝ) * x + 2 * (g : ℝ)) ^ 4 else 0 := by
    apply Finset.sum_le_sum
    intro u hu
    apply Finset.sum_le_sum
    intro w hw
    by_cases h : D.Adj u w
    · simpa [h] using hF_le u w
    · simp [h]
  have hadj :
      (∑ u : Fin n, ∑ w : Fin n, if D.Adj u w then (1 : ℝ) else 0) =
        2 * (D.edgeFinset.card : ℝ) := by
    have hrow (u : Fin n) :
        (∑ w : Fin n, if D.Adj u w then (1 : ℝ) else 0) = (D.degree u : ℝ) := by
      have hnat := D.degree_eq_sum_if_adj (R := ℕ) u
      exact_mod_cast hnat.symm
    calc
      _ = ∑ u : Fin n, (D.degree u : ℝ) := by
        apply Finset.sum_congr rfl
        intro u hu
        exact hrow u
      _ = 2 * (D.edgeFinset.card : ℝ) := by
        exact_mod_cast D.sum_degrees_eq_twice_card_edges
  have hscale :
      (∑ u : Fin n, ∑ w : Fin n,
        if D.Adj u w then ((n : ℝ) * x + 2 * (g : ℝ)) ^ 4 else 0) =
        2 * (D.edgeFinset.card : ℝ) *
          ((n : ℝ) * x + 2 * (g : ℝ)) ^ 4 := by
    calc
      _ = ∑ u : Fin n, ∑ w : Fin n,
          (if D.Adj u w then (1 : ℝ) else 0) *
            ((n : ℝ) * x + 2 * (g : ℝ)) ^ 4 := by
        apply Finset.sum_congr rfl
        intro u hu
        apply Finset.sum_congr rfl
        intro w hw
        by_cases h : D.Adj u w <;> simp [h]
      _ = ∑ u : Fin n,
          (∑ w : Fin n, if D.Adj u w then (1 : ℝ) else 0) *
            ((n : ℝ) * x + 2 * (g : ℝ)) ^ 4 := by
        apply Finset.sum_congr rfl
        intro u hu
        rw [Finset.sum_mul]
      _ = (∑ u : Fin n, ∑ w : Fin n,
          if D.Adj u w then (1 : ℝ) else 0) *
          ((n : ℝ) * x + 2 * (g : ℝ)) ^ 4 := by
        rw [Finset.sum_mul]
      _ = _ := by rw [hadj]
  rw [hfactor]
  exact hbound.trans_eq hscale

/-- At endpoint count two, the geometric weight is the four-cell source moment. -/
theorem mckayWormaldDSwitchingReverseY3CellSourceWeight_endpoint_two_eq
    {n : ℕ} (D : SimpleGraph (Fin n)) (x : ℝ)
    (a b : Fin n) (e : (Fin n × Fin n) × (Fin n × Fin n))
    (hend : mckayWormaldDSwitchingReverseY3CellEndpointDoubleLinkCount D e = 2) :
    ((2 ^ mckayWormaldDSwitchingReverseY3CellSourceDoubleLinkCount D a b e : ℕ) : ℝ) *
        x ^ (6 - mckayWormaldDSwitchingReverseY3CellEndpointDoubleLinkCount D e -
          mckayWormaldDSwitchingReverseY3CellSourceDoubleLinkCount D a b e) =
      mckayWormaldDSwitchingReverseY3CellSourceWeight D x a e.1.1 *
        mckayWormaldDSwitchingReverseY3CellSourceWeight D x a e.2.1 *
        mckayWormaldDSwitchingReverseY3CellSourceWeight D x b e.1.2 *
        mckayWormaldDSwitchingReverseY3CellSourceWeight D x b e.2.2 := by
  rw [hend]
  by_cases h₁ : D.Adj a e.1.1 <;>
    by_cases h₂ : D.Adj a e.2.1 <;>
      by_cases h₃ : D.Adj b e.1.2 <;>
        by_cases h₄ : D.Adj b e.2.2 <;>
          simp [mckayWormaldDSwitchingReverseY3CellSourceWeight,
            mckayWormaldDSwitchingReverseY3CellSourceDoubleLinkCount,
            h₁, h₂, h₃, h₄] <;> ring_nf; simp

/-- The guarded `r = 2` source moment is bounded by one prescribed endpoint adjacency. -/
theorem mckayWormaldDSwitchingReverseY3CellSourceWeight_endpoint_two_guard_le
    {n g : ℕ} (D : SimpleGraph (Fin n)) (x : ℝ)
    (hx : 0 ≤ x)
    (hdeg : ∀ v : Fin n, D.degree v ≤ g) :
    (∑ ab : {ab : Fin n × Fin n // ab.1 ≠ ab.2},
      ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
        if mckayWormaldDSwitchingReverseY3CellEndpointDoubleLinkCount D e = 2 ∧
            mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
              ab.1.1 ab.1.2 e then
          ((2 ^ mckayWormaldDSwitchingReverseY3CellSourceDoubleLinkCount
            D ab.1.1 ab.1.2 e : ℕ) : ℝ) *
            x ^ (6 - mckayWormaldDSwitchingReverseY3CellEndpointDoubleLinkCount D e -
              mckayWormaldDSwitchingReverseY3CellSourceDoubleLinkCount
                D ab.1.1 ab.1.2 e)
        else 0) ≤
      2 * (D.edgeFinset.card : ℝ) *
        ((n : ℝ) * x + 2 * (g : ℝ)) ^ 4 := by
  have hweight (u v : Fin n) :
      0 ≤ mckayWormaldDSwitchingReverseY3CellSourceWeight D x u v := by
    by_cases h : D.Adj u v
    · simp [mckayWormaldDSwitchingReverseY3CellSourceWeight, h]
    · simp [mckayWormaldDSwitchingReverseY3CellSourceWeight, h, hx]
  have hproduct (a b : Fin n) (e : (Fin n × Fin n) × (Fin n × Fin n)) :
      0 ≤
        mckayWormaldDSwitchingReverseY3CellSourceWeight D x a e.1.1 *
          mckayWormaldDSwitchingReverseY3CellSourceWeight D x a e.2.1 *
          mckayWormaldDSwitchingReverseY3CellSourceWeight D x b e.1.2 *
          mckayWormaldDSwitchingReverseY3CellSourceWeight D x b e.2.2 := by
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg
          (hweight a e.1.1)
          (hweight a e.2.1))
        (hweight b e.1.2))
      (hweight b e.2.2)
  have hfirst (e : (Fin n × Fin n) × (Fin n × Fin n))
      (hend : mckayWormaldDSwitchingReverseY3CellEndpointDoubleLinkCount D e = 2) :
      D.Adj e.1.1 e.1.2 := by
    by_cases h₁ : D.Adj e.1.1 e.1.2
    · exact h₁
    · by_cases h₂ : D.Adj e.2.1 e.2.2
      · simp [mckayWormaldDSwitchingReverseY3CellEndpointDoubleLinkCount, h₁, h₂]
          at hend
      · simp [mckayWormaldDSwitchingReverseY3CellEndpointDoubleLinkCount, h₁, h₂]
          at hend
  have hterm (ab : {ab : Fin n × Fin n // ab.1 ≠ ab.2})
      (e : (Fin n × Fin n) × (Fin n × Fin n)) :
      (if mckayWormaldDSwitchingReverseY3CellEndpointDoubleLinkCount D e = 2 ∧
          mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
            ab.1.1 ab.1.2 e then
        ((2 ^ mckayWormaldDSwitchingReverseY3CellSourceDoubleLinkCount
          D ab.1.1 ab.1.2 e : ℕ) : ℝ) *
          x ^ (6 - mckayWormaldDSwitchingReverseY3CellEndpointDoubleLinkCount D e -
            mckayWormaldDSwitchingReverseY3CellSourceDoubleLinkCount
              D ab.1.1 ab.1.2 e)
      else 0) ≤
        if D.Adj e.1.1 e.1.2 then
          mckayWormaldDSwitchingReverseY3CellSourceWeight D x ab.1.1 e.1.1 *
            mckayWormaldDSwitchingReverseY3CellSourceWeight D x ab.1.1 e.2.1 *
            mckayWormaldDSwitchingReverseY3CellSourceWeight D x ab.1.2 e.1.2 *
            mckayWormaldDSwitchingReverseY3CellSourceWeight D x ab.1.2 e.2.2
        else 0 := by
    by_cases h : mckayWormaldDSwitchingReverseY3CellEndpointDoubleLinkCount D e = 2 ∧
        mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
          ab.1.1 ab.1.2 e
    · have hid :=
        mckayWormaldDSwitchingReverseY3CellSourceWeight_endpoint_two_eq
          D x ab.1.1 ab.1.2 e h.1
      have hfirst' := hfirst e h.1
      simpa [h, hfirst'] using hid.le
    · have hp := hproduct ab.1.1 ab.1.2 e
      by_cases hfirst' : D.Adj e.1.1 e.1.2
      · simp [h, hfirst']
        exact hp
      · simp [h, hfirst']
  have hguard :
      (∑ ab : {ab : Fin n × Fin n // ab.1 ≠ ab.2},
        ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
          if mckayWormaldDSwitchingReverseY3CellEndpointDoubleLinkCount D e = 2 ∧
              mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
                ab.1.1 ab.1.2 e then
            ((2 ^ mckayWormaldDSwitchingReverseY3CellSourceDoubleLinkCount
              D ab.1.1 ab.1.2 e : ℕ) : ℝ) *
              x ^ (6 - mckayWormaldDSwitchingReverseY3CellEndpointDoubleLinkCount D e -
                mckayWormaldDSwitchingReverseY3CellSourceDoubleLinkCount
                  D ab.1.1 ab.1.2 e)
          else 0) ≤
        ∑ ab : {ab : Fin n × Fin n // ab.1 ≠ ab.2},
          ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
            if D.Adj e.1.1 e.1.2 then
              mckayWormaldDSwitchingReverseY3CellSourceWeight D x ab.1.1 e.1.1 *
                mckayWormaldDSwitchingReverseY3CellSourceWeight D x ab.1.1 e.2.1 *
                mckayWormaldDSwitchingReverseY3CellSourceWeight D x ab.1.2 e.1.2 *
                mckayWormaldDSwitchingReverseY3CellSourceWeight D x ab.1.2 e.2.2
            else 0 := by
    apply Finset.sum_le_sum
    intro ab hab
    apply Finset.sum_le_sum
    intro e he
    exact hterm ab e
  let P : Fin n × Fin n → ℝ := fun ab =>
    ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
      if D.Adj e.1.1 e.1.2 then
        mckayWormaldDSwitchingReverseY3CellSourceWeight D x ab.1 e.1.1 *
          mckayWormaldDSwitchingReverseY3CellSourceWeight D x ab.1 e.2.1 *
          mckayWormaldDSwitchingReverseY3CellSourceWeight D x ab.2 e.1.2 *
          mckayWormaldDSwitchingReverseY3CellSourceWeight D x ab.2 e.2.2
      else 0
  have hP_nonneg (ab : Fin n × Fin n) : 0 ≤ P ab := by
    apply Finset.sum_nonneg
    intro e he
    by_cases h : D.Adj e.1.1 e.1.2
    · simp [h]
      exact hproduct ab.1 ab.2 e
    · simp [h]
  have hsub :
      (∑ ab : {ab : Fin n × Fin n // ab.1 ≠ ab.2}, P ab.1) ≤
        ∑ a : Fin n, ∑ b : Fin n, P (a, b) := by
    let s : Finset (Fin n × Fin n) :=
      (Finset.univ : Finset (Fin n × Fin n)).filter (fun ab => ab.1 ≠ ab.2)
    have heq :
        (∑ ab : {ab : Fin n × Fin n // ab.1 ≠ ab.2}, P ab.1) =
          Finset.sum s P := by
      symm
      exact Finset.sum_subtype s (by
        intro ab
        simp [s]) P
    rw [heq]
    have hle :
        Finset.sum s P ≤ ∑ ab : Fin n × Fin n, P ab := by
      have hs : s ⊆ (Finset.univ : Finset (Fin n × Fin n)) := by
        intro ab hab
        simp
      apply Finset.sum_le_sum_of_subset_of_nonneg hs
      intro ab hab hnot
      exact hP_nonneg ab
    simpa only [Fintype.sum_prod_type] using hle
  calc
    _ ≤ ∑ ab : {ab : Fin n × Fin n // ab.1 ≠ ab.2}, P ab.1 := hguard
    _ ≤ ∑ a : Fin n, ∑ b : Fin n, P (a, b) := hsub
    _ ≤ 2 * (D.edgeFinset.card : ℝ) *
        ((n : ℝ) * x + 2 * (g : ℝ)) ^ 4 := by
      dsimp [P]
      exact mckayWormaldDSwitchingReverseY3CellSourceWeight_oneEndpointAggregate_le
        D x hx hdeg

/-- At endpoint count one, the geometric weight is `x` times the four-cell source moment. -/
theorem mckayWormaldDSwitchingReverseY3CellSourceWeight_endpoint_one_eq
    {n : ℕ} (D : SimpleGraph (Fin n)) (x : ℝ)
    (a b : Fin n) (e : (Fin n × Fin n) × (Fin n × Fin n))
    (hend : mckayWormaldDSwitchingReverseY3CellEndpointDoubleLinkCount D e = 1) :
    ((2 ^ mckayWormaldDSwitchingReverseY3CellSourceDoubleLinkCount D a b e : ℕ) : ℝ) *
        x ^ (6 - mckayWormaldDSwitchingReverseY3CellEndpointDoubleLinkCount D e -
          mckayWormaldDSwitchingReverseY3CellSourceDoubleLinkCount D a b e) =
      x *
        (mckayWormaldDSwitchingReverseY3CellSourceWeight D x a e.1.1 *
          mckayWormaldDSwitchingReverseY3CellSourceWeight D x a e.2.1 *
          mckayWormaldDSwitchingReverseY3CellSourceWeight D x b e.1.2 *
          mckayWormaldDSwitchingReverseY3CellSourceWeight D x b e.2.2) := by
  rw [hend]
  by_cases h₁ : D.Adj a e.1.1 <;>
    by_cases h₂ : D.Adj a e.2.1 <;>
      by_cases h₃ : D.Adj b e.1.2 <;>
        by_cases h₄ : D.Adj b e.2.2 <;>
          simp [mckayWormaldDSwitchingReverseY3CellSourceWeight,
            mckayWormaldDSwitchingReverseY3CellSourceDoubleLinkCount,
            h₁, h₂, h₃, h₄] <;> ring_nf

/-- The guarded `r = 1` source moment is bounded by both endpoint choices. -/
theorem mckayWormaldDSwitchingReverseY3CellSourceWeight_endpoint_one_guard_le
    {n g : ℕ} (D : SimpleGraph (Fin n)) (x : ℝ)
    (hx : 0 ≤ x)
    (hdeg : ∀ v : Fin n, D.degree v ≤ g) :
    (∑ ab : {ab : Fin n × Fin n // ab.1 ≠ ab.2},
      ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
        if mckayWormaldDSwitchingReverseY3CellEndpointDoubleLinkCount D e = 1 ∧
            mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
              ab.1.1 ab.1.2 e then
          ((2 ^ mckayWormaldDSwitchingReverseY3CellSourceDoubleLinkCount
            D ab.1.1 ab.1.2 e : ℕ) : ℝ) *
            x ^ (6 - mckayWormaldDSwitchingReverseY3CellEndpointDoubleLinkCount D e -
              mckayWormaldDSwitchingReverseY3CellSourceDoubleLinkCount
                D ab.1.1 ab.1.2 e)
        else 0) ≤
      4 * (D.edgeFinset.card : ℝ) * x *
        ((n : ℝ) * x + 2 * (g : ℝ)) ^ 4 := by
  have hweight (u v : Fin n) :
      0 ≤ mckayWormaldDSwitchingReverseY3CellSourceWeight D x u v := by
    by_cases h : D.Adj u v
    · simp [mckayWormaldDSwitchingReverseY3CellSourceWeight, h]
    · simp [mckayWormaldDSwitchingReverseY3CellSourceWeight, h, hx]
  have hproduct (a b : Fin n) (e : (Fin n × Fin n) × (Fin n × Fin n)) :
      0 ≤
        mckayWormaldDSwitchingReverseY3CellSourceWeight D x a e.1.1 *
          mckayWormaldDSwitchingReverseY3CellSourceWeight D x a e.2.1 *
          mckayWormaldDSwitchingReverseY3CellSourceWeight D x b e.1.2 *
          mckayWormaldDSwitchingReverseY3CellSourceWeight D x b e.2.2 := by
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg
          (hweight a e.1.1)
          (hweight a e.2.1))
        (hweight b e.1.2))
      (hweight b e.2.2)
  let R : Fin n → Fin n → (Fin n × Fin n) × (Fin n × Fin n) → ℝ :=
    fun a b e =>
      mckayWormaldDSwitchingReverseY3CellSourceWeight D x a e.1.1 *
        mckayWormaldDSwitchingReverseY3CellSourceWeight D x a e.2.1 *
        mckayWormaldDSwitchingReverseY3CellSourceWeight D x b e.1.2 *
        mckayWormaldDSwitchingReverseY3CellSourceWeight D x b e.2.2
  have hR_nonneg (a b : Fin n) (e : (Fin n × Fin n) × (Fin n × Fin n)) :
      0 ≤ R a b e := by
    dsimp [R]
    exact hproduct a b e
  have hterm (ab : {ab : Fin n × Fin n // ab.1 ≠ ab.2})
      (e : (Fin n × Fin n) × (Fin n × Fin n)) :
      (if mckayWormaldDSwitchingReverseY3CellEndpointDoubleLinkCount D e = 1 ∧
          mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
            ab.1.1 ab.1.2 e then
        ((2 ^ mckayWormaldDSwitchingReverseY3CellSourceDoubleLinkCount
          D ab.1.1 ab.1.2 e : ℕ) : ℝ) *
          x ^ (6 - mckayWormaldDSwitchingReverseY3CellEndpointDoubleLinkCount D e -
            mckayWormaldDSwitchingReverseY3CellSourceDoubleLinkCount
              D ab.1.1 ab.1.2 e)
      else 0) ≤
        (if D.Adj e.1.1 e.1.2 then x * R ab.1.1 ab.1.2 e else 0) +
          (if D.Adj e.2.1 e.2.2 then x * R ab.1.1 ab.1.2 e else 0) := by
    by_cases h : mckayWormaldDSwitchingReverseY3CellEndpointDoubleLinkCount D e = 1 ∧
        mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
          ab.1.1 ab.1.2 e
    · have hid :=
        mckayWormaldDSwitchingReverseY3CellSourceWeight_endpoint_one_eq
          D x ab.1.1 ab.1.2 e h.1
      by_cases h₁ : D.Adj e.1.1 e.1.2
      · by_cases h₂ : D.Adj e.2.1 e.2.2
        · simp [mckayWormaldDSwitchingReverseY3CellEndpointDoubleLinkCount,
            h₁, h₂] at h
        · simpa [h, h₁, h₂, R] using hid.le
      · by_cases h₂ : D.Adj e.2.1 e.2.2
        · simpa [h, h₁, h₂, R] using hid.le
        · simp [mckayWormaldDSwitchingReverseY3CellEndpointDoubleLinkCount,
            h₁, h₂] at h
    · have h₁ : 0 ≤ if D.Adj e.1.1 e.1.2 then x * R ab.1.1 ab.1.2 e else 0 := by
        by_cases h' : D.Adj e.1.1 e.1.2
        · simpa [h'] using mul_nonneg hx (hR_nonneg ab.1.1 ab.1.2 e)
        · simp [h']
      have h₂ : 0 ≤ if D.Adj e.2.1 e.2.2 then x * R ab.1.1 ab.1.2 e else 0 := by
        by_cases h' : D.Adj e.2.1 e.2.2
        · simpa [h'] using mul_nonneg hx (hR_nonneg ab.1.1 ab.1.2 e)
        · simp [h']
      simpa [h] using add_nonneg h₁ h₂
  have hguard :
      (∑ ab : {ab : Fin n × Fin n // ab.1 ≠ ab.2},
        ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
          if mckayWormaldDSwitchingReverseY3CellEndpointDoubleLinkCount D e = 1 ∧
              mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
                ab.1.1 ab.1.2 e then
            ((2 ^ mckayWormaldDSwitchingReverseY3CellSourceDoubleLinkCount
              D ab.1.1 ab.1.2 e : ℕ) : ℝ) *
              x ^ (6 - mckayWormaldDSwitchingReverseY3CellEndpointDoubleLinkCount D e -
                mckayWormaldDSwitchingReverseY3CellSourceDoubleLinkCount
                  D ab.1.1 ab.1.2 e)
          else 0) ≤
        (∑ ab : {ab : Fin n × Fin n // ab.1 ≠ ab.2},
          ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
            ((if D.Adj e.1.1 e.1.2 then x * R ab.1.1 ab.1.2 e else 0) +
              (if D.Adj e.2.1 e.2.2 then x * R ab.1.1 ab.1.2 e else 0))) := by
    apply Finset.sum_le_sum
    intro ab hab
    apply Finset.sum_le_sum
    intro e he
    exact hterm ab e
  let P₁ : Fin n × Fin n → ℝ := fun ab =>
    ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
      if D.Adj e.1.1 e.1.2 then x * R ab.1 ab.2 e else 0
  let P₂ : Fin n × Fin n → ℝ := fun ab =>
    ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
      if D.Adj e.2.1 e.2.2 then x * R ab.1 ab.2 e else 0
  have hP₁_nonneg (ab : Fin n × Fin n) : 0 ≤ P₁ ab := by
    dsimp [P₁]
    apply Finset.sum_nonneg
    intro e he
    by_cases h : D.Adj e.1.1 e.1.2
    · simp [h]
      exact mul_nonneg hx (hR_nonneg ab.1 ab.2 e)
    · simp [h]
  have hP₂_nonneg (ab : Fin n × Fin n) : 0 ≤ P₂ ab := by
    dsimp [P₂]
    apply Finset.sum_nonneg
    intro e he
    by_cases h : D.Adj e.2.1 e.2.2
    · simp [h]
      exact mul_nonneg hx (hR_nonneg ab.1 ab.2 e)
    · simp [h]
  have hsplit_sub :
      (∑ ab : {ab : Fin n × Fin n // ab.1 ≠ ab.2},
        ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
          ((if D.Adj e.1.1 e.1.2 then x * R ab.1.1 ab.1.2 e else 0) +
            (if D.Adj e.2.1 e.2.2 then x * R ab.1.1 ab.1.2 e else 0))) =
        (∑ ab : {ab : Fin n × Fin n // ab.1 ≠ ab.2}, P₁ ab.1) +
          (∑ ab : {ab : Fin n × Fin n // ab.1 ≠ ab.2}, P₂ ab.1) := by
    calc
      _ = ∑ ab : {ab : Fin n × Fin n // ab.1 ≠ ab.2},
          (P₁ ab.1 + P₂ ab.1) := by
        apply Finset.sum_congr rfl
        intro ab hab
        dsimp [P₁, P₂]
        rw [Finset.sum_add_distrib]
      _ = _ := by rw [Finset.sum_add_distrib]
  have hsub₁ :
      (∑ ab : {ab : Fin n × Fin n // ab.1 ≠ ab.2}, P₁ ab.1) ≤
        ∑ a : Fin n, ∑ b : Fin n, P₁ (a, b) := by
    let s : Finset (Fin n × Fin n) :=
      (Finset.univ : Finset (Fin n × Fin n)).filter (fun ab => ab.1 ≠ ab.2)
    have heq :
        (∑ ab : {ab : Fin n × Fin n // ab.1 ≠ ab.2}, P₁ ab.1) =
          Finset.sum s P₁ := by
      symm
      exact Finset.sum_subtype s (by
        intro ab
        simp [s]) P₁
    rw [heq]
    have hle :
        Finset.sum s P₁ ≤ ∑ ab : Fin n × Fin n, P₁ ab := by
      have hs : s ⊆ (Finset.univ : Finset (Fin n × Fin n)) := by
        intro ab hab
        simp
      apply Finset.sum_le_sum_of_subset_of_nonneg hs
      intro ab hab hnot
      exact hP₁_nonneg ab
    simpa only [Fintype.sum_prod_type] using hle
  have hsub₂ :
      (∑ ab : {ab : Fin n × Fin n // ab.1 ≠ ab.2}, P₂ ab.1) ≤
        ∑ a : Fin n, ∑ b : Fin n, P₂ (a, b) := by
    let s : Finset (Fin n × Fin n) :=
      (Finset.univ : Finset (Fin n × Fin n)).filter (fun ab => ab.1 ≠ ab.2)
    have heq :
        (∑ ab : {ab : Fin n × Fin n // ab.1 ≠ ab.2}, P₂ ab.1) =
          Finset.sum s P₂ := by
      symm
      exact Finset.sum_subtype s (by
        intro ab
        simp [s]) P₂
    rw [heq]
    have hle :
        Finset.sum s P₂ ≤ ∑ ab : Fin n × Fin n, P₂ ab := by
      have hs : s ⊆ (Finset.univ : Finset (Fin n × Fin n)) := by
        intro ab hab
        simp
      apply Finset.sum_le_sum_of_subset_of_nonneg hs
      intro ab hab hnot
      exact hP₂_nonneg ab
    simpa only [Fintype.sum_prod_type] using hle
  let eswap :
      ((Fin n × Fin n) × (Fin n × Fin n)) ≃
        (Fin n × Fin n) × (Fin n × Fin n) :=
    { toFun := fun e => (e.2, e.1)
      invFun := fun e => (e.2, e.1)
      left_inv := by
        intro e
        cases e
        rfl
      right_inv := by
        intro e
        cases e
        rfl }
  have hswap (a b : Fin n) : P₂ (a, b) = P₁ (a, b) := by
    dsimp [P₁, P₂]
    apply Fintype.sum_equiv eswap
    intro e
    by_cases h : D.Adj e.2.1 e.2.2
    · simp [eswap, h, R]
      ring_nf
      simp
    · simp [eswap, h]
  have hsecond :
      (∑ a : Fin n, ∑ b : Fin n, P₂ (a, b)) =
        ∑ a : Fin n, ∑ b : Fin n, P₁ (a, b) := by
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro b hb
    exact hswap a b
  have hfactor₁ (a b : Fin n) :
      (∑ e : (Fin n × Fin n) × (Fin n × Fin n),
        if D.Adj e.1.1 e.1.2 then x * R a b e else 0) =
        x *
          (∑ e : (Fin n × Fin n) × (Fin n × Fin n),
            if D.Adj e.1.1 e.1.2 then R a b e else 0) := by
    calc
      _ = ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
          x * (if D.Adj e.1.1 e.1.2 then R a b e else 0) := by
        apply Finset.sum_congr rfl
        intro e he
        by_cases h : D.Adj e.1.1 e.1.2 <;> simp [h]
      _ = _ := by rw [Finset.mul_sum]
  have hP₁_eq :
      (∑ a : Fin n, ∑ b : Fin n, P₁ (a, b)) =
        x *
          (∑ a : Fin n, ∑ b : Fin n,
            ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
              if D.Adj e.1.1 e.1.2 then R a b e else 0) := by
    dsimp [P₁]
    calc
      _ = ∑ a : Fin n, ∑ b : Fin n, x *
          (∑ e : (Fin n × Fin n) × (Fin n × Fin n),
            if D.Adj e.1.1 e.1.2 then R a b e else 0) := by
        apply Finset.sum_congr rfl
        intro a ha
        apply Finset.sum_congr rfl
        intro b hb
        exact hfactor₁ a b
      _ = ∑ a : Fin n, x *
          (∑ b : Fin n,
            ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
              if D.Adj e.1.1 e.1.2 then R a b e else 0) := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [Finset.mul_sum]
      _ = _ := by
        rw [Finset.mul_sum]
  have hP₁_bound :
      (∑ a : Fin n, ∑ b : Fin n, P₁ (a, b)) ≤
        2 * (D.edgeFinset.card : ℝ) * x *
          ((n : ℝ) * x + 2 * (g : ℝ)) ^ 4 := by
    rw [hP₁_eq]
    have hone :=
      mckayWormaldDSwitchingReverseY3CellSourceWeight_oneEndpointAggregate_le
        D x hx hdeg
    have hmul := mul_le_mul_of_nonneg_left hone hx
    exact (hmul.trans_eq (by ring))
  calc
    _ ≤ ∑ ab : {ab : Fin n × Fin n // ab.1 ≠ ab.2},
        (∑ e : (Fin n × Fin n) × (Fin n × Fin n),
          ((if D.Adj e.1.1 e.1.2 then x * R ab.1.1 ab.1.2 e else 0) +
            (if D.Adj e.2.1 e.2.2 then x * R ab.1.1 ab.1.2 e else 0))) := hguard
    _ = (∑ ab : {ab : Fin n × Fin n // ab.1 ≠ ab.2}, P₁ ab.1) +
        ∑ ab : {ab : Fin n × Fin n // ab.1 ≠ ab.2}, P₂ ab.1 := hsplit_sub
    _ ≤ (∑ a : Fin n, ∑ b : Fin n, P₁ (a, b)) +
        ∑ a : Fin n, ∑ b : Fin n, P₂ (a, b) := add_le_add hsub₁ hsub₂
    _ = 2 * (∑ a : Fin n, ∑ b : Fin n, P₁ (a, b)) := by
      rw [hsecond]
      ring
    _ ≤ 2 * (2 * (D.edgeFinset.card : ℝ) * x *
        ((n : ℝ) * x + 2 * (g : ℝ)) ^ 4) :=
      mul_le_mul_of_nonneg_left hP₁_bound (by norm_num)
    _ = 4 * (D.edgeFinset.card : ℝ) * x *
        ((n : ℝ) * x + 2 * (g : ℝ)) ^ 4 := by ring

/-- The endpoint-cell tuple is the same source moment after expanding its two product cells. -/
theorem mckayWormaldDSwitchingReverseY3CellSourceWeight_endpointAggregate_le
    {n g : ℕ} (D : SimpleGraph (Fin n)) (x : ℝ)
    (hx : 0 ≤ x)
    (hdeg : ∀ v : Fin n, D.degree v ≤ g) :
    (∑ a : Fin n, ∑ b : Fin n,
      ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
        mckayWormaldDSwitchingReverseY3CellSourceWeight D x a e.1.1 *
          mckayWormaldDSwitchingReverseY3CellSourceWeight D x a e.2.1 *
          mckayWormaldDSwitchingReverseY3CellSourceWeight D x b e.1.2 *
          mckayWormaldDSwitchingReverseY3CellSourceWeight D x b e.2.2) ≤
      ((n : ℝ) * ((n : ℝ) * x + 2 * (g : ℝ)) ^ 2) ^ 2 := by
  have hfactor :
      (∑ a : Fin n, ∑ b : Fin n,
        ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
          mckayWormaldDSwitchingReverseY3CellSourceWeight D x a e.1.1 *
            mckayWormaldDSwitchingReverseY3CellSourceWeight D x a e.2.1 *
            mckayWormaldDSwitchingReverseY3CellSourceWeight D x b e.1.2 *
            mckayWormaldDSwitchingReverseY3CellSourceWeight D x b e.2.2) =
      (∑ a : Fin n, ∑ u : Fin n, ∑ v : Fin n,
        mckayWormaldDSwitchingReverseY3CellSourceWeight D x a u *
          mckayWormaldDSwitchingReverseY3CellSourceWeight D x a v) *
        (∑ b : Fin n, ∑ w : Fin n, ∑ z : Fin n,
          mckayWormaldDSwitchingReverseY3CellSourceWeight D x b w *
            mckayWormaldDSwitchingReverseY3CellSourceWeight D x b z) := by
    simp only [Fintype.sum_prod_type]
    calc
      _ = ∑ a : Fin n, ∑ b : Fin n, ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, ∑ z : Fin n,
          mckayWormaldDSwitchingReverseY3CellSourceWeight D x a u *
            mckayWormaldDSwitchingReverseY3CellSourceWeight D x a v *
            mckayWormaldDSwitchingReverseY3CellSourceWeight D x b w *
            mckayWormaldDSwitchingReverseY3CellSourceWeight D x b z := by
        apply Finset.sum_congr rfl
        intro a ha
        apply Finset.sum_congr rfl
        intro b hb
        apply Finset.sum_congr rfl
        intro u hu
        rw [Finset.sum_comm]
      _ = _ := by
        calc
          _ = ∑ a : Fin n, ∑ b : Fin n, ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, ∑ z : Fin n,
            (mckayWormaldDSwitchingReverseY3CellSourceWeight D x a u *
              mckayWormaldDSwitchingReverseY3CellSourceWeight D x a v) *
              (mckayWormaldDSwitchingReverseY3CellSourceWeight D x b w *
                mckayWormaldDSwitchingReverseY3CellSourceWeight D x b z) := by
              apply Finset.sum_congr rfl
              intro a ha
              apply Finset.sum_congr rfl
              intro b hb
              apply Finset.sum_congr rfl
              intro u hu
              apply Finset.sum_congr rfl
              intro v hv
              apply Finset.sum_congr rfl
              intro w hw
              apply Finset.sum_congr rfl
              intro z hz
              ring
          _ = _ := by
            rw [Finset.sum_mul_sum]
            simp_rw [Finset.sum_mul]
            simp_rw [Finset.mul_sum]
  have hnat :
      (∑ a : Fin n, ∑ u : Fin n, ∑ v : Fin n,
        mckayWormaldDSwitchingReverseY3CellSourceWeight D x a u *
          mckayWormaldDSwitchingReverseY3CellSourceWeight D x a v) *
        (∑ b : Fin n, ∑ w : Fin n, ∑ z : Fin n,
          mckayWormaldDSwitchingReverseY3CellSourceWeight D x b w *
            mckayWormaldDSwitchingReverseY3CellSourceWeight D x b z) =
      ∑ a : Fin n, ∑ b : Fin n, ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, ∑ z : Fin n,
        mckayWormaldDSwitchingReverseY3CellSourceWeight D x a u *
          mckayWormaldDSwitchingReverseY3CellSourceWeight D x a v *
          mckayWormaldDSwitchingReverseY3CellSourceWeight D x b w *
          mckayWormaldDSwitchingReverseY3CellSourceWeight D x b z := by
    calc
      _ = ∑ a : Fin n, ∑ b : Fin n, ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, ∑ z : Fin n,
          (mckayWormaldDSwitchingReverseY3CellSourceWeight D x a u *
            mckayWormaldDSwitchingReverseY3CellSourceWeight D x a v) *
            (mckayWormaldDSwitchingReverseY3CellSourceWeight D x b w *
              mckayWormaldDSwitchingReverseY3CellSourceWeight D x b z) := by
        rw [Finset.sum_mul_sum]
        simp_rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro a ha
        apply Finset.sum_congr rfl
        intro b hb
        apply Finset.sum_congr rfl
        intro u hu
        apply Finset.sum_congr rfl
        intro v hv
        apply Finset.sum_congr rfl
        intro w hw
        apply Finset.sum_congr rfl
        intro z hz
        ring
  calc
    _ = (∑ a : Fin n, ∑ u : Fin n, ∑ v : Fin n,
        mckayWormaldDSwitchingReverseY3CellSourceWeight D x a u *
          mckayWormaldDSwitchingReverseY3CellSourceWeight D x a v) *
        (∑ b : Fin n, ∑ w : Fin n, ∑ z : Fin n,
          mckayWormaldDSwitchingReverseY3CellSourceWeight D x b w *
            mckayWormaldDSwitchingReverseY3CellSourceWeight D x b z) := hfactor
    _ = ∑ a : Fin n, ∑ b : Fin n, ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, ∑ z : Fin n,
        mckayWormaldDSwitchingReverseY3CellSourceWeight D x a u *
          mckayWormaldDSwitchingReverseY3CellSourceWeight D x a v *
          mckayWormaldDSwitchingReverseY3CellSourceWeight D x b w *
          mckayWormaldDSwitchingReverseY3CellSourceWeight D x b z := hnat
    _ ≤ _ := mckayWormaldDSwitchingReverseY3CellSourceWeight_fullAggregate_le D x hx hdeg

/-- At endpoint count zero, the geometric weight factors into the two source-cell moments. -/
theorem mckayWormaldDSwitchingReverseY3CellSourceWeight_endpoint_zero_eq
    {n : ℕ} (D : SimpleGraph (Fin n)) (x : ℝ)
    (a b : Fin n) (e : (Fin n × Fin n) × (Fin n × Fin n))
    (hend : mckayWormaldDSwitchingReverseY3CellEndpointDoubleLinkCount D e = 0) :
    ((2 ^ mckayWormaldDSwitchingReverseY3CellSourceDoubleLinkCount D a b e : ℕ) : ℝ) *
        x ^ (6 - mckayWormaldDSwitchingReverseY3CellEndpointDoubleLinkCount D e -
          mckayWormaldDSwitchingReverseY3CellSourceDoubleLinkCount D a b e) =
      x ^ 2 *
        mckayWormaldDSwitchingReverseY3CellSourceWeight D x a e.1.1 *
        mckayWormaldDSwitchingReverseY3CellSourceWeight D x a e.2.1 *
        mckayWormaldDSwitchingReverseY3CellSourceWeight D x b e.1.2 *
        mckayWormaldDSwitchingReverseY3CellSourceWeight D x b e.2.2 := by
  rw [hend]
  by_cases h₁ : D.Adj a e.1.1 <;>
    by_cases h₂ : D.Adj a e.2.1 <;>
      by_cases h₃ : D.Adj b e.1.2 <;>
        by_cases h₄ : D.Adj b e.2.2 <;>
          simp [mckayWormaldDSwitchingReverseY3CellSourceWeight,
            mckayWormaldDSwitchingReverseY3CellSourceDoubleLinkCount,
            h₁, h₂, h₃, h₄] <;> ring

/-- The guarded `r = 0` source moment is bounded by the unrestricted two-cell moment. -/
theorem mckayWormaldDSwitchingReverseY3CellSourceWeight_endpoint_zero_guard_le
    {n g : ℕ} (D : SimpleGraph (Fin n)) (x : ℝ)
    (hx : 0 ≤ x)
    (hdeg : ∀ v : Fin n, D.degree v ≤ g) :
    (∑ ab : {ab : Fin n × Fin n // ab.1 ≠ ab.2},
      ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
        if mckayWormaldDSwitchingReverseY3CellEndpointDoubleLinkCount D e = 0 ∧
            mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
              ab.1.1 ab.1.2 e then
          ((2 ^ mckayWormaldDSwitchingReverseY3CellSourceDoubleLinkCount
            D ab.1.1 ab.1.2 e : ℕ) : ℝ) *
            x ^ (6 - mckayWormaldDSwitchingReverseY3CellEndpointDoubleLinkCount D e -
              mckayWormaldDSwitchingReverseY3CellSourceDoubleLinkCount
                D ab.1.1 ab.1.2 e)
        else 0) ≤
      x ^ 2 * ((n : ℝ) * ((n : ℝ) * x + 2 * (g : ℝ)) ^ 2) ^ 2 := by
  have hweight (u v : Fin n) :
      0 ≤ mckayWormaldDSwitchingReverseY3CellSourceWeight D x u v := by
    by_cases h : D.Adj u v
    · simp [mckayWormaldDSwitchingReverseY3CellSourceWeight, h]
    · simp [mckayWormaldDSwitchingReverseY3CellSourceWeight, h, hx]
  have hproduct (a b : Fin n) (e : (Fin n × Fin n) × (Fin n × Fin n)) :
      0 ≤ x ^ 2 *
        mckayWormaldDSwitchingReverseY3CellSourceWeight D x a e.1.1 *
        mckayWormaldDSwitchingReverseY3CellSourceWeight D x a e.2.1 *
        mckayWormaldDSwitchingReverseY3CellSourceWeight D x b e.1.2 *
        mckayWormaldDSwitchingReverseY3CellSourceWeight D x b e.2.2 := by
    have h₁ : 0 ≤ x ^ 2 *
        mckayWormaldDSwitchingReverseY3CellSourceWeight D x a e.1.1 :=
      mul_nonneg (sq_nonneg x) (hweight a e.1.1)
    have h₂ : 0 ≤ (x ^ 2 *
        mckayWormaldDSwitchingReverseY3CellSourceWeight D x a e.1.1) *
        mckayWormaldDSwitchingReverseY3CellSourceWeight D x a e.2.1 :=
      mul_nonneg h₁ (hweight a e.2.1)
    have h₃ : 0 ≤ (x ^ 2 *
        mckayWormaldDSwitchingReverseY3CellSourceWeight D x a e.1.1) *
        mckayWormaldDSwitchingReverseY3CellSourceWeight D x a e.2.1 *
        mckayWormaldDSwitchingReverseY3CellSourceWeight D x b e.1.2 :=
      mul_nonneg h₂ (hweight b e.1.2)
    exact mul_nonneg h₃ (hweight b e.2.2)
  have hterm (ab : {ab : Fin n × Fin n // ab.1 ≠ ab.2})
      (e : (Fin n × Fin n) × (Fin n × Fin n)) :
      (if mckayWormaldDSwitchingReverseY3CellEndpointDoubleLinkCount D e = 0 ∧
          mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
            ab.1.1 ab.1.2 e then
        ((2 ^ mckayWormaldDSwitchingReverseY3CellSourceDoubleLinkCount
          D ab.1.1 ab.1.2 e : ℕ) : ℝ) *
          x ^ (6 - mckayWormaldDSwitchingReverseY3CellEndpointDoubleLinkCount D e -
            mckayWormaldDSwitchingReverseY3CellSourceDoubleLinkCount
              D ab.1.1 ab.1.2 e)
      else 0) ≤
        x ^ 2 *
          mckayWormaldDSwitchingReverseY3CellSourceWeight D x ab.1.1 e.1.1 *
          mckayWormaldDSwitchingReverseY3CellSourceWeight D x ab.1.1 e.2.1 *
          mckayWormaldDSwitchingReverseY3CellSourceWeight D x ab.1.2 e.1.2 *
          mckayWormaldDSwitchingReverseY3CellSourceWeight D x ab.1.2 e.2.2 := by
    by_cases h : mckayWormaldDSwitchingReverseY3CellEndpointDoubleLinkCount D e = 0 ∧
        mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
          ab.1.1 ab.1.2 e
    · have hid :=
        mckayWormaldDSwitchingReverseY3CellSourceWeight_endpoint_zero_eq
          D x ab.1.1 ab.1.2 e h.1
      simpa [h] using hid.le
    · simp [h]
      exact hproduct ab.1.1 ab.1.2 e
  have hguard :
      (∑ ab : {ab : Fin n × Fin n // ab.1 ≠ ab.2},
        ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
          if mckayWormaldDSwitchingReverseY3CellEndpointDoubleLinkCount D e = 0 ∧
              mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
                ab.1.1 ab.1.2 e then
            ((2 ^ mckayWormaldDSwitchingReverseY3CellSourceDoubleLinkCount
              D ab.1.1 ab.1.2 e : ℕ) : ℝ) *
              x ^ (6 - mckayWormaldDSwitchingReverseY3CellEndpointDoubleLinkCount D e -
                mckayWormaldDSwitchingReverseY3CellSourceDoubleLinkCount
                  D ab.1.1 ab.1.2 e)
          else 0) ≤
        ∑ ab : {ab : Fin n × Fin n // ab.1 ≠ ab.2},
          ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
            x ^ 2 *
              mckayWormaldDSwitchingReverseY3CellSourceWeight D x ab.1.1 e.1.1 *
              mckayWormaldDSwitchingReverseY3CellSourceWeight D x ab.1.1 e.2.1 *
              mckayWormaldDSwitchingReverseY3CellSourceWeight D x ab.1.2 e.1.2 *
              mckayWormaldDSwitchingReverseY3CellSourceWeight D x ab.1.2 e.2.2 := by
    apply Finset.sum_le_sum
    intro ab hab
    apply Finset.sum_le_sum
    intro e he
    exact hterm ab e
  let P : Fin n × Fin n → ℝ := fun ab =>
    ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
      x ^ 2 *
        mckayWormaldDSwitchingReverseY3CellSourceWeight D x ab.1 e.1.1 *
        mckayWormaldDSwitchingReverseY3CellSourceWeight D x ab.1 e.2.1 *
        mckayWormaldDSwitchingReverseY3CellSourceWeight D x ab.2 e.1.2 *
        mckayWormaldDSwitchingReverseY3CellSourceWeight D x ab.2 e.2.2
  have hP_nonneg (ab : Fin n × Fin n) : 0 ≤ P ab := by
    apply Finset.sum_nonneg
    intro e he
    exact hproduct ab.1 ab.2 e
  have hsub :
      (∑ ab : {ab : Fin n × Fin n // ab.1 ≠ ab.2}, P ab.1) ≤
        ∑ a : Fin n, ∑ b : Fin n, P (a, b) := by
    let s : Finset (Fin n × Fin n) :=
      (Finset.univ : Finset (Fin n × Fin n)).filter (fun ab => ab.1 ≠ ab.2)
    have heq :
        (∑ ab : {ab : Fin n × Fin n // ab.1 ≠ ab.2}, P ab.1) =
          Finset.sum s P := by
      symm
      exact Finset.sum_subtype s (by
        intro ab
        simp [s]) P
    rw [heq]
    have hle :
        Finset.sum s P ≤ ∑ ab : Fin n × Fin n, P ab := by
      have hs : s ⊆ (Finset.univ : Finset (Fin n × Fin n)) := by
        intro ab hab
        simp
      apply Finset.sum_le_sum_of_subset_of_nonneg hs
      intro ab hab hnot
      exact hP_nonneg ab
    simpa only [Fintype.sum_prod_type] using hle
  have hscale :
      (∑ a : Fin n, ∑ b : Fin n, P (a, b)) =
        x ^ 2 *
          (∑ a : Fin n, ∑ b : Fin n, ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
            mckayWormaldDSwitchingReverseY3CellSourceWeight D x a e.1.1 *
              mckayWormaldDSwitchingReverseY3CellSourceWeight D x a e.2.1 *
              mckayWormaldDSwitchingReverseY3CellSourceWeight D x b e.1.2 *
              mckayWormaldDSwitchingReverseY3CellSourceWeight D x b e.2.2) := by
    dsimp [P]
    calc
      _ = ∑ a : Fin n, ∑ b : Fin n, x ^ 2 *
          (∑ e : (Fin n × Fin n) × (Fin n × Fin n),
            mckayWormaldDSwitchingReverseY3CellSourceWeight D x a e.1.1 *
              mckayWormaldDSwitchingReverseY3CellSourceWeight D x a e.2.1 *
              mckayWormaldDSwitchingReverseY3CellSourceWeight D x b e.1.2 *
              mckayWormaldDSwitchingReverseY3CellSourceWeight D x b e.2.2) := by
        apply Finset.sum_congr rfl
        intro a ha
        apply Finset.sum_congr rfl
        intro b hb
        rw [Finset.mul_sum]
        simp [mul_assoc]
      _ = _ := by
        calc
          _ = ∑ a : Fin n, x ^ 2 *
              (∑ b : Fin n, ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
                mckayWormaldDSwitchingReverseY3CellSourceWeight D x a e.1.1 *
                  mckayWormaldDSwitchingReverseY3CellSourceWeight D x a e.2.1 *
                  mckayWormaldDSwitchingReverseY3CellSourceWeight D x b e.1.2 *
                  mckayWormaldDSwitchingReverseY3CellSourceWeight D x b e.2.2) := by
            apply Finset.sum_congr rfl
            intro a ha
            rw [Finset.mul_sum]
          _ = _ := by
            rw [← Finset.mul_sum]
  calc
    _ ≤ ∑ ab : {ab : Fin n × Fin n // ab.1 ≠ ab.2}, P ab.1 := hguard
    _ ≤ ∑ a : Fin n, ∑ b : Fin n, P (a, b) := hsub
    _ = x ^ 2 *
        (∑ a : Fin n, ∑ b : Fin n, ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
          mckayWormaldDSwitchingReverseY3CellSourceWeight D x a e.1.1 *
            mckayWormaldDSwitchingReverseY3CellSourceWeight D x a e.2.1 *
            mckayWormaldDSwitchingReverseY3CellSourceWeight D x b e.1.2 *
            mckayWormaldDSwitchingReverseY3CellSourceWeight D x b e.2.2) := hscale
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mckayWormaldDSwitchingReverseY3CellSourceWeight_endpointAggregate_le D x hx hdeg)
      (sq_nonneg x)

/-- The `r = 0` endpoint stratum of the source-cell main-term aggregate is at most
`(Γ/M)² · (n · (n Γ/M + 2g)²)²`. -/
theorem mckayWormaldDSwitchingReverseY3CleanCellMainTermAggregate_endpoint_zero_le_sourceMoment
    {n d Gamma g : ℕ} (D : SimpleGraph (Fin n))
    (hM : 0 < (∑ _v : Fin n, d) / 2)
    (hGamma : mckayWormaldDegreeMaximum (fun _ : Fin n => d) ^ 2 ≤ Gamma)
    (hmass :
      ∀ (a b : Fin n) (e : (Fin n × Fin n) × (Fin n × Fin n)),
        mckayWormaldDSwitchingReverseY3CellSixCellsDistinct a b e →
          2 * (2 * D.edgeFinset.card + Gamma +
            (mckayWormaldDSwitchingReverseY3CellResidualCarrier D a b e).edgeFinset.card) ≤
            (∑ _v : Fin n, d) / 2)
    (hdeg : ∀ v : Fin n, D.degree v ≤ g) :
    mckayWormaldDSwitchingReverseY3CleanCellMainTermAggregateByEndpointDoubleLinkCount
        (d := d) D (0 : Fin 3) ≤
      ((Gamma : ℝ) / (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ)) ^ 2 *
        ((n : ℝ) *
          ((n : ℝ) * ((Gamma : ℝ) / (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ)) +
            2 * (g : ℝ)) ^ 2) ^ 2 := by
  have hMreal : (0 : ℝ) < (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ) := by
    exact_mod_cast hM
  have hx : 0 ≤ (Gamma : ℝ) / (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ) := by
    exact div_nonneg (by positivity) (le_of_lt hMreal)
  have hgeo :=
    mckayWormaldDSwitchingReverseY3CleanCellMainTermAggregateByEndpointDoubleLinkCount_le_geometric
      (d := d) D (0 : Fin 3) hM hGamma hmass
  have hsource :=
    mckayWormaldDSwitchingReverseY3CellSourceWeight_endpoint_zero_guard_le
      D ((Gamma : ℝ) / (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ)) hx hdeg
  exact hgeo.trans hsource

/-- The `r = 1` endpoint stratum of the source-cell main-term aggregate is at most
`4 |E(D)| · (Γ/M) · (n Γ/M + 2g)⁴`. -/
theorem mckayWormaldDSwitchingReverseY3CleanCellMainTermAggregate_endpoint_one_le_sourceMoment
    {n d Gamma g : ℕ} (D : SimpleGraph (Fin n))
    (hM : 0 < (∑ _v : Fin n, d) / 2)
    (hGamma : mckayWormaldDegreeMaximum (fun _ : Fin n => d) ^ 2 ≤ Gamma)
    (hmass :
      ∀ (a b : Fin n) (e : (Fin n × Fin n) × (Fin n × Fin n)),
        mckayWormaldDSwitchingReverseY3CellSixCellsDistinct a b e →
          2 * (2 * D.edgeFinset.card + Gamma +
            (mckayWormaldDSwitchingReverseY3CellResidualCarrier D a b e).edgeFinset.card) ≤
            (∑ _v : Fin n, d) / 2)
    (hdeg : ∀ v : Fin n, D.degree v ≤ g) :
    mckayWormaldDSwitchingReverseY3CleanCellMainTermAggregateByEndpointDoubleLinkCount
        (d := d) D (1 : Fin 3) ≤
      4 * (D.edgeFinset.card : ℝ) *
          ((Gamma : ℝ) / (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ)) *
        ((n : ℝ) * ((Gamma : ℝ) / (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ)) +
          2 * (g : ℝ)) ^ 4 := by
  have hMreal : (0 : ℝ) < (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ) := by
    exact_mod_cast hM
  have hx : 0 ≤ (Gamma : ℝ) / (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ) := by
    exact div_nonneg (by positivity) (le_of_lt hMreal)
  have hgeo :=
    mckayWormaldDSwitchingReverseY3CleanCellMainTermAggregateByEndpointDoubleLinkCount_le_geometric
      (d := d) D (1 : Fin 3) hM hGamma hmass
  have hsource :=
    mckayWormaldDSwitchingReverseY3CellSourceWeight_endpoint_one_guard_le
      D ((Gamma : ℝ) / (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ)) hx hdeg
  exact hgeo.trans hsource

/-- The `r = 2` endpoint stratum of the source-cell main-term aggregate is at most
`2 |E(D)| · (n Γ/M + 2g)⁴`. -/
theorem mckayWormaldDSwitchingReverseY3CleanCellMainTermAggregate_endpoint_two_le_sourceMoment
    {n d Gamma g : ℕ} (D : SimpleGraph (Fin n))
    (hM : 0 < (∑ _v : Fin n, d) / 2)
    (hGamma : mckayWormaldDegreeMaximum (fun _ : Fin n => d) ^ 2 ≤ Gamma)
    (hmass :
      ∀ (a b : Fin n) (e : (Fin n × Fin n) × (Fin n × Fin n)),
        mckayWormaldDSwitchingReverseY3CellSixCellsDistinct a b e →
          2 * (2 * D.edgeFinset.card + Gamma +
            (mckayWormaldDSwitchingReverseY3CellResidualCarrier D a b e).edgeFinset.card) ≤
            (∑ _v : Fin n, d) / 2)
    (hdeg : ∀ v : Fin n, D.degree v ≤ g) :
    mckayWormaldDSwitchingReverseY3CleanCellMainTermAggregateByEndpointDoubleLinkCount
        (d := d) D (2 : Fin 3) ≤
      2 * (D.edgeFinset.card : ℝ) *
        ((n : ℝ) * ((Gamma : ℝ) / (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ)) +
          2 * (g : ℝ)) ^ 4 := by
  have hMreal : (0 : ℝ) < (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ) := by
    exact_mod_cast hM
  have hx : 0 ≤ (Gamma : ℝ) / (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ) := by
    exact div_nonneg (by positivity) (le_of_lt hMreal)
  have hgeo :=
    mckayWormaldDSwitchingReverseY3CleanCellMainTermAggregateByEndpointDoubleLinkCount_le_geometric
      (d := d) D (2 : Fin 3) hM hGamma hmass
  have hsource :=
    mckayWormaldDSwitchingReverseY3CellSourceWeight_endpoint_two_guard_le
      D ((Gamma : ℝ) / (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ)) hx hdeg
  exact hgeo.trans hsource

/-- The source-cell main-term aggregate is at most the sum of the three endpoint-stratum
bounds (`r = 0, 1, 2`). -/
theorem mckayWormaldDSwitchingReverseY3CleanCellMainTermAggregate_le_endpointSourceMoments
    {n d Gamma g : ℕ} (D : SimpleGraph (Fin n))
    (hM : 0 < (∑ _v : Fin n, d) / 2)
    (hGamma : mckayWormaldDegreeMaximum (fun _ : Fin n => d) ^ 2 ≤ Gamma)
    (hmass :
      ∀ (a b : Fin n) (e : (Fin n × Fin n) × (Fin n × Fin n)),
        mckayWormaldDSwitchingReverseY3CellSixCellsDistinct a b e →
          2 * (2 * D.edgeFinset.card + Gamma +
            (mckayWormaldDSwitchingReverseY3CellResidualCarrier D a b e).edgeFinset.card) ≤
            (∑ _v : Fin n, d) / 2)
    (hdeg : ∀ v : Fin n, D.degree v ≤ g) :
    mckayWormaldDSwitchingReverseY3CleanCellMainTermAggregate (d := d) D ≤
      ((Gamma : ℝ) / (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ)) ^ 2 *
          ((n : ℝ) *
            ((n : ℝ) * ((Gamma : ℝ) / (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ)) +
              2 * (g : ℝ)) ^ 2) ^ 2 +
        (4 * (D.edgeFinset.card : ℝ) *
            ((Gamma : ℝ) / (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ)) *
            ((n : ℝ) * ((Gamma : ℝ) / (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ)) +
              2 * (g : ℝ)) ^ 4 +
          2 * (D.edgeFinset.card : ℝ) *
            ((n : ℝ) * ((Gamma : ℝ) / (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ)) +
              2 * (g : ℝ)) ^ 4) := by
  have hzero :=
    mckayWormaldDSwitchingReverseY3CleanCellMainTermAggregate_endpoint_zero_le_sourceMoment
      D hM hGamma hmass hdeg
  have hone :=
    mckayWormaldDSwitchingReverseY3CleanCellMainTermAggregate_endpoint_one_le_sourceMoment
      D hM hGamma hmass hdeg
  have htwo :=
    mckayWormaldDSwitchingReverseY3CleanCellMainTermAggregate_endpoint_two_le_sourceMoment
      D hM hGamma hmass hdeg
  rw [mckayWormaldDSwitchingReverseY3CleanCellMainTermAggregate_eq_endpointDoubleLinkCount_sum]
  simpa only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, zero_add, add_zero] using
    add_le_add hzero (add_le_add hone htwo)

/-- Exact finite-fibre reindexing of the two labelled same-cell pairs. -/
theorem mckayWormaldDSwitchingReverseY3InitialChoice_sum_eq_sourceCell_sum_mul_portCard
    {n d : ℕ}
    (f : mckayWormaldDSwitchingReverseInitialChoice n d → ℝ)
    (g : Fin n × Fin n → ℝ)
    (hf : ∀ z, f z = g (z.1.1, z.2.1)) :
    (∑ z : {z : mckayWormaldDSwitchingReverseInitialChoice n d //
        z.1.1 ≠ z.2.1}, f z.1) =
      ((d * (d - 1) : ℕ) : ℝ) ^ 2 *
        ∑ ab : {ab : Fin n × Fin n // ab.1 ≠ ab.2}, g ab.1 := by
  let A := mckayWormaldDSwitchingOrderedSameCellPair n d
  let OP := mckayWormaldDSwitchingOrderedPortPair d
  let Z := {z : A × A // z.1.1 ≠ z.2.1}
  let B := {ab : Fin n × Fin n // ab.1 ≠ ab.2}
  let e : Z ≃ Σ ab : B, OP × OP :=
    { toFun := fun z =>
        let a : Fin n := z.1.1.1
        let b : Fin n := z.1.2.1
        let u : OP := z.1.1.2
        let v : OP := z.1.2.2
        ⟨⟨(a, b), z.2⟩, (u, v)⟩
      invFun := fun y =>
        let ab : Fin n × Fin n := y.1.1
        ⟨((ab.1, y.2.1), (ab.2, y.2.2)), y.1.2⟩
      left_inv := by
        intro z
        apply Subtype.ext
        rfl
      right_inv := by
        intro y
        cases y
        rfl }
  have heval : ∀ z : Z, f z.1 = g (e z).1.1 := by
    intro z
    simpa [e] using hf z.1
  have hop : Fintype.card OP = d * (d - 1) := by
    dsimp [OP]
    exact mckayWormaldDSwitchingOrderedPortPair_card d
  have hop' : (Finset.univ : Finset OP).card = d * (d - 1) := by
    rw [Finset.card_univ, hop]
  change (∑ z : Z, f z.1) =
    ((d * (d - 1) : ℕ) : ℝ) ^ 2 * ∑ ab : B, g ab.1
  rw [Fintype.sum_equiv e (fun z : Z => f z.1)
    (fun y : Σ ab : B, OP × OP => g y.1.1) heval]
  rw [Fintype.sum_sigma]
  simp_rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  rw [hop']
  calc
    ((d * (d - 1) : ℕ) : ℝ) *
        ∑ x : B, ((d * (d - 1) : ℕ) : ℝ) * g x.1 =
        ((d * (d - 1) : ℕ) : ℝ) *
          (((d * (d - 1) : ℕ) : ℝ) * ∑ x : B, g x.1) := by
      rw [← Finset.mul_sum]
    _ = ((d * (d - 1) : ℕ) : ℝ) ^ 2 * ∑ x : B, g x.1 := by
      ring

/-- The initial-choice main-term aggregate is exactly the source-cell aggregate times
the two ordered port-pair multiplicities. -/
theorem mckayWormaldDSwitchingReverseY3CleanCarrierMainTermAggregate_eq_cellAggregate_mul_portCard
    {n d : ℕ} (D : SimpleGraph (Fin n)) :
    mckayWormaldDSwitchingReverseY3CleanCarrierMainTermAggregate (d := d) D =
      ((d * (d - 1) : ℕ) : ℝ) ^ 2 *
        mckayWormaldDSwitchingReverseY3CleanCellMainTermAggregate (d := d) D := by
  let f : mckayWormaldDSwitchingReverseInitialChoice n d → ℝ := fun z =>
    ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
      if mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
          z.1.1 z.2.1 e then
        ((2 ^ mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount D z e : ℕ) : ℝ) *
          (if 0 < Fintype.card
              (mckayWormaldCleanResidualGraphWithPrescribedGraph
                (d := d) D
                (mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier D z e)) then
            mckayWormaldGraphClassRatioMainTerm
              (mckayWormaldDoubleProfileMultigraph D)
              (mckayWormaldSimpleGraphMultigraph
                (mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier D z e))
              (fun _ : Fin n => d)
          else 0)
      else 0
  let g : Fin n × Fin n → ℝ := fun ab =>
    ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
      if mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
          ab.1 ab.2 e then
        ((2 ^ mckayWormaldDSwitchingReverseY3CellSourceDoubleLinkCount
          D ab.1 ab.2 e : ℕ) : ℝ) *
          (if 0 < Fintype.card
              (mckayWormaldCleanResidualGraphWithPrescribedGraph
                (d := d) D
                (mckayWormaldDSwitchingReverseY3CellResidualCarrier
                  D ab.1 ab.2 e)) then
            mckayWormaldGraphClassRatioMainTerm
              (mckayWormaldDoubleProfileMultigraph D)
              (mckayWormaldSimpleGraphMultigraph
                (mckayWormaldDSwitchingReverseY3CellResidualCarrier
                  D ab.1 ab.2 e))
              (fun _ : Fin n => d)
          else 0)
      else 0
  have hf : ∀ z, f z = g (z.1.1, z.2.1) := by
    intro z
    dsimp [f, g]
    rfl
  change (∑ z : {z : mckayWormaldDSwitchingReverseInitialChoice n d //
      z.1.1 ≠ z.2.1}, f z.1) =
    ((d * (d - 1) : ℕ) : ℝ) ^ 2 *
      mckayWormaldDSwitchingReverseY3CleanCellMainTermAggregate (d := d) D
  rw [mckayWormaldDSwitchingReverseY3InitialChoice_sum_eq_sourceCell_sum_mul_portCard
    f g hf]
  rfl

/-- The clean `Y₃` main-term aggregate over initial choices is at most `(d (d - 1))²` times the
three-stratum source-cell bound; the factor counts the two labelled port pairs. -/
theorem mckayWormaldDSwitchingReverseY3CleanCarrierMainTermAggregate_le_endpointSourceMoments
    {n d Gamma g : ℕ} (D : SimpleGraph (Fin n))
    (hM : 0 < (∑ _v : Fin n, d) / 2)
    (hGamma : mckayWormaldDegreeMaximum (fun _ : Fin n => d) ^ 2 ≤ Gamma)
    (hmass :
      ∀ (a b : Fin n) (e : (Fin n × Fin n) × (Fin n × Fin n)),
        mckayWormaldDSwitchingReverseY3CellSixCellsDistinct a b e →
          2 * (2 * D.edgeFinset.card + Gamma +
            (mckayWormaldDSwitchingReverseY3CellResidualCarrier D a b e).edgeFinset.card) ≤
            (∑ _v : Fin n, d) / 2)
    (hdeg : ∀ v : Fin n, D.degree v ≤ g) :
    mckayWormaldDSwitchingReverseY3CleanCarrierMainTermAggregate (d := d) D ≤
      ((d * (d - 1) : ℕ) : ℝ) ^ 2 *
        ((((Gamma : ℝ) / (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ)) ^ 2 *
            ((n : ℝ) *
              ((n : ℝ) * ((Gamma : ℝ) / (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ)) +
                2 * (g : ℝ)) ^ 2) ^ 2) +
          (4 * (D.edgeFinset.card : ℝ) *
              ((Gamma : ℝ) / (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ)) *
              ((n : ℝ) *
                  ((Gamma : ℝ) / (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ)) +
                2 * (g : ℝ)) ^ 4 +
            2 * (D.edgeFinset.card : ℝ) *
              ((n : ℝ) *
                  ((Gamma : ℝ) / (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ)) +
                2 * (g : ℝ)) ^ 4)) := by
  rw [mckayWormaldDSwitchingReverseY3CleanCarrierMainTermAggregate_eq_cellAggregate_mul_portCard]
  exact mul_le_mul_of_nonneg_left
    (mckayWormaldDSwitchingReverseY3CleanCellMainTermAggregate_le_endpointSourceMoments
      D hM hGamma hmass hdeg)
    (by positivity)

/-- The class-fiber bound divided by the number of clean residual graphs: the colored clean
class fiber over that number is at most `(d-2)!² · d!^(n-2)` times the prescribed-carrier
aggregate over the same number. -/
theorem mckayWormaldDSwitchingReverseY3CleanOverlap_fixedD_classFiber_conditional_le_prescribedCarrierConditionalAggregate
    {n d : ℕ} {i : mckayWormaldClassIndex n d} (D : SimpleGraph (Fin n))
    (hiell : (i.1.1 : ℕ) = 0)
    (hidouble : (i.2.1.1 : ℕ) = D.edgeFinset.card)
    (hit : (i.2.2.1 : ℕ) = 0)
    (hcard : 0 < Fintype.card (mckayWormaldCleanResidualGraph (d := d) D)) :
    let A : ℕ :=
      (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        ∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S.1,
          Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY3CleanOverlap (p.1.1.1.1) z}) *
        2 ^ D.edgeFinset.card
    let C : ℕ :=
      ∑ z : {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          z.1.1 ≠ z.2.1},
        ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
      if mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
          z.1.1.1 z.1.2.1 e then
            2 ^ mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount D z.1 e *
              Fintype.card
                (mckayWormaldCleanResidualGraphWithPrescribedGraph
                  (d := d) D
                  (mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier D z.1 e))
          else 0
    let K : ℕ := (d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2)
    ((A : ℝ) / (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ)) ≤
      (((K * C : ℕ) : ℝ) /
        (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ)) := by
  dsimp only
  apply div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast
    (mckayWormaldDSwitchingReverseY3CleanOverlap_fixedD_classFiber_card_mul_colorFactor_le_prescribedCarrierAggregate
      D hiell hidouble hit)

/-- Fixed-`D` clean `Y₃` bound with relative errors. If each prescribed-carrier probability is
the graph-class main term times `1 + r z e` with `|r z e| ≤ B` (the fixed-`D` relative error of
Lemma 3.4), then the colored clean class fiber divided by the number of clean residual graphs is
at most `(d-2)!² · d!^(n-2)` times the main-term aggregate times `1 + R`, for some `|R| ≤ B`. -/
theorem mckayWormaldDSwitchingReverseY3CleanOverlap_fixedD_classFiber_conditional_le_mainTermAggregate_of_relativeError
    {n d : ℕ} {i : mckayWormaldClassIndex n d} (D : SimpleGraph (Fin n))
    (hiell : (i.1.1 : ℕ) = 0)
    (hidouble : (i.2.1.1 : ℕ) = D.edgeFinset.card)
    (hit : (i.2.2.1 : ℕ) = 0)
    (hcard : 0 < Fintype.card (mckayWormaldCleanResidualGraph (d := d) D))
    (r : {z : mckayWormaldDSwitchingReverseInitialChoice n d // z.1.1 ≠ z.2.1} →
      ((Fin n × Fin n) × (Fin n × Fin n)) → ℝ)
    (hr : ∀ z e,
      ((Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
          (mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier D z.1 e)) : ℝ) /
        (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ)) =
        (if 0 < Fintype.card
          (mckayWormaldCleanResidualGraphWithPrescribedGraph
            (d := d) D
            (mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier D z.1 e)) then
          mckayWormaldGraphClassRatioMainTerm
            (mckayWormaldDoubleProfileMultigraph D)
            (mckayWormaldSimpleGraphMultigraph
              (mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier D z.1 e))
            (fun _ : Fin n => d) * (1 + r z e)
        else 0))
    (B : ℝ)
    (hrBound : ∀ z e, |r z e| ≤ B)
    (hB : 0 ≤ B) :
    ∃ R : ℝ,
      ((mckayWormaldDSwitchingReverseY3CleanClassFiberCardMulColorFactor i D : ℝ) /
        (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ)) ≤
        (((d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2) : ℕ) : ℝ) *
          mckayWormaldDSwitchingReverseY3CleanCarrierMainTermAggregate (d := d) D * (1 + R) ∧
      |R| ≤ B := by
  have hcond :=
    mckayWormaldDSwitchingReverseY3CleanOverlap_fixedD_classFiber_conditional_le_prescribedCarrierConditionalAggregate
      D hiell hidouble hit hcard
  dsimp only at hcond
  change
    ((mckayWormaldDSwitchingReverseY3CleanClassFiberCardMulColorFactor i D : ℝ) /
        (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ)) ≤
      (((((d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2)) *
        mckayWormaldDSwitchingReverseY3CleanCarrierCardAggregate (d := d) D : ℕ) : ℝ) /
        (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ)) at hcond
  rcases
      mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier_fixedD_aggregate_exists_relativeError
        D (fun _ => 1)
        (fun z e =>
          mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
            z.1.1.1 z.1.2.1 e)
        hcard r hr B hrBound hB with
    ⟨R, hR, hRbound⟩
  refine ⟨R, ?_, hRbound⟩
  have hcast :
      (mckayWormaldDSwitchingReverseY3CleanCarrierCardAggregate (d := d) D : ℝ) =
        mckayWormaldDSwitchingReverseY3CleanCarrierCardRealAggregate (d := d) D := by
    simp only [mckayWormaldDSwitchingReverseY3CleanCarrierCardAggregate,
      mckayWormaldDSwitchingReverseY3CleanCarrierCardRealAggregate, Nat.cast_sum,
      Nat.cast_ite, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_zero]
  have hRcard :
      ((mckayWormaldDSwitchingReverseY3CleanCarrierCardAggregate (d := d) D : ℝ) /
        (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ)) =
        mckayWormaldDSwitchingReverseY3CleanCarrierMainTermAggregate (d := d) D * (1 + R) := by
    rw [hcast]
    simpa only [mckayWormaldDSwitchingReverseY3CleanCarrierCardRealAggregate,
      mckayWormaldDSwitchingReverseY3CleanCarrierMainTermAggregate, Nat.cast_one,
      Nat.cast_pow, Nat.cast_ofNat, one_mul] using hR
  have hcond' :
      ((mckayWormaldDSwitchingReverseY3CleanClassFiberCardMulColorFactor i D : ℝ) /
        (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ)) ≤
        (((d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2) : ℕ) : ℝ) *
          ((mckayWormaldDSwitchingReverseY3CleanCarrierCardAggregate (d := d) D : ℝ) /
            (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ)) := by
    calc
      _ ≤ (((((d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2)) *
          mckayWormaldDSwitchingReverseY3CleanCarrierCardAggregate (d := d) D : ℕ) : ℝ) /
            (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ)) := hcond
      _ = _ := by
        rw [Nat.cast_mul]
        ring
  calc
    _ ≤ (((d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2) : ℕ) : ℝ) *
        ((mckayWormaldDSwitchingReverseY3CleanCarrierCardAggregate (d := d) D : ℝ) /
          (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ)) := hcond'
    _ = (((d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2) : ℕ) : ℝ) *
        mckayWormaldDSwitchingReverseY3CleanCarrierMainTermAggregate (d := d) D * (1 + R) := by
      rw [hRcard]
      ring

/-- Fixed-`D` clean `Y₃` source-moment bound: under `|r z e| ≤ B` and the mass and degree
conditions, the colored clean class fiber divided by the number of clean residual graphs is at
most `(d-2)!² · d!^(n-2) · Q · (1 + R)` with `|R| ≤ B`, where `Q` is `(d (d - 1))²` times the
three-stratum endpoint source moment. -/
theorem mckayWormaldDSwitchingReverseY3CleanOverlap_fixedD_classFiber_conditional_le_endpointSourceMoments_of_relativeError
    {n d Gamma g : ℕ} {i : mckayWormaldClassIndex n d} (D : SimpleGraph (Fin n))
    (hiell : (i.1.1 : ℕ) = 0)
    (hidouble : (i.2.1.1 : ℕ) = D.edgeFinset.card)
    (hit : (i.2.2.1 : ℕ) = 0)
    (hcard : 0 < Fintype.card (mckayWormaldCleanResidualGraph (d := d) D))
    (r : {z : mckayWormaldDSwitchingReverseInitialChoice n d // z.1.1 ≠ z.2.1} →
      ((Fin n × Fin n) × (Fin n × Fin n)) → ℝ)
    (hr : ∀ z e,
      ((Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
          (mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier D z.1 e)) : ℝ) /
        (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ)) =
        (if 0 < Fintype.card
          (mckayWormaldCleanResidualGraphWithPrescribedGraph
            (d := d) D
            (mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier D z.1 e)) then
          mckayWormaldGraphClassRatioMainTerm
            (mckayWormaldDoubleProfileMultigraph D)
            (mckayWormaldSimpleGraphMultigraph
              (mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier D z.1 e))
            (fun _ : Fin n => d) * (1 + r z e)
        else 0))
    (B : ℝ)
    (hrBound : ∀ z e, |r z e| ≤ B)
    (hB : 0 ≤ B)
    (hM : 0 < (∑ _v : Fin n, d) / 2)
    (hGamma : mckayWormaldDegreeMaximum (fun _ : Fin n => d) ^ 2 ≤ Gamma)
    (hmass :
      ∀ (a b : Fin n) (e : (Fin n × Fin n) × (Fin n × Fin n)),
        mckayWormaldDSwitchingReverseY3CellSixCellsDistinct a b e →
          2 * (2 * D.edgeFinset.card + Gamma +
            (mckayWormaldDSwitchingReverseY3CellResidualCarrier D a b e).edgeFinset.card) ≤
            (∑ _v : Fin n, d) / 2)
    (hdeg : ∀ v : Fin n, D.degree v ≤ g) :
    let Q : ℝ :=
      ((d * (d - 1) : ℕ) : ℝ) ^ 2 *
        ((((Gamma : ℝ) / (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ)) ^ 2 *
            ((n : ℝ) *
              ((n : ℝ) * ((Gamma : ℝ) / (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ)) +
                2 * (g : ℝ)) ^ 2) ^ 2) +
          (4 * (D.edgeFinset.card : ℝ) *
              ((Gamma : ℝ) / (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ)) *
              ((n : ℝ) * ((Gamma : ℝ) / (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ)) +
                2 * (g : ℝ)) ^ 4 +
            2 * (D.edgeFinset.card : ℝ) *
              ((n : ℝ) * ((Gamma : ℝ) / (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ)) +
                2 * (g : ℝ)) ^ 4))
    ∃ R : ℝ,
      ((mckayWormaldDSwitchingReverseY3CleanClassFiberCardMulColorFactor i D : ℝ) /
        (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ)) ≤
        (((d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2) : ℕ) : ℝ) * Q * (1 + R) ∧
      |R| ≤ B := by
  dsimp only
  rcases
      mckayWormaldDSwitchingReverseY3CleanOverlap_fixedD_classFiber_conditional_le_mainTermAggregate_of_relativeError
        D hiell hidouble hit hcard r hr B hrBound hB with
    ⟨R, hmain, hRbound⟩
  have hcarrier :=
    mckayWormaldDSwitchingReverseY3CleanCarrierMainTermAggregate_le_endpointSourceMoments
      D hM hGamma hmass hdeg
  have hcarrier_nonneg :
      0 ≤ mckayWormaldDSwitchingReverseY3CleanCarrierMainTermAggregate (d := d) D := by
    unfold mckayWormaldDSwitchingReverseY3CleanCarrierMainTermAggregate
    apply Finset.sum_nonneg
    intro z hz
    apply Finset.sum_nonneg
    intro e he
    by_cases hguard :
        mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
          z.1.1.1 z.1.2.1 e
    · simp only [hguard, ↓reduceIte]
      by_cases hpositive :
          0 < Fintype.card
            (mckayWormaldCleanResidualGraphWithPrescribedGraph
              (d := d) D
              (mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier D z.1 e))
      · simp only [hpositive, ↓reduceIte]
        exact mul_nonneg (by positivity)
          (mckayWormaldGraphClassRatioMainTerm_doubleProfile_simpleGraph_nonneg
            D (mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier D z.1 e)
            (mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier_disjoint D z.1 e))
      · simp [hpositive]
    · simp [hguard]
  have hleft :
      0 ≤
        ((mckayWormaldDSwitchingReverseY3CleanClassFiberCardMulColorFactor i D : ℝ) /
          (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ)) := by
    positivity
  have hcoefficient :
      0 ≤ (((d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2) : ℕ) : ℝ) *
        mckayWormaldDSwitchingReverseY3CleanCarrierMainTermAggregate (d := d) D :=
    mul_nonneg (by positivity) hcarrier_nonneg
  by_cases hcoefficient_zero :
      (((d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2) : ℕ) : ℝ) *
        mckayWormaldDSwitchingReverseY3CleanCarrierMainTermAggregate (d := d) D = 0
  · refine ⟨0, ?_, ?_⟩
    · have hleft_zero :
          ((mckayWormaldDSwitchingReverseY3CleanClassFiberCardMulColorFactor i D : ℝ) /
            (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ)) = 0 := by
        apply le_antisymm
        · calc
            ((mckayWormaldDSwitchingReverseY3CleanClassFiberCardMulColorFactor i D : ℝ) /
                (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ)) ≤
                (((d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2) : ℕ) : ℝ) *
                  mckayWormaldDSwitchingReverseY3CleanCarrierMainTermAggregate (d := d) D *
                    (1 + R) := hmain
            _ = 0 := by rw [hcoefficient_zero]; simp
        · exact hleft
      rw [hleft_zero]
      positivity
    · simp only [abs_zero]
      exact hB
  · have hcoefficient_pos :
        0 < (((d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2) : ℕ) : ℝ) *
          mckayWormaldDSwitchingReverseY3CleanCarrierMainTermAggregate (d := d) D := by
      rcases lt_or_eq_of_le hcoefficient with hpos | heq
      · exact hpos
      · exact False.elim (hcoefficient_zero heq.symm)
    have hfactor : 0 ≤ 1 + R := by
      by_contra hnot
      have hnegative : 1 + R < 0 := lt_of_not_ge hnot
      have hproduct_negative :
          (((d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2) : ℕ) : ℝ) *
              mckayWormaldDSwitchingReverseY3CleanCarrierMainTermAggregate (d := d) D *
            (1 + R) < 0 :=
        mul_neg_of_pos_of_neg hcoefficient_pos hnegative
      linarith
    refine ⟨R, ?_, hRbound⟩
    calc
      _ ≤ (((d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2) : ℕ) : ℝ) *
          mckayWormaldDSwitchingReverseY3CleanCarrierMainTermAggregate (d := d) D * (1 + R) :=
        hmain
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hcarrier (by positivity)) hfactor

set_option linter.constructorNameAsVariable false in
/-- Lift of a fixed-`D` estimate through the exact class partition: if every `D` with the
class's double-edge count satisfies the fixed-`D` bound with moment `Q D` and error at most `B`,
the number of clean `Y₃` initial choices summed over the configuration class is at most
`(d-2)!² · d!^(n-2) / d!^n · ∑_D |fiber D| · Q D · (1 + R)` with `|R| ≤ B`. The factor
`cleanCard / 2^|D| = doubleLinkFiberCard / d!^n` is the finite colour normalization which lets
the resulting `D`-sum use the class fibre as its weight. -/
theorem mckayWormaldDSwitchingReverseY3CleanOverlap_classAggregate_lift_fixedD
    {n d : ℕ} {i : mckayWormaldClassIndex n d}
    (hiell : (i.1.1 : ℕ) = 0)
    (hit : (i.2.2.1 : ℕ) = 0)
    (Q : SimpleGraph (Fin n) → ℝ)
    (hQ : ∀ D, 0 ≤ Q D)
    (B : ℝ)
    (hB : 0 ≤ B)
    (hfixed : ∀ (D : SimpleGraph (Fin n)),
      (i.2.1.1 : ℕ) = D.edgeFinset.card →
      0 < Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) →
      ∃ R : ℝ,
        ((mckayWormaldDSwitchingReverseY3CleanClassFiberCardMulColorFactor i D : ℝ) /
          (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ)) ≤
          (((d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2) : ℕ) : ℝ) *
            Q D * (1 + R) ∧
        |R| ≤ B) :
    ∃ R : ℝ,
      ((∑ q : mckayWormaldConfigurationClass i,
        Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY3CleanOverlap q.1.1 z}) : ℝ) ≤
        ((((d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2) : ℕ) : ℝ) /
          ((Nat.factorial d) ^ n : ℕ) : ℝ) *
          (∑ D : SimpleGraph (Fin n),
            (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) * Q D) *
          (1 + R) ∧
      |R| ≤ B := by
  let F : SimpleGraph (Fin n) → ℕ := fun D =>
    ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
      ∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S.1,
        Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY3CleanOverlap (p.1.1.1.1) z}
  let K : ℕ := (d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2)
  let P : ℕ := (Nat.factorial d) ^ n
  have hsumS (D : SimpleGraph (Fin n)) :
      (∑ S : SimpleGraph (Fin n),
        ∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
          Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY3CleanOverlap p.1.1.1.1 z}) =
        (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
          ∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S.1,
            Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY3CleanOverlap p.1.1.1.1 z}) := by
    let e :
        (Σ S : SimpleGraph (Fin n),
          mckayWormaldDoubleLinkSingleLinkFiber i D S) ≃
          (Σ S : mckayWormaldCleanResidualGraph (d := d) D,
            mckayWormaldDoubleLinkSingleLinkFiber i D S.1) := by
      let toFun :
          (Σ S : SimpleGraph (Fin n),
            mckayWormaldDoubleLinkSingleLinkFiber i D S) →
            (Σ S : mckayWormaldCleanResidualGraph (d := d) D,
              mckayWormaldDoubleLinkSingleLinkFiber i D S.1) :=
        fun z =>
          ⟨⟨z.1,
              mckayWormaldDoubleLinkSingleLinkFiber_disjoint i D z.1 z.2,
              fun v =>
                mckayWormaldDoubleLinkSingleLinkFiber_degree_profile
                  i D z.1 hiell hit z.2 v⟩,
            z.2⟩
      let invFun :
          (Σ S : mckayWormaldCleanResidualGraph (d := d) D,
            mckayWormaldDoubleLinkSingleLinkFiber i D S.1) →
            (Σ S : SimpleGraph (Fin n),
              mckayWormaldDoubleLinkSingleLinkFiber i D S) :=
        fun z => ⟨z.1.1, z.2⟩
      refine
        { toFun := toFun
          invFun := invFun
          left_inv := ?_
          right_inv := ?_ }
      · intro z
        cases z
        rfl
      · intro z
        cases z
        rfl
    let a :
        (Σ S : SimpleGraph (Fin n),
          mckayWormaldDoubleLinkSingleLinkFiber i D S) → ℕ :=
      fun z => Fintype.card {u : mckayWormaldDSwitchingReverseInitialChoice n d //
        mckayWormaldDSwitchingReverseY3CleanOverlap z.2.1.1.1.1 u}
    let b :
        (Σ S : mckayWormaldCleanResidualGraph (d := d) D,
          mckayWormaldDoubleLinkSingleLinkFiber i D S.1) → ℕ :=
      fun z => Fintype.card {u : mckayWormaldDSwitchingReverseInitialChoice n d //
        mckayWormaldDSwitchingReverseY3CleanOverlap z.2.1.1.1.1 u}
    have hab : ∀ z, a z = b (e z) := by
      intro z
      dsimp [a, b, e]
    calc
      (∑ S : SimpleGraph (Fin n),
          ∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
            Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY3CleanOverlap p.1.1.1.1 z}) =
          ∑ z : (Σ S : SimpleGraph (Fin n),
            mckayWormaldDoubleLinkSingleLinkFiber i D S), a z := by
        rw [Fintype.sum_sigma]
      _ = ∑ z : (Σ S : mckayWormaldCleanResidualGraph (d := d) D,
          mckayWormaldDoubleLinkSingleLinkFiber i D S.1), b z :=
        Fintype.sum_equiv e a b hab
      _ = (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
          ∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S.1,
            Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY3CleanOverlap p.1.1.1.1 z}) := by
        rw [Fintype.sum_sigma]
  have hclass :
      (∑ q : mckayWormaldConfigurationClass i,
        Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY3CleanOverlap q.1.1 z}) =
        ∑ D : SimpleGraph (Fin n), F D := by
    calc
      (∑ q : mckayWormaldConfigurationClass i,
          Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY3CleanOverlap q.1.1 z}) =
          ∑ D : SimpleGraph (Fin n),
            ∑ S : SimpleGraph (Fin n),
              ∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
                Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
                  mckayWormaldDSwitchingReverseY3CleanOverlap p.1.1.1.1 z} :=
        mckayWormaldDSwitchingReverseY3CleanOverlap_classAggregate_eq_fixedDResidualFiberSum i
      _ = ∑ D : SimpleGraph (Fin n), F D := by
        apply Finset.sum_congr rfl
        intro D hD
        simpa [F] using hsumS D
  have hclassReal :
      ((∑ q : mckayWormaldConfigurationClass i,
        Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY3CleanOverlap q.1.1 z}) : ℝ) =
        ∑ D : SimpleGraph (Fin n), (F D : ℝ) := by
    exact_mod_cast hclass
  have hFzero (D : SimpleGraph (Fin n))
      (hzero : Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) = 0) :
      F D = 0 := by
    have hEmpty : IsEmpty (mckayWormaldCleanResidualGraph (d := d) D) :=
      Fintype.card_eq_zero_iff.mp hzero
    dsimp [F]
    apply Finset.sum_eq_zero
    intro S hS
    exact False.elim (hEmpty.false S)
  have hFzero_of_not_match (D : SimpleGraph (Fin n))
      (hmatch : ¬ ((i.2.1.1 : ℕ) = D.edgeFinset.card)) :
      F D = 0 := by
    dsimp [F]
    apply Finset.sum_eq_zero
    intro S hS
    apply Finset.sum_eq_zero
    intro p hp
    have hcountGraph :
        D.edgeFinset.card = mckayWormaldDoubleLinkCount p.1.1.1.1 := by
      rw [← mckayWormaldDoubleLinkGraph_edgeFinset_card_eq_count]
      rw [p.1.2]
    have hcountClass :
        mckayWormaldDoubleLinkCount p.1.1.1.1 = i.2.1.1 :=
      mckayWormaldConfigurationClass_doubleLinkCount_eq i p.1.1
    exact (hmatch (hcountClass.symm.trans hcountGraph.symm)).elim
  have hFiberZero_of_not_match (D : SimpleGraph (Fin n))
      (hmatch : ¬ ((i.2.1.1 : ℕ) = D.edgeFinset.card)) :
      Fintype.card (mckayWormaldDoubleLinkFiber i D) = 0 := by
    refine Fintype.card_eq_zero_iff.mpr ⟨?_⟩
    intro p
    have hcountGraph :
        D.edgeFinset.card = mckayWormaldDoubleLinkCount p.1.1.1 := by
      rw [← mckayWormaldDoubleLinkGraph_edgeFinset_card_eq_count]
      rw [p.2]
    have hcountClass :
        mckayWormaldDoubleLinkCount p.1.1.1 = i.2.1.1 :=
      mckayWormaldConfigurationClass_doubleLinkCount_eq i p.1
    exact hmatch (hcountClass.symm.trans hcountGraph.symm)
  have hFiberZero (D : SimpleGraph (Fin n))
      (hmatch : (i.2.1.1 : ℕ) = D.edgeFinset.card)
      (hzero : Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) = 0) :
      Fintype.card (mckayWormaldDoubleLinkFiber i D) = 0 := by
    have hfactor :=
      mckayWormaldDoubleLinkFiber_card_mul_colorFactor_eq_residualGraph_card_mul_factorial_pow
        i D hiell hmatch hit
    have hprod : Fintype.card (mckayWormaldDoubleLinkFiber i D) *
        2 ^ D.edgeFinset.card = 0 := by
      rw [hfactor, hzero]
      simp
    rcases Nat.mul_eq_zero.mp hprod with h | h
    · exact h
    · have hpow : 0 < 2 ^ D.edgeFinset.card := by
        positivity
      omega
  have hratio (D : SimpleGraph (Fin n))
      (hmatch : (i.2.1.1 : ℕ) = D.edgeFinset.card) :
      ((Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ) /
        ((2 ^ D.edgeFinset.card : ℕ) : ℝ)) =
        ((Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) /
          ((Nat.factorial d) ^ n : ℕ)) := by
    have hfactor :=
      mckayWormaldDoubleLinkFiber_card_mul_colorFactor_eq_residualGraph_card_mul_factorial_pow
        i D hiell hmatch hit
    have hfactorR :
        (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) *
            ((2 ^ D.edgeFinset.card : ℕ) : ℝ) =
          (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ) *
            ((Nat.factorial d) ^ n : ℕ) := by
      exact_mod_cast hfactor
    apply (div_eq_div_iff (by positivity) (by positivity)).2
    exact hfactorR.symm
  let r : SimpleGraph (Fin n) → ℝ := fun D =>
    if hmatch : (i.2.1.1 : ℕ) = D.edgeFinset.card then
      if hclean : 0 < Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) then
        Classical.choose (hfixed D hmatch hclean)
      else 0
    else 0
  have hrSpec (D : SimpleGraph (Fin n))
      (hmatch : (i.2.1.1 : ℕ) = D.edgeFinset.card)
      (hD : 0 < Fintype.card (mckayWormaldCleanResidualGraph (d := d) D)) :
      ((mckayWormaldDSwitchingReverseY3CleanClassFiberCardMulColorFactor i D : ℝ) /
        (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ)) ≤
        (K : ℝ) * Q D * (1 + r D) ∧
        |r D| ≤ B := by
    dsimp [r]
    rw [dite_eq_left hmatch, dite_eq_left hD]
    simpa [K] using Classical.choose_spec (hfixed D hmatch hD)
  have hpoint (D : SimpleGraph (Fin n)) :
      (F D : ℝ) ≤
        ((K : ℝ) / (P : ℝ)) *
          ((Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) * Q D *
            (1 + r D)) := by
    clear hsumS hclass hclassReal
    by_cases hmatch : (i.2.1.1 : ℕ) = D.edgeFinset.card
    · by_cases hD : 0 < Fintype.card (mckayWormaldCleanResidualGraph (d := d) D)
      · have hDreal :
            0 < (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ) := by
          exact_mod_cast hD
        have hpowreal : 0 < ((2 ^ D.edgeFinset.card : ℕ) : ℝ) := by
          positivity
        have hA :
            (mckayWormaldDSwitchingReverseY3CleanClassFiberCardMulColorFactor i D : ℝ) =
              (F D : ℝ) * ((2 ^ D.edgeFinset.card : ℕ) : ℝ) := by
          change ((F D * 2 ^ D.edgeFinset.card : ℕ) : ℝ) =
            (F D : ℝ) * ((2 ^ D.edgeFinset.card : ℕ) : ℝ)
          simp only [Nat.cast_mul]
        have hraw :
            (F D : ℝ) =
              (mckayWormaldDSwitchingReverseY3CleanClassFiberCardMulColorFactor i D : ℝ) /
                ((2 ^ D.edgeFinset.card : ℕ) : ℝ) := by
          rw [hA]
          apply (eq_div_iff (ne_of_gt hpowreal)).2
          ring
        have hmain := (hrSpec D hmatch hD).1
        calc
          (F D : ℝ) =
              (mckayWormaldDSwitchingReverseY3CleanClassFiberCardMulColorFactor i D : ℝ) /
                ((2 ^ D.edgeFinset.card : ℕ) : ℝ) := hraw
          _ =
              ((mckayWormaldDSwitchingReverseY3CleanClassFiberCardMulColorFactor i D : ℝ) /
                (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ)) *
                ((Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ) /
                  ((2 ^ D.edgeFinset.card : ℕ) : ℝ)) := by
            field_simp [ne_of_gt hDreal, ne_of_gt hpowreal]
          _ ≤ ((K : ℝ) * Q D * (1 + r D)) *
                ((Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ) /
                  ((2 ^ D.edgeFinset.card : ℕ) : ℝ)) := by
            exact mul_le_mul_of_nonneg_right hmain (by positivity)
          _ = ((K : ℝ) / (P : ℝ)) *
                ((Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) * Q D *
                  (1 + r D)) := by
            rw [hratio D hmatch]
            dsimp [P]
            ring
      · have hzero := Nat.eq_zero_of_not_pos hD
        have hzeroF := hFzero D hzero
        have hzeroFiber := hFiberZero D hmatch hzero
        have hrzero : r D = 0 := by
          dsimp [r]
          rw [dite_eq_left hmatch, dite_eq_right hD]
        rw [hzeroF, hzeroFiber, hrzero]
        simp
    · have hzeroF := hFzero_of_not_match D hmatch
      have hzeroFiber := hFiberZero_of_not_match D hmatch
      have hrzero : r D = 0 := by
        dsimp [r]
        rw [dite_eq_right hmatch]
      rw [hzeroF, hzeroFiber, hrzero]
      simp
  have hB_all : ∀ D ∈ (Finset.univ : Finset (SimpleGraph (Fin n))), |r D| ≤ B := by
    intro D hD
    by_cases hmatch : (i.2.1.1 : ℕ) = D.edgeFinset.card
    · by_cases hclean :
          0 < Fintype.card (mckayWormaldCleanResidualGraph (d := d) D)
      · exact (hrSpec D hmatch hclean).2
      · have hrzero : r D = 0 := by
          dsimp [r]
          rw [dite_eq_left hmatch, dite_eq_right hclean]
        rw [hrzero, abs_zero]
        exact hB
    · have hrzero : r D = 0 := by
        dsimp [r]
        rw [dite_eq_right hmatch]
      rw [hrzero, abs_zero]
      exact hB
  have hnonneg : ∀ D ∈ (Finset.univ : Finset (SimpleGraph (Fin n))),
      0 ≤ (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) * Q D := by
    intro D hD
    have hcard : (0 : ℝ) ≤ (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) := by
      exact_mod_cast (Nat.zero_le (Fintype.card (mckayWormaldDoubleLinkFiber i D)))
    exact mul_nonneg hcard (hQ D)
  obtain ⟨R, hRsum, hRbound⟩ :=
    mckayWormald_finite_weighted_relativeError_exists
      (s := (Finset.univ : Finset (SimpleGraph (Fin n))))
      (a := fun D => (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) * Q D)
      (r := r) (B := B) hnonneg hB_all hB
  have hsum :
      (∑ D : SimpleGraph (Fin n), (F D : ℝ)) ≤
        ((K : ℝ) / (P : ℝ)) *
          ∑ D : SimpleGraph (Fin n),
            (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) * Q D *
              (1 + r D) := by
    calc
      (∑ D : SimpleGraph (Fin n), (F D : ℝ)) ≤
          ∑ D : SimpleGraph (Fin n),
            ((K : ℝ) / (P : ℝ)) *
              ((Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) * Q D *
                (1 + r D)) := by
        apply Finset.sum_le_sum
        intro D hD
        exact hpoint D
      _ = _ := by
        rw [Finset.mul_sum]
  refine ⟨R, ?_, hRbound⟩
  rw [hclassReal]
  calc
    (∑ D : SimpleGraph (Fin n), (F D : ℝ)) ≤
        ((K : ℝ) / (P : ℝ)) *
          ∑ D : SimpleGraph (Fin n),
            (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) * Q D *
              (1 + r D) := hsum
    _ = ((K : ℝ) / (P : ℝ)) *
          (∑ D : SimpleGraph (Fin n),
            (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) * Q D) *
          (1 + R) := by
      have hRsum' :
          (∑ D : SimpleGraph (Fin n),
            (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) * Q D *
              (1 + r D)) =
              (∑ D : SimpleGraph (Fin n),
              (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) * Q D) *
              (1 + R) := by
        exact hRsum
      rw [hRsum']
      ring
    _ = _ := by
      rfl

end
end
end Games.FeigeKilian
