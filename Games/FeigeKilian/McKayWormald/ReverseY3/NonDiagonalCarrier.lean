import Games.FeigeKilian.McKayWormald.ReverseY3.FixedD
import Games.FeigeKilian.McKayWormald.ReverseY3.OverlapPartition
import Games.FeigeKilian.McKayWormald.Lemma34.PrescribedGraph
import Games.FeigeKilian.McKayWormald.ReverseY3.FixedDAggregate

/-!
# McKay--Wormald: the non-diagonal reverse `Y₃` carrier

For non-diagonal endpoint cells, each of the two support edges and each of the four
source-to-endpoint edges is either already supplied by the fixed double-link graph `D` or must
be supplied by the residual graph `S`.  This file treats all source-link patterns at once in one
exact carrier identity.  The factor `2 ^ sourceDoubleLinkCount` records the multiplicity of the
links supplied by `D`; no source-link pattern is discarded.  The resulting prescribed-graph
probabilities are then expanded with the fixed-`D` form of Lemma 3.4 of McKay and Wormald.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open Filter
open Asymptotics
open scoped BigOperators

/-- The residual carrier of a non-diagonal reverse `Y₃` cell: the graph of those of the six links
(the two support edges `e.1`, `e.2` and the four source-to-endpoint edges from `z.1.1`, `z.2.1`)
that are not already edges of `D`. -/
def mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n)) : SimpleGraph (Fin n) :=
  (if D.Adj e.1.1 e.1.2 then (⊥ : SimpleGraph (Fin n))
    else SimpleGraph.edge e.1.1 e.1.2) ⊔
  ((if D.Adj e.2.1 e.2.2 then (⊥ : SimpleGraph (Fin n))
    else SimpleGraph.edge e.2.1 e.2.2) ⊔
  ((if D.Adj z.1.1 e.1.1 then (⊥ : SimpleGraph (Fin n))
    else SimpleGraph.edge z.1.1 e.1.1) ⊔
  ((if D.Adj z.1.1 e.2.1 then (⊥ : SimpleGraph (Fin n))
    else SimpleGraph.edge z.1.1 e.2.1) ⊔
  ((if D.Adj z.2.1 e.1.2 then (⊥ : SimpleGraph (Fin n))
    else SimpleGraph.edge z.2.1 e.1.2) ⊔
    (if D.Adj z.2.1 e.2.2 then (⊥ : SimpleGraph (Fin n))
      else SimpleGraph.edge z.2.1 e.2.2)))))

/-- The number of the four source-to-endpoint links that are edges of `D`; each such link has
multiplicity two. -/
def mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n)) : ℕ :=
  (if D.Adj z.1.1 e.1.1 then 1 else 0) +
  (if D.Adj z.1.1 e.2.1 then 1 else 0) +
  (if D.Adj z.2.1 e.1.2 then 1 else 0) +
  (if D.Adj z.2.1 e.2.2 then 1 else 0)

/-- The six cells `e.1.1, a, e.2.1, e.1.2, b, e.2.2` (in the clean-overlap order) are pairwise
distinct. -/
def mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
    {n : ℕ} (a b : Fin n)
    (e : (Fin n × Fin n) × (Fin n × Fin n)) : Prop :=
  Function.Injective
    (![e.1.1, a, e.2.1, e.1.2, b, e.2.2] : Fin 6 → Fin n)

lemma mckayWormaldDSwitchingReverseY3CellSixCellsDistinct_ne
    {n : ℕ} {a b : Fin n}
    {e : (Fin n × Fin n) × (Fin n × Fin n)}
    (hcells : mckayWormaldDSwitchingReverseY3CellSixCellsDistinct a b e)
    {i j : Fin 6} (hij : i ≠ j) :
    (![e.1.1, a, e.2.1, e.1.2, b, e.2.2] : Fin 6 → Fin n) i ≠
      (![e.1.1, a, e.2.1, e.1.2, b, e.2.2] : Fin 6 → Fin n) j := by
  intro heq
  exact hij (hcells heq)

/-- The clean-overlap condition gives the eight cell inequalities used by the non-diagonal
carrier. -/
theorem mckayWormaldDSwitchingReverseY3CleanOverlap_portEndpointCellTuple_noncollision
    {n d : ℕ}
    {D S : SimpleGraph (Fin n)}
    (A : mckayWormaldDSPortAssignment (d := d) D S)
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (hclean :
      mckayWormaldDSwitchingReverseY3CleanOverlap
        (mckayWormaldDSPortAssignmentPairing D S A) z) :
    let x := mckayWormaldDSwitchingReverseY3PortEndpointTuple D S A z
    let e := mckayWormaldDSwitchingReverseY3PortEndpointCellTuple D S z x
    e.1.1 ≠ e.1.2 ∧ e.2.1 ≠ e.2.2 ∧
      z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1 ∧
      z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2 ∧
      e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2 := by
  let x := mckayWormaldDSwitchingReverseY3PortEndpointTuple D S A z
  let e := mckayWormaldDSwitchingReverseY3PortEndpointCellTuple D S z x
  have hcells :=
    mckayWormaldDSwitchingReverseY3CleanOverlap_label_sixCellsDistinct hclean
  have h03 := mckayWormaldDSwitchingSixCellsDistinct_ne hcells
    (by decide : (0 : Fin 6) ≠ 3)
  have h25 := mckayWormaldDSwitchingSixCellsDistinct_ne hcells
    (by decide : (2 : Fin 6) ≠ 5)
  have h01 := mckayWormaldDSwitchingSixCellsDistinct_ne hcells
    (by decide : (0 : Fin 6) ≠ 1)
  have h12 := mckayWormaldDSwitchingSixCellsDistinct_ne hcells
    (by decide : (1 : Fin 6) ≠ 2)
  have h34 := mckayWormaldDSwitchingSixCellsDistinct_ne hcells
    (by decide : (3 : Fin 6) ≠ 4)
  have h45 := mckayWormaldDSwitchingSixCellsDistinct_ne hcells
    (by decide : (4 : Fin 6) ≠ 5)
  have h02 := mckayWormaldDSwitchingSixCellsDistinct_ne hcells
    (by decide : (0 : Fin 6) ≠ 2)
  have h35 := mckayWormaldDSwitchingSixCellsDistinct_ne hcells
    (by decide : (3 : Fin 6) ≠ 5)
  have h03' : mckayWormaldDSIncidenceEndpoint (A z.1.1 z.1.2.1.1) ≠
      mckayWormaldDSIncidenceEndpoint (A z.2.1 z.2.2.1.1) := by
    simpa [mckayWormaldDSwitchingCellMap,
      mckayWormaldDSwitchingReverseLabelOfInitialChoice,
      mckayWormaldDSPortAssignmentPairing, mckayWormaldDSPortAssignmentMate] using h03
  have h25' : mckayWormaldDSIncidenceEndpoint (A z.1.1 z.1.2.1.2) ≠
      mckayWormaldDSIncidenceEndpoint (A z.2.1 z.2.2.1.2) := by
    simpa [mckayWormaldDSwitchingCellMap,
      mckayWormaldDSwitchingReverseLabelOfInitialChoice,
      mckayWormaldDSPortAssignmentPairing, mckayWormaldDSPortAssignmentMate] using h25
  have h01' : z.1.1 ≠
      mckayWormaldDSIncidenceEndpoint (A z.1.1 z.1.2.1.1) := by
    simpa [mckayWormaldDSwitchingCellMap,
      mckayWormaldDSwitchingReverseLabelOfInitialChoice,
      mckayWormaldDSPortAssignmentPairing, mckayWormaldDSPortAssignmentMate] using
      (Ne.symm h01)
  have h12' : z.1.1 ≠
      mckayWormaldDSIncidenceEndpoint (A z.1.1 z.1.2.1.2) := by
    simpa [mckayWormaldDSwitchingCellMap,
      mckayWormaldDSwitchingReverseLabelOfInitialChoice,
      mckayWormaldDSPortAssignmentPairing, mckayWormaldDSPortAssignmentMate] using h12
  have h34' : z.2.1 ≠
      mckayWormaldDSIncidenceEndpoint (A z.2.1 z.2.2.1.1) := by
    simpa [mckayWormaldDSwitchingCellMap,
      mckayWormaldDSwitchingReverseLabelOfInitialChoice,
      mckayWormaldDSPortAssignmentPairing, mckayWormaldDSPortAssignmentMate] using
      (Ne.symm h34)
  have h45' : z.2.1 ≠
      mckayWormaldDSIncidenceEndpoint (A z.2.1 z.2.2.1.2) := by
    simpa [mckayWormaldDSwitchingCellMap,
      mckayWormaldDSwitchingReverseLabelOfInitialChoice,
      mckayWormaldDSPortAssignmentPairing, mckayWormaldDSPortAssignmentMate] using h45
  have h02' : mckayWormaldDSIncidenceEndpoint (A z.1.1 z.1.2.1.1) ≠
      mckayWormaldDSIncidenceEndpoint (A z.1.1 z.1.2.1.2) := by
    simpa [mckayWormaldDSwitchingCellMap,
      mckayWormaldDSwitchingReverseLabelOfInitialChoice,
      mckayWormaldDSPortAssignmentPairing, mckayWormaldDSPortAssignmentMate] using h02
  have h35' : mckayWormaldDSIncidenceEndpoint (A z.2.1 z.2.2.1.1) ≠
      mckayWormaldDSIncidenceEndpoint (A z.2.1 z.2.2.1.2) := by
    simpa [mckayWormaldDSwitchingCellMap,
      mckayWormaldDSwitchingReverseLabelOfInitialChoice,
      mckayWormaldDSPortAssignmentPairing, mckayWormaldDSPortAssignmentMate] using h35
  simpa [e, x, mckayWormaldDSwitchingReverseY3PortEndpointCellTuple,
    mckayWormaldDSwitchingReverseY3PortEndpointTuple] using
    ⟨h03', h25', h01', h12', h34', h45', h02', h35'⟩

/-- The clean-overlap condition makes all six representative cells pairwise distinct, not only
the eight pairs separated by the carrier's edges. -/
theorem mckayWormaldDSwitchingReverseY3CleanOverlap_portEndpointCellTuple_sixCellsDistinct
    {n d : ℕ}
    {D S : SimpleGraph (Fin n)}
    (A : mckayWormaldDSPortAssignment (d := d) D S)
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (hclean :
      mckayWormaldDSwitchingReverseY3CleanOverlap
        (mckayWormaldDSPortAssignmentPairing D S A) z) :
    let x := mckayWormaldDSwitchingReverseY3PortEndpointTuple D S A z
    let e := mckayWormaldDSwitchingReverseY3PortEndpointCellTuple D S z x
    mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1 e := by
  let x := mckayWormaldDSwitchingReverseY3PortEndpointTuple D S A z
  let e := mckayWormaldDSwitchingReverseY3PortEndpointCellTuple D S z x
  have hcells :=
    mckayWormaldDSwitchingReverseY3CleanOverlap_label_sixCellsDistinct hclean
  simpa [mckayWormaldDSwitchingReverseY3CellSixCellsDistinct,
    mckayWormaldDSwitchingSixCellsDistinct,
    mckayWormaldDSwitchingCellMap,
    mckayWormaldDSwitchingReverseLabelOfInitialChoice,
    mckayWormaldDSPortAssignmentPairing, mckayWormaldDSPortAssignmentMate,
    e, x, mckayWormaldDSwitchingReverseY3PortEndpointCellTuple,
    mckayWormaldDSwitchingReverseY3PortEndpointTuple] using hcells

/-- An endpoint tuple is guarded if it is supported and its six representative cells are pairwise
distinct. -/
def mckayWormaldDSwitchingReverseY3PortEndpointTupleCarrierGuard
    {n d : ℕ}
    (D S : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (x : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z) : Prop :=
  mckayWormaldDSwitchingReverseY3PortEndpointTupleSupported D S z x ∧
    let e := mckayWormaldDSwitchingReverseY3PortEndpointCellTuple D S z x
    mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
      z.1.1 z.2.1 e

/-- The clean-overlap port assignments inject into the sum, over source pairs, of the guarded
endpoint fibers. -/
theorem mckayWormaldDSwitchingReverseY3CleanOverlap_portAssignment_card_le_carrierEndpointFiberSum
    {n d : ℕ}
    (D S : SimpleGraph (Fin n))
    (hdisjoint : Disjoint D S) :
    (∑ A : mckayWormaldDSPortAssignment (d := d) D S,
      Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
        mckayWormaldDSwitchingReverseY3CleanOverlap
          (mckayWormaldDSPortAssignmentPairing D S A) z}) ≤
      ∑ z : {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          z.1.1 ≠ z.2.1},
        ∑ x : mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z.1,
          if mckayWormaldDSwitchingReverseY3PortEndpointTupleCarrierGuard D S z.1 x then
            Fintype.card {A : mckayWormaldDSPortAssignment (d := d) D S //
              mckayWormaldDSwitchingReverseY3PortEndpointTuple D S A z.1 = x}
          else 0 := by
  let Z := {z : mckayWormaldDSwitchingReverseInitialChoice n d // z.1.1 ≠ z.2.1}
  let X := fun z : Z =>
    mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z.1
  let α := Σ A : mckayWormaldDSPortAssignment (d := d) D S,
    {z : mckayWormaldDSwitchingReverseInitialChoice n d //
      mckayWormaldDSwitchingReverseY3CleanOverlap
        (mckayWormaldDSPortAssignmentPairing D S A) z}
  let γ := Σ z : Z, {x : X z //
    mckayWormaldDSwitchingReverseY3PortEndpointTupleCarrierGuard D S z.1 x}
  let β := Σ y : γ, {A : mckayWormaldDSPortAssignment (d := d) D S //
    mckayWormaldDSwitchingReverseY3PortEndpointTuple D S A y.1.1 = y.2.1}
  let f : α → β := fun u => by
    let A := u.1
    let z0 := u.2.1
    let x0 := mckayWormaldDSwitchingReverseY3PortEndpointTuple D S A z0
    have hclean := u.2.2
    have hcells :=
      mckayWormaldDSwitchingReverseY3CleanOverlap_label_sixCellsDistinct hclean
    have hsource : z0.1.1 ≠ z0.2.1 := by
      have h := mckayWormaldDSwitchingSixCellsDistinct_ne hcells
        (by decide : (1 : Fin 6) ≠ 4)
      simpa [mckayWormaldDSwitchingCellMap,
        mckayWormaldDSwitchingReverseLabelOfInitialChoice,
        mckayWormaldDSPortAssignmentPairing, mckayWormaldDSPortAssignmentMate] using h
    have hoverlap :
        mckayWormaldDSwitchingReverseY3Overlap
          (mckayWormaldDSPortAssignmentPairing D S A) z0 :=
      ⟨hclean.2.1, hclean.2.2⟩
    have hsupport :=
      (mckayWormaldDSwitchingReverseY3Overlap_iff_portAssignmentSupport
        D S hdisjoint A z0).mp hoverlap
    have hsupport' :
        mckayWormaldDSwitchingReverseY3PortEndpointTupleSupported D S z0 x0 := by
      simpa [mckayWormaldDSwitchingReverseY3PortEndpointTupleSupported,
        mckayWormaldDSwitchingReverseY3PortEndpointTuple,
        mckayWormaldDSwitchingReverseY3PortEndpointCellTuple,
        mckayWormaldDSwitchingReverseY3P1P5PortSupportPair,
        mckayWormaldDSwitchingReverseY3P4P8PortSupportPair, x0] using hsupport
    have hguard :
        mckayWormaldDSwitchingReverseY3PortEndpointTupleCarrierGuard D S z0 x0 := by
      dsimp [mckayWormaldDSwitchingReverseY3PortEndpointTupleCarrierGuard]
      refine ⟨hsupport', ?_⟩
      simpa [x0, mckayWormaldDSwitchingReverseY3PortEndpointCellTuple] using
        (mckayWormaldDSwitchingReverseY3CleanOverlap_portEndpointCellTuple_sixCellsDistinct
          A z0 hclean)
    exact ⟨⟨⟨z0, hsource⟩, ⟨x0, hguard⟩⟩, ⟨A, rfl⟩⟩
  have hf : Function.Injective f := by
    intro u v huv
    rcases u with ⟨uA, uz⟩
    rcases v with ⟨vA, vz⟩
    dsimp [f] at huv
    have hA : uA = vA := congrArg (fun y : β => y.2.1) huv
    have hz : uz.1 = vz.1 := congrArg (fun y : β => y.1.1.1) huv
    cases hA
    have hz' : uz = vz := Subtype.ext hz
    cases hz'
    rfl
  have hcardα :
      Fintype.card α =
        ∑ A : mckayWormaldDSPortAssignment (d := d) D S,
          Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY3CleanOverlap
              (mckayWormaldDSPortAssignmentPairing D S A) z} := by
    simp [α, Fintype.card_sigma]
  have hcardβ :
      Fintype.card β =
        ∑ z : Z, ∑ x : X z,
          if mckayWormaldDSwitchingReverseY3PortEndpointTupleCarrierGuard D S z.1 x then
            Fintype.card {A : mckayWormaldDSPortAssignment (d := d) D S //
              mckayWormaldDSwitchingReverseY3PortEndpointTuple D S A z.1 = x}
          else 0 := by
    dsimp [β]
    rw [Fintype.card_sigma]
    dsimp [γ]
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro z hz
    let Pz : X z → Prop := fun x =>
      mckayWormaldDSwitchingReverseY3PortEndpointTupleCarrierGuard D S z.1 x
    let Fz : Fintype {x : X z // Pz x} :=
      Fintype.subtype (Finset.univ.filter Pz) (by
        intro x
        simp)
    have hsub := Finset.sum_subtype
      (F := Fz)
      (p := Pz) (s := Finset.univ.filter Pz)
      (h := by
        intro x
        simp)
      (f := fun x =>
        Fintype.card {A : mckayWormaldDSPortAssignment (d := d) D S //
          mckayWormaldDSwitchingReverseY3PortEndpointTuple D S A z.1 = x})
    calc
      (∑ x : {x : X z // Pz x},
          Fintype.card {A : mckayWormaldDSPortAssignment (d := d) D S //
            mckayWormaldDSwitchingReverseY3PortEndpointTuple D S A z.1 = x.1}) =
          ∑ x ∈ (Finset.univ.filter Pz),
            Fintype.card {A : mckayWormaldDSPortAssignment (d := d) D S //
              mckayWormaldDSwitchingReverseY3PortEndpointTuple D S A z.1 = x} := hsub.symm
      _ = ∑ x : X z,
          if Pz x then
            Fintype.card {A : mckayWormaldDSPortAssignment (d := d) D S //
              mckayWormaldDSwitchingReverseY3PortEndpointTuple D S A z.1 = x}
          else 0 := by
        rw [Finset.sum_ite]
        simp
  rw [← hcardα, ← hcardβ]
  exact Fintype.card_le_of_injective f hf

/-- The number of clean-overlap port assignments is at most `(d - 2)! ^ 2 * (d!) ^ (n - 2)` times
the fixed-`D`, fixed-`S` aggregate of two-endpoint profiles over guarded, supported cells. -/
theorem mckayWormaldDSwitchingReverseY3CleanOverlap_portAssignment_card_le_profileAggregate
    {n d : ℕ}
    (D S : SimpleGraph (Fin n))
    (hdisjoint : Disjoint D S)
    (hprofile : ∀ r : Fin n, S.degree r + 2 * D.degree r = d) :
    (∑ A : mckayWormaldDSPortAssignment (d := d) D S,
      Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
        mckayWormaldDSwitchingReverseY3CleanOverlap
          (mckayWormaldDSPortAssignmentPairing D S A) z}) ≤
      (d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2) *
        ∑ z : {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            z.1.1 ≠ z.2.1},
          ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
            if
              mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
                z.1.1.1 z.1.2.1 e ∧
                mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e then
              mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1.1 e.1.1 e.2.1 *
                mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.2.1 e.1.2 e.2.2
            else 0 := by
  let Z := {z : mckayWormaldDSwitchingReverseInitialChoice n d // z.1.1 ≠ z.2.1}
  let X := fun z : Z =>
    mckayWormaldDSwitchingReverseY3PortEndpointTupleType D S z.1
  let K := (d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2)
  have hinj :=
    mckayWormaldDSwitchingReverseY3CleanOverlap_portAssignment_card_le_carrierEndpointFiberSum
      (d := d) D S hdisjoint
  have hcard (z : Z) (x : X z) :
      (if mckayWormaldDSwitchingReverseY3PortEndpointTupleCarrierGuard D S z.1 x then
          Fintype.card {A : mckayWormaldDSPortAssignment (d := d) D S //
            mckayWormaldDSwitchingReverseY3PortEndpointTuple D S A z.1 = x}
        else 0) =
        (if mckayWormaldDSwitchingReverseY3PortEndpointTupleCarrierGuard D S z.1 x then
          K else 0) := by
    by_cases hg :
        mckayWormaldDSwitchingReverseY3PortEndpointTupleCarrierGuard D S z.1 x
    · rw [ite_eq_left hg, ite_eq_left hg]
      have hg' := hg
      dsimp [mckayWormaldDSwitchingReverseY3PortEndpointTupleCarrierGuard,
        mckayWormaldDSwitchingReverseY3PortEndpointCellTuple] at hg'
      rcases hg' with ⟨hsupport, hfull⟩
      have hfirst : x.1.1 ≠ x.1.2 := by
        intro hx
        apply
          (mckayWormaldDSwitchingReverseY3CellSixCellsDistinct_ne hfull
            (i := (0 : Fin 6)) (j := (2 : Fin 6)) (by decide))
        simp [hx]
      have hsecond : x.2.1 ≠ x.2.2 := by
        intro hx
        apply
          (mckayWormaldDSwitchingReverseY3CellSixCellsDistinct_ne hfull
            (i := (3 : Fin 6)) (j := (5 : Fin 6)) (by decide))
        simp [hx]
      simpa [K] using
        (mckayWormaldDSwitchingReverseY3EndpointFiber_card_eq_factorial
          D S z.1 x hprofile z.2 hfirst hsecond)
    · simp [hg]
  have hfiber :
      (∑ z : Z,
        ∑ x : X z,
          if mckayWormaldDSwitchingReverseY3PortEndpointTupleCarrierGuard D S z.1 x then
            Fintype.card {A : mckayWormaldDSPortAssignment (d := d) D S //
              mckayWormaldDSwitchingReverseY3PortEndpointTuple D S A z.1 = x}
          else 0) =
        K * (∑ z : Z,
          ∑ x : X z,
            if mckayWormaldDSwitchingReverseY3PortEndpointTupleCarrierGuard D S z.1 x then
              1 else 0) := by
    calc
      _ = ∑ z : Z, ∑ x : X z,
          if mckayWormaldDSwitchingReverseY3PortEndpointTupleCarrierGuard D S z.1 x then
            K else 0 := by
        apply Finset.sum_congr rfl
        intro z hz
        apply Finset.sum_congr rfl
        intro x hx
        exact hcard z x
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro z hz
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x hx
        by_cases hp :
            mckayWormaldDSwitchingReverseY3PortEndpointTupleCarrierGuard D S z.1 x
        · simp [hp]
        · simp [hp]
  let H := fun (z0 : mckayWormaldDSwitchingReverseInitialChoice n d)
      (e : (Fin n × Fin n) × (Fin n × Fin n)) =>
    mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z0.1.1 z0.2.1 e
  have hguard_iff (z : Z) (x : X z) :
      mckayWormaldDSwitchingReverseY3PortEndpointTupleCarrierGuard D S z.1 x ↔
        (mckayWormaldDSwitchingReverseY3PortEndpointTupleSupported D S z.1 x ∧
          H z.1 (mckayWormaldDSwitchingReverseY3PortEndpointCellTuple D S z.1 x)) := by
    rfl
  have hprofileGuard (z : Z) :
      (∑ x : X z,
        if mckayWormaldDSwitchingReverseY3PortEndpointTupleCarrierGuard D S z.1 x then
          1 else 0) =
      ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
        if H z.1 e ∧ mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e then
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1.1 e.1.1 e.2.1 *
            mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.2.1 e.1.2 e.2.2
        else 0 := by
    let w := fun e : (Fin n × Fin n) × (Fin n × Fin n) => if H z.1 e then 1 else 0
    have hp :=
      mckayWormaldDSwitchingReverseY3EndpointCellWeightedNoncollision_eq_profile
        D S hdisjoint z.1 w
    have hleft (x : X z) :
        (if mckayWormaldDSwitchingReverseY3PortEndpointTupleCarrierGuard D S z.1 x then
            1 else 0) =
          (if mckayWormaldDSwitchingReverseY3PortEndpointTupleSupported D S z.1 x ∧
              x.1.1 ≠ x.1.2 ∧ x.2.1 ≠ x.2.2 then
            w (mckayWormaldDSwitchingReverseY3PortEndpointCellTuple D S z.1 x)
          else 0) := by
      have hiff := hguard_iff z x
      by_cases hp' :
          mckayWormaldDSwitchingReverseY3PortEndpointTupleSupported D S z.1 x ∧
            x.1.1 ≠ x.1.2 ∧ x.2.1 ≠ x.2.2
      · by_cases hh :
            H z.1 (mckayWormaldDSwitchingReverseY3PortEndpointCellTuple D S z.1 x)
        · have hguard := hiff.mpr ⟨hp'.1, hh⟩
          simp [hguard, hp', hh, w]
        · have hguard :
              ¬mckayWormaldDSwitchingReverseY3PortEndpointTupleCarrierGuard D S z.1 x := by
            intro h
            rcases hiff.mp h with ⟨hs, hH⟩
            exact hh hH
          simp [hguard, hp', hh, w]
      · have hguard :
            ¬mckayWormaldDSwitchingReverseY3PortEndpointTupleCarrierGuard D S z.1 x := by
          intro h
          rcases hiff.mp h with ⟨hs, hH⟩
          have hfull :
              mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1.1 z.1.2.1
                (mckayWormaldDSwitchingReverseY3PortEndpointCellTuple D S z.1 x) := by
            simpa [H] using hH
          have hfirst : x.1.1 ≠ x.1.2 := by
            intro hx
            apply
              (mckayWormaldDSwitchingReverseY3CellSixCellsDistinct_ne hfull
                (i := (0 : Fin 6)) (j := (2 : Fin 6)) (by decide))
            simp [hx, mckayWormaldDSwitchingReverseY3PortEndpointCellTuple]
          have hsecond : x.2.1 ≠ x.2.2 := by
            intro hx
            apply
              (mckayWormaldDSwitchingReverseY3CellSixCellsDistinct_ne hfull
                (i := (3 : Fin 6)) (j := (5 : Fin 6)) (by decide))
            simp [hx, mckayWormaldDSwitchingReverseY3PortEndpointCellTuple]
          exact hp' ⟨hs, hfirst, hsecond⟩
        simp [hguard, hp', w]
    have hright (e : (Fin n × Fin n) × (Fin n × Fin n)) :
        (if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e then
            w e *
              mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1.1 e.1.1 e.2.1 *
                mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.2.1 e.1.2 e.2.2
          else 0) =
          (if H z.1 e ∧ mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e then
            mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1.1 e.1.1 e.2.1 *
              mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.2.1 e.1.2 e.2.2
          else 0) := by
      by_cases hh : H z.1 e <;>
        by_cases hs :
          mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e <;>
        simp [hh, hs, w]
    calc
      _ = ∑ x : X z,
          if mckayWormaldDSwitchingReverseY3PortEndpointTupleSupported D S z.1 x ∧
              x.1.1 ≠ x.1.2 ∧ x.2.1 ≠ x.2.2 then
            w (mckayWormaldDSwitchingReverseY3PortEndpointCellTuple D S z.1 x)
          else 0 := by
            apply Finset.sum_congr rfl
            intro x hx
            exact hleft x
      _ = ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
          if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e then
            w e *
              mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1.1 e.1.1 e.2.1 *
                mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.2.1 e.1.2 e.2.2
          else 0 := hp
      _ = _ := by
        apply Finset.sum_congr rfl
        intro e he
        exact hright e
  calc
    _ ≤ ∑ z : Z, ∑ x : X z,
        if mckayWormaldDSwitchingReverseY3PortEndpointTupleCarrierGuard D S z.1 x then
          Fintype.card {A : mckayWormaldDSPortAssignment (d := d) D S //
            mckayWormaldDSwitchingReverseY3PortEndpointTuple D S A z.1 = x}
        else 0 := hinj
    _ = K * (∑ z : Z, ∑ x : X z,
        if mckayWormaldDSwitchingReverseY3PortEndpointTupleCarrierGuard D S z.1 x then
          1 else 0) := hfiber
    _ = K * (∑ z : Z, ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
        if H z.1 e ∧ mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e then
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1.1 e.1.1 e.2.1 *
            mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.2.1 e.1.2 e.2.2
        else 0) := by
      congr 1
      apply Finset.sum_congr rfl
      intro z hz
      exact hprofileGuard z
    _ = _ := by
      simp only [Z, H, K]

/-- Under the eight cell inequalities, `S` contains the residual carrier exactly when each of the
six links is an edge of `D` or of `S`. -/
theorem mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier_contains_iff
    {n d : ℕ}
    (D S : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (hneq :
      e.1.1 ≠ e.1.2 ∧ e.2.1 ≠ e.2.2 ∧
      z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1 ∧
      z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2 ∧
      e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2) :
    (∀ u v,
        (mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier D z e).Adj u v →
          S.Adj u v) ↔
      ((D.Adj e.1.1 e.1.2 ∨ S.Adj e.1.1 e.1.2) ∧
        (D.Adj e.2.1 e.2.2 ∨ S.Adj e.2.1 e.2.2) ∧
        (D.Adj z.1.1 e.1.1 ∨ S.Adj z.1.1 e.1.1) ∧
        (D.Adj z.1.1 e.2.1 ∨ S.Adj z.1.1 e.2.1) ∧
        (D.Adj z.2.1 e.1.2 ∨ S.Adj z.2.1 e.1.2) ∧
        (D.Adj z.2.1 e.2.2 ∨ S.Adj z.2.1 e.2.2)) := by
  rcases hneq with ⟨he1, he2, hza, hzc, hwb, hwd, hac, hbd⟩
  have htransport {a b : Fin n} (hab : S.Adj a b)
      {u v : Fin n} (huv : (SimpleGraph.edge a b).Adj u v) : S.Adj u v := by
    rw [SimpleGraph.edge_adj] at huv
    rcases huv.1 with ⟨hua, hvb⟩ | ⟨hub, hva⟩
    · subst u
      subst v
      exact hab
    · subst u
      subst v
      exact (S.adj_comm _ _).mp hab
  constructor
  · intro h
    have h1 : D.Adj e.1.1 e.1.2 ∨ S.Adj e.1.1 e.1.2 := by
      by_cases hD : D.Adj e.1.1 e.1.2
      · exact Or.inl hD
      · right
        apply h
        dsimp [mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier]
        simp only [hD, ↓reduceIte]
        rw [SimpleGraph.sup_adj]
        left
        rw [SimpleGraph.edge_adj]
        exact ⟨Or.inl ⟨rfl, rfl⟩, he1⟩
    have h2 : D.Adj e.2.1 e.2.2 ∨ S.Adj e.2.1 e.2.2 := by
      by_cases hD : D.Adj e.2.1 e.2.2
      · exact Or.inl hD
      · right
        apply h
        dsimp [mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier]
        simp only [hD, ↓reduceIte]
        rw [SimpleGraph.sup_adj]
        right
        left
        rw [SimpleGraph.edge_adj]
        exact ⟨Or.inl ⟨rfl, rfl⟩, he2⟩
    have h3 : D.Adj z.1.1 e.1.1 ∨ S.Adj z.1.1 e.1.1 := by
      by_cases hD : D.Adj z.1.1 e.1.1
      · exact Or.inl hD
      · right
        apply h
        dsimp [mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier]
        simp only [hD, ↓reduceIte]
        rw [SimpleGraph.sup_adj]
        right
        right
        left
        rw [SimpleGraph.edge_adj]
        exact ⟨Or.inl ⟨rfl, rfl⟩, hza⟩
    have h4 : D.Adj z.1.1 e.2.1 ∨ S.Adj z.1.1 e.2.1 := by
      by_cases hD : D.Adj z.1.1 e.2.1
      · exact Or.inl hD
      · right
        apply h
        dsimp [mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier]
        simp only [hD, ↓reduceIte]
        rw [SimpleGraph.sup_adj]
        right
        right
        right
        left
        rw [SimpleGraph.edge_adj]
        exact ⟨Or.inl ⟨rfl, rfl⟩, hzc⟩
    have h5 : D.Adj z.2.1 e.1.2 ∨ S.Adj z.2.1 e.1.2 := by
      by_cases hD : D.Adj z.2.1 e.1.2
      · exact Or.inl hD
      · right
        apply h
        dsimp [mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier]
        simp only [hD, ↓reduceIte]
        rw [SimpleGraph.sup_adj]
        right
        right
        right
        right
        left
        rw [SimpleGraph.edge_adj]
        exact ⟨Or.inl ⟨rfl, rfl⟩, hwb⟩
    have h6 : D.Adj z.2.1 e.2.2 ∨ S.Adj z.2.1 e.2.2 := by
      by_cases hD : D.Adj z.2.1 e.2.2
      · exact Or.inl hD
      · right
        apply h
        dsimp [mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier]
        simp only [hD, ↓reduceIte]
        rw [SimpleGraph.sup_adj]
        right
        right
        right
        right
        right
        rw [SimpleGraph.edge_adj]
        exact ⟨Or.inl ⟨rfl, rfl⟩, hwd⟩
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    have h1' : ∀ u v,
        (if D.Adj e.1.1 e.1.2 then (⊥ : SimpleGraph (Fin n))
          else SimpleGraph.edge e.1.1 e.1.2).Adj u v → S.Adj u v := by
      intro u v huv
      by_cases hD : D.Adj e.1.1 e.1.2
      · simp [hD] at huv
      · simp only [hD, ↓reduceIte] at huv
        exact htransport (h1.resolve_left hD) huv
    have h2' : ∀ u v,
        (if D.Adj e.2.1 e.2.2 then (⊥ : SimpleGraph (Fin n))
          else SimpleGraph.edge e.2.1 e.2.2).Adj u v → S.Adj u v := by
      intro u v huv
      by_cases hD : D.Adj e.2.1 e.2.2
      · simp [hD] at huv
      · simp only [hD, ↓reduceIte] at huv
        exact htransport (h2.resolve_left hD) huv
    have h3' : ∀ u v,
        (if D.Adj z.1.1 e.1.1 then (⊥ : SimpleGraph (Fin n))
          else SimpleGraph.edge z.1.1 e.1.1).Adj u v → S.Adj u v := by
      intro u v huv
      by_cases hD : D.Adj z.1.1 e.1.1
      · simp [hD] at huv
      · simp only [hD, ↓reduceIte] at huv
        exact htransport (h3.resolve_left hD) huv
    have h4' : ∀ u v,
        (if D.Adj z.1.1 e.2.1 then (⊥ : SimpleGraph (Fin n))
          else SimpleGraph.edge z.1.1 e.2.1).Adj u v → S.Adj u v := by
      intro u v huv
      by_cases hD : D.Adj z.1.1 e.2.1
      · simp [hD] at huv
      · simp only [hD, ↓reduceIte] at huv
        exact htransport (h4.resolve_left hD) huv
    have h5' : ∀ u v,
        (if D.Adj z.2.1 e.1.2 then (⊥ : SimpleGraph (Fin n))
          else SimpleGraph.edge z.2.1 e.1.2).Adj u v → S.Adj u v := by
      intro u v huv
      by_cases hD : D.Adj z.2.1 e.1.2
      · simp [hD] at huv
      · simp only [hD, ↓reduceIte] at huv
        exact htransport (h5.resolve_left hD) huv
    have h6' : ∀ u v,
        (if D.Adj z.2.1 e.2.2 then (⊥ : SimpleGraph (Fin n))
          else SimpleGraph.edge z.2.1 e.2.2).Adj u v → S.Adj u v := by
      intro u v huv
      by_cases hD : D.Adj z.2.1 e.2.2
      · simp [hD] at huv
      · simp only [hD, ↓reduceIte] at huv
        exact htransport (h6.resolve_left hD) huv
    intro u v huv
    dsimp [mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier] at huv
    rw [SimpleGraph.sup_adj] at huv
    rcases huv with huv | huv
    · exact h1' u v huv
    rw [SimpleGraph.sup_adj] at huv
    rcases huv with huv | huv
    · exact h2' u v huv
    rw [SimpleGraph.sup_adj] at huv
    rcases huv with huv | huv
    · exact h3' u v huv
    rw [SimpleGraph.sup_adj] at huv
    rcases huv with huv | huv
    · exact h4' u v huv
    rw [SimpleGraph.sup_adj] at huv
    rcases huv with huv | huv
    · exact h5' u v huv
    exact h6' u v huv

/-- The non-diagonal profile weight is `w * 2 ^ sourceDoubleLinkCount` times the indicator that
`S` contains the residual carrier. -/
theorem mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier_profile_indicator
    {n d : ℕ}
    (D S : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (hneq :
      e.1.1 ≠ e.1.2 ∧ e.2.1 ≠ e.2.2 ∧
      z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1 ∧
      z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2 ∧
      e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2) :
    (if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e then
        w *
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S z.2.1 e.1.2 e.2.2
      else 0) =
      w * 2 ^ mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount D z e *
        (if ∀ u v,
            (mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier D z e).Adj u v →
              S.Adj u v then 1 else 0) := by
  have hcarrier :=
    mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier_contains_iff D S z e hneq
  rcases hneq with ⟨he1, he2, hza, hzc, hwb, hwd, hac, hbd⟩
  have hfactor (p q : Prop) :
      (if p then 2 else if q then 1 else 0) =
        (if p then 2 else 1) * (if p ∨ q then 1 else 0) := by
    by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]
  have hpower (p q r s : Prop) :
      2 ^ ((if p then 1 else 0) + (if q then 1 else 0) +
        (if r then 1 else 0) + (if s then 1 else 0)) =
        (if p then 2 else 1) * (if q then 2 else 1) *
          (if r then 2 else 1) * (if s then 2 else 1) := by
    by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;>
      by_cases hs : s <;> simp [hp, hq, hr, hs]
  have hindicator (p1 p2 p3 p4 p5 p6 : Prop) :
      (if p1 ∧ p2 then 1 else 0) *
          ((if p3 then 1 else 0) * (if p4 then 1 else 0)) *
            ((if p5 then 1 else 0) * (if p6 then 1 else 0)) =
        (if p1 ∧ p2 ∧ p3 ∧ p4 ∧ p5 ∧ p6 then 1 else 0) := by
    by_cases hp1 : p1 <;> by_cases hp2 : p2 <;> by_cases hp3 : p3 <;>
      by_cases hp4 : p4 <;> by_cases hp5 : p5 <;> by_cases hp6 : p6 <;>
        simp [hp1, hp2, hp3, hp4, hp5, hp6]
  have h3 := hfactor (D.Adj z.1.1 e.1.1) (S.Adj z.1.1 e.1.1)
  have h4 := hfactor (D.Adj z.1.1 e.2.1) (S.Adj z.1.1 e.2.1)
  have h5 := hfactor (D.Adj z.2.1 e.1.2) (S.Adj z.2.1 e.1.2)
  have h6 := hfactor (D.Adj z.2.1 e.2.2) (S.Adj z.2.1 e.2.2)
  have hp := hpower
    (D.Adj z.1.1 e.1.1) (D.Adj z.1.1 e.2.1)
    (D.Adj z.2.1 e.1.2) (D.Adj z.2.1 e.2.2)
  have hi := hindicator
    (D.Adj e.1.1 e.1.2 ∨ S.Adj e.1.1 e.1.2)
    (D.Adj e.2.1 e.2.2 ∨ S.Adj e.2.1 e.2.2)
    (D.Adj z.1.1 e.1.1 ∨ S.Adj z.1.1 e.1.1)
    (D.Adj z.1.1 e.2.1 ∨ S.Adj z.1.1 e.2.1)
    (D.Adj z.2.1 e.1.2 ∨ S.Adj z.2.1 e.1.2)
    (D.Adj z.2.1 e.2.2 ∨ S.Adj z.2.1 e.2.2)
  by_cases hsupport :
      mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S e
  · rw [ite_eq_left hsupport]
    change
      (D.Adj e.1.1 e.1.2 ∨ S.Adj e.1.1 e.1.2) ∧
        (D.Adj e.2.1 e.2.2 ∨ S.Adj e.2.1 e.2.2) at hsupport
    have hcarrier_indicator :
        (if ∀ u v,
            (mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier D z e).Adj u v →
              S.Adj u v then 1 else 0) =
          (if
              (D.Adj e.1.1 e.1.2 ∨ S.Adj e.1.1 e.1.2) ∧
                (D.Adj e.2.1 e.2.2 ∨ S.Adj e.2.1 e.2.2) ∧
                  (D.Adj z.1.1 e.1.1 ∨ S.Adj z.1.1 e.1.1) ∧
                    (D.Adj z.1.1 e.2.1 ∨ S.Adj z.1.1 e.2.1) ∧
                      (D.Adj z.2.1 e.1.2 ∨ S.Adj z.2.1 e.1.2) ∧
                        (D.Adj z.2.1 e.2.2 ∨ S.Adj z.2.1 e.2.2) then 1 else 0) := by
      by_cases hc : ∀ u v,
          (mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier D z e).Adj u v →
            S.Adj u v
      · have hr := hcarrier.mp hc
        rw [ite_eq_left hc, ite_eq_left hr]
      · have hr : ¬(
            (D.Adj e.1.1 e.1.2 ∨ S.Adj e.1.1 e.1.2) ∧
              (D.Adj e.2.1 e.2.2 ∨ S.Adj e.2.1 e.2.2) ∧
                (D.Adj z.1.1 e.1.1 ∨ S.Adj z.1.1 e.1.1) ∧
                  (D.Adj z.1.1 e.2.1 ∨ S.Adj z.1.1 e.2.1) ∧
                    (D.Adj z.2.1 e.1.2 ∨ S.Adj z.2.1 e.1.2) ∧
                      (D.Adj z.2.1 e.2.2 ∨ S.Adj z.2.1 e.2.2)) := by
          intro hr
          exact hc (hcarrier.mpr hr)
        rw [ite_eq_right hc, ite_eq_right hr]
    rw [hcarrier_indicator]
    simp only [mckayWormaldDSIncidenceTwoEndpointProfile, hac, hbd,
      ite_false, mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount]
    rw [h3, h4, h5, h6]
    have hi' :
        ((if D.Adj z.1.1 e.1.1 ∨ S.Adj z.1.1 e.1.1 then 1 else 0) *
            (if D.Adj z.1.1 e.2.1 ∨ S.Adj z.1.1 e.2.1 then 1 else 0)) *
            ((if D.Adj z.2.1 e.1.2 ∨ S.Adj z.2.1 e.1.2 then 1 else 0) *
              (if D.Adj z.2.1 e.2.2 ∨ S.Adj z.2.1 e.2.2 then 1 else 0)) =
          (if
              (D.Adj e.1.1 e.1.2 ∨ S.Adj e.1.1 e.1.2) ∧
                (D.Adj e.2.1 e.2.2 ∨ S.Adj e.2.1 e.2.2) ∧
                  (D.Adj z.1.1 e.1.1 ∨ S.Adj z.1.1 e.1.1) ∧
                    (D.Adj z.1.1 e.2.1 ∨ S.Adj z.1.1 e.2.1) ∧
                      (D.Adj z.2.1 e.1.2 ∨ S.Adj z.2.1 e.1.2) ∧
                        (D.Adj z.2.1 e.2.2 ∨ S.Adj z.2.1 e.2.2) then 1 else 0) := by
      simpa [hsupport] using hi
    calc
      _ = w *
            ((((if D.Adj z.1.1 e.1.1 then 2 else 1) *
                (if D.Adj z.1.1 e.2.1 then 2 else 1)) *
              (if D.Adj z.2.1 e.1.2 then 2 else 1)) *
              (if D.Adj z.2.1 e.2.2 then 2 else 1)) *
            (((if D.Adj z.1.1 e.1.1 ∨ S.Adj z.1.1 e.1.1 then 1 else 0) *
                (if D.Adj z.1.1 e.2.1 ∨ S.Adj z.1.1 e.2.1 then 1 else 0)) *
              ((if D.Adj z.2.1 e.1.2 ∨ S.Adj z.2.1 e.1.2 then 1 else 0) *
                (if D.Adj z.2.1 e.2.2 ∨ S.Adj z.2.1 e.2.2 then 1 else 0))) := by
          ac_rfl
      _ = w *
            ((((if D.Adj z.1.1 e.1.1 then 2 else 1) *
                (if D.Adj z.1.1 e.2.1 then 2 else 1)) *
              (if D.Adj z.2.1 e.1.2 then 2 else 1)) *
              (if D.Adj z.2.1 e.2.2 then 2 else 1)) *
            (if
                (D.Adj e.1.1 e.1.2 ∨ S.Adj e.1.1 e.1.2) ∧
                  (D.Adj e.2.1 e.2.2 ∨ S.Adj e.2.1 e.2.2) ∧
                    (D.Adj z.1.1 e.1.1 ∨ S.Adj z.1.1 e.1.1) ∧
                      (D.Adj z.1.1 e.2.1 ∨ S.Adj z.1.1 e.2.1) ∧
                        (D.Adj z.2.1 e.1.2 ∨ S.Adj z.2.1 e.1.2) ∧
                          (D.Adj z.2.1 e.2.2 ∨ S.Adj z.2.1 e.2.2) then 1 else 0) := by
          rw [hi']
      _ = w * 2 ^ ((if D.Adj z.1.1 e.1.1 then 1 else 0) +
          (if D.Adj z.1.1 e.2.1 then 1 else 0) +
          (if D.Adj z.2.1 e.1.2 then 1 else 0) +
          (if D.Adj z.2.1 e.2.2 then 1 else 0)) *
            (if
                (D.Adj e.1.1 e.1.2 ∨ S.Adj e.1.1 e.1.2) ∧
                  (D.Adj e.2.1 e.2.2 ∨ S.Adj e.2.1 e.2.2) ∧
                    (D.Adj z.1.1 e.1.1 ∨ S.Adj z.1.1 e.1.1) ∧
                      (D.Adj z.1.1 e.2.1 ∨ S.Adj z.1.1 e.2.1) ∧
                        (D.Adj z.2.1 e.1.2 ∨ S.Adj z.2.1 e.1.2) ∧
                          (D.Adj z.2.1 e.2.2 ∨ S.Adj z.2.1 e.2.2) then 1 else 0) := by
          rw [← hp]
  · have hnotcarrier : ¬(
        ∀ u v,
          (mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier D z e).Adj u v →
            S.Adj u v) := by
      intro hc
      have hr := hcarrier.mp hc
      exact hsupport ⟨hr.1, hr.2.1⟩
    rw [ite_eq_right hsupport, ite_eq_right hnotcarrier]
    simp

/-- Summing the non-diagonal profile weight over clean residual graphs gives
`w * 2 ^ sourceDoubleLinkCount` times the number of clean residual graphs containing the residual
carrier. -/
theorem mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier_sum_eq_prescribedGraph_card
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (w : ℕ)
    (hneq :
      e.1.1 ≠ e.1.2 ∧ e.2.1 ≠ e.2.2 ∧
      z.1.1 ≠ e.1.1 ∧ z.1.1 ≠ e.2.1 ∧
      z.2.1 ≠ e.1.2 ∧ z.2.1 ≠ e.2.2 ∧
      e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2) :
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
      if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S.1 e then
        w *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
          mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
      else 0) =
      w * 2 ^ mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount D z e *
        Fintype.card
          (mckayWormaldCleanResidualGraphWithPrescribedGraph
            (d := d) D
            (mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier D z e)) := by
  let P : mckayWormaldCleanResidualGraph (d := d) D → Prop :=
    fun S => ∀ u v,
      (mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier D z e).Adj u v → S.1.Adj u v
  calc
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S.1 e then
          w *
            mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1 e.1.1 e.2.1 *
            mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.2.1 e.1.2 e.2.2
        else 0) =
        ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
          if P S then
            w * 2 ^ mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount D z e
          else 0 := by
      apply Finset.sum_congr rfl
      intro S hS
      simpa [P] using
        (mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier_profile_indicator
          D S.1 z e w hneq)
    _ = w * 2 ^ mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount D z e *
        Fintype.card {S : mckayWormaldCleanResidualGraph (d := d) D // P S} := by
      rw [Fintype.card_subtype]
      rw [Finset.sum_ite]
      simp [Nat.mul_comm, Nat.mul_assoc]
    _ = w * 2 ^ mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount D z e *
        Fintype.card
          (mckayWormaldCleanResidualGraphWithPrescribedGraph
            (d := d) D
            (mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier D z e)) := by
      rfl

/-- The non-diagonal fixed-`D` profile aggregate equals a weighted sum of prescribed-carrier
cardinalities, with the source-cell and endpoint-cell noncollision guard retained. -/
theorem mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier_aggregate_sum_eq_prescribedGraph_card_sum
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (weight : ((Fin n × Fin n) × (Fin n × Fin n)) → ℕ) :
    (∑ z : {z : mckayWormaldDSwitchingReverseInitialChoice n d // z.1.1 ≠ z.2.1},
      ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
        if
          z.1.1.1 ≠ e.1.1 ∧ z.1.1.1 ≠ e.2.1 ∧
              z.1.2.1 ≠ e.1.2 ∧ z.1.2.1 ≠ e.2.2 ∧
              e.1.1 ≠ e.1.2 ∧ e.2.1 ≠ e.2.2 ∧
              e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2 then
          ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
            if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S.1 e then
              weight e *
                mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1.1 e.1.1 e.2.1 *
                mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.2.1 e.1.2 e.2.2
            else 0
        else 0) =
      ∑ z : {z : mckayWormaldDSwitchingReverseInitialChoice n d // z.1.1 ≠ z.2.1},
        ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
          if
            z.1.1.1 ≠ e.1.1 ∧ z.1.1.1 ≠ e.2.1 ∧
                z.1.2.1 ≠ e.1.2 ∧ z.1.2.1 ≠ e.2.2 ∧
                e.1.1 ≠ e.1.2 ∧ e.2.1 ≠ e.2.2 ∧
                e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2 then
            weight e * 2 ^ mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount D z.1 e *
              Fintype.card
                (mckayWormaldCleanResidualGraphWithPrescribedGraph
                  (d := d) D
                  (mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier D z.1 e))
          else 0 := by
  apply Finset.sum_congr rfl
  intro z hz
  apply Finset.sum_congr rfl
  intro e he
  by_cases hneq :
      z.1.1.1 ≠ e.1.1 ∧ z.1.1.1 ≠ e.2.1 ∧
        z.1.2.1 ≠ e.1.2 ∧ z.1.2.1 ≠ e.2.2 ∧
        e.1.1 ≠ e.1.2 ∧ e.2.1 ≠ e.2.2 ∧
        e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2
  · rw [ite_eq_left hneq, ite_eq_left hneq]
    rcases hneq with ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩
    exact mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier_sum_eq_prescribedGraph_card
      D z.1 e (weight e) ⟨h₅, h₆, h₁, h₂, h₃, h₄, h₇, h₈⟩
  · simp [hneq]

/-- The same identity as
`mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier_aggregate_sum_eq_prescribedGraph_card_sum`,
with the six-cell distinctness guard in place of the eight inequalities. -/
theorem mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier_sixCellsDistinct_aggregate_sum_eq_prescribedGraph_card_sum
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (weight : ((Fin n × Fin n) × (Fin n × Fin n)) → ℕ) :
    (∑ z : {z : mckayWormaldDSwitchingReverseInitialChoice n d // z.1.1 ≠ z.2.1},
      ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
        if mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
            z.1.1.1 z.1.2.1 e then
          ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
            if mckayWormaldDSwitchingReverseY3PortEndpointCellTupleSupported D S.1 e then
              weight e *
                mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.1.1 e.1.1 e.2.1 *
                mckayWormaldDSIncidenceTwoEndpointProfile D S.1 z.1.2.1 e.1.2 e.2.2
            else 0
        else 0) =
      ∑ z : {z : mckayWormaldDSwitchingReverseInitialChoice n d // z.1.1 ≠ z.2.1},
        ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
          if mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
              z.1.1.1 z.1.2.1 e then
            weight e * 2 ^ mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount D z.1 e *
              Fintype.card
                (mckayWormaldCleanResidualGraphWithPrescribedGraph
                  (d := d) D
                  (mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier D z.1 e))
          else 0 := by
  apply Finset.sum_congr rfl
  intro z hz
  apply Finset.sum_congr rfl
  intro e he
  by_cases hcells : mckayWormaldDSwitchingReverseY3CellSixCellsDistinct
      z.1.1.1 z.1.2.1 e
  · rw [ite_eq_left hcells, ite_eq_left hcells]
    have h03 := mckayWormaldDSwitchingReverseY3CellSixCellsDistinct_ne hcells
      (by decide : (0 : Fin 6) ≠ 3)
    have h25 := mckayWormaldDSwitchingReverseY3CellSixCellsDistinct_ne hcells
      (by decide : (2 : Fin 6) ≠ 5)
    have h10 := mckayWormaldDSwitchingReverseY3CellSixCellsDistinct_ne hcells
      (by decide : (1 : Fin 6) ≠ 0)
    have h12 := mckayWormaldDSwitchingReverseY3CellSixCellsDistinct_ne hcells
      (by decide : (1 : Fin 6) ≠ 2)
    have h43 := mckayWormaldDSwitchingReverseY3CellSixCellsDistinct_ne hcells
      (by decide : (4 : Fin 6) ≠ 3)
    have h45 := mckayWormaldDSwitchingReverseY3CellSixCellsDistinct_ne hcells
      (by decide : (4 : Fin 6) ≠ 5)
    have h02 := mckayWormaldDSwitchingReverseY3CellSixCellsDistinct_ne hcells
      (by decide : (0 : Fin 6) ≠ 2)
    have h35 := mckayWormaldDSwitchingReverseY3CellSixCellsDistinct_ne hcells
      (by decide : (3 : Fin 6) ≠ 5)
    exact mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier_sum_eq_prescribedGraph_card
      D z.1 e (weight e) (by
        simpa [mckayWormaldDSwitchingReverseY3CellSixCellsDistinct] using
          ⟨h03, h25, h10, h12, h43, h45, h02, h35⟩)
  · simp [hcells]

/-- The residual carrier is disjoint from the fixed double-link graph `D`. -/
theorem mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier_disjoint
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n)) :
    Disjoint D (mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier D z e) := by
  have hlink (a b : Fin n) :
      Disjoint D
        (if D.Adj a b then (⊥ : SimpleGraph (Fin n)) else SimpleGraph.edge a b) := by
    by_cases h : D.Adj a b
    · simp [h]
    · rw [ite_eq_right h]
      exact (SimpleGraph.disjoint_edge D).2 h
  dsimp [mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier]
  exact disjoint_sup_right.mpr ⟨
    hlink e.1.1 e.1.2,
    disjoint_sup_right.mpr ⟨
      hlink e.2.1 e.2.2,
      disjoint_sup_right.mpr ⟨
        hlink z.1.1 e.1.1,
        disjoint_sup_right.mpr ⟨
          hlink z.1.1 e.2.1,
          disjoint_sup_right.mpr ⟨
            hlink z.2.1 e.1.2,
            hlink z.2.1 e.2.2⟩⟩⟩⟩⟩

/-- The residual carrier has at most six edges. -/
theorem mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier_edgeFinset_card_le_six
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n)) :
    (mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier D z e).edgeFinset.card ≤ 6 := by
  have edge_card_le_one (a b : Fin n) :
      (SimpleGraph.edge a b).edgeFinset.card ≤ 1 := by
    apply (Finset.card_le_one).2
    intro x hx y hy
    by_cases h : a = b
    · have hx' := SimpleGraph.mem_edgeFinset.mp hx
      rw [SimpleGraph.edgeSet_edge] at hx'
      have hdiag : (s(a, b) : Sym2 (Fin n)).IsDiag := by
        rw [h]
        apply Sym2.mem_diagSet.mp
        simp
      exact False.elim (hx'.2 (hx'.1 ▸ hdiag))
    · have hx' := SimpleGraph.mem_edgeFinset.mp hx
      have hy' := SimpleGraph.mem_edgeFinset.mp hy
      rw [SimpleGraph.edgeSet_edge_of_ne h] at hx' hy'
      simpa using hx'.trans hy'.symm
  have card_edgeFinset_le_one_of_le
      (G : SimpleGraph (Fin n)) (a b : Fin n)
      (hG : G ≤ SimpleGraph.edge a b) :
      G.edgeFinset.card ≤ 1 := by
    exact (Finset.card_le_card (SimpleGraph.edgeFinset_mono hG)).trans
      (edge_card_le_one a b)
  rw [mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier]
  simp only [SimpleGraph.edgeFinset_sup]
  let A : Finset (Sym2 (Fin n)) :=
    (if D.Adj e.1.1 e.1.2 then (⊥ : SimpleGraph (Fin n))
      else SimpleGraph.edge e.1.1 e.1.2).edgeFinset
  let B : Finset (Sym2 (Fin n)) :=
    (if D.Adj e.2.1 e.2.2 then (⊥ : SimpleGraph (Fin n))
      else SimpleGraph.edge e.2.1 e.2.2).edgeFinset
  let C : Finset (Sym2 (Fin n)) :=
    (if D.Adj z.1.1 e.1.1 then (⊥ : SimpleGraph (Fin n))
      else SimpleGraph.edge z.1.1 e.1.1).edgeFinset
  let E : Finset (Sym2 (Fin n)) :=
    (if D.Adj z.1.1 e.2.1 then (⊥ : SimpleGraph (Fin n))
      else SimpleGraph.edge z.1.1 e.2.1).edgeFinset
  let F : Finset (Sym2 (Fin n)) :=
    (if D.Adj z.2.1 e.1.2 then (⊥ : SimpleGraph (Fin n))
      else SimpleGraph.edge z.2.1 e.1.2).edgeFinset
  let G : Finset (Sym2 (Fin n)) :=
    (if D.Adj z.2.1 e.2.2 then (⊥ : SimpleGraph (Fin n))
      else SimpleGraph.edge z.2.1 e.2.2).edgeFinset
  have hA : A.card ≤ 1 := by
    dsimp [A]
    apply card_edgeFinset_le_one_of_le
    by_cases h : D.Adj e.1.1 e.1.2
    · rw [ite_eq_left h]
      exact bot_le
    · rw [ite_eq_right h]
  have hB : B.card ≤ 1 := by
    dsimp [B]
    apply card_edgeFinset_le_one_of_le
    by_cases h : D.Adj e.2.1 e.2.2
    · rw [ite_eq_left h]
      exact bot_le
    · rw [ite_eq_right h]
  have hC : C.card ≤ 1 := by
    dsimp [C]
    apply card_edgeFinset_le_one_of_le
    by_cases h : D.Adj z.1.1 e.1.1
    · rw [ite_eq_left h]
      exact bot_le
    · rw [ite_eq_right h]
  have hE : E.card ≤ 1 := by
    dsimp [E]
    apply card_edgeFinset_le_one_of_le
    by_cases h : D.Adj z.1.1 e.2.1
    · rw [ite_eq_left h]
      exact bot_le
    · rw [ite_eq_right h]
  have hF : F.card ≤ 1 := by
    dsimp [F]
    apply card_edgeFinset_le_one_of_le
    by_cases h : D.Adj z.2.1 e.1.2
    · rw [ite_eq_left h]
      exact bot_le
    · rw [ite_eq_right h]
  have hG : G.card ≤ 1 := by
    dsimp [G]
    apply card_edgeFinset_le_one_of_le
    by_cases h : D.Adj z.2.1 e.2.2
    · rw [ite_eq_left h]
      exact bot_le
    · rw [ite_eq_right h]
  have hFG : (F ∪ G).card ≤ F.card + G.card := Finset.card_union_le _ _
  have hEFG : (E ∪ (F ∪ G)).card ≤ E.card + (F.card + G.card) := by
    calc
      (E ∪ (F ∪ G)).card ≤ E.card + (F ∪ G).card := Finset.card_union_le _ _
      _ ≤ E.card + (F.card + G.card) := Nat.add_le_add_left hFG _
  have hCEFG : (C ∪ (E ∪ (F ∪ G))).card ≤
      C.card + (E.card + (F.card + G.card)) := by
    calc
      (C ∪ (E ∪ (F ∪ G))).card ≤ C.card + (E ∪ (F ∪ G)).card :=
        Finset.card_union_le _ _
      _ ≤ C.card + (E.card + (F.card + G.card)) :=
        Nat.add_le_add_left hEFG _
  have hBCEFG : (B ∪ (C ∪ (E ∪ (F ∪ G)))).card ≤
      B.card + (C.card + (E.card + (F.card + G.card))) := by
    calc
      (B ∪ (C ∪ (E ∪ (F ∪ G)))).card ≤
          B.card + (C ∪ (E ∪ (F ∪ G))).card := Finset.card_union_le _ _
      _ ≤ B.card + (C.card + (E.card + (F.card + G.card))) :=
        Nat.add_le_add_left hCEFG _
  change (A ∪ (B ∪ (C ∪ (E ∪ (F ∪ G))))).card ≤ 6
  calc
    (A ∪ (B ∪ (C ∪ (E ∪ (F ∪ G))))).card ≤
        A.card + (B ∪ (C ∪ (E ∪ (F ∪ G)))).card := Finset.card_union_le _ _
    _ ≤ A.card + (B.card + (C.card + (E.card + (F.card + G.card)))) :=
      Nat.add_le_add_left hBCEFG _
    _ ≤ 6 := by omega

/-- The collision scale of `D ⊔ carrier` is at most `8 * Δ * (Δ + Δ_D)`, where `Δ` is the maximum
degree and `Δ_D` the maximum degree of the looped support of `D`. -/
theorem mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier_collisionScale_le_eight_mul
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (hg : 1 ≤ mckayWormaldDegreeMaximum (fun _ : Fin n => d)) :
    mckayWormaldLoopUpperCollisionScale
        (mckayWormaldLoopedSimpleGraphSupport
          (D ⊔ mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier D z e))
        (fun _ : Fin n => d) ≤
      8 * mckayWormaldDegreeMaximum (fun _ : Fin n => d) *
        (mckayWormaldDegreeMaximum (fun _ : Fin n => d) +
          mckayWormaldSupportDegreeMaximum
            (mckayWormaldLoopedSimpleGraphSupport D)) := by
  have hscale :
      mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            (D ⊔ mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier D z e))
          (fun _ : Fin n => d) ≤
        mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport D) (fun _ : Fin n => d) +
          6 * mckayWormaldDegreeMaximum (fun _ : Fin n => d) := by
    let G := mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier D z e
    change mckayWormaldLoopUpperCollisionScale
        (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
        (fun _ : Fin n => d) ≤
      mckayWormaldLoopUpperCollisionScale
        (mckayWormaldLoopedSimpleGraphSupport D) (fun _ : Fin n => d) +
        6 * mckayWormaldDegreeMaximum (fun _ : Fin n => d)
    have hG : G.edgeFinset.card ≤ 6 := by
      simpa [G] using
        mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier_edgeFinset_card_le_six
          D z e
    let : DecidableRel (D ⊔ G).Adj := fun u v => Classical.propDecidable _
    have hdegree (v : Fin n) :
        (D ⊔ G).degree v ≤ D.degree v + G.degree v := by
      calc
        (D ⊔ G).degree v =
            ((D ⊔ G).neighborFinset v).card := by
              rw [SimpleGraph.card_neighborFinset_eq_degree]
        _ = (D.neighborFinset v ∪ G.neighborFinset v).card := by
          rw [SimpleGraph.neighborFinset_sup]
        _ ≤ (D.neighborFinset v).card + (G.neighborFinset v).card :=
          Finset.card_union_le _ _
        _ = D.degree v + G.degree v := by
          rw [SimpleGraph.card_neighborFinset_eq_degree,
            SimpleGraph.card_neighborFinset_eq_degree]
    have hGdegree (v : Fin n) : G.degree v ≤ 6 := by
      exact (G.degree_le_card_edgeFinset v).trans hG
    have hsupport :
        mckayWormaldSupportDegreeMaximum
            (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G)) ≤
          mckayWormaldSupportDegreeMaximum
            (mckayWormaldLoopedSimpleGraphSupport D) + 6 := by
      refine Finset.sup_le ?_
      intro v hv
      rw [mckayWormaldLoopedSimpleGraphSupport_degree_eq]
      have hmax := mckayWormaldSupportDegree_le_maximum
        (mckayWormaldLoopedSimpleGraphSupport D) v
      rw [mckayWormaldLoopedSimpleGraphSupport_degree_eq] at hmax
      have hvdeg := hdegree v
      have hvGdeg := hGdegree v
      have hstep :
          (D ⊔ G).degree v + 2 ≤ D.degree v + 6 + 2 := by
        omega
      have hmax' :
          D.degree v + 6 + 2 ≤
            mckayWormaldSupportDegreeMaximum
              (mckayWormaldLoopedSimpleGraphSupport D) + 6 := by
        omega
      exact hstep.trans hmax'
    unfold mckayWormaldLoopUpperCollisionScale
    have hmul := Nat.mul_le_mul_left
      (mckayWormaldDegreeMaximum (fun _ : Fin n => d)) hsupport
    have hmul' :
        mckayWormaldDegreeMaximum (fun _ : Fin n => d) *
            mckayWormaldSupportDegreeMaximum
              (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G)) ≤
          mckayWormaldDegreeMaximum (fun _ : Fin n => d) *
              mckayWormaldSupportDegreeMaximum
                (mckayWormaldLoopedSimpleGraphSupport D) +
            6 * mckayWormaldDegreeMaximum (fun _ : Fin n => d) := by
      simpa [Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hmul
    have hbase := Nat.add_le_add_left hmul'
      (1 + mckayWormaldDegreeMaximum (fun _ : Fin n => d) +
        mckayWormaldDegreeMaximum (fun _ : Fin n => d) ^ 2)
    simpa [Nat.add_assoc] using hbase
  let g := mckayWormaldDegreeMaximum (fun _ : Fin n => d)
  let ell := mckayWormaldSupportDegreeMaximum
    (mckayWormaldLoopedSimpleGraphSupport D)
  let q := g * (g + ell)
  have hqg : g ≤ q := by
    dsimp [q]
    nlinarith
  have hn : 0 < n := by
    by_contra hn
    have hnzero : n = 0 := by omega
    subst n
    simp [mckayWormaldDegreeMaximum] at hg
  let v0 : Fin n := ⟨0, hn⟩
  have hell' := mckayWormaldSupportDegree_le_maximum
    (mckayWormaldLoopedSimpleGraphSupport D) v0
  rw [mckayWormaldLoopedSimpleGraphSupport_degree_eq] at hell'
  have hell : 1 ≤ ell := by
    dsimp [ell]
    omega
  have hqgap : g + 1 ≤ q := by
    dsimp [q]
    nlinarith
  have hqone : 1 ≤ q := le_trans hg hqg
  have hbase :
      mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport D) (fun _ : Fin n => d) =
        1 + g + q := by
    simp [mckayWormaldLoopUpperCollisionScale, q, g, ell]
    ring
  rw [hbase] at hscale
  have hscale' :
      mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            (D ⊔ mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier D z e))
          (fun _ : Fin n => d) ≤ 1 + q + 7 * g := by
    omega
  have hresult :
      mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            (D ⊔ mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier D z e))
          (fun _ : Fin n => d) ≤ 8 * q := by
    omega
  simpa [q, g, ell, Nat.mul_assoc] using hresult

/-- If `256 h ≤ 2M`, where `h` is the edge count of the doubled multigraph of `D`, and
`4096 Δ (Δ + Δ_D) ≤ 2M`, then the three finite side conditions of the prescribed-graph
probability estimate hold for the residual carrier. -/
theorem mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier_sideConditions_of_global_scales
    {n d M : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (hg : 1 ≤ mckayWormaldDegreeMaximum (fun _ : Fin n => d))
    (hH : 256 * mckayWormaldMultigraphEdgeCount
        (mckayWormaldDoubleProfileMultigraph D) ≤ 2 * M)
    (hq : 4096 *
        (mckayWormaldDegreeMaximum (fun _ : Fin n => d) *
          (mckayWormaldDegreeMaximum (fun _ : Fin n => d) +
            mckayWormaldSupportDegreeMaximum
              (mckayWormaldLoopedSimpleGraphSupport D))) ≤ 2 * M) :
    2 * (mckayWormaldMultigraphEdgeCount
        (mckayWormaldDoubleProfileMultigraph D) +
        mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            (D ⊔ mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier D z e))
          (fun _ : Fin n => d) +
        (mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier D z e).edgeFinset.card) ≤ M ∧
      2 * mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            (D ⊔ mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier D z e))
          (fun _ : Fin n => d) *
        (mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier D z e).edgeFinset.card ≤ M ∧
      ((mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            (D ⊔ mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier D z e))
          (fun _ : Fin n => d) : ℝ) *
        ((mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier D z e).edgeFinset.card : ℝ)) /
        (M : ℝ) ≤ 1 / 32 := by
  let G := mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier D z e
  let g := mckayWormaldDegreeMaximum (fun _ : Fin n => d)
  let ell := mckayWormaldSupportDegreeMaximum
    (mckayWormaldLoopedSimpleGraphSupport D)
  let q := g * (g + ell)
  let gamma := mckayWormaldLoopUpperCollisionScale
    (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
    (fun _ : Fin n => d)
  have hG : G.edgeFinset.card ≤ 6 := by
    simpa [G] using
      mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier_edgeFinset_card_le_six
        D z e
  have hgamma : gamma ≤ 8 * q := by
    have hscale :=
      mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier_collisionScale_le_eight_mul
        D z e hg
    simpa [gamma, q, g, ell, G, Nat.mul_assoc] using hscale
  have hqg : g ≤ q := by
    dsimp [q]
    nlinarith
  have hqone : 1 ≤ q := le_trans hg hqg
  have hH' : 256 * mckayWormaldMultigraphEdgeCount
      (mckayWormaldDoubleProfileMultigraph D) ≤ 2 * M := hH
  have hq' : 4096 * q ≤ 2 * M := by
    simpa [q, g, ell] using hq
  have hSpos : 0 < 2 * M := by omega
  have hMpos : 0 < M := by omega
  have hprod : gamma * G.edgeFinset.card ≤ (8 * q) * 6 := by
    exact Nat.mul_le_mul hgamma hG
  have hmass : 2 *
      (mckayWormaldMultigraphEdgeCount
          (mckayWormaldDoubleProfileMultigraph D) + gamma +
        G.edgeFinset.card) ≤ M := by
    omega
  have hprod2 : 2 * gamma * G.edgeFinset.card ≤ 2 * ((8 * q) * 6) := by
    simpa [Nat.mul_assoc] using Nat.mul_le_mul_left 2 hprod
  have hprodM : 2 * ((8 * q) * 6) ≤ M := by
    omega
  have hproduct : 2 * gamma * G.edgeFinset.card ≤ M := hprod2.trans hprodM
  have hnum : 32 * (gamma * G.edgeFinset.card) ≤ M := by
    nlinarith
  have hMreal : (0 : ℝ) < (M : ℝ) := by
    exact_mod_cast hMpos
  have hnumreal : (gamma : ℝ) * (G.edgeFinset.card : ℝ) ≤ (M : ℝ) / 32 := by
    have hnum' : (32 : ℝ) * ((gamma * G.edgeFinset.card : ℕ) : ℝ) ≤
        (M : ℝ) := by
      exact_mod_cast hnum
    have hcast : ((gamma * G.edgeFinset.card : ℕ) : ℝ) =
        (gamma : ℝ) * (G.edgeFinset.card : ℝ) := by
      norm_num
    rw [hcast] at hnum'
    linarith
  refine ⟨?_, ?_, ?_⟩
  · simpa [G, gamma] using hmass
  · simpa [G, gamma] using hproduct
  · apply (div_le_iff₀ hMreal).2
    nlinarith [hnumreal]

/-- The finite prescribed-graph probability estimate for the residual carrier: the probability
that a clean residual graph contains the carrier is the main term times `1 + r` (or `0` if no clean
residual graph contains it), with `|r|` at most `40` times collision scale times carrier size over
the number of edges. -/
theorem mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier_probability_exists_relativeError_or_zero
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (z : mckayWormaldDSwitchingReverseInitialChoice n d)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (hmass :
      2 * (mckayWormaldMultigraphEdgeCount
        (mckayWormaldDoubleProfileMultigraph D) +
        mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            (D ⊔ mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier D z e))
          (fun _ : Fin n => d) +
        (mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier D z e).edgeFinset.card) ≤
      (∑ _v : Fin n, d) / 2)
    (hproduct :
      2 * mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            (D ⊔ mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier D z e))
          (fun _ : Fin n => d) *
        (mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier D z e).edgeFinset.card ≤
      (∑ _v : Fin n, d) / 2)
    (hsmall :
      ((mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            (D ⊔ mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier D z e))
          (fun _ : Fin n => d) : ℝ) *
        ((mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier D z e).edgeFinset.card : ℝ)) /
        (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ) ≤ 1 / 32)
    (hport : Fintype.card (mckayWormaldPort (fun _ : Fin n => d)) =
      2 * ((∑ _v : Fin n, d) / 2))
    (hg : 1 ≤ mckayWormaldDegreeMaximum (fun _ : Fin n => d)) :
    ∃ r : ℝ,
      ((Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
          (mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier D z e)) : ℝ) /
        (Fintype.card
          (mckayWormaldCleanResidualGraph (d := d) D) : ℝ)) =
        (if 0 < Fintype.card
          (mckayWormaldCleanResidualGraphWithPrescribedGraph
            (d := d) D
            (mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier D z e)) then
          mckayWormaldGraphClassRatioMainTerm
            (mckayWormaldDoubleProfileMultigraph D)
            (mckayWormaldSimpleGraphMultigraph
              (mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier D z e))
            (fun _ : Fin n => d) * (1 + r)
        else 0) ∧
      |r| ≤ 40 * ((mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            (D ⊔ mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier D z e))
          (fun _ : Fin n => d) : ℝ) *
        ((mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier D z e).edgeFinset.card : ℝ)) /
        (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ) := by
  let G := mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier D z e
  have hDG : Disjoint D G := by
    simpa [G] using
      mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier_disjoint D z e
  have hmass' :
      2 * (mckayWormaldMultigraphEdgeCount
        (mckayWormaldDoubleProfileMultigraph D) +
        mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
          (fun _ : Fin n => d) + G.edgeFinset.card) ≤
      (∑ _v : Fin n, d) / 2 := by
    simpa [G] using hmass
  have hproduct' :
      2 * mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
          (fun _ : Fin n => d) * G.edgeFinset.card ≤
      (∑ _v : Fin n, d) / 2 := by
    simpa [G] using hproduct
  have hsmall' :
      ((mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
          (fun _ : Fin n => d) : ℝ) * (G.edgeFinset.card : ℝ)) /
        (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ) ≤ 1 / 32 := by
    simpa [G] using hsmall
  have hgamma_two :
      2 ≤ mckayWormaldLoopUpperCollisionScale
        (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
        (fun _ : Fin n => d) := by
    unfold mckayWormaldLoopUpperCollisionScale
    omega
  have hM : 0 < (∑ _v : Fin n, d) / 2 := by
    omega
  by_cases hcleanG : 0 < Fintype.card
      (mckayWormaldCleanResidualGraphWithPrescribedGraph (d := d) D G)
  · have hdelta :=
      mckayWormaldCloseSwitchingDeltaPrime_le_loopUpperCollisionScale_add_one
        (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G)) (fun _ : Fin n => d)
    have hendpoint :
        mckayWormaldMultigraphEdgeCount
            (mckayWormaldDoubleProfileMultigraph D) +
          mckayWormaldMultigraphEdgeCount
            (mckayWormaldSimpleGraphMultigraph G) +
          mckayWormaldCloseSwitchingDeltaPrime
            (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
            (fun _ : Fin n => d) <
          (∑ _v : Fin n, d) / 2 := by
      rw [mckayWormaldSimpleGraphMultigraph_edgeCount_eq]
      omega
    have hsource :=
      mckayWormaldFixedD_sourceGraphClass_card_pos_of_prescribed_carrier
        (mckayWormaldFixedDClassIndex (d := d) D) D G
        (mckayWormaldFixedDClassIndex_loopCount (d := d) D)
        (mckayWormaldFixedDClassIndex_doubleLinkCount (d := d) D)
        (mckayWormaldFixedDClassIndex_tripleLinkCount (d := d) D)
        hDG hport hg hendpoint hcleanG
    have hmassProb :
        2 * (2 * D.edgeFinset.card +
          mckayWormaldLoopUpperCollisionScale
            (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
            (fun _ : Fin n => d) + G.edgeFinset.card) ≤
          (∑ _v : Fin n, d) / 2 := by
      simpa only [mckayWormaldDoubleProfileMultigraph_edgeCount_eq] using hmass'
    obtain ⟨r, hrEq, hrBound⟩ :=
      mckayWormald_fixedD_prescribedGraph_probability_exists_relativeError_of_mass
        D G hDG hsource hM hmassProb hproduct' hport hg hsmall'
    refine ⟨r, ?_, hrBound⟩
    simpa [G, hcleanG] using hrEq
  · have hzero :
        Fintype.card
          (mckayWormaldCleanResidualGraphWithPrescribedGraph (d := d) D G) = 0 :=
      Nat.eq_zero_of_not_pos hcleanG
    have hzero' :
        Fintype.card
          (mckayWormaldCleanResidualGraphWithPrescribedGraph (d := d) D
            (mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier D z e)) = 0 := by
      simpa [G] using hzero
    refine ⟨0, ?_, ?_⟩
    · simp [hzero']
    · rw [abs_zero]
      apply div_nonneg <;> positivity

/-- Under the global little-o hypotheses, eventually along `l` the probability expansion of
`mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier_probability_exists_relativeError_or_zero`
holds for every reverse `Y₃` choice `z` and endpoint cell `e`. -/
theorem mckayWormald_eventually_fixedD_reverseY3_unifiedCarrier_probability_exists_relativeError_or_zero
    {ι : Type*} (l : Filter ι)
    (n : ι → ℕ) (d : ℕ)
    (D : ∀ i, SimpleGraph (Fin (n i)))
    (hM : Tendsto
      (fun i => ((∑ _v : Fin (n i), d) : ℝ)) l atTop)
    (hHsmall :
      (fun i =>
        (mckayWormaldMultigraphEdgeCount
          (mckayWormaldDoubleProfileMultigraph (D i)) : ℝ)) =o[l]
        (fun i => ((∑ _v : Fin (n i), d) : ℝ)))
    (hqsmall :
      (fun i =>
        (mckayWormaldDegreeMaximum (fun _ : Fin (n i) => d) : ℝ) *
          ((mckayWormaldDegreeMaximum (fun _ : Fin (n i) => d) : ℝ) +
            (mckayWormaldSupportDegreeMaximum
              (mckayWormaldLoopedSimpleGraphSupport (D i)) : ℝ))) =o[l]
        (fun i => ((∑ _v : Fin (n i), d) : ℝ)))
    (hnonempty : ∀ᶠ i in l,
      0 < Fintype.card
        (mckayWormaldGraphClass
          (mckayWormaldLoopedSimpleGraphSupport (D i))
          (mckayWormaldDoubleProfileMultigraph (D i))
          (fun _ : Fin (n i) => d))) :
    ∀ᶠ i in l, ∀ z : mckayWormaldDSwitchingReverseInitialChoice (n i) d,
      ∀ e : (Fin (n i) × Fin (n i)) × (Fin (n i) × Fin (n i)),
        ∃ r : ℝ,
          ((Fintype.card
            (mckayWormaldCleanResidualGraphWithPrescribedGraph
              (d := d) (D i)
              (mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier
                (D i) z e)) : ℝ) /
            (Fintype.card
              (mckayWormaldCleanResidualGraph (d := d) (D i)) : ℝ)) =
            (if 0 < Fintype.card
              (mckayWormaldCleanResidualGraphWithPrescribedGraph
                (d := d) (D i)
                (mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier
                  (D i) z e)) then
              mckayWormaldGraphClassRatioMainTerm
                (mckayWormaldDoubleProfileMultigraph (D i))
                (mckayWormaldSimpleGraphMultigraph
                  (mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier
                    (D i) z e))
                (fun _ : Fin (n i) => d) * (1 + r)
            else 0) ∧
          |r| ≤ 40 * ((mckayWormaldLoopUpperCollisionScale
              (mckayWormaldLoopedSimpleGraphSupport
                ((D i) ⊔
                  mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier
                    (D i) z e))
              (fun _ : Fin (n i) => d) : ℝ) *
            ((mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier
              (D i) z e).edgeFinset.card : ℝ)) /
            (((∑ _v : Fin (n i), d) / 2 : ℕ) : ℝ) := by
  have hparity : ∀ᶠ i in l, 2 ∣ ∑ _v : Fin (n i), d := by
    filter_upwards [hnonempty] with i hi
    obtain ⟨p⟩ := Fintype.card_pos_iff.mp hi
    have hEven : Even (Fintype.card
        (mckayWormaldPort (fun _ : Fin (n i) => d))) :=
      mckayWormald_finitePairingOn_card_even p.1
    rw [even_iff_two_dvd] at hEven
    simpa [mckayWormaldPort, Fintype.card_sigma] using hEven
  have hHbound := hHsmall.bound (by norm_num : (0 : ℝ) < 1 / 256)
  have hqbound := hqsmall.bound (by norm_num : (0 : ℝ) < 1 / 4096)
  have hSpos : ∀ᶠ i in l,
      (0 : ℝ) < ((∑ _v : Fin (n i), d) : ℝ) :=
    hM.eventually_gt_atTop 0
  filter_upwards [hparity, hHbound, hqbound, hSpos] with
      i hpar hHb hqb hSp
  have hg : 1 ≤ mckayWormaldDegreeMaximum (fun _ : Fin (n i) => d) := by
    by_contra hn
    have hz : mckayWormaldDegreeMaximum (fun _ : Fin (n i) => d) = 0 := by
      omega
    have hzero : ∑ _v : Fin (n i), d = 0 := Finset.sum_eq_zero (fun v _ => by
      have hv := mckayWormaldDegree_le_maximum (fun _ : Fin (n i) => d) v
      omega)
    have hSpN : 0 < ∑ _v : Fin (n i), d := by
      exact_mod_cast hSp
    omega
  let S : ℕ := ∑ _v : Fin (n i), d
  let h : ℕ := mckayWormaldMultigraphEdgeCount
    (mckayWormaldDoubleProfileMultigraph (D i))
  let g : ℕ := mckayWormaldDegreeMaximum (fun _ : Fin (n i) => d)
  let ell : ℕ := mckayWormaldSupportDegreeMaximum
    (mckayWormaldLoopedSimpleGraphSupport (D i))
  let q : ℕ := g * (g + ell)
  have hcastS : (S : ℝ) = ∑ _v : Fin (n i), (d : ℝ) := by
    simp [S]
  change ‖(h : ℝ)‖ ≤
    (1 / 256 : ℝ) * ‖∑ _v : Fin (n i), (d : ℝ)‖ at hHb
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs,
    abs_of_nonneg (by positivity), ← hcastS] at hHb
  have hH256 : 256 * h ≤ S := by
    exact_mod_cast (show (256 : ℝ) * h ≤ S by nlinarith [hHb])
  change ‖(g : ℝ) * ((g : ℝ) + (ell : ℝ))‖ ≤
    (1 / 4096 : ℝ) * ‖∑ _v : Fin (n i), (d : ℝ)‖ at hqb
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs,
    abs_of_nonneg (by positivity), ← hcastS] at hqb
  have hq4096 : 4096 * q ≤ S := by
    have hcastQ : (q : ℝ) =
        (g : ℝ) * ((g : ℝ) + (ell : ℝ)) := by
      simp [q]
    rw [← hcastQ] at hqb
    exact_mod_cast (show (4096 : ℝ) * q ≤ S by nlinarith [hqb])
  have h2half : 2 * (S / 2) = S := by
    obtain ⟨k, hk⟩ := hpar
    omega
  have hH' : 256 * h ≤ 2 * (S / 2) := by
    omega
  have hq' : 4096 * q ≤ 2 * (S / 2) := by
    omega
  intro z e
  have hside :=
    mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier_sideConditions_of_global_scales
      (M := S / 2) (D i) z e hg (by simpa [h] using hH')
      (by simpa [q, g, ell] using hq')
  rcases hside with ⟨hmass, hproduct, hsmall⟩
  exact
    mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier_probability_exists_relativeError_or_zero
      (D i) z e hmass hproduct hsmall (by
        have hcard : Fintype.card (mckayWormaldPort (fun _ : Fin (n i) => d)) =
            ∑ _v : Fin (n i), d := by
          simp [mckayWormaldPort, Fintype.card_sigma]
        rw [hcard]
        omega) hg

/-- If every carrier ratio has relative error `r z e` with `|r z e| ≤ B`, then the weighted
aggregate of carrier ratios is the weighted aggregate of main terms times `1 + R` with `|R| ≤ B`. -/
theorem mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier_fixedD_aggregate_exists_relativeError
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (weight : ((Fin n × Fin n) × (Fin n × Fin n)) → ℕ)
    (guard : {z : mckayWormaldDSwitchingReverseInitialChoice n d // z.1.1 ≠ z.2.1} →
      ((Fin n × Fin n) × (Fin n × Fin n)) → Prop)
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
      (((∑ z : {z : mckayWormaldDSwitchingReverseInitialChoice n d // z.1.1 ≠ z.2.1},
        ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
          if guard z e then
            weight e * 2 ^ mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount D z.1 e *
              Fintype.card
                (mckayWormaldCleanResidualGraphWithPrescribedGraph
                  (d := d) D
                  (mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier D z.1 e))
          else 0) : ℝ) /
        (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ)) =
        (∑ z : {z : mckayWormaldDSwitchingReverseInitialChoice n d // z.1.1 ≠ z.2.1},
          ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
            if guard z e then
              (weight e : ℝ) *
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
            else 0) * (1 + R) ∧
      |R| ≤ B := by
  let valid :
      ({z : mckayWormaldDSwitchingReverseInitialChoice n d // z.1.1 ≠ z.2.1} ×
        ((Fin n × Fin n) × (Fin n × Fin n))) → Prop := fun x =>
    guard x.1 x.2 ∧
      0 < Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
          (mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier D x.1.1 x.2))
  let a :
      ({z : mckayWormaldDSwitchingReverseInitialChoice n d // z.1.1 ≠ z.2.1} ×
        ((Fin n × Fin n) × (Fin n × Fin n))) → ℝ := fun x =>
    if valid x then
      (weight x.2 : ℝ) *
        ((2 ^ mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount D x.1.1 x.2 : ℕ) : ℝ) *
        mckayWormaldGraphClassRatioMainTerm
          (mckayWormaldDoubleProfileMultigraph D)
          (mckayWormaldSimpleGraphMultigraph
            (mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier D x.1.1 x.2))
          (fun _ : Fin n => d)
    else 0
  let r' :
      ({z : mckayWormaldDSwitchingReverseInitialChoice n d // z.1.1 ≠ z.2.1} ×
        ((Fin n × Fin n) × (Fin n × Fin n))) → ℝ := fun x => r x.1 x.2
  have ha : ∀ x ∈ Finset.univ.filter valid, 0 ≤ a x := by
    intro x hx
    have hxvalid : valid x := (Finset.mem_filter.mp hx).2
    have hmain :
        0 ≤ mckayWormaldGraphClassRatioMainTerm
          (mckayWormaldDoubleProfileMultigraph D)
          (mckayWormaldSimpleGraphMultigraph
            (mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier D x.1.1 x.2))
          (fun _ : Fin n => d) := by
      exact mckayWormaldGraphClassRatioMainTerm_doubleProfile_simpleGraph_nonneg
        D (mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier D x.1.1 x.2)
        (mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier_disjoint
          D x.1.1 x.2)
    dsimp [a]
    rw [ite_eq_left hxvalid]
    exact mul_nonneg (mul_nonneg (by positivity) (by positivity)) hmain
  have hr' : ∀ x ∈ Finset.univ.filter valid, |r' x| ≤ B := by
    intro x hx
    simpa [r'] using hrBound x.1 x.2
  obtain ⟨R, hRsum, hRbound⟩ :=
    mckayWormald_finite_weighted_relativeError_exists
      (s := Finset.univ.filter valid) (a := a) (r := r') (B := B) ha hr' hB
  have hratio_insert :
      (((∑ z : {z : mckayWormaldDSwitchingReverseInitialChoice n d // z.1.1 ≠ z.2.1},
        ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
          if guard z e then
            weight e * 2 ^ mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount D z.1 e *
              Fintype.card
                (mckayWormaldCleanResidualGraphWithPrescribedGraph
                  (d := d) D
                  (mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier D z.1 e))
          else 0) : ℝ) /
        (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ)) =
      ∑ z : {z : mckayWormaldDSwitchingReverseInitialChoice n d // z.1.1 ≠ z.2.1},
        ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
          if guard z e then
            (weight e : ℝ) *
              ((2 ^ mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount D z.1 e : ℕ) : ℝ) *
              ((Fintype.card
                (mckayWormaldCleanResidualGraphWithPrescribedGraph
                  (d := d) D
                  (mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier D z.1 e)) : ℝ) /
                (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ))
          else 0 := by
    have hcardR :
        (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt hcard)
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro z hz
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro e he
    by_cases h : guard z e
    · simp [h]
      field_simp [hcardR]
    · simp [h]
  have hsum_insert :
      (∑ z : {z : mckayWormaldDSwitchingReverseInitialChoice n d // z.1.1 ≠ z.2.1},
        ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
          if guard z e then
            (weight e : ℝ) *
              ((2 ^ mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount D z.1 e : ℕ) : ℝ) *
              (if 0 < Fintype.card
                (mckayWormaldCleanResidualGraphWithPrescribedGraph
                  (d := d) D
                  (mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier D z.1 e)) then
                mckayWormaldGraphClassRatioMainTerm
                    (mckayWormaldDoubleProfileMultigraph D)
                    (mckayWormaldSimpleGraphMultigraph
                      (mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier D z.1 e))
                    (fun _ : Fin n => d) * (1 + r z e)
              else 0)
          else 0) =
      ∑ x ∈ Finset.univ.filter valid, a x * (1 + r' x) := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro z hz
    apply Finset.sum_congr rfl
    intro e he
    by_cases houter : guard z e
    · by_cases hclean : 0 < Fintype.card
          (mckayWormaldCleanResidualGraphWithPrescribedGraph
            (d := d) D
            (mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier D z.1 e))
      · simp [valid, a, r', houter, hclean, mul_assoc]
      · simp [houter, hclean]
    · simp [houter]
  have hsum_main :
      (∑ x ∈ Finset.univ.filter valid, a x) =
        ∑ z : {z : mckayWormaldDSwitchingReverseInitialChoice n d // z.1.1 ≠ z.2.1},
          ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
            if guard z e then
              (weight e : ℝ) *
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
            else 0 := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro z hz
    apply Finset.sum_congr rfl
    intro e he
    by_cases houter : guard z e
    · by_cases hclean : 0 < Fintype.card
          (mckayWormaldCleanResidualGraphWithPrescribedGraph
            (d := d) D
            (mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier D z.1 e))
      · simp [valid, a, houter, hclean]
      · simp [a, houter, hclean]
    · simp [a, houter]
  have hprob :
      (∑ z : {z : mckayWormaldDSwitchingReverseInitialChoice n d // z.1.1 ≠ z.2.1},
        ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
          if guard z e then
            (weight e : ℝ) *
              ((2 ^ mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount D z.1 e : ℕ) : ℝ) *
              ((Fintype.card
                (mckayWormaldCleanResidualGraphWithPrescribedGraph
                  (d := d) D
                  (mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier D z.1 e)) : ℝ) /
                (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ))
          else 0) =
      ∑ z : {z : mckayWormaldDSwitchingReverseInitialChoice n d // z.1.1 ≠ z.2.1},
        ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
          if guard z e then
            (weight e : ℝ) *
              ((2 ^ mckayWormaldDSwitchingReverseY3SourceDoubleLinkCount D z.1 e : ℕ) : ℝ) *
              (if 0 < Fintype.card
                (mckayWormaldCleanResidualGraphWithPrescribedGraph
                  (d := d) D
                  (mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier D z.1 e)) then
                mckayWormaldGraphClassRatioMainTerm
                    (mckayWormaldDoubleProfileMultigraph D)
                    (mckayWormaldSimpleGraphMultigraph
                      (mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier D z.1 e))
                    (fun _ : Fin n => d) * (1 + r z e)
              else 0)
          else 0 := by
    apply Finset.sum_congr rfl
    intro z hz
    apply Finset.sum_congr rfl
    intro e he
    by_cases h : guard z e
    · simp [h, hr z e]
    · simp [h]
  refine ⟨R, ?_, hRbound⟩
  rw [hratio_insert, hprob]
  calc
    _ = ∑ x ∈ Finset.univ.filter valid, a x * (1 + r' x) := hsum_insert
    _ = (∑ x ∈ Finset.univ.filter valid, a x) * (1 + R) := hRsum
    _ = _ := by rw [hsum_main]

end
end
end Games.FeigeKilian
