import PCP.MRLowDegree.Section8.Canonical.AlmostTransitive

/-!
# Common-neighbor fiberization for Section 8

This file derives the common-neighbor cover in Lemma 7.1 of Moshkovitz–Raz (MR), *Sub-constant
error low degree test of almost-linear size*, from finite graph data. The spotting data
`PlowDimFixedCoreSection8CanonicalCommonNeighborGeometry` ask for a cover of every common
neighbor by a bad event or a zero of the discrepancy polynomial. Here that cover is derived from
the chart geometry of a distinct-nonedge `SpottingGeometry`, once each common neighbor is sent
to a Section 8 pair fiber (a *fiberization*,
`PlowDimFixedCoreSection8CanonicalCommonNeighborFiberization`).

The fiberization must also satisfy two distributional conditions: the pulled-back bad event has
small probability, and the pulled-back spotting point has a marginal dominating the uniform
distribution.
-/

namespace PCP.MRLowDegree
section
open DHK

open PCP.Graph
open PCP.MRLowDegree.Section8.DistinctNonedge PCP.MRLowDegree.ReedMuller Probability

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]
variable {n : ℕ}

namespace PlowDimFixedCoreSection8CanonicalCommonNeighborFiber

variable {B : ManifoldAmbient F (n + 2) → F}
variable {localPolynomial :
  PlowDimRepresentedHyperplaneIndex K F (n + 1) →
    MvPolynomial (Fin (n + 1)) F}
variable (G :
  SpottingGeometry
    (K := K) (F := F) (n := n) B localPolynomial)

/--
The bad event for a common neighbor `w` of the pair `(i, j)`: the chart-tangency bad geometry of
the distinct-nonedge chart, evaluated at the pair fiber assigned to `w`.
-/
def bad
    (G :
      SpottingGeometry
        (K := K) (F := F) (n := n) B localPolynomial)
    (fiber :
      ∀ i j : PlowDimRepresentedHyperplaneIndex K F (n + 1), i ≠ j →
        ¬ plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := n + 1) localPolynomial i j →
          PlowDimRepresentedHyperplaneIndex K F (n + 1) →
            PlowDimFixedCoreSection8PairFiber K F (n + 1))
    (i j : PlowDimRepresentedHyperplaneIndex K F (n + 1))
    (hne : i ≠ j)
    (hnonedge :
      ¬ plowDimFixedCoreSection8OffDiagonalRelation
        (K := K) (F := F) (k := n + 1) localPolynomial i j)
    (w : PlowDimRepresentedHyperplaneIndex K F (n + 1)) : Prop :=
  (G.intersectionChart hne hnonedge).fiberBadGeometry (fiber i j hne hnonedge w)

/--
The spotting point for a common neighbor `w` of the pair `(i, j)`: the spotting point of the
distinct-nonedge chart at the pair fiber assigned to `w`.
-/
def spotPoint
    (G :
      SpottingGeometry
        (K := K) (F := F) (n := n) B localPolynomial)
    (fiber :
      ∀ i j : PlowDimRepresentedHyperplaneIndex K F (n + 1), i ≠ j →
        ¬ plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := n + 1) localPolynomial i j →
          PlowDimRepresentedHyperplaneIndex K F (n + 1) →
            PlowDimFixedCoreSection8PairFiber K F (n + 1))
    (i j : PlowDimRepresentedHyperplaneIndex K F (n + 1))
    (hne : i ≠ j)
    (hnonedge :
      ¬ plowDimFixedCoreSection8OffDiagonalRelation
        (K := K) (F := F) (k := n + 1) localPolynomial i j)
    (w : PlowDimRepresentedHyperplaneIndex K F (n + 1)) :
    ManifoldAmbient F n :=
  G.spotPoint i j hne hnonedge (fiber i j hne hnonedge w)

end PlowDimFixedCoreSection8CanonicalCommonNeighborFiber

/--
A fiberization of common neighbors, with bad-event bound `β`.

For each distinct off-diagonal nonedge `(i,j)`, `fiber` sends a common neighbor `w` to a
Section 8 pair fiber, the same kind of fiber the distinct-nonedge chart uses.
`common_neighbor_success` says that both endpoint views succeed on the fiber of a common
neighbor, so that the fiber cover of the spotting geometry applies. `bad_event_bound` bounds the
probability of the pulled-back bad event by `β`, and `spotPoint_marginal` asks that the
pulled-back spotting point satisfy `PointMarginalDomination`.
-/
structure PlowDimFixedCoreSection8CanonicalCommonNeighborFiberization
    (B : ManifoldAmbient F (n + 2) → F)
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F (n + 1) →
        MvPolynomial (Fin (n + 1)) F)
    (G :
      SpottingGeometry
        (K := K) (F := F) (n := n) B localPolynomial)
    (β : ℝ) where
  fiber :
    ∀ i j : PlowDimRepresentedHyperplaneIndex K F (n + 1), i ≠ j →
      ¬ plowDimFixedCoreSection8OffDiagonalRelation
        (K := K) (F := F) (k := n + 1) localPolynomial i j →
        PlowDimRepresentedHyperplaneIndex K F (n + 1) →
          PlowDimFixedCoreSection8PairFiber K F (n + 1)
  common_neighbor_success :
    ∀ i j w : PlowDimRepresentedHyperplaneIndex K F (n + 1),
      (hne : i ≠ j) →
      (hnonedge :
        ¬ plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := n + 1) localPolynomial i j) →
      commonNeighborEvent
          (plowDimFixedCoreSection8OffDiagonalRelation
            (K := K) (F := F) (k := n + 1) localPolynomial)
          i j w →
        plowDimFixedCoreSection8FiberSuccess
          (K := K) (F := F) (k := n + 1) B localPolynomial i j
          (fiber i j hne hnonedge w)
  bad_event_bound :
    ∀ i j : PlowDimRepresentedHyperplaneIndex K F (n + 1),
      (hne : i ≠ j) →
      (hnonedge :
        ¬ plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := n + 1) localPolynomial i j) →
        eventProb
          (PlowDimFixedCoreSection8CanonicalCommonNeighborFiber.bad
            (K := K) (F := F) (n := n) G fiber i j hne hnonedge) ≤ β
  spotPoint_marginal :
    ∀ i j : PlowDimRepresentedHyperplaneIndex K F (n + 1),
      (hne : i ≠ j) →
      (hnonedge :
        ¬ plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := n + 1) localPolynomial i j) →
        PointMarginalDomination
          (PlowDimFixedCoreSection8CanonicalCommonNeighborFiber.spotPoint
            (K := K) (F := F) (n := n) G fiber i j hne hnonedge)

namespace PlowDimFixedCoreSection8CanonicalCommonNeighborFiberization

variable {B : ManifoldAmbient F (n + 2) → F}
variable {localPolynomial :
  PlowDimRepresentedHyperplaneIndex K F (n + 1) →
    MvPolynomial (Fin (n + 1)) F}
variable {G :
  SpottingGeometry
    (K := K) (F := F) (n := n) B localPolynomial}
variable {β : ℝ}
variable (Φ :
  PlowDimFixedCoreSection8CanonicalCommonNeighborFiberization
    (K := K) (F := F) (n := n) B localPolynomial G β)

omit [Fintype Fˣ] in
/--
Common-neighbor spotting data from a fiberization, with discrepancy degree `d` when every local
polynomial has total degree at most `d`. The common-neighbor cover is `G.success_cover` applied
to the fiber supplied by `Φ`.
-/
def toCanonicalCommonNeighborGeometry {d : ℕ}
    (hdegree :
      ∀ i : PlowDimRepresentedHyperplaneIndex K F (n + 1),
        (localPolynomial i).totalDegree ≤ d) :
    PlowDimFixedCoreSection8CanonicalCommonNeighborGeometry
      (K := K) (F := F) (k := n + 1) localPolynomial β d where
  sameCarrierConsistent := G.sameCarrierConsistent
  bad := PlowDimFixedCoreSection8CanonicalCommonNeighborFiber.bad
    (K := K) (F := F) (n := n) G Φ.fiber
  spotPoint := PlowDimFixedCoreSection8CanonicalCommonNeighborFiber.spotPoint
    (K := K) (F := F) (n := n) G Φ.fiber
  discrepancy := by
    intro i j hne hnonedge
    exact (G.intersectionChart hne hnonedge).discrepancyPolynomial localPolynomial
  bad_event_bound := Φ.bad_event_bound
  spotPoint_marginal := Φ.spotPoint_marginal
  discrepancy_ne_zero := by
    intro i j hne hnonedge
    exact G.chart_discrepancyPolynomial_ne_zero hne hnonedge
  discrepancy_totalDegree_le := by
    intro i j hne hnonedge
    exact G.chart_discrepancyPolynomial_totalDegree_le hdegree hne hnonedge
  common_neighbor_cover := by
    intro i j w hne hnonedge hcommon
    exact
      G.success_cover i j hne hnonedge (Φ.fiber i j hne hnonedge w)
        (Φ.common_neighbor_success i j w hne hnonedge hcommon)

omit [Fintype Fˣ] in
/--
MR Lemma 7.1 from a fiberization: the off-diagonal consistency relation is
`(β + d / |F|)`-almost transitive, with the common-neighbor cover obtained from the chart cover
of the distinct-nonedge spotting geometry.
-/
theorem almostTransitive_of_commonNeighborFiberization {d : ℕ}
    (Φ :
      PlowDimFixedCoreSection8CanonicalCommonNeighborFiberization
        (K := K) (F := F) (n := n) B localPolynomial G β)
    (hdegree :
      ∀ i : PlowDimRepresentedHyperplaneIndex K F (n + 1),
        (localPolynomial i).totalDegree ≤ d) :
    AlmostTransitive
      (plowDimFixedCoreSection8OffDiagonalRelation
        (K := K) (F := F) (k := n + 1) localPolynomial)
      (β + (d : ℝ) / (Fintype.card F : ℝ)) :=
  PlowDimFixedCoreSection8CanonicalCommonNeighborGeometry.almostTransitive
    (K := K) (F := F) (k := n + 1)
    (localPolynomial := localPolynomial) (β := β) (d := d)
    (toCanonicalCommonNeighborGeometry (K := K) (F := F) (n := n) Φ hdegree)

end PlowDimFixedCoreSection8CanonicalCommonNeighborFiberization

end

end
end PCP.MRLowDegree
