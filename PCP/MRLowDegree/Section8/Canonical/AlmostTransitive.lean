import PCP.MRLowDegree.Section8.Canonical.Bridge

/-!
# Almost transitivity of the Section 8 consistency graph (Lemma 7.1)

This file states Lemma 7.1 of Moshkovitz–Raz (MR), *Sub-constant error low degree test of
almost-linear size*, for represented hyperplane indices. The paper's graph has the affine
hyperplanes themselves as vertices, not their representations, so we keep the condition that
two indices with the same carrier (the same affine hyperplane) are consistent as an explicit
hypothesis, and state the common-neighbor spotting theorem in terms of named bad events,
spotting maps and discrepancy polynomials.

The record `PlowDimFixedCoreSection8CanonicalCommonNeighborGeometry` collects these data; its
field types do not mention the chart of a distinct nonedge. The almost-transitivity proof needs
only the resulting nonzero low-degree discrepancy polynomial and the spotting cover;
`ofDistinctNonedgeSpottingGeometry` builds the record from the chart discrepancy of a
`SpottingGeometry`.
-/

namespace PCP.MRLowDegree
section
open DHK

open PCP.Graph
open PCP.MRLowDegree.Section8.DistinctNonedge PCP.MRLowDegree.ReedMuller Probability

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]
variable {k : ℕ}

/--
Common-neighbor spotting data for Lemma 7.1, for local polynomials `localPolynomial`.

`sameCarrierConsistent` says that indices with the same carrier are consistent, which aligns the
represented-index graph with the paper's graph on affine hyperplanes. For every pair `i ≠ j`
that is not an edge of the off-diagonal relation, the remaining fields give a bad event of
probability at most `β`, a spotting point whose marginal dominates the uniform distribution, a
nonzero discrepancy polynomial of total degree at most `d`, and the statement that every common
neighbor lies in the bad event or is a zero of the discrepancy at its spotting point.
-/
structure PlowDimFixedCoreSection8CanonicalCommonNeighborGeometry
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (β : ℝ) (d : ℕ) where
  sameCarrierConsistent :
    Section8.DistinctNonedge.sameCarrierConsistent
      (K := K) (F := F) (k := k) localPolynomial
  bad :
    ∀ i j : PlowDimRepresentedHyperplaneIndex K F k, i ≠ j →
      ¬ plowDimFixedCoreSection8OffDiagonalRelation
        (K := K) (F := F) (k := k) localPolynomial i j →
        PlowDimRepresentedHyperplaneIndex K F k → Prop
  spotPoint :
    ∀ i j : PlowDimRepresentedHyperplaneIndex K F k, i ≠ j →
      ¬ plowDimFixedCoreSection8OffDiagonalRelation
        (K := K) (F := F) (k := k) localPolynomial i j →
        PlowDimRepresentedHyperplaneIndex K F k → ManifoldAmbient F (k - 1)
  discrepancy :
    ∀ i j : PlowDimRepresentedHyperplaneIndex K F k, i ≠ j →
      ¬ plowDimFixedCoreSection8OffDiagonalRelation
        (K := K) (F := F) (k := k) localPolynomial i j →
        MvPolynomial (Fin (k - 1)) F
  bad_event_bound :
    ∀ i j : PlowDimRepresentedHyperplaneIndex K F k,
      (hne : i ≠ j) →
      (hnonedge :
        ¬ plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := k) localPolynomial i j) →
        eventProb (bad i j hne hnonedge) ≤ β
  spotPoint_marginal :
    ∀ i j : PlowDimRepresentedHyperplaneIndex K F k,
      (hne : i ≠ j) →
      (hnonedge :
        ¬ plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := k) localPolynomial i j) →
        PointMarginalDomination (spotPoint i j hne hnonedge)
  discrepancy_ne_zero :
    ∀ i j : PlowDimRepresentedHyperplaneIndex K F k,
      (hne : i ≠ j) →
      (hnonedge :
        ¬ plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := k) localPolynomial i j) →
        discrepancy i j hne hnonedge ≠ 0
  discrepancy_totalDegree_le :
    ∀ i j : PlowDimRepresentedHyperplaneIndex K F k,
      (hne : i ≠ j) →
      (hnonedge :
        ¬ plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := k) localPolynomial i j) →
        (discrepancy i j hne hnonedge).totalDegree ≤ d
  common_neighbor_cover :
    ∀ i j w : PlowDimRepresentedHyperplaneIndex K F k,
      (hne : i ≠ j) →
      (hnonedge :
        ¬ plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := k) localPolynomial i j) →
      commonNeighborEvent
          (plowDimFixedCoreSection8OffDiagonalRelation
            (K := K) (F := F) (k := k) localPolynomial)
          i j w →
        bad i j hne hnonedge w ∨
          MvPolynomial.eval (spotPoint i j hne hnonedge w)
            (discrepancy i j hne hnonedge) = 0

namespace PlowDimFixedCoreSection8CanonicalCommonNeighborGeometry

variable {localPolynomial :
  PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F}
variable {β : ℝ} {d : ℕ}
variable (G :
  PlowDimFixedCoreSection8CanonicalCommonNeighborGeometry localPolynomial β d)

/-- `G.bad i j` extended by `False` to all pairs, as the generic spotting theorem needs. -/
def totalBad
    (i j w : PlowDimRepresentedHyperplaneIndex K F k) : Prop := by
  classical
  exact
    if hne : i ≠ j then
      if hnonedge :
          ¬ plowDimFixedCoreSection8OffDiagonalRelation
            (K := K) (F := F) (k := k) localPolynomial i j then
        G.bad i j hne hnonedge w
      else
        False
    else
      False

/-- `G.spotPoint i j` extended by `0` to all pairs, as the generic spotting theorem needs. -/
def totalSpotPoint
    (i j w : PlowDimRepresentedHyperplaneIndex K F k) :
    ManifoldAmbient F (k - 1) := by
  classical
  exact
    if hne : i ≠ j then
      if hnonedge :
          ¬ plowDimFixedCoreSection8OffDiagonalRelation
            (K := K) (F := F) (k := k) localPolynomial i j then
        G.spotPoint i j hne hnonedge w
      else
        0
    else
      0

/-- `G.discrepancy i j` extended by `0` to all pairs, as the generic spotting theorem needs. -/
def totalDiscrepancy
    (i j : PlowDimRepresentedHyperplaneIndex K F k) :
    MvPolynomial (Fin (k - 1)) F := by
  classical
  exact
    if hne : i ≠ j then
      if hnonedge :
          ¬ plowDimFixedCoreSection8OffDiagonalRelation
            (K := K) (F := F) (k := k) localPolynomial i j then
        G.discrepancy i j hne hnonedge
      else
        0
    else
      0

omit [Fintype Fˣ] in
/--
Lemma 7.1 for represented hyperplane indices: given the spotting data `G`, the off-diagonal
consistency relation is `(β + d / |F|)`-almost transitive.

This is the probability and Schwartz–Zippel part of the paper's proof; the geometric spotting
data for each represented nonedge are the fields of `G`.
-/
theorem almostTransitive :
    (G :
      PlowDimFixedCoreSection8CanonicalCommonNeighborGeometry localPolynomial β d) →
    AlmostTransitive
      (plowDimFixedCoreSection8OffDiagonalRelation
        (K := K) (F := F) (k := k) localPolynomial)
      (β + (d : ℝ) / (Fintype.card F : ℝ)) := by
  intro G
  classical
  apply
    almostTransitive_plowDimFixedCoreSection8OffDiagonalRelation_of_commonNeighbor_spotting
      (K := K) (F := F) (k := k) (n := k - 1) (d := d) (β := β)
      localPolynomial G.totalBad G.totalSpotPoint G.totalDiscrepancy
  · intro i j w hne hnon hcommon
    have hnonedge :
        ¬ plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := k) localPolynomial i j :=
      (not_plowDimFixedCoreSection8OffDiagonalRelation_iff_not_consistent_of_ne
        (K := K) (F := F) (k := k) (localPolynomial := localPolynomial) hne).2 hnon
    simpa [totalBad, totalSpotPoint, totalDiscrepancy,
      plowDimFixedCoreSection8CommonNeighborSpottingZero, hne, hnonedge] using
      G.common_neighbor_cover i j w hne hnonedge hcommon
  · intro i j hne hnon
    have hnonedge :
        ¬ plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := k) localPolynomial i j :=
      (not_plowDimFixedCoreSection8OffDiagonalRelation_iff_not_consistent_of_ne
        (K := K) (F := F) (k := k) (localPolynomial := localPolynomial) hne).2 hnon
    rw [show G.totalBad i j = G.bad i j hne hnonedge by
      funext w
      simp [totalBad, hne, hnonedge]]
    exact G.bad_event_bound i j hne hnonedge
  · intro i j hne hnon
    have hnonedge :
        ¬ plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := k) localPolynomial i j :=
      (not_plowDimFixedCoreSection8OffDiagonalRelation_iff_not_consistent_of_ne
        (K := K) (F := F) (k := k) (localPolynomial := localPolynomial) hne).2 hnon
    rw [show G.totalSpotPoint i j = G.spotPoint i j hne hnonedge by
      funext w
      simp [totalSpotPoint, hne, hnonedge]]
    exact G.spotPoint_marginal i j hne hnonedge
  · intro i j hne hnon
    have hnonedge :
        ¬ plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := k) localPolynomial i j :=
      (not_plowDimFixedCoreSection8OffDiagonalRelation_iff_not_consistent_of_ne
        (K := K) (F := F) (k := k) (localPolynomial := localPolynomial) hne).2 hnon
    simpa [totalDiscrepancy, hne, hnonedge] using
      G.discrepancy_ne_zero i j hne hnonedge
  · intro i j hne hnon
    have hnonedge :
        ¬ plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := k) localPolynomial i j :=
      (not_plowDimFixedCoreSection8OffDiagonalRelation_iff_not_consistent_of_ne
        (K := K) (F := F) (k := k) (localPolynomial := localPolynomial) hne).2 hnon
    simpa [totalDiscrepancy, hne, hnonedge] using
      G.discrepancy_totalDegree_le i j hne hnonedge

end PlowDimFixedCoreSection8CanonicalCommonNeighborGeometry

namespace PlowDimFixedCoreSection8CanonicalCommonNeighborGeometry

variable {n : ℕ}
variable {B : ManifoldAmbient F (n + 2) → F}
variable {localPolynomial :
  PlowDimRepresentedHyperplaneIndex K F (n + 1) →
    MvPolynomial (Fin (n + 1)) F}

/--
Common-neighbor spotting data from a distinct-nonedge `SpottingGeometry` and the
common-neighbor cover.

The `SpottingGeometry` supplies same-carrier consistency and the discrepancy of the chart of a
nonparallel pair (of total degree at most `d` when every local polynomial has degree at most
`d`). The remaining input is the geometric statement of Lemma 7.1: every common neighbor of an
inconsistent pair lies in the bad event or is a zero of that discrepancy at its spotting point.
-/
def ofDistinctNonedgeSpottingGeometry
    (G :
      SpottingGeometry
        (K := K) (F := F) (n := n) B localPolynomial)
    {β : ℝ} {d : ℕ}
    (hdegree :
      ∀ i : PlowDimRepresentedHyperplaneIndex K F (n + 1),
        (localPolynomial i).totalDegree ≤ d)
    (bad :
      ∀ i j : PlowDimRepresentedHyperplaneIndex K F (n + 1), i ≠ j →
        ¬ plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := n + 1) localPolynomial i j →
          PlowDimRepresentedHyperplaneIndex K F (n + 1) → Prop)
    (spotPoint :
      ∀ i j : PlowDimRepresentedHyperplaneIndex K F (n + 1), i ≠ j →
        ¬ plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := n + 1) localPolynomial i j →
          PlowDimRepresentedHyperplaneIndex K F (n + 1) → ManifoldAmbient F n)
    (bad_event_bound :
      ∀ i j : PlowDimRepresentedHyperplaneIndex K F (n + 1),
        (hne : i ≠ j) →
        (hnonedge :
          ¬ plowDimFixedCoreSection8OffDiagonalRelation
            (K := K) (F := F) (k := n + 1) localPolynomial i j) →
          eventProb (bad i j hne hnonedge) ≤ β)
    (spotPoint_marginal :
      ∀ i j : PlowDimRepresentedHyperplaneIndex K F (n + 1),
        (hne : i ≠ j) →
        (hnonedge :
          ¬ plowDimFixedCoreSection8OffDiagonalRelation
            (K := K) (F := F) (k := n + 1) localPolynomial i j) →
          PointMarginalDomination (spotPoint i j hne hnonedge))
    (common_neighbor_cover :
      ∀ i j w : PlowDimRepresentedHyperplaneIndex K F (n + 1),
        (hne : i ≠ j) →
        (hnonedge :
          ¬ plowDimFixedCoreSection8OffDiagonalRelation
            (K := K) (F := F) (k := n + 1) localPolynomial i j) →
        commonNeighborEvent
            (plowDimFixedCoreSection8OffDiagonalRelation
              (K := K) (F := F) (k := n + 1) localPolynomial)
            i j w →
          bad i j hne hnonedge w ∨
            MvPolynomial.eval (spotPoint i j hne hnonedge w)
              (G.commonNeighborDiscrepancy hne
                ((not_plowDimFixedCoreSection8OffDiagonalRelation_iff_not_consistent_of_ne
                  (K := K) (F := F) (k := n + 1)
                  (localPolynomial := localPolynomial) hne).1 hnonedge)) = 0) :
    PlowDimFixedCoreSection8CanonicalCommonNeighborGeometry
      (K := K) (F := F) (k := n + 1) localPolynomial β d where
  sameCarrierConsistent := G.sameCarrierConsistent
  bad := bad
  spotPoint := spotPoint
  discrepancy := by
    intro i j hne hnonedge
    exact G.commonNeighborDiscrepancy hne
      ((not_plowDimFixedCoreSection8OffDiagonalRelation_iff_not_consistent_of_ne
        (K := K) (F := F) (k := n + 1)
        (localPolynomial := localPolynomial) hne).1 hnonedge)
  bad_event_bound := bad_event_bound
  spotPoint_marginal := spotPoint_marginal
  discrepancy_ne_zero := by
    intro i j hne hnonedge
    exact G.commonNeighborDiscrepancy_ne_zero hne
      ((not_plowDimFixedCoreSection8OffDiagonalRelation_iff_not_consistent_of_ne
        (K := K) (F := F) (k := n + 1)
        (localPolynomial := localPolynomial) hne).1 hnonedge)
  discrepancy_totalDegree_le := by
    intro i j hne hnonedge
    exact G.commonNeighborDiscrepancy_totalDegree_le hdegree hne
      ((not_plowDimFixedCoreSection8OffDiagonalRelation_iff_not_consistent_of_ne
        (K := K) (F := F) (k := n + 1)
        (localPolynomial := localPolynomial) hne).1 hnonedge)
  common_neighbor_cover := by
    intro i j w hne hnonedge hcommon
    exact common_neighbor_cover i j w hne hnonedge hcommon

end PlowDimFixedCoreSection8CanonicalCommonNeighborGeometry

end

end
end PCP.MRLowDegree
