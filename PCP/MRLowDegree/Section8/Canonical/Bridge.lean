import PCP.MRLowDegree.Section8.Spotting.DistinctNonedge

/-!
# Discrepancy polynomials for the Section 8 common-neighbor argument

For Lemma 7.1 of Moshkovitz–Raz, *Sub-constant error low degree test of almost-linear size*,
every distinct inconsistent pair of represented hyperplanes needs a nonzero low-degree
discrepancy polynomial. A distinct-nonedge `SpottingGeometry` contains the same-carrier
consistency needed to choose the nonparallel chart of every such pair, and the chart gives the
discrepancy. The structure
`PlowDimFixedCoreSection8CanonicalCommonNeighborDiscrepancyContract` records only the resulting
discrepancy polynomial with its nonvanishing and degree bound; the dependent
intersection-chart type stays inside the definitions. The last theorem derives almost
transitivity of the off-diagonal relation from these data and the common-neighbor cover.
-/

namespace PCP.MRLowDegree
section
open DHK

open PCP.Graph PCP.MRLowDegree.ReedMuller Probability

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]
variable {n : ℕ}

/--
Discrepancy data for the common-neighbor spotting theorem in dimension `n + 1`: same-carrier
consistency, and for every distinct pair `i ≠ j` that is not consistent a nonzero discrepancy
polynomial in `n` variables whose total degree is at most `d` whenever every local polynomial
has total degree at most `d`.

The pairs are indexed by raw inconsistency, as in the common-neighbor spotting theorem. The
fields do not mention `PlowDimFixedCoreSection8IntersectionChart`.
-/
structure PlowDimFixedCoreSection8CanonicalCommonNeighborDiscrepancyContract
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F (n + 1) →
        MvPolynomial (Fin (n + 1)) F) where
  sameCarrierConsistent :
    Section8.DistinctNonedge.sameCarrierConsistent
      (K := K) (F := F) (k := n + 1) localPolynomial
  discrepancy :
    ∀ i j : PlowDimRepresentedHyperplaneIndex K F (n + 1), i ≠ j →
      ¬ plowDimFixedCoreSection8Consistent
        (K := K) (F := F) (k := n + 1) localPolynomial i j →
        MvPolynomial (Fin n) F
  discrepancy_ne_zero :
    ∀ i j : PlowDimRepresentedHyperplaneIndex K F (n + 1),
      (hne : i ≠ j) →
      (hnon :
        ¬ plowDimFixedCoreSection8Consistent
          (K := K) (F := F) (k := n + 1) localPolynomial i j) →
        discrepancy i j hne hnon ≠ 0
  discrepancy_totalDegree_le :
    ∀ {d : ℕ},
      (∀ v : PlowDimRepresentedHyperplaneIndex K F (n + 1),
        (localPolynomial v).totalDegree ≤ d) →
      ∀ i j : PlowDimRepresentedHyperplaneIndex K F (n + 1),
        (hne : i ≠ j) →
        (hnon :
          ¬ plowDimFixedCoreSection8Consistent
            (K := K) (F := F) (k := n + 1) localPolynomial i j) →
          (discrepancy i j hne hnon).totalDegree ≤ d

namespace Section8.DistinctNonedge.SpottingGeometry

variable {B : ManifoldAmbient F (n + 2) → F}
variable {localPolynomial :
  PlowDimRepresentedHyperplaneIndex K F (n + 1) →
    MvPolynomial (Fin (n + 1)) F}
variable (G :
  SpottingGeometry
    (K := K) (F := F) (n := n) B localPolynomial)

/--
The discrepancy polynomial of a distinct inconsistent pair, read off the intersection chart that
the distinct-nonedge spotting geometry chooses for it.
-/
def commonNeighborDiscrepancy
    {i j : PlowDimRepresentedHyperplaneIndex K F (n + 1)}
    (hne : i ≠ j)
    (hnon :
      ¬ plowDimFixedCoreSection8Consistent
        (K := K) (F := F) (k := n + 1) localPolynomial i j) :
    MvPolynomial (Fin n) F :=
  (intersectionChart (K := K) (F := F) G hne
    ((not_plowDimFixedCoreSection8OffDiagonalRelation_iff_not_consistent_of_ne
      (K := K) (F := F) (k := n + 1) (localPolynomial := localPolynomial) hne).2
        hnon)).discrepancyPolynomial localPolynomial

omit [Fintype Fˣ] in
/-- The common-neighbor discrepancy is nonzero. -/
theorem commonNeighborDiscrepancy_ne_zero
    {i j : PlowDimRepresentedHyperplaneIndex K F (n + 1)}
    (hne : i ≠ j)
    (hnon :
      ¬ plowDimFixedCoreSection8Consistent
        (K := K) (F := F) (k := n + 1) localPolynomial i j) :
    commonNeighborDiscrepancy (K := K) (F := F) G hne hnon ≠ 0 :=
  chart_discrepancyPolynomial_ne_zero (K := K) (F := F) G hne
    ((not_plowDimFixedCoreSection8OffDiagonalRelation_iff_not_consistent_of_ne
      (K := K) (F := F) (k := n + 1) (localPolynomial := localPolynomial) hne).2
        hnon)

omit [DecidableEq F] [Fintype Fˣ] in
/-- If every local polynomial has total degree at most `d`, so does the common-neighbor
discrepancy. -/
theorem commonNeighborDiscrepancy_totalDegree_le
    {d : ℕ}
    (hdegree :
      ∀ v : PlowDimRepresentedHyperplaneIndex K F (n + 1),
        (localPolynomial v).totalDegree ≤ d)
    {i j : PlowDimRepresentedHyperplaneIndex K F (n + 1)}
    (hne : i ≠ j)
    (hnon :
      ¬ plowDimFixedCoreSection8Consistent
        (K := K) (F := F) (k := n + 1) localPolynomial i j) :
    (commonNeighborDiscrepancy (K := K) (F := F) G hne hnon).totalDegree ≤ d :=
  chart_discrepancyPolynomial_totalDegree_le (K := K) (F := F) G hdegree hne
    ((not_plowDimFixedCoreSection8OffDiagonalRelation_iff_not_consistent_of_ne
      (K := K) (F := F) (k := n + 1) (localPolynomial := localPolynomial) hne).2
        hnon)

/--
The discrepancy data of a distinct-nonedge spotting geometry.
-/
def toCanonicalCommonNeighborDiscrepancyContract :
    PlowDimFixedCoreSection8CanonicalCommonNeighborDiscrepancyContract
      (K := K) (F := F) (n := n) localPolynomial where
  sameCarrierConsistent := G.sameCarrierConsistent
  discrepancy := fun i j hne hnon =>
    commonNeighborDiscrepancy (K := K) (F := F) G (i := i) (j := j) hne hnon
  discrepancy_ne_zero := by
    intro i j hne hnon
    exact commonNeighborDiscrepancy_ne_zero
      (K := K) (F := F) G (i := i) (j := j) hne hnon
  discrepancy_totalDegree_le := by
    intro d hdegree i j hne hnon
    exact
      commonNeighborDiscrepancy_totalDegree_le
        (K := K) (F := F) G (i := i) (j := j) hdegree hne hnon

end Section8.DistinctNonedge.SpottingGeometry

namespace PlowDimFixedCoreSection8CanonicalCommonNeighborDiscrepancyContract

variable {localPolynomial :
  PlowDimRepresentedHyperplaneIndex K F (n + 1) →
    MvPolynomial (Fin (n + 1)) F}
variable (C :
  PlowDimFixedCoreSection8CanonicalCommonNeighborDiscrepancyContract
    (K := K) (F := F) (n := n) localPolynomial)

/-- `C.discrepancy i j` extended by `0` to all pairs, as the generic common-neighbor spotting
lemmas need. -/
def totalDiscrepancy
    (i j : PlowDimRepresentedHyperplaneIndex K F (n + 1)) :
    MvPolynomial (Fin n) F := by
  classical
  exact
    if hne : i ≠ j then
      if hnon :
          ¬ plowDimFixedCoreSection8Consistent
            (K := K) (F := F) (k := n + 1) localPolynomial i j then
        C.discrepancy i j hne hnon
      else
        0
    else
      0

omit [Fintype Fˣ] in
/--
Almost transitivity from the discrepancy data: if every local polynomial has total degree at
most `d`, and for every distinct inconsistent pair the bad event has probability at most `β`, the
spotting point satisfies `PointMarginalDomination`, and every common neighbor lies in the bad
event or is a zero of the discrepancy, then the off-diagonal relation is
`(β + d / |F|)`-almost transitive.
-/
theorem almostTransitive_of_commonNeighbor_spotting
    {d : ℕ} {β : ℝ}
    (hdegree :
      ∀ v : PlowDimRepresentedHyperplaneIndex K F (n + 1),
        (localPolynomial v).totalDegree ≤ d)
    (Bad :
      PlowDimRepresentedHyperplaneIndex K F (n + 1) →
        PlowDimRepresentedHyperplaneIndex K F (n + 1) →
          PlowDimRepresentedHyperplaneIndex K F (n + 1) → Prop)
    (spotPoint :
      PlowDimRepresentedHyperplaneIndex K F (n + 1) →
        PlowDimRepresentedHyperplaneIndex K F (n + 1) →
          PlowDimRepresentedHyperplaneIndex K F (n + 1) → ManifoldAmbient F n)
    (hcover :
      ∀ i j w : PlowDimRepresentedHyperplaneIndex K F (n + 1),
        (hne : i ≠ j) →
        (hnon :
          ¬ plowDimFixedCoreSection8Consistent
            (K := K) (F := F) (k := n + 1) localPolynomial i j) →
        commonNeighborEvent
            (plowDimFixedCoreSection8OffDiagonalRelation
              (K := K) (F := F) (k := n + 1) localPolynomial)
            i j w →
          Bad i j w ∨
            MvPolynomial.eval (spotPoint i j w)
              (C.discrepancy i j hne hnon) = 0)
    (hBad :
      ∀ i j : PlowDimRepresentedHyperplaneIndex K F (n + 1), i ≠ j →
        ¬ plowDimFixedCoreSection8Consistent
          (K := K) (F := F) (k := n + 1) localPolynomial i j →
          eventProb (Bad i j) ≤ β)
    (hpoint :
      ∀ i j : PlowDimRepresentedHyperplaneIndex K F (n + 1), i ≠ j →
        ¬ plowDimFixedCoreSection8Consistent
          (K := K) (F := F) (k := n + 1) localPolynomial i j →
          PointMarginalDomination (spotPoint i j)) :
    AlmostTransitive
      (plowDimFixedCoreSection8OffDiagonalRelation
        (K := K) (F := F) (k := n + 1) localPolynomial)
      (β + (d : ℝ) / (Fintype.card F : ℝ)) := by
  classical
  apply
    almostTransitive_plowDimFixedCoreSection8OffDiagonalRelation_of_commonNeighbor_spotting
      (K := K) (F := F) (k := n + 1)
      (localPolynomial := localPolynomial)
      Bad spotPoint C.totalDiscrepancy
  · intro i j w hne hnon hcommon
    simpa [plowDimFixedCoreSection8CommonNeighborSpottingZero, totalDiscrepancy, hne, hnon]
      using hcover i j w hne hnon hcommon
  · exact hBad
  · exact hpoint
  · intro i j hne hnon
    simpa [totalDiscrepancy, hne, hnon] using C.discrepancy_ne_zero i j hne hnon
  · intro i j hne hnon
    simpa [totalDiscrepancy, hne, hnon] using
      C.discrepancy_totalDegree_le hdegree i j hne hnon

end PlowDimFixedCoreSection8CanonicalCommonNeighborDiscrepancyContract

end

end
end PCP.MRLowDegree
