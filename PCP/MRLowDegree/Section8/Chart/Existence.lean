import PCP.MRLowDegree.Section8.Spotting.Geometry

/-!
# Intersection charts and the Section 8 bad-polynomial bound

In Section 8 of Moshkovitz–Raz, *Sub-constant error low degree test of almost-linear size*, two
distinct hyperplanes whose local polynomials disagree on their intersection are handled by
restricting both polynomials to the intersection, a codimension-two flat; their difference there
is a nonzero discrepancy polynomial (`PCP.MRLowDegree.Section8.Spotting.Geometry`).

This file defines `PlowDimFixedCoreSection8OffDiagonalIntersectionChartExistence`, the assertion
that every such pair has a represented intersection chart, and the fiberwise spotting data built
on a chart. From a spotting family it derives the bound `1 / |K| + d / |F|` on the
successful-nonedge event (`eventProb_successfulNonedgeBadPoly_le_inv_card_add_degree_div_card`).
-/

namespace PCP.MRLowDegree
section
open PCP.MRLowDegree.ReedMuller Probability PCP.MRLowDegree.ReedMuller Probability

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]
variable {k : ℕ}

/--
An intersection chart for every pair `i ≠ j` of represented hyperplanes whose local polynomials
are not consistent: a represented codimension-two flat whose carrier is the intersection of the
two hyperplanes.
-/
structure PlowDimFixedCoreSection8OffDiagonalIntersectionChartExistence
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F) where
  chart :
    ∀ i j : PlowDimRepresentedHyperplaneIndex K F k, i ≠ j →
      ¬ plowDimFixedCoreSection8Consistent
        (K := K) (F := F) (k := k) localPolynomial i j →
        PlowDimFixedCoreSection8IntersectionChart (K := K) (F := F) i j

namespace PlowDimFixedCoreSection8OffDiagonalIntersectionChartExistence

variable {localPolynomial :
  PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F}
omit [DecidableEq F] [Fintype Fˣ] in
/-- A distinct nonedge of the off-diagonal relation supplies an intersection chart. -/
def chartOfOffDiagonalNonedge
    (E :
      PlowDimFixedCoreSection8OffDiagonalIntersectionChartExistence
        (K := K) (F := F) (k := k) localPolynomial)
    {i j : PlowDimRepresentedHyperplaneIndex K F k}
    (hne : i ≠ j)
    (hnonedge :
      ¬ plowDimFixedCoreSection8OffDiagonalRelation
        (K := K) (F := F) (k := k) localPolynomial i j) :
    PlowDimFixedCoreSection8IntersectionChart (K := K) (F := F) i j :=
  E.chart i j hne
    ((not_plowDimFixedCoreSection8OffDiagonalRelation_iff_not_consistent_of_ne
      (K := K) (F := F) (k := k) (localPolynomial := localPolynomial) hne).1 hnonedge)

end PlowDimFixedCoreSection8OffDiagonalIntersectionChartExistence

/--
Spotting data for one pair `(i, j)` of represented hyperplanes: an intersection chart, and a map
`spotPoint` from pair fibers to chart coordinates with marginal dominated by the uniform
distribution, such that every fiber on which both hyperplanes succeed is either tangent to the
chart (`fiberBadGeometry`, from `PCP.MRLowDegree.Section8.Chart.IntersectionGeometry`) or has
the chart discrepancy polynomial vanishing at its spot point.
-/
structure PlowDimFixedCoreSection8FiberChartSpottingData
    (B : ManifoldAmbient F (k + 1) → F)
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (i j : PlowDimRepresentedHyperplaneIndex K F k) where
  chart : PlowDimFixedCoreSection8IntersectionChart (K := K) (F := F) i j
  spotPoint : PlowDimFixedCoreSection8PairFiber K F k → ManifoldAmbient F (k - 1)
  spotPoint_marginal : PointMarginalDomination spotPoint
  success_cover :
    ∀ fiber : PlowDimFixedCoreSection8PairFiber K F k,
      plowDimFixedCoreSection8FiberSuccess
        (K := K) (F := F) (k := k) B localPolynomial i j fiber →
        chart.fiberBadGeometry fiber ∨
          MvPolynomial.eval (spotPoint fiber)
            (chart.discrepancyPolynomial localPolynomial) = 0

/--
Spotting data for every nonedge `(i, j)` of the consistency graph, together with the assertion
that every nonedge is inconsistent (`not_consistent`), which makes the discrepancy polynomials
nonzero.

The nonedges include the diagonal pairs `(i, i)`, which are always consistent. So
`not_consistent` fails at `(i, i)`, and the structure has no instance unless there are no
represented hyperplanes. `PCP.MRLowDegree.Section8.Chart.DistinctPair` and
`PCP.MRLowDegree.Section8.Chart.Diagonal` treat diagonal pairs separately.
-/
structure PlowDimFixedCoreSection8SuccessfulNonedgeChartSpottingFamily
    (B : ManifoldAmbient F (k + 1) → F)
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F) where
  data :
    ∀ i j : PlowDimRepresentedHyperplaneIndex K F k,
      ¬ plowDimFixedCoreSection8OffDiagonalRelation
        (K := K) (F := F) (k := k) localPolynomial i j →
        PlowDimFixedCoreSection8FiberChartSpottingData
          (K := K) (F := F) (k := k) B localPolynomial i j
  not_consistent :
    ∀ i j : PlowDimRepresentedHyperplaneIndex K F k,
      (hnonedge :
        ¬ plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := k) localPolynomial i j) →
        ¬ plowDimFixedCoreSection8Consistent
          (K := K) (F := F) (k := k) localPolynomial i j

namespace PlowDimFixedCoreSection8SuccessfulNonedgeChartSpottingFamily

variable {B : ManifoldAmbient F (k + 1) → F}
variable {localPolynomial :
  PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F}
variable (G :
  PlowDimFixedCoreSection8SuccessfulNonedgeChartSpottingFamily
    (K := K) (F := F) (k := k) B localPolynomial)

/-- The chart-tangency event of the pair `(i, j)`, extended by `False` to edges. -/
def badGeometry
    (i j : PlowDimRepresentedHyperplaneIndex K F k)
    (fiber : PlowDimFixedCoreSection8PairFiber K F k) : Prop := by
  classical
  exact
    if hnonedge :
        ¬ plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := k) localPolynomial i j then
      (data G i j hnonedge).chart.fiberBadGeometry fiber
    else
      False

/-- The spot point of the pair `(i, j)`, extended by `0` to edges. -/
def spotPoint
    (i j : PlowDimRepresentedHyperplaneIndex K F k)
    (fiber : PlowDimFixedCoreSection8PairFiber K F k) :
    ManifoldAmbient F (k - 1) := by
  classical
  exact
    if hnonedge :
        ¬ plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := k) localPolynomial i j then
      (data G i j hnonedge).spotPoint fiber
    else
      0

/--
The chart discrepancy polynomial of the pair `(i, j)`, extended by `0` to edges.
-/
def discrepancy
    (i j : PlowDimRepresentedHyperplaneIndex K F k) :
    MvPolynomial (Fin (k - 1)) F := by
  classical
  exact
    if hnonedge :
        ¬ plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := k) localPolynomial i j then
      (data G i j hnonedge).chart.discrepancyPolynomial localPolynomial
    else
      0

omit [DecidableEq F] [Fintype Fˣ] in
/-- On a nonedge, every fiber on which both hyperplanes succeed lies in `badGeometry` or has
`discrepancy` vanishing at its spot point. -/
theorem cover
    {i j : PlowDimRepresentedHyperplaneIndex K F k}
    (hnonedge :
      ¬ plowDimFixedCoreSection8OffDiagonalRelation
        (K := K) (F := F) (k := k) localPolynomial i j)
    (fiber : PlowDimFixedCoreSection8PairFiber K F k)
    (hsuccess :
      plowDimFixedCoreSection8FiberSuccess
        (K := K) (F := F) (k := k) B localPolynomial i j fiber) :
    badGeometry G i j fiber ∨
      plowDimFixedCoreSection8FiberSpottingZero
        (K := K) (F := F) (k := k)
        (spotPoint G) (discrepancy G) i j fiber := by
  classical
  simpa [badGeometry, spotPoint, discrepancy,
    plowDimFixedCoreSection8FiberSpottingZero, hnonedge] using
    (data G i j hnonedge).success_cover fiber hsuccess

omit [DecidableEq F] [Fintype Fˣ] in
/-- On a nonedge, the chart-tangency event has probability at most `1 / |K|`. -/
theorem eventProb_badGeometry_le_inv_card
    {i j : PlowDimRepresentedHyperplaneIndex K F k}
    (hnonedge :
      ¬ plowDimFixedCoreSection8OffDiagonalRelation
        (K := K) (F := F) (k := k) localPolynomial i j) :
    eventProb (badGeometry G i j) ≤ 1 / (Fintype.card K : ℝ) := by
  classical
  rw [show badGeometry G i j = (data G i j hnonedge).chart.fiberBadGeometry by
    funext fiber
    simp [badGeometry, hnonedge]]
  exact (data G i j hnonedge).chart.eventProb_fiberBadGeometry_le_inv_card

omit [DecidableEq F] [Fintype Fˣ] in
/-- On a nonedge, the spot point has marginal dominated by the uniform distribution. -/
theorem spotPoint_marginal
    {i j : PlowDimRepresentedHyperplaneIndex K F k}
    (hnonedge :
      ¬ plowDimFixedCoreSection8OffDiagonalRelation
        (K := K) (F := F) (k := k) localPolynomial i j) :
    PointMarginalDomination (spotPoint G i j) := by
  classical
  rw [show spotPoint G i j = (data G i j hnonedge).spotPoint by
    funext fiber
    simp [spotPoint, hnonedge]]
  exact (data G i j hnonedge).spotPoint_marginal

omit [Fintype Fˣ] in
/-- On a nonedge, the chart discrepancy polynomial is nonzero. -/
theorem discrepancy_ne_zero
    {i j : PlowDimRepresentedHyperplaneIndex K F k}
    (hnonedge :
      ¬ plowDimFixedCoreSection8OffDiagonalRelation
        (K := K) (F := F) (k := k) localPolynomial i j) :
    discrepancy G i j ≠ 0 := by
  classical
  simpa [discrepancy, hnonedge] using
    (data G i j hnonedge).chart.discrepancyPolynomial_ne_zero_of_not_consistent
      (not_consistent G i j hnonedge)

omit [DecidableEq F] [Fintype Fˣ] in
/--
If every local polynomial has total degree at most `d`, so does the chart discrepancy of every
nonedge.
-/
theorem discrepancy_totalDegree_le
    {d : ℕ}
    (hdegree :
      ∀ i : PlowDimRepresentedHyperplaneIndex K F k,
        (localPolynomial i).totalDegree ≤ d)
    {i j : PlowDimRepresentedHyperplaneIndex K F k}
    (hnonedge :
      ¬ plowDimFixedCoreSection8OffDiagonalRelation
        (K := K) (F := F) (k := k) localPolynomial i j) :
    (discrepancy G i j).totalDegree ≤ d := by
  classical
  simpa [discrepancy, hnonedge] using
    (data G i j hnonedge).chart.discrepancyPolynomial_totalDegree_le
      localPolynomial (hdegree i) (hdegree j)

omit [Fintype Fˣ] in
/--
If every local polynomial has total degree at most `d`, a spotting family bounds the
successful-nonedge event by `1 / |K| + d / |F|`. (The hypothesis is satisfiable only when there
are no represented hyperplanes; see the structure's docstring.)
-/
theorem eventProb_successfulNonedgeBadPoly_le_inv_card_add_degree_div_card
    {d : ℕ}
    (G :
      PlowDimFixedCoreSection8SuccessfulNonedgeChartSpottingFamily
        (K := K) (F := F) (k := k) B localPolynomial)
    (hdegree :
      ∀ i : PlowDimRepresentedHyperplaneIndex K F k,
        (localPolynomial i).totalDegree ≤ d) :
    eventProb
        (plowDimFixedCoreSection8SuccessfulNonedgeBadPoly
          (K := K) (F := F) (k := k) B localPolynomial) ≤
      1 / (Fintype.card K : ℝ) + (d : ℝ) / (Fintype.card F : ℝ) := by
  exact
    eventProb_plowDimFixedCoreSection8SuccessfulNonedgeBadPoly_le_inv_card_add_degree_div_card_of_fiber_spotting
      (K := K) (F := F) (k := k) (n := k - 1) (d := d)
      B localPolynomial (badGeometry G) (spotPoint G) (discrepancy G)
      (by
        intro i j hnonedge fiber hsuccess
        exact cover G hnonedge fiber hsuccess)
      (by
        intro i j hnonedge
        exact eventProb_badGeometry_le_inv_card G hnonedge)
      (by
        intro i j hnonedge
        exact spotPoint_marginal G hnonedge)
      (by
        intro i j hnonedge
        exact discrepancy_ne_zero G hnonedge)
      (by
        intro i j hnonedge
        exact discrepancy_totalDegree_le G hdegree hnonedge)

end PlowDimFixedCoreSection8SuccessfulNonedgeChartSpottingFamily

end

end
end PCP.MRLowDegree
