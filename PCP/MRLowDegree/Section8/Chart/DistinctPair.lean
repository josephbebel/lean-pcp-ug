import PCP.MRLowDegree.Section8.Chart.Diagonal
import PCP.MRLowDegree.Section8.Chart.Existence

/-!
# Section 8 distinct-pair chart bound

Section 8 of Moshkovitz–Raz, *Sub-constant error low degree test of almost-linear size*, bounds
the probability of the event `plowDimFixedCoreSection8SuccessfulNonedgeBadPoly`. The loopless
Section 8 graph makes every diagonal pair a graph nonedge, while the represented-intersection
chart geometry only applies to distinct hyperplanes. This module states the bound keeping those
two effects separate: diagonal pairs pay the explicit finite loss from
`PCP.MRLowDegree.Section8.Chart.Diagonal`, and the chart/spotting geometry is only
required on distinct nonedges.
-/

namespace PCP.MRLowDegree
section
open DHK

open PCP.Graph PCP.MRLowDegree.ReedMuller Probability

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]
variable {k : ℕ}

/--
Chart spotting data for every distinct fixed-pair nonedge of the concrete
`SuccessfulNonedgeBadPoly` event: for each pair `i ≠ j` not related by
`plowDimFixedCoreSection8OffDiagonalRelation`, a `PlowDimFixedCoreSection8FiberChartSpottingData`.

Unlike `PlowDimFixedCoreSection8SuccessfulNonedgeChartSpottingFamily`, this
structure has no diagonal case.  Raw inconsistency is recovered
from `i ≠ j` and the off-diagonal nonedge predicate, while diagonal samples
are handled by the explicit `1 / |V|` loss in the bound below.
-/
structure PlowDimFixedCoreSection8DistinctNonedgeChartSpottingFamily
    (B : ManifoldAmbient F (k + 1) → F)
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F) where
  data :
    ∀ i j : PlowDimRepresentedHyperplaneIndex K F k, i ≠ j →
      ¬ plowDimFixedCoreSection8OffDiagonalRelation
        (K := K) (F := F) (k := k) localPolynomial i j →
        PlowDimFixedCoreSection8FiberChartSpottingData
          (K := K) (F := F) (k := k) B localPolynomial i j

namespace PlowDimFixedCoreSection8DistinctNonedgeChartSpottingFamily

variable {B : ManifoldAmbient F (k + 1) → F}
variable {localPolynomial :
  PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F}
variable (G :
  PlowDimFixedCoreSection8DistinctNonedgeChartSpottingFamily
    (K := K) (F := F) (k := k) B localPolynomial)

/-- The bad-geometry event of the chart attached to `(i, j)`, extended by `False` to diagonal
pairs and to edges. -/
def badGeometry
    (i j : PlowDimRepresentedHyperplaneIndex K F k)
    (fiber : PlowDimFixedCoreSection8PairFiber K F k) : Prop := by
  classical
  exact
    if hne : i ≠ j then
      if hnonedge :
          ¬ plowDimFixedCoreSection8OffDiagonalRelation
            (K := K) (F := F) (k := k) localPolynomial i j then
        (G.data i j hne hnonedge).chart.fiberBadGeometry fiber
      else
        False
    else
      False

/-- The spotting point map of the data attached to `(i, j)`, extended by `0` to diagonal pairs
and to edges; only its distinct-nonedge fibers are used. -/
def spotPoint
    (i j : PlowDimRepresentedHyperplaneIndex K F k)
    (fiber : PlowDimFixedCoreSection8PairFiber K F k) :
    ManifoldAmbient F (k - 1) := by
  classical
  exact
    if hne : i ≠ j then
      if hnonedge :
          ¬ plowDimFixedCoreSection8OffDiagonalRelation
            (K := K) (F := F) (k := k) localPolynomial i j then
        (G.data i j hne hnonedge).spotPoint fiber
      else
        0
    else
      0

/-- The chart discrepancy polynomial of `(i, j)`, extended by `0` to diagonal pairs and to
edges; only its distinct-nonedge values are used. -/
def discrepancy
    (i j : PlowDimRepresentedHyperplaneIndex K F k) :
    MvPolynomial (Fin (k - 1)) F := by
  classical
  exact
    if hne : i ≠ j then
      if hnonedge :
          ¬ plowDimFixedCoreSection8OffDiagonalRelation
            (K := K) (F := F) (k := k) localPolynomial i j then
        (G.data i j hne hnonedge).chart.discrepancyPolynomial localPolynomial
      else
        0
    else
      0

omit [DecidableEq F] [Fintype Fˣ] in
/-- The supplied distinct chart geometry covers successful distinct-nonedge fibers. -/
theorem cover
    {i j : PlowDimRepresentedHyperplaneIndex K F k}
    (hne : i ≠ j)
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
    plowDimFixedCoreSection8FiberSpottingZero, hne, hnonedge] using
    (G.data i j hne hnonedge).success_cover fiber hsuccess

omit [DecidableEq F] [Fintype Fˣ] in
/-- The chart bad-geometry event of a distinct nonedge has probability at most `1 / |K|`. -/
theorem eventProb_badGeometry_le_inv_card
    {i j : PlowDimRepresentedHyperplaneIndex K F k}
    (hne : i ≠ j)
    (hnonedge :
      ¬ plowDimFixedCoreSection8OffDiagonalRelation
        (K := K) (F := F) (k := k) localPolynomial i j) :
    eventProb (badGeometry G i j) ≤ 1 / (Fintype.card K : ℝ) := by
  classical
  rw [show badGeometry G i j = (G.data i j hne hnonedge).chart.fiberBadGeometry by
    funext fiber
    simp [badGeometry, hne, hnonedge]]
  exact (G.data i j hne hnonedge).chart.eventProb_fiberBadGeometry_le_inv_card

omit [DecidableEq F] [Fintype Fˣ] in
/-- The selected distinct-nonedge chart point has dominated uniform marginal. -/
theorem spotPoint_marginal
    {i j : PlowDimRepresentedHyperplaneIndex K F k}
    (hne : i ≠ j)
    (hnonedge :
      ¬ plowDimFixedCoreSection8OffDiagonalRelation
        (K := K) (F := F) (k := k) localPolynomial i j) :
    PointMarginalDomination (spotPoint G i j) := by
  classical
  rw [show spotPoint G i j = (G.data i j hne hnonedge).spotPoint by
    funext fiber
    simp [spotPoint, hne, hnonedge]]
  exact (G.data i j hne hnonedge).spotPoint_marginal

omit [Fintype Fˣ] in
/-- The constructed chart discrepancy is nonzero on distinct raw-inconsistent nonedges. -/
theorem discrepancy_ne_zero
    {i j : PlowDimRepresentedHyperplaneIndex K F k}
    (hne : i ≠ j)
    (hnonedge :
      ¬ plowDimFixedCoreSection8OffDiagonalRelation
        (K := K) (F := F) (k := k) localPolynomial i j) :
    discrepancy G i j ≠ 0 := by
  classical
  have hraw :
      ¬ plowDimFixedCoreSection8Consistent
        (K := K) (F := F) (k := k) localPolynomial i j :=
    ((not_plowDimFixedCoreSection8OffDiagonalRelation_iff_not_consistent_of_ne
      (K := K) (F := F) (k := k) (localPolynomial := localPolynomial) hne).1 hnonedge)
  simpa [discrepancy, hne, hnonedge] using
    (G.data i j hne hnonedge).chart.discrepancyPolynomial_ne_zero_of_not_consistent hraw

omit [DecidableEq F] [Fintype Fˣ] in
/-- The constructed chart discrepancy inherits the local polynomial degree budget. -/
theorem discrepancy_totalDegree_le
    {d : ℕ}
    (hdegree :
      ∀ i : PlowDimRepresentedHyperplaneIndex K F k,
        (localPolynomial i).totalDegree ≤ d)
    {i j : PlowDimRepresentedHyperplaneIndex K F k}
    (hne : i ≠ j)
    (hnonedge :
      ¬ plowDimFixedCoreSection8OffDiagonalRelation
        (K := K) (F := F) (k := k) localPolynomial i j) :
    (discrepancy G i j).totalDegree ≤ d := by
  classical
  simpa [discrepancy, hne, hnonedge] using
    (G.data i j hne hnonedge).chart.discrepancyPolynomial_totalDegree_le
      localPolynomial (hdegree i) (hdegree j)

omit [Fintype Fˣ] in
/--
Main distinct-pair bound: the probability of `plowDimFixedCoreSection8SuccessfulNonedgeBadPoly`
is at most `1 / |V| + (1 / |K| + d / |F|)`, where `V` is the set of represented hyperplanes and
`d` bounds the total degree of every local polynomial. Diagonal pairs pay `1 / |V|`; every
distinct successful nonedge is covered by the represented-intersection chart geometry (cost
`1 / |K|`) and a degree-`d` spotting polynomial (cost `d / |F|`).
-/
theorem eventProb_successfulNonedgeBadPoly_le_diag_add_inv_card_add_degree_div_card
    {d : ℕ}
    (G :
      PlowDimFixedCoreSection8DistinctNonedgeChartSpottingFamily
        (K := K) (F := F) (k := k) B localPolynomial)
    (hdegree :
      ∀ i : PlowDimRepresentedHyperplaneIndex K F k,
        (localPolynomial i).totalDegree ≤ d) :
    eventProb
        (plowDimFixedCoreSection8SuccessfulNonedgeBadPoly
          (K := K) (F := F) (k := k) B localPolynomial) ≤
      1 / (Fintype.card (PlowDimRepresentedHyperplaneIndex K F k) : ℝ) +
        (1 / (Fintype.card K : ℝ) + (d : ℝ) / (Fintype.card F : ℝ)) := by
  have hcardF_pos : 0 < (Fintype.card F : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card F)
  have hzero_nonneg : 0 ≤ (d : ℝ) / (Fintype.card F : ℝ) := by
    exact div_nonneg (Nat.cast_nonneg d) (le_of_lt hcardF_pos)
  exact
    eventProb_plowDimFixedCoreSection8SuccessfulNonedgeBadPoly_le_diag_add_bad_add_zero
      (K := K) (F := F) (k := k)
      B localPolynomial (badGeometry G)
      (plowDimFixedCoreSection8FiberSpottingZero
        (K := K) (F := F) (k := k) (spotPoint G) (discrepancy G))
      (by positivity) hzero_nonneg
      (by
        intro i j hne hnonedge fiber hsuccess
        exact cover G hne hnonedge fiber hsuccess)
      (by
        intro i j hne hnonedge
        exact eventProb_badGeometry_le_inv_card G hne hnonedge)
      (by
        intro i j hne hnonedge
        exact
          eventProb_plowDimFixedCoreSection8FiberSpottingZero_le_degree_div_card
            (K := K) (F := F) (k := k)
            (spotPoint G) (discrepancy G)
            (spotPoint_marginal G hne hnonedge)
            (discrepancy_ne_zero G hne hnonedge)
            (discrepancy_totalDegree_le G hdegree hne hnonedge))

end PlowDimFixedCoreSection8DistinctNonedgeChartSpottingFamily

end

end
end PCP.MRLowDegree
