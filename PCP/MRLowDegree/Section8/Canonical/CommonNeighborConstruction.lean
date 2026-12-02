import PCP.MRLowDegree.Section8.Canonical.FiberDistribution
import PCP.MRLowDegree.Section8.Canonical.SamplerCounting
import PCP.MRLowDegree.Section8.Chart.FaithfulReading
import PCP.MRLowDegree.Section8.GoingUp.PrimitiveConstruction

/-!
# Constructing the common-neighbor spotting geometry

This file constructs, for every degree-bounded family of local polynomials, the common-neighbor
spotting data `PlowDimFixedCoreSection8CanonicalCommonNeighborGeometry localPolynomial βAT dAT`
used in Section 8 for Lemma 7.1 (almost transitivity) of Moshkovitz–Raz (MR), *Sub-constant
error low degree test of almost-linear size*. This is the spotting geometry of the consistency
graph `G_T` (MR §7.1 constructs the graph, §7.2 proves almost transitivity; Raz–Safra [RS97],
Claim 3, gives the shape `β(G_T) ≤ α + 1/|F|`).

## How the data are assembled

```
goingUpCommonNeighborWitnessFamily          (GoingUp.PrimitiveConstruction)
  ⟶ FaithfulCommonNeighborChartReadingFamily (RS97 Claim-3 reading)
  ⟶ DistinctNonedge.SpottingGeometry  G       (success_cover derived by construction)
commonNeighborFiberWitnessFamily  W           (§8.2 list-decoded neighbour)
pairFiberCountingFamily           C           (§7.2 finite uniformity counting)
  ⟶ CanonicalCommonNeighborFiberDistribution  (canonicalCommonNeighborFiberDistribution_of_witnessPairCounting)
  ⟶ Fiberization (β = 1/|K|)                   (toFiberization)
  ⟶ CanonicalCommonNeighborGeometry (d = degree bound)   (toCanonicalCommonNeighborGeometry)
```

The `1/|K|` term is the §7.2 bad-event term `1/|ℍ|` (`K` is the subfield `ℍ`),
and the `d/|F|` term in `.almostTransitive` is the §7.2 Schwartz–Zippel term;
together they give the bound `1/|ℍ| + d/|F|` of MR Lemma 7.1, of the shape `α + 1/|F|` of
RS97 Claim 3.

## Main results

* `canonicalCommonNeighborGeometry_of_fiberization`: from a faithful chart-reading family and a
  fiberization at `βAT` for the given local polynomials, the spotting data
  `CanonicalCommonNeighborGeometry localPolynomial βAT ((n+1)*d0)`.
* `canonicalCommonNeighborField_of_goingUpAndFiberization`: the same for every degree-bounded
  family of local polynomials at once, from a going-up chart-data family.
* `canonicalCommonNeighborGeometry_of_witnessPairCounting`: from a distinct-nonedge spotting
  geometry, a common-neighbour fiber-witness family and a pair-fiber counting family, the
  spotting data `CanonicalCommonNeighborGeometry localPolynomial (1/|K|) d`, with the §7.2
  bad-event probability equal to the paper's `1/|K|`.
* `almostTransitive_of_witnessPairCounting`: the resulting Lemma 7.1, almost transitivity with
  error `1/|K| + d/|F|`.

## Inputs

The remaining content of MR §7/§8 enters as hypotheses of these definitions:

* the going-up common-neighbour witness family
  `PlowDimFixedCoreSection8GoingUpCommonNeighborWitnessFamily`
  (the §8.2 list-decoded neighbour `Q ≡ A` through the chart point, read at a single point as
  in RS97 Claim 3; see `PCP.MRLowDegree.Section8.GoingUp.PrimitiveConstruction`), and
* the fiberization or pair-fiber counting data
  (`PlowDimFixedCoreSection8CanonicalCommonNeighborFiberization`,
  `PlowDimFixedCoreSection8CommonNeighborPairFiberCountingFamily`), the §7.2 finite uniformity
  bound `Pr[s₃ bad] ≤ 1/|ℍ|` (MR eq. (3)).
-/

namespace PCP.MRLowDegree
section
open Section8.DistinctNonedge
open DHK

open PCP.Graph PCP.MRLowDegree.ReedMuller

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]
variable {n d0 : ℕ}

/-!
## Spotting data from a fiberization at `βAT`

The discrepancy degree is the local degree bound `(n+1)*d0` of the paper, the same as the
hypothesis on the local polynomials.
-/

/--
Common-neighbor spotting data from a fiberization at `βAT`.

For a family of local polynomials of total degree at most `(n+1)*d0`, the distinct-nonedge
spotting geometry obtained from the chart-reading family `R`, together with a fiberization at
`βAT`, gives spotting data with bad-event probability `βAT` and discrepancy degree `(n+1)*d0`.
This is `toCanonicalCommonNeighborGeometry` applied to the fiberization.
-/
def canonicalCommonNeighborGeometry_of_fiberization
    {B : ManifoldAmbient F (n + 2) → F}
    {βAT : ℝ}
    (R :
      PlowDimFixedCoreSection8FaithfulCommonNeighborChartReadingFamily
        (K := K) (F := F) (n := n) (B := B) (d0 := d0))
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F (n + 1) →
        MvPolynomial (Fin (n + 1)) F)
    (hdegree :
      ∀ i : PlowDimRepresentedHyperplaneIndex K F (n + 1),
        (localPolynomial i).totalDegree ≤ (n + 1) * d0)
    (Φ :
      PlowDimFixedCoreSection8CanonicalCommonNeighborFiberization
        (K := K) (F := F) (n := n) B localPolynomial
        (spottingGeometryOfFaithfulChartReadingFamily
          (K := K) (F := F) (n := n) (B := B) (d0 := d0) R
          localPolynomial hdegree)
        βAT) :
    PlowDimFixedCoreSection8CanonicalCommonNeighborGeometry
      (K := K) (F := F) (k := n + 1) localPolynomial βAT ((n + 1) * d0) :=
  Φ.toCanonicalCommonNeighborGeometry hdegree

/--
Common-neighbor spotting data for every family of local polynomials.

For *every* family of local polynomials of total degree at most `(n+1)*d0`, the going-up
chart-data family `D` and a fiberization `Fz` for that family give spotting data with
bad-event probability `βAT`, via `canonicalCommonNeighborGeometry_of_fiberization`.
-/
def canonicalCommonNeighborField_of_goingUpAndFiberization
    {B : ManifoldAmbient F (n + 2) → F}
    {βAT : ℝ}
    (D :
      PlowDimFixedCoreSection8GoingUpCommonNeighborChartDataFamily
        (K := K) (F := F) (n := n) (B := B) (d0 := d0))
    (Fz :
      ∀ (localPolynomial :
          PlowDimRepresentedHyperplaneIndex K F (n + 1) →
            MvPolynomial (Fin (n + 1)) F)
        (hdegree :
          ∀ i : PlowDimRepresentedHyperplaneIndex K F (n + 1),
            (localPolynomial i).totalDegree ≤ (n + 1) * d0),
          PlowDimFixedCoreSection8CanonicalCommonNeighborFiberization
            (K := K) (F := F) (n := n) B localPolynomial
            (spottingGeometryOfFaithfulChartReadingFamily
              (K := K) (F := F) (n := n) (B := B) (d0 := d0)
              (PlowDimFixedCoreSection8FaithfulCommonNeighborChartReadingFamily.ofGoingUpCommonNeighborChartDataFamily
                (K := K) (F := F) (n := n) (B := B) (d0 := d0) D)
              localPolynomial hdegree)
            βAT) :
    ∀ localPolynomial :
        PlowDimRepresentedHyperplaneIndex K F (n + 1) →
          MvPolynomial (Fin (n + 1)) F,
      (∀ i : PlowDimRepresentedHyperplaneIndex K F (n + 1),
        (localPolynomial i).totalDegree ≤ (n + 1) * d0) →
        PlowDimFixedCoreSection8CanonicalCommonNeighborGeometry
          (K := K) (F := F) (k := n + 1) localPolynomial βAT ((n + 1) * d0) :=
  fun localPolynomial hdegree =>
    canonicalCommonNeighborGeometry_of_fiberization
      (K := K) (F := F) (n := n) (d0 := d0) (B := B) (βAT := βAT)
      (PlowDimFixedCoreSection8FaithfulCommonNeighborChartReadingFamily.ofGoingUpCommonNeighborChartDataFamily
        (K := K) (F := F) (n := n) (B := B) (d0 := d0) D)
      localPolynomial hdegree (Fz localPolynomial hdegree)

/-!
## Spotting data with `β = 1/|K|` from witness and counting data

Here the bad-event probability is the §7.2 value `1/|ℍ| = 1/|K|`, obtained from a
common-neighbour fiber-witness family (the §8.2 list-decoded neighbour) and a
pair-fiber counting family (the §7.2 finite uniformity bound). The discrepancy
degree is any common upper bound `d` on the degrees of the local polynomials.
-/

/--
Common-neighbor spotting data with `β = 1/|K|`.

From the distinct-nonedge spotting geometry `G`, a common-neighbour fiber-witness
family `W` and a pair-fiber counting family `C`, this builds the spotting data with
bad-event probability `1/|K|` (the §7.2 value) and discrepancy degree `d`, by
`canonicalCommonNeighborFiberDistribution_of_witnessPairCounting`,
then `toFiberization` (which fixes `β = 1/|K|`), then
`toCanonicalCommonNeighborGeometry`.
-/
def canonicalCommonNeighborGeometry_of_witnessPairCounting
    {B : ManifoldAmbient F (n + 2) → F}
    {localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F (n + 1) →
        MvPolynomial (Fin (n + 1)) F}
    {d : ℕ}
    (G :
      SpottingGeometry
        (K := K) (F := F) (n := n) B localPolynomial)
    (W :
      PlowDimFixedCoreSection8CommonNeighborFiberWitnessFamily
        (K := K) (F := F) (n := n) B localPolynomial)
    (C :
      PlowDimFixedCoreSection8CommonNeighborPairFiberCountingFamily
        (K := K) (F := F) (n := n) localPolynomial
        (plowDimFixedCoreSection8CommonNeighborToPairFiberMapOfWitnessFamily
          (K := K) (F := F) (n := n) W))
    (hdegree :
      ∀ i : PlowDimRepresentedHyperplaneIndex K F (n + 1),
        (localPolynomial i).totalDegree ≤ d) :
    PlowDimFixedCoreSection8CanonicalCommonNeighborGeometry
      (K := K) (F := F) (k := n + 1) localPolynomial
      (1 / (Fintype.card K : ℝ)) d :=
  ((canonicalCommonNeighborFiberDistribution_of_witnessPairCounting
      (K := K) (F := F) (n := n) G W C).toFiberization).toCanonicalCommonNeighborGeometry
    hdegree

omit [Fintype Fˣ] in
/--
MR Lemma 7.1 (almost transitivity) from witness and counting data: the off-diagonal consistency
relation is `(1/|K| + d/|F|)`-almost transitive, the §7.2 error (of the shape of RS97 Claim 3).
This is `.almostTransitive` applied to `canonicalCommonNeighborGeometry_of_witnessPairCounting`.
-/
theorem almostTransitive_of_witnessPairCounting
    {B : ManifoldAmbient F (n + 2) → F}
    {localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F (n + 1) →
        MvPolynomial (Fin (n + 1)) F}
    {d : ℕ}
    (G :
      SpottingGeometry
        (K := K) (F := F) (n := n) B localPolynomial)
    (W :
      PlowDimFixedCoreSection8CommonNeighborFiberWitnessFamily
        (K := K) (F := F) (n := n) B localPolynomial)
    (C :
      PlowDimFixedCoreSection8CommonNeighborPairFiberCountingFamily
        (K := K) (F := F) (n := n) localPolynomial
        (plowDimFixedCoreSection8CommonNeighborToPairFiberMapOfWitnessFamily
          (K := K) (F := F) (n := n) W))
    (hdegree :
      ∀ i : PlowDimRepresentedHyperplaneIndex K F (n + 1),
        (localPolynomial i).totalDegree ≤ d) :
    AlmostTransitive
      (plowDimFixedCoreSection8OffDiagonalRelation
        (K := K) (F := F) (k := n + 1) localPolynomial)
      (1 / (Fintype.card K : ℝ) + (d : ℝ) / (Fintype.card F : ℝ)) :=
  PlowDimFixedCoreSection8CanonicalCommonNeighborGeometry.almostTransitive
    (K := K) (F := F) (k := n + 1)
    (localPolynomial := localPolynomial)
    (β := 1 / (Fintype.card K : ℝ)) (d := d)
    (canonicalCommonNeighborGeometry_of_witnessPairCounting
      (K := K) (F := F) (n := n) (d := d) G W C hdegree)

end

end
end PCP.MRLowDegree
