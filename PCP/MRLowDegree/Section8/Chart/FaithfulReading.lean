import PCP.MRLowDegree.Section8.Spotting.GeometryAssembly
import PCP.MRLowDegree.Section8.Canonical.SamplerCounting

/-!
# Single-point chart readings (Raz–Safra Claim 3)

Section 8 of Moshkovitz–Raz, *Sub-constant error low degree test of almost-linear size*, follows
Claim 3 of Raz–Safra, *A sub-constant error-probability low-degree test* (RS97). There a common
neighbour `p₃` of two planes reads the table at the single point `x ∈ p₃ ∩ ℓ` that lies in
`p₁`, `p₂` and `p₃`, and agrees with both endpoint decoders there. A reading of `B` at the two
distinct points `Hᵢ.point fiber.2` and `Hⱼ.point fiber.2` (as in
`PlowDimFixedCoreSection8CommonNeighborFiberWitness`) cannot force the two local views to agree
on the codimension-two intersection; see `PCP.MRLowDegree.Sampling.FaithfulGoingUp`.

The structure `PlowDimFixedCoreSection8FaithfulCommonNeighborChartReading` holds a
`FaithfulChartReading`: for every distinct nonedge `(i, j)` and every coordinate `a` of the
intersection chart `C`, the value of `B` at `C.point a` matches both local decoders. From it,
`PlowDimFixedCoreSection8FaithfulCommonNeighborChartReading.spottingGeometry` builds the full
`SpottingGeometry` of a distinct nonedge, including its `success_cover` field, and the
`...Family` definitions do the same uniformly over all degree-bounded local decoder families.
The readings are obtained from `PlowDimFixedCoreSection8GoingUpCommonNeighborChartData` by
`faithfulChartReading_of_goingUpCommonNeighborChartData`.

A reading at every chart point forces both local views to agree on the whole intersection, which
is the consistency of `i` and `j`. So these hypotheses hold only when there is no distinct
nonedge (see the docstring of `FaithfulChartReading`).
-/

namespace PCP.MRLowDegree
section
open DHK

open PCP.Graph
open PCP.MRLowDegree.Section8.DistinctNonedge PCP.MRLowDegree.ReedMuller

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]
variable {n : ℕ}

variable {B : ManifoldAmbient F (n + 2) → F}
variable {localPolynomial :
  PlowDimRepresentedHyperplaneIndex K F (n + 1) →
    MvPolynomial (Fin (n + 1)) F}

/--
The single-point chart reading of RS97 Claim 3, as a structure holding a `FaithfulChartReading`:
for each distinct nonedge `(i, j)` and every coordinate `a` of the intersection chart, the value
of `B` at the intersection point `C.point a` matches both local decoders.

This implies that `i` and `j` are consistent, so it can hold only when there is no distinct
nonedge.
-/
structure PlowDimFixedCoreSection8FaithfulCommonNeighborChartReading
    (B : ManifoldAmbient F (n + 2) → F)
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F (n + 1) →
        MvPolynomial (Fin (n + 1)) F)
    (hcanon :
      Section8.DistinctNonedge.sameCarrierConsistent
        (K := K) (F := F) (k := n + 1) localPolynomial) where
  chart_reading :
    FaithfulChartReading
      (K := K) (F := F) (n := n) (B := B)
      (localPolynomial := localPolynomial) hcanon

omit [DecidableEq F] [Fintype Fˣ] in
/--
A going-up common-neighbour datum (a common neighbour through every chart intersection point,
with a reading of `B` there matching the left decoder) gives the single-point chart reading, by
`faithfulChartReading_of_goingUpCommonNeighborChartData`.
-/
theorem PlowDimFixedCoreSection8FaithfulCommonNeighborChartReading.ofGoingUpCommonNeighborChartData
    {hcanon :
      Section8.DistinctNonedge.sameCarrierConsistent
        (K := K) (F := F) (k := n + 1) localPolynomial}
    (D :
      PlowDimFixedCoreSection8GoingUpCommonNeighborChartData
        (K := K) (F := F) (n := n) (B := B)
        (localPolynomial := localPolynomial) hcanon) :
    PlowDimFixedCoreSection8FaithfulCommonNeighborChartReading
      (K := K) (F := F) (n := n) B localPolynomial hcanon where
  chart_reading :=
    faithfulChartReading_of_goingUpCommonNeighborChartData
      (K := K) (F := F) (n := n) (B := B)
      (localPolynomial := localPolynomial) hcanon D

namespace PlowDimFixedCoreSection8FaithfulCommonNeighborChartReading

variable {hcanon :
  Section8.DistinctNonedge.sameCarrierConsistent
    (K := K) (F := F) (k := n + 1) localPolynomial}
variable (R :
  PlowDimFixedCoreSection8FaithfulCommonNeighborChartReading
    (K := K) (F := F) (n := n) B localPolynomial hcanon)

/--
The distinct-nonedge `SpottingGeometry` obtained from a single-point chart reading, by
`distinctNonedgeSpottingGeometryOfFaithfulChartReading`; its `success_cover` field comes from
the reading.
-/
def spottingGeometry :
    SpottingGeometry
      (K := K) (F := F) (n := n) B localPolynomial :=
  distinctNonedgeSpottingGeometryOfFaithfulChartReading
    (K := K) (F := F) (n := n) (B := B)
    (localPolynomial := localPolynomial) hcanon R.chart_reading

end PlowDimFixedCoreSection8FaithfulCommonNeighborChartReading

/--
A single-point chart reading for every family of local polynomials of total degree at most
`(n + 1) * d0`, together with the same-carrier consistency `sameCarrierConsistent` of that
family.

This is a universal statement over all degree-bounded families. Since each single-point reading
forces consistency of every distinct nonedge, it can hold only if no such family has a distinct
nonedge.
-/
def PlowDimFixedCoreSection8FaithfulCommonNeighborChartReadingFamily
    (B : ManifoldAmbient F (n + 2) → F) (d0 : ℕ) : Type _ :=
  ∀ localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F (n + 1) →
        MvPolynomial (Fin (n + 1)) F,
    (∀ i : PlowDimRepresentedHyperplaneIndex K F (n + 1),
      (localPolynomial i).totalDegree ≤ (n + 1) * d0) →
      (hcanon :
        Section8.DistinctNonedge.sameCarrierConsistent
          (K := K) (F := F) (k := n + 1) localPolynomial) ×'
        PlowDimFixedCoreSection8FaithfulCommonNeighborChartReading
          (K := K) (F := F) (n := n) B localPolynomial hcanon

/--
A going-up common-neighbour chart datum (`PlowDimFixedCoreSection8GoingUpCommonNeighborChartData`)
for every family of local polynomials of total degree at most `(n + 1) * d0`, together with the
same-carrier consistency of that family.
-/
def PlowDimFixedCoreSection8GoingUpCommonNeighborChartDataFamily
    (B : ManifoldAmbient F (n + 2) → F) (d0 : ℕ) : Type _ :=
  ∀ localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F (n + 1) →
        MvPolynomial (Fin (n + 1)) F,
    (∀ i : PlowDimRepresentedHyperplaneIndex K F (n + 1),
      (localPolynomial i).totalDegree ≤ (n + 1) * d0) →
      (hcanon :
        Section8.DistinctNonedge.sameCarrierConsistent
          (K := K) (F := F) (k := n + 1) localPolynomial) ×'
        PlowDimFixedCoreSection8GoingUpCommonNeighborChartData
          (K := K) (F := F) (n := n) (B := B) (localPolynomial := localPolynomial) hcanon

/--
A family of going-up common-neighbour chart data gives a family of single-point chart readings,
by `ofGoingUpCommonNeighborChartData` at each local decoder family.
-/
def PlowDimFixedCoreSection8FaithfulCommonNeighborChartReadingFamily.ofGoingUpCommonNeighborChartDataFamily
    {B : ManifoldAmbient F (n + 2) → F} {d0 : ℕ}
    (D :
      PlowDimFixedCoreSection8GoingUpCommonNeighborChartDataFamily
        (K := K) (F := F) (n := n) (B := B) (d0 := d0)) :
    PlowDimFixedCoreSection8FaithfulCommonNeighborChartReadingFamily
      (K := K) (F := F) (n := n) (B := B) (d0 := d0) :=
  fun localPolynomial hdegree =>
    ⟨(D localPolynomial hdegree).1,
      PlowDimFixedCoreSection8FaithfulCommonNeighborChartReading.ofGoingUpCommonNeighborChartData
        (K := K) (F := F) (n := n) (B := B)
        (localPolynomial := localPolynomial) (D localPolynomial hdegree).2⟩

/--
A family of single-point chart readings gives, for every family of local polynomials of total
degree at most `(n + 1) * d0`, the distinct-nonedge `SpottingGeometry`.
-/
def spottingGeometryOfFaithfulChartReadingFamily
    {B : ManifoldAmbient F (n + 2) → F} {d0 : ℕ}
    (R :
      PlowDimFixedCoreSection8FaithfulCommonNeighborChartReadingFamily
        (K := K) (F := F) (n := n) (B := B) (d0 := d0)) :
    ∀ localPolynomial :
        PlowDimRepresentedHyperplaneIndex K F (n + 1) →
          MvPolynomial (Fin (n + 1)) F,
      (∀ i : PlowDimRepresentedHyperplaneIndex K F (n + 1),
        (localPolynomial i).totalDegree ≤ (n + 1) * d0) →
        SpottingGeometry
          (K := K) (F := F) (n := n) B localPolynomial :=
  fun localPolynomial hdegree => (R localPolynomial hdegree).2.spottingGeometry

end

end
end PCP.MRLowDegree
