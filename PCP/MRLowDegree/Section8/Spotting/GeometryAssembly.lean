import PCP.MRLowDegree.Section8.Spotting.DiscrepancyRS97
import PCP.MRLowDegree.Section8.Spotting.PointConstruction
import PCP.MRLowDegree.Section8.Spotting.SuccessCover
import PCP.MRLowDegree.Sampling.FaithfulGoingUp

/-!
# Assembly of the Section 8 distinct-nonedge spotting geometry

For the Section 8 going-up step of Moshkovitz–Raz (MR), *Sub-constant error low degree test of
almost-linear size*, this file builds a `Section8.DistinctNonedge.SpottingGeometry` (and the
carrier-indexed variant `CarrierSpottingData`) from three pieces:

* **discrepancy** (`PCP.MRLowDegree.Section8.Spotting.DiscrepancyRS97`): the Schwartz–Zippel
  vanishing bound used by Lemma 7.1;
* **spotPoint** (`PCP.MRLowDegree.Section8.Spotting.PointConstruction`): the spotting
  point `spotPointProjection` and its dominated marginal
  `pointMarginalDomination_spotPointProjection`;
* **cover** (`PCP.MRLowDegree.Section8.Spotting.SuccessCover`): the cover reduction
  `fiberCover_of_localValue_agree`, which gives the `success_cover` field
  once the two restricted local views agree at the spotted chart coordinate on
  every successful fiber.

## What is constructed and what is a hypothesis

`SpottingGeometry` has four fields.  Three of them are constructed here:

* `sameCarrierConsistent`: the canonicality hypothesis `hcanon` (for carrier-indexed
  families it holds automatically, via `L.represented_sameCarrierConsistent`);
* `spotPoint`: the coordinate projection `spotPointProjection`;
* `spotPoint_marginal`: `pointMarginalDomination_spotPointProjection`.

The fourth field, `success_cover`, is reduced by `fiberCover_of_localValue_agree` to one
geometric hypothesis: **per-fiber local-view agreement** at the spotted coordinate on every
successful fiber of every distinct nonedge (`SpottingProjectionLocalViewAgree`, the hypothesis
`hagree`).  This is MR's transverse-cut statement: a transverse subfield line through the
sampled point meets the codimension-two intersection where a successful fiber forces both local
views to equal the proof `B`. It does not follow from `plowDimFixedCoreSection8FiberSuccess`,
because that success predicate does not record the line direction (see
`PCP.MRLowDegree.Section8.Spotting.SuccessCover`).

The later sections replace `hagree` by sampling hypotheses
(`FaithfulProjectionSuccess`, `FaithfulChartReading`,
`PlowDimFixedCoreSection8GoingUpCommonNeighborChartData`) from which the agreement follows by
construction.  The last two can hold only when there is no distinct represented nonedge (see
their docstrings).  The assembled geometry yields the canonical common-neighbor discrepancy
contract via `toCanonicalCommonNeighborDiscrepancyContract`.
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

/-!
## The geometric hypothesis

The hypothesis behind a full spotting geometry: for every
distinct represented nonedge and every *successful* pair fiber, the two
restricted local views of the distinct-nonedge chart agree at the
spotting point `spotPointProjection`.

By `PlowDimFixedCoreSection8IntersectionChart.eval_discrepancyPolynomial`, this
is equivalent to the discrepancy polynomial vanishing at the spotted
coordinate, which is the right disjunct of the distinct-nonedge fiber
cover.  It is a deterministic statement, MR's transverse-cut geometry.
-/

/--
Per-fiber local-view agreement at the spotting point `spotPointProjection`: for every distinct
represented nonedge and every successful pair fiber, the two restricted local views of the
intersection chart agree at the spotted coordinate.  This is the only geometric hypothesis of
`distinctNonedgeSpottingGeometryOfLocalViewAgree`.
-/
def SpottingProjectionLocalViewAgree
    (hcanon :
      Section8.DistinctNonedge.sameCarrierConsistent
        (K := K) (F := F) (k := n + 1) localPolynomial) : Prop :=
  ∀ i j : PlowDimRepresentedHyperplaneIndex K F (n + 1),
    (hne : i ≠ j) →
    (hnonedge :
      ¬ plowDimFixedCoreSection8OffDiagonalRelation
        (K := K) (F := F) (k := n + 1) localPolynomial i j) →
    ∀ fiber : PlowDimFixedCoreSection8PairFiber K F (n + 1),
      plowDimFixedCoreSection8FiberSuccess
          (K := K) (F := F) (k := n + 1) B localPolynomial i j fiber →
        (Section8.DistinctNonedge.chart (K := K) (F := F)
            (Section8.DistinctNonedge.direction_ne_of_nonedge_of_sameCarrierConsistent
              (K := K) (F := F) hcanon hne hnonedge)).leftLocalValue
            localPolynomial
            (spotPointProjection (K := K) (F := F) (n := n) fiber) =
          (Section8.DistinctNonedge.chart (K := K) (F := F)
              (Section8.DistinctNonedge.direction_ne_of_nonedge_of_sameCarrierConsistent
                (K := K) (F := F) hcanon hne hnonedge)).rightLocalValue
            localPolynomial
            (spotPointProjection (K := K) (F := F) (n := n) fiber)

omit [DecidableEq F] [Fintype Fˣ] in
/--
The local-view agreement hypothesis gives the projection-point success
cover (the `success_cover` field, specialized to `spotPointProjection`), via the
cover-reduction lemma `fiberCover_of_localValue_agree`.
-/
theorem spottingProjectionSuccessCover_of_localViewAgree
    (hcanon :
      Section8.DistinctNonedge.sameCarrierConsistent
        (K := K) (F := F) (k := n + 1) localPolynomial)
    (hagree :
      SpottingProjectionLocalViewAgree
        (K := K) (F := F) (n := n) (B := B)
        (localPolynomial := localPolynomial) hcanon) :
    SpottingProjectionSuccessCover
      (K := K) (F := F) (n := n) B localPolynomial hcanon := by
  intro i j hne hnonedge
  exact
    fiberCover_of_localValue_agree
      (K := K) (F := F)
      (Section8.DistinctNonedge.direction_ne_of_nonedge_of_sameCarrierConsistent
        (K := K) (F := F) hcanon hne hnonedge)
      (spotPointProjection (K := K) (F := F) (n := n))
      (hagree i j hne hnonedge)

/-!
## The assembled distinct-nonedge spotting geometry
-/

/--
**The Section 8 distinct-nonedge spotting geometry from local-view agreement.**

From same-carrier canonicality `hcanon` (automatic for carrier-indexed
families) and the per-fiber local-view agreement hypothesis `hagree`
(MR's transverse-cut geometry), this builds a `SpottingGeometry` with
`spotPoint := spotPointProjection`, `spotPoint_marginal` from
`pointMarginalDomination_spotPointProjection`, `sameCarrierConsistent := hcanon`, and
`success_cover` from `hagree`.
-/
def distinctNonedgeSpottingGeometryOfLocalViewAgree
    (hcanon :
      Section8.DistinctNonedge.sameCarrierConsistent
        (K := K) (F := F) (k := n + 1) localPolynomial)
    (hagree :
      SpottingProjectionLocalViewAgree
        (K := K) (F := F) (n := n) (B := B)
        (localPolynomial := localPolynomial) hcanon) :
    SpottingGeometry
      (K := K) (F := F) (n := n) B localPolynomial :=
  projectionGeometry
    (K := K) (F := F) (n := n) hcanon
    (spottingProjectionSuccessCover_of_localViewAgree
      (K := K) (F := F) (n := n) (B := B)
      (localPolynomial := localPolynomial) hcanon hagree)

/-!
## The canonical common-neighbor discrepancy contract

The spotting geometry gives discrepancy data for the common-neighbor spotting theorem: a
discrepancy polynomial for every distinct inconsistent pair, with the nonzero and low-degree
facts, as a `PlowDimFixedCoreSection8CanonicalCommonNeighborDiscrepancyContract`.
-/

/--
The `PlowDimFixedCoreSection8CanonicalCommonNeighborDiscrepancyContract` given by the spotting
geometry `distinctNonedgeSpottingGeometryOfLocalViewAgree`.
-/
def canonicalCommonNeighborDiscrepancyContractOfLocalViewAgree
    (hcanon :
      Section8.DistinctNonedge.sameCarrierConsistent
        (K := K) (F := F) (k := n + 1) localPolynomial)
    (hagree :
      SpottingProjectionLocalViewAgree
        (K := K) (F := F) (n := n) (B := B)
        (localPolynomial := localPolynomial) hcanon) :
    PlowDimFixedCoreSection8CanonicalCommonNeighborDiscrepancyContract
      (K := K) (F := F) (n := n) localPolynomial :=
  (distinctNonedgeSpottingGeometryOfLocalViewAgree
    (K := K) (F := F) (n := n) (B := B)
    (localPolynomial := localPolynomial) hcanon hagree).toCanonicalCommonNeighborDiscrepancyContract
/-!
## Raz–Safra (RS97) Claim 3 sampling: agreement by construction

The hypothesis `SpottingProjectionLocalViewAgree` asks that the two local views agree at the
spotted coordinate on every successful fiber. The fiber success predicate
`plowDimFixedCoreSection8FiberSuccess` reads the table `B` at *two distinct* ambient points, so
it does not force that agreement.

The RS97 sampling (`PCP.MRLowDegree.Sampling.FaithfulGoingUp`) reads `B` once, at the single
ambient intersection point `C.point a`, and checks *both* local decoders there.  When the
spotting coordinate is sampled with that predicate, the local-view agreement holds by
construction.  The predicate `FaithfulProjectionSuccess` records this success of the
distinct-nonedge chart at the projection coordinate, and
`spottingProjectionLocalViewAgree_of_faithfulProjectionSuccess` derives
`SpottingProjectionLocalViewAgree` from it.
-/

/--
Per-fiber success of the distinct-nonedge chart at the projection coordinate, in the sense of
RS97 Claim 3: on every successful fiber of every distinct nonedge, the table `B` read at the
single ambient intersection point `C.point (spotPointProjection fiber)` matches *both* local
decoders.  It implies local-view agreement directly.
-/
def FaithfulProjectionSuccess
    (hcanon :
      Section8.DistinctNonedge.sameCarrierConsistent
        (K := K) (F := F) (k := n + 1) localPolynomial) : Prop :=
  ∀ i j : PlowDimRepresentedHyperplaneIndex K F (n + 1),
    (hne : i ≠ j) →
    (hnonedge :
      ¬ plowDimFixedCoreSection8OffDiagonalRelation
        (K := K) (F := F) (k := n + 1) localPolynomial i j) →
    ∀ fiber : PlowDimFixedCoreSection8PairFiber K F (n + 1),
      plowDimFixedCoreSection8FiberSuccess
          (K := K) (F := F) (k := n + 1) B localPolynomial i j fiber →
        (Section8.DistinctNonedge.chart (K := K) (F := F)
            (Section8.DistinctNonedge.direction_ne_of_nonedge_of_sameCarrierConsistent
              (K := K) (F := F) hcanon hne hnonedge)).FaithfulFiberSuccess
          B localPolynomial
          (spotPointProjection (K := K) (F := F) (n := n) fiber)

omit [DecidableEq F] [Fintype Fˣ] in
/--
Projection success at the chart point gives `SpottingProjectionLocalViewAgree`: the agreement
is `leftLocalValue_eq_rightLocalValue_of_faithfulFiberSuccess`.
-/
theorem spottingProjectionLocalViewAgree_of_faithfulProjectionSuccess
    (hcanon :
      Section8.DistinctNonedge.sameCarrierConsistent
        (K := K) (F := F) (k := n + 1) localPolynomial)
    (hfaithful :
      FaithfulProjectionSuccess
        (K := K) (F := F) (n := n) (B := B)
        (localPolynomial := localPolynomial) hcanon) :
    SpottingProjectionLocalViewAgree
      (K := K) (F := F) (n := n) (B := B)
      (localPolynomial := localPolynomial) hcanon := by
  intro i j hne hnonedge fiber hsuccess
  exact
    (Section8.DistinctNonedge.chart (K := K) (F := F)
        (Section8.DistinctNonedge.direction_ne_of_nonedge_of_sameCarrierConsistent
          (K := K) (F := F) hcanon hne hnonedge)).leftLocalValue_eq_rightLocalValue_of_faithfulFiberSuccess
      (hfaithful i j hne hnonedge fiber hsuccess)

/--
**Spotting geometry from RS97 sampling.**  From same-carrier canonicality and projection
success (`FaithfulProjectionSuccess`), build a distinct-nonedge spotting geometry, with
`success_cover` obtained through
`spottingProjectionLocalViewAgree_of_faithfulProjectionSuccess`.
-/
def distinctNonedgeSpottingGeometryOfFaithfulSuccess
    (hcanon :
      Section8.DistinctNonedge.sameCarrierConsistent
        (K := K) (F := F) (k := n + 1) localPolynomial)
    (hfaithful :
      FaithfulProjectionSuccess
        (K := K) (F := F) (n := n) (B := B)
        (localPolynomial := localPolynomial) hcanon) :
    SpottingGeometry
      (K := K) (F := F) (n := n) B localPolynomial :=
  distinctNonedgeSpottingGeometryOfLocalViewAgree
    (K := K) (F := F) (n := n) (B := B)
    (localPolynomial := localPolynomial) hcanon
    (spottingProjectionLocalViewAgree_of_faithfulProjectionSuccess
      (K := K) (F := F) (n := n) (B := B)
      (localPolynomial := localPolynomial) hcanon hfaithful)

/-!
## The chart-reading family

`FaithfulProjectionSuccess` still includes the fiber-success event
`plowDimFixedCoreSection8FiberSuccess` (which reads `B` at the two distinct hyperplane points
`Hᵢ.point` / `Hⱼ.point`) as a condition, although the agreement comes entirely from the reading
at the single chart intersection point.  An RS97 Claim 3 sampler reads `B` once at `C.point a`
and checks both decoders there, with no reference to the two-point event.

`FaithfulChartReading` states this for every distinct represented nonedge and *every* chart
coordinate: the table `B`, read once at the chart intersection point, matches both local
decoders.  It implies `FaithfulProjectionSuccess` (and hence `success_cover`) directly.
-/

/--
The chart-reading family: for every distinct represented nonedge and *every* chart
coordinate `a`, the table `B` read once at the chart intersection point `C.point a` matches
both local decoders.

On a nonedge `(i, j)` this asks both local views to match `B`, hence each other, at every point
of the intersection chart, which is the consistency of `i` and `j`
(`plowDimFixedCoreSection8Consistent`). So it can hold only when there is no distinct
represented nonedge. The probabilistic hypothesis `PlowDimFixedCoreSection8ProbabilisticGoingUpData`
(`PCP.MRLowDegree.Section8.Lemma82.Probabilistic`) is phrased with `eventProb`, mentions no
oracle, decoder or consistency relation, and is compatible with a nonedge
(`probabilisticGoingUpData_coexists_with_nonedge`); the dimension-induction going-up step built
on it is `fixedCorePatched_stepFlatGeometry_of_probabilisticGoingUp`
(`PCP.MRLowDegree.DimensionInduction.FixedCoreAssembly`).
-/
def FaithfulChartReading
    (hcanon :
      Section8.DistinctNonedge.sameCarrierConsistent
        (K := K) (F := F) (k := n + 1) localPolynomial) : Prop :=
  ∀ i j : PlowDimRepresentedHyperplaneIndex K F (n + 1),
    (hne : i ≠ j) →
    (hnonedge :
      ¬ plowDimFixedCoreSection8OffDiagonalRelation
        (K := K) (F := F) (k := n + 1) localPolynomial i j) →
    ∀ a : ManifoldAmbient F n,
      (Section8.DistinctNonedge.chart (K := K) (F := F)
          (Section8.DistinctNonedge.direction_ne_of_nonedge_of_sameCarrierConsistent
            (K := K) (F := F) hcanon hne hnonedge)).FaithfulFiberSuccess
        B localPolynomial a

omit [DecidableEq F] [Fintype Fˣ] in
/--
A chart-reading family entails `FaithfulProjectionSuccess`: the per-coordinate reading is
used at the projection coordinate `spotPointProjection fiber`, and the fiber-success
hypothesis is not needed.
-/
theorem faithfulProjectionSuccess_of_faithfulChartReading
    (hcanon :
      Section8.DistinctNonedge.sameCarrierConsistent
        (K := K) (F := F) (k := n + 1) localPolynomial)
    (hread :
      FaithfulChartReading
        (K := K) (F := F) (n := n) (B := B)
        (localPolynomial := localPolynomial) hcanon) :
    FaithfulProjectionSuccess
      (K := K) (F := F) (n := n) (B := B)
      (localPolynomial := localPolynomial) hcanon := by
  intro i j hne hnonedge fiber _hsuccess
  exact hread i j hne hnonedge (spotPointProjection (K := K) (F := F) (n := n) fiber)

/--
**Spotting geometry from a chart-reading family.**  From same-carrier canonicality and a
chart-reading family (`FaithfulChartReading`), build a distinct-nonedge spotting geometry with
`success_cover` obtained by construction, without the two-point fiber-success condition.
-/
def distinctNonedgeSpottingGeometryOfFaithfulChartReading
    (hcanon :
      Section8.DistinctNonedge.sameCarrierConsistent
        (K := K) (F := F) (k := n + 1) localPolynomial)
    (hread :
      FaithfulChartReading
        (K := K) (F := F) (n := n) (B := B)
        (localPolynomial := localPolynomial) hcanon) :
    SpottingGeometry
      (K := K) (F := F) (n := n) B localPolynomial :=
  distinctNonedgeSpottingGeometryOfFaithfulSuccess
    (K := K) (F := F) (n := n) (B := B)
    (localPolynomial := localPolynomial) hcanon
    (faithfulProjectionSuccess_of_faithfulChartReading
      (K := K) (F := F) (n := n) (B := B)
      (localPolynomial := localPolynomial) hcanon hread)

/-!
## The chart reading from going-up common-neighbour data

Here `FaithfulChartReading` is derived from a going-up common-neighbour datum.
For every distinct represented nonedge `(i, j)` and *every* distinct-nonedge chart
coordinate `a`, the datum supplies:

* a third represented hyperplane `w` (the *common neighbour*) whose carrier
  contains the single ambient intersection point `C.point a`
  (`commonNeighbor_mem`);
* the going-up consistency fact that `w` is a common neighbour of `(i, j)`
  (`commonNeighbor_event`); and
* one reading of the proof table `B` at that single point, matching the *left*
  decoder (`left_reading`): the RS97 `T(p₃)(x) = T(p₁)(x)` reading at the
  common point `x ∈ p₃ ∩ ℓ`.

`FaithfulChartReading` then follows from
`faithfulFiberSuccess_of_commonNeighbor_of_leftReading`: the agreement with the
*right* decoder is transported through `w` by the going-up consistency.  This is the
RS97 Claim 3 step.
-/

/--
Going-up common-neighbour chart-reading data.  For every distinct represented nonedge and
*every* distinct-nonedge chart coordinate `a`, a going-up common neighbour `w a` passes through
the single intersection point `C.point a`, and the proof table `B` read there matches the left
decoder.  This is the content of "`p₃` is a common neighbour reading consistently at
`x ∈ p₃ ∩ ℓ`".

This asks for a common neighbour of `(i, j)` at *every* coordinate `a`, which is more than
the probabilistic Lemma 8.2 gives (success only on a `γ² − 3δ` fraction of points).  Since it
implies `FaithfulChartReading` (`faithfulChartReading_of_goingUpCommonNeighborChartData`),
which entails `Consistent i j`, it cannot hold on a nonedge.  The probabilistic
hypothesis `PlowDimFixedCoreSection8ProbabilisticGoingUpData` and the going-up step
`fixedCorePatched_stepFlatGeometry_of_probabilisticGoingUp` do not have this defect.
-/
structure PlowDimFixedCoreSection8GoingUpCommonNeighborChartData
    (B : ManifoldAmbient F (n + 2) → F)
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F (n + 1) →
        MvPolynomial (Fin (n + 1)) F)
    (hcanon :
      Section8.DistinctNonedge.sameCarrierConsistent
        (K := K) (F := F) (k := n + 1) localPolynomial) where
  commonNeighbor :
    ∀ i j : PlowDimRepresentedHyperplaneIndex K F (n + 1),
      i ≠ j →
      ¬ plowDimFixedCoreSection8OffDiagonalRelation
        (K := K) (F := F) (k := n + 1) localPolynomial i j →
      ManifoldAmbient F n →
        PlowDimRepresentedHyperplaneIndex K F (n + 1)
  commonNeighbor_mem :
    ∀ i j : PlowDimRepresentedHyperplaneIndex K F (n + 1),
      (hne : i ≠ j) →
      (hnonedge :
        ¬ plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := n + 1) localPolynomial i j) →
      ∀ a : ManifoldAmbient F n,
        (Section8.DistinctNonedge.chart (K := K) (F := F)
            (Section8.DistinctNonedge.direction_ne_of_nonedge_of_sameCarrierConsistent
              (K := K) (F := F) hcanon hne hnonedge)).point a ∈
          (plowDimFixedCoreSection8Hyperplane (K := K) (F := F)
            (commonNeighbor i j hne hnonedge a)).carrier
  commonNeighbor_event :
    ∀ i j : PlowDimRepresentedHyperplaneIndex K F (n + 1),
      (hne : i ≠ j) →
      (hnonedge :
        ¬ plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := n + 1) localPolynomial i j) →
      ∀ a : ManifoldAmbient F n,
        commonNeighborEvent
          (plowDimFixedCoreSection8OffDiagonalRelation
            (K := K) (F := F) (k := n + 1) localPolynomial)
          i j (commonNeighbor i j hne hnonedge a)
  left_reading :
    ∀ i j : PlowDimRepresentedHyperplaneIndex K F (n + 1),
      (hne : i ≠ j) →
      (hnonedge :
        ¬ plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := n + 1) localPolynomial i j) →
      ∀ a : ManifoldAmbient F n,
        B ((Section8.DistinctNonedge.chart (K := K) (F := F)
              (Section8.DistinctNonedge.direction_ne_of_nonedge_of_sameCarrierConsistent
                (K := K) (F := F) hcanon hne hnonedge)).point a) =
          (Section8.DistinctNonedge.chart (K := K) (F := F)
              (Section8.DistinctNonedge.direction_ne_of_nonedge_of_sameCarrierConsistent
                (K := K) (F := F) hcanon hne hnonedge)).leftLocalValue
            localPolynomial a

omit [DecidableEq F] [Fintype Fˣ] in
/--
**The chart reading from common-neighbour data.**  The going-up common-neighbour chart data
yields `FaithfulChartReading`: at every coordinate the left reading plus the common-neighbour
consistency through `w` gives the full per-coordinate success (both decoders matched at the
single intersection point), via `faithfulFiberSuccess_of_commonNeighbor_of_leftReading`.
-/
theorem faithfulChartReading_of_goingUpCommonNeighborChartData
    (hcanon :
      Section8.DistinctNonedge.sameCarrierConsistent
        (K := K) (F := F) (k := n + 1) localPolynomial)
    (D :
      PlowDimFixedCoreSection8GoingUpCommonNeighborChartData
        (K := K) (F := F) (n := n) (B := B)
        (localPolynomial := localPolynomial) hcanon) :
    FaithfulChartReading
      (K := K) (F := F) (n := n) (B := B)
      (localPolynomial := localPolynomial) hcanon := by
  intro i j hne hnonedge a
  exact
    (Section8.DistinctNonedge.chart (K := K) (F := F)
        (Section8.DistinctNonedge.direction_ne_of_nonedge_of_sameCarrierConsistent
          (K := K) (F := F) hcanon hne hnonedge)).faithfulFiberSuccess_of_commonNeighbor_of_leftReading
      (D.commonNeighbor_mem i j hne hnonedge a)
      (D.commonNeighbor_event i j hne hnonedge a)
      (D.left_reading i j hne hnonedge a)

/--
**Spotting geometry from going-up common-neighbour data.**

A `SpottingGeometry` built from going-up common-neighbour chart data: the chart reading
`faithfulChartReading_of_goingUpCommonNeighborChartData` is passed to
`distinctNonedgeSpottingGeometryOfFaithfulChartReading`.
-/
def distinctNonedgeSpottingGeometryOfGoingUpCommonNeighborChartData
    (hcanon :
      Section8.DistinctNonedge.sameCarrierConsistent
        (K := K) (F := F) (k := n + 1) localPolynomial)
    (D :
      PlowDimFixedCoreSection8GoingUpCommonNeighborChartData
        (K := K) (F := F) (n := n) (B := B)
        (localPolynomial := localPolynomial) hcanon) :
    SpottingGeometry
      (K := K) (F := F) (n := n) B localPolynomial :=
  distinctNonedgeSpottingGeometryOfFaithfulChartReading
    (K := K) (F := F) (n := n) (B := B)
    (localPolynomial := localPolynomial) hcanon
    (faithfulChartReading_of_goingUpCommonNeighborChartData
      (K := K) (F := F) (n := n) (B := B)
      (localPolynomial := localPolynomial) hcanon D)

/-!
## Carrier-indexed families

For a carrier-indexed local family `L`, same-carrier consistency is automatic, so
the only hypothesis is the per-fiber local-view agreement against
`L.representedLocalPolynomial` (or one of the sampling hypotheses implying it).
-/

variable {d : ℕ}

/--
**Carrier spotting data from local-view agreement.**

For a carrier-indexed local family, the `CarrierSpottingData` given by the per-fiber local-view
agreement hypothesis; same-carrier consistency is automatic.
-/
def carrierNonedgeSpottingDataOfLocalViewAgree
    (L : PlowDimFixedCoreSection8CarrierLocalFamily K F (n + 1) d)
    (hagree :
      SpottingProjectionLocalViewAgree
        (K := K) (F := F) (n := n) (B := B)
        (localPolynomial := L.representedLocalPolynomial)
        L.represented_sameCarrierConsistent) :
    CarrierSpottingData
      (K := K) (F := F) (n := n) B L :=
  carrierProjectionData
    (K := K) (F := F) (n := n) L
    (spottingProjectionSuccessCover_of_localViewAgree
      (K := K) (F := F) (n := n) (B := B)
      (localPolynomial := L.representedLocalPolynomial)
      L.represented_sameCarrierConsistent hagree)

/--
**Carrier spotting data from RS97 sampling.**

For a carrier-indexed local family, the `CarrierSpottingData` given by RS97 Claim 3 projection
success (`FaithfulProjectionSuccess`) against `L.representedLocalPolynomial`.
-/
def carrierNonedgeSpottingDataOfFaithfulSuccess
    (L : PlowDimFixedCoreSection8CarrierLocalFamily K F (n + 1) d)
    (hfaithful :
      FaithfulProjectionSuccess
        (K := K) (F := F) (n := n) (B := B)
        (localPolynomial := L.representedLocalPolynomial)
        L.represented_sameCarrierConsistent) :
    CarrierSpottingData
      (K := K) (F := F) (n := n) B L :=
  carrierNonedgeSpottingDataOfLocalViewAgree
    (K := K) (F := F) (n := n) (B := B) L
    (spottingProjectionLocalViewAgree_of_faithfulProjectionSuccess
      (K := K) (F := F) (n := n) (B := B)
      (localPolynomial := L.representedLocalPolynomial)
      L.represented_sameCarrierConsistent hfaithful)

/--
**Carrier spotting data from a chart-reading family.**

For a carrier-indexed local family, the `CarrierSpottingData` given by a chart-reading family
(`FaithfulChartReading`) against `L.representedLocalPolynomial`; `success_cover` holds by
construction.
-/
def carrierNonedgeSpottingDataOfFaithfulChartReading
    (L : PlowDimFixedCoreSection8CarrierLocalFamily K F (n + 1) d)
    (hread :
      FaithfulChartReading
        (K := K) (F := F) (n := n) (B := B)
        (localPolynomial := L.representedLocalPolynomial)
        L.represented_sameCarrierConsistent) :
    CarrierSpottingData
      (K := K) (F := F) (n := n) B L :=
  carrierNonedgeSpottingDataOfFaithfulSuccess
    (K := K) (F := F) (n := n) (B := B) L
    (faithfulProjectionSuccess_of_faithfulChartReading
      (K := K) (F := F) (n := n) (B := B)
      (localPolynomial := L.representedLocalPolynomial)
      L.represented_sameCarrierConsistent hread)

end

end
end PCP.MRLowDegree
