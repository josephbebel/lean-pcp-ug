import PCP.MRLowDegree.Section8.Incidence.CommonNeighborFiberBad
import PCP.MRLowDegree.Section8.Incidence.RegularFiberBadFibration
import PCP.MRLowDegree.Section8.Incidence.LocalizedFiberBadCounting

/-!
# Transverse cuts and almost transitivity (Lemma 7.1)

This file derives the almost-transitivity conclusion of Lemma 7.1 of Moshkovitz–Raz,
*Sub-constant error low degree test of almost-linear size*, from the transverse-cut and
incidence results.

## Outline

The transverse-cut lemmas
`PlowDimFixedCoreSection8IntersectionChart.point_mem_third_of_exists_mem_thirdCoordinateCutOfTransverseDirection`
and `...regularIncidence_spotPoint_mem_third_of_thirdTransverse` give the
`spotPoint_mem_third` field of the incidence chart fibration: on a transverse
third hyperplane, the sampled chart point lands in that hyperplane.  Through
`CommonNeighborIncidenceFiberBadFibration.ofRegularIncidence` and
`PlowDimFixedCoreSection8CanonicalCommonNeighborIncidenceFiberBadGeometry.ofChartIncidenceFiberBadFibration`
this `spotPoint_mem_third` becomes the `incidence_cover` of the Section 8
canonical common-neighbor incidence geometry (via
`commonNeighbor_discrepancyPolynomial_eval_eq_zero_of_point_mem_third`), and
`...almostTransitive` then yields
`AlmostTransitive (offDiagonalRelation) (β + d / |F|)`.

## Main results

* `almostTransitive_of_chartIncidenceFiberBadFibration`: almost transitivity from a per-chart
  incidence-fiber-bad fibration (whatever the source of its `spotPoint_mem_third`);
* `almostTransitive_of_chartLocalizedIncidenceFiberBadFibration`: the localized variant
  following the paper, where the chart-point marginal is only required on the non-bad event;
* `localizedIncidenceFiberBadFibrationFamily_exists`, `almostTransitive_offDiagonalRelation`,
  `almostTransitive_offDiagonalRelation_any`: Lemma 7.1 for the represented fixed-core graph,
  with error `1 / |K| + d / |F|`;
* `commonNeighborIncidenceFiberBadFibration_ofTransverse`: the per-chart fibration from the
  `regularIncidence` sampler, with `spotPoint_mem_third` given by the transverse-cut lemma, so
  the remaining per-chart hypotheses are the view-regularity counts, the dominated chart-point
  marginal, the bad-event bound, and the geometric hypothesis "every non-bad sample is
  transverse".

## What remains a hypothesis

In `commonNeighborIncidenceFiberBadFibration_ofTransverse` the transverse-cut lemmas reduce
`spotPoint_mem_third` to the hypothesis that every non-bad incidence sample is *transverse*
(`C.thirdTransverse sample.1`), taken as the hypothesis `htrans`. Transversality is a fact of
affine geometry (a codimension-two chart whose direction carrier is not contained in the sampled
third hyperplane's) that does not follow from the abstract incidence sampler.

Separately, the `success_cover` field of the *pair-fiber* distinct-nonedge spotting
geometry (`distinctNonedgeSpottingGeometryOfLocalViewAgree`) does not follow from these
results: as explained in `PCP.MRLowDegree.Section8.Spotting.SuccessCover`, the pair-fiber
success predicate `plowDimFixedCoreSection8FiberSuccess` pins the proof `B` only at the two
hyperplane points `Hᵢ.point x` / `Hⱼ.point x`, never at a common codimension-two
intersection point, and ignores the line direction, so a successful pair fiber does not give
local-view agreement at the spotted coordinate.  The
transverse-cut conclusion here is hyperplane *incidence membership* of a chart
point, a different geometric object from pair-fiber local-view *value*
agreement.  The pair-fiber `hagree` therefore remains a hypothesis of
`distinctNonedgeSpottingGeometryOfLocalViewAgree`.
-/

namespace PCP.MRLowDegree
section
open DHK DHK.ReedMuller

open PCP.Graph Probability

noncomputable section

universe uK uF

variable {K : Type uK} {F : Type uF} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]

omit [Fintype Fˣ] in
/--
Lemma 7.1 almost transitivity from a per-chart incidence-fiber-bad fibration.

Given the canonical same-carrier consistency, a degree bound on the local polynomials, a
codimension-two intersection chart for every distinct represented nonedge, and an
incidence-fiber-bad fibration on each such chart, the off-diagonal relation is almost
transitive with error `β + d / |F|`.  The `spotPoint_mem_third` field of each fibration is the
transverse-cut conclusion.
-/
theorem almostTransitive_of_chartIncidenceFiberBadFibration
    {k : ℕ}
    {localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F}
    {β : ℝ} {d : ℕ}
    (sameCarrier :
      Section8.DistinctNonedge.sameCarrierConsistent
        (K := K) (F := F) (k := k) localPolynomial)
    (hdegree :
      ∀ i : PlowDimRepresentedHyperplaneIndex K F k,
        (localPolynomial i).totalDegree ≤ d)
    (chart :
      ∀ i j : PlowDimRepresentedHyperplaneIndex K F k,
        (hne : i ≠ j) →
        ¬ plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := k) localPolynomial i j →
          PlowDimFixedCoreSection8IntersectionChart (K := K) (F := F) i j)
    (fibration :
      ∀ i j : PlowDimRepresentedHyperplaneIndex K F k,
        (hne : i ≠ j) →
        (hnonedge :
          ¬ plowDimFixedCoreSection8OffDiagonalRelation
            (K := K) (F := F) (k := k) localPolynomial i j) →
          (chart i j hne hnonedge).CommonNeighborIncidenceFiberBadFibration β) :
    AlmostTransitive
      (plowDimFixedCoreSection8OffDiagonalRelation
        (K := K) (F := F) (k := k) localPolynomial)
      (β + (d : ℝ) / (Fintype.card F : ℝ)) :=
  PlowDimFixedCoreSection8CanonicalCommonNeighborIncidenceFiberBadGeometry.almostTransitive
    (PlowDimFixedCoreSection8CanonicalCommonNeighborIncidenceFiberBadGeometry.ofChartIncidenceFiberBadFibration
      sameCarrier hdegree chart fibration)

omit [Fintype Fˣ] in
/--
Localized Lemma 7.1 from per-chart incidence fibrations.

This follows the paper's proof: the bad incidence samples account for
equation (3), and only the complement of that bad event is pushed through the
Schwartz–Zippel spotting step, so the chart-point marginal is required only on non-bad
samples.
-/
theorem almostTransitive_of_chartLocalizedIncidenceFiberBadFibration
    {k : ℕ}
    {localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F}
    {β : ℝ} {d : ℕ}
    (sameCarrier :
      Section8.DistinctNonedge.sameCarrierConsistent
        (K := K) (F := F) (k := k) localPolynomial)
    (hdegree :
      ∀ i : PlowDimRepresentedHyperplaneIndex K F k,
        (localPolynomial i).totalDegree ≤ d)
    (chart :
      ∀ i j : PlowDimRepresentedHyperplaneIndex K F k,
        (hne : i ≠ j) →
        ¬ plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := k) localPolynomial i j →
          PlowDimFixedCoreSection8IntersectionChart (K := K) (F := F) i j)
    (fibration :
      ∀ i j : PlowDimRepresentedHyperplaneIndex K F k,
        (hne : i ≠ j) →
        (hnonedge :
          ¬ plowDimFixedCoreSection8OffDiagonalRelation
            (K := K) (F := F) (k := k) localPolynomial i j) →
          (chart i j hne hnonedge).CommonNeighborLocalizedIncidenceFiberBadFibration β) :
    AlmostTransitive
      (plowDimFixedCoreSection8OffDiagonalRelation
        (K := K) (F := F) (k := k) localPolynomial)
      (β + (d : ℝ) / (Fintype.card F : ℝ)) :=
  PlowDimFixedCoreSection8CanonicalCommonNeighborLocalizedIncidenceFiberBadGeometry.almostTransitive
    (PlowDimFixedCoreSection8CanonicalCommonNeighborLocalizedIncidenceFiberBadGeometry.ofChartLocalizedIncidenceFiberBadFibration
      sameCarrier hdegree chart fibration)

namespace PlowDimFixedCoreSection8IntersectionChart

omit [DecidableEq F] [Fintype Fˣ] in
/-- Lemma 7.1 eq (3), view-level, for an arbitrary cut dimension
(no `1 ≤ n`): the chart's first direction is a fixed nonzero direction, so a
random represented third hyperplane contains it with probability `≤ 1/|K|`. -/
theorem regularIncidenceNontransverseViewBad_le_inv_card_any
    {n : ℕ} {i j : PlowDimRepresentedHyperplaneIndex K F (n + 2)}
    (C : PlowDimFixedCoreSection8IntersectionChart (K := K) (F := F) i j) :
    eventProb (C.regularIncidenceNontransverseViewBad (K := K) (F := F)) ≤
      1 / (Fintype.card K : ℝ) := by
  classical
  let u : Fin (n + 3) → K := C.chart.direction (0 : Fin (n + 1))
  have hu_ne : u ≠ 0 := C.chart_firstDirection_ne_zero (K := K) (F := F)
  have hbad_le :
      eventProb (C.regularIncidenceNontransverseViewBad (K := K) (F := F)) ≤
        eventProb (fun w : PlowDimRepresentedHyperplaneIndex K F (n + 2) =>
          embeddedSubfieldVector (K := K) (F := F) u ∈
            (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) w).directionCarrier) := by
    apply eventProb_mono
    intro w hbad
    exact (C.regularIncidenceNontransverseViewBad_iff_directionCarrier_subset
        (K := K) (F := F) w).1 hbad
      (by
        change embeddedSubfieldVector (K := K) (F := F)
            (C.chart.direction (0 : Fin (n + 1))) ∈ C.chart.directionCarrier
        exact C.embedded_chart_firstDirection_mem_directionCarrier (K := K) (F := F))
  exact hbad_le.trans
    (by
      simpa [plowDimFixedCoreSection8Hyperplane, u] using
        eventProb_plowDimRepresentedHyperplaneIndex_contains_fixed_nonzero_le_inv_card
          (K := K) (F := F) (k := n + 2) u hu_ne)

omit [DecidableEq F] [Fintype Fˣ] in
/-- Lemma 7.1 eq (3), incidence-level, for arbitrary cut dimension. -/
theorem regularIncidenceNontransverseBad_le_inv_card_any
    {n : ℕ} {i j : PlowDimRepresentedHyperplaneIndex K F (n + 2)}
    (C : PlowDimFixedCoreSection8IntersectionChart (K := K) (F := F) i j) :
    eventProb (C.regularIncidenceNontransverseBad (K := K) (F := F)) ≤
      1 / (Fintype.card K : ℝ) := by
  classical
  have : Nonempty (PlowDimRepresentedHyperplaneIndex K F (n + 2)) :=
    plowDimRepresentedHyperplaneIndex_nonempty (K := K) (F := F) (k := n + 2)
  calc
    eventProb (C.regularIncidenceNontransverseBad (K := K) (F := F))
        = eventProb (C.regularIncidenceNontransverseViewBad (K := K) (F := F)) := by
          exact
            IncidenceSampler.Incidence.viewSample_viewMarginalUniform
              (regularIncidence (K := K) (F := F) C)
              (regularIncidence_viewFiberNonempty (K := K) (F := F) C)
              (regularIncidenceViewFiberCard (F := F) (n := n))
              (regularIncidence_hViewCard (K := K) (F := F) C)
              (C.regularIncidenceNontransverseViewBad (K := K) (F := F))
    _ ≤ 1 / (Fintype.card K : ℝ) :=
          C.regularIncidenceNontransverseViewBad_le_inv_card_any (K := K) (F := F)

omit [Fintype Fˣ] in
/-- Localized nonbad chart-point marginal for arbitrary cut dimension. -/
theorem regularIncidenceNonbadPointMarginal_any
    {n : ℕ} {i j : PlowDimRepresentedHyperplaneIndex K F (n + 2)}
    (C : PlowDimFixedCoreSection8IntersectionChart (K := K) (F := F) i j) :
    NonbadPointMarginalDomination
      (C.regularIncidenceNontransverseBad (K := K) (F := F))
      (regularIncidence (K := K) (F := F) C).viewSamplePoint := by
  classical
  exact
    nonbadPointMarginalDomination_of_card_nonbad_fiber_le_expected
      (C.regularIncidenceNontransverseBad (K := K) (F := F))
      (regularIncidence (K := K) (F := F) C).viewSamplePoint
      (regularIncidenceNonbadPointMultiplicity (K := K) (F := F) (n := n))
      (C.regularIncidence_viewSample_card_eq_chartPoint_mul_fixedPointMultiplicity
        (K := K) (F := F))
      (C.regularIncidence_nonbadPointFiber_card_le_fixedPointMultiplicity
        (K := K) (F := F))

/-- The Lemma 7.1 chart fibration for arbitrary cut dimension: the same construction
as `regularIncidence_toLocalizedFiberBadFibration_of_paper`, without its hypothesis `hn : 1 ≤ n`,
which that construction does not use. -/
noncomputable def regularIncidence_toLocalizedFiberBadFibration_of_paper_any
    {n : ℕ} {i j : PlowDimRepresentedHyperplaneIndex K F (n + 2)}
    (C : PlowDimFixedCoreSection8IntersectionChart (K := K) (F := F) i j) :
    C.CommonNeighborLocalizedIncidenceFiberBadFibration
      (1 / (Fintype.card K : ℝ)) := by
  classical
  have : Nonempty (PlowDimRepresentedHyperplaneIndex K F (n + 2)) :=
    plowDimRepresentedHyperplaneIndex_nonempty (K := K) (F := F) (k := n + 2)
  exact
    CommonNeighborLocalizedIncidenceFiberBadFibration.ofViewRegularIncidenceNonbadMarginal
      (C := C)
      (regularIncidence (K := K) (F := F) C)
      (regularIncidence_viewFiberNonempty (K := K) (F := F) C)
      (regularIncidenceViewFiberCard (F := F) (n := n))
      (regularIncidence_hViewCard (K := K) (F := F) C)
      (C.regularIncidenceNontransverseBad (K := K) (F := F))
      (C.regularIncidenceNontransverseBad_le_inv_card_any (K := K) (F := F))
      (C.regularIncidenceNonbadPointMarginal_any (K := K) (F := F))
      (by
        intro sample hgood
        have htrans : C.thirdTransverse sample.1 := by
          by_contra hnottrans
          exact hgood hnottrans
        exact
          C.regularIncidence_spotPoint_mem_third_of_thirdTransverse
            (K := K) (F := F) sample htrans)

end PlowDimFixedCoreSection8IntersectionChart

namespace Section8.CoreA

omit [Fintype Fˣ] in
/--
Localized incidence fibrations for Lemma 7.1 (for `1 ≤ n`): there is a choice, for every
distinct nonedge, of a codimension-two chart with a localized incidence-fiber-bad fibration of
error `1 / |K|`.

The construction follows the paper's argument:

* For a distinct nonedge `(s₁,s₂)`, the represented codimension-two chart `a = s₁ ∩ s₂`
  exists by closedness under intersection (Prop. 4.6); here it is
  `Section8.DistinctNonedge.chart`.
* Sample `s₃` through the chart incidence relation `regularIncidence`;
  `regularIncidence_viewFiberNonempty` and `regularIncidence_hViewCard`
  give the uniform third-hyperplane marginal.
* The bad event is the paper event "`s₃` contains `a` or misses it",
  represented by non-transversality of the chart direction.  Equation (3)
  follows from Prop. 3.2: the directions of `a` are linearly dependent in the sampled
  `(k-1)` directions with probability at most `1 / |K|`.
* Off the bad event, `s₃ ∩ a` is a `(k-3)`-flat, and the uniformity/closedness paragraph
  of the paper gives the localized non-bad point marginal required by
  `CommonNeighborLocalizedIncidenceFiberBadFibration`.
* `regularIncidence_toLocalizedFiberBadFibration_of_paper` assembles those finite counts into
  the fibration.
-/
theorem localizedIncidenceFiberBadFibrationFamily_exists
    {n : ℕ}
    {localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F (n + 2) → MvPolynomial (Fin (n + 2)) F}
    (hn : 1 ≤ n)
    (sameCarrier :
      Section8.DistinctNonedge.sameCarrierConsistent
        (K := K) (F := F) (k := n + 2) localPolynomial) :
    Nonempty
      (Σ chart :
        ∀ i j : PlowDimRepresentedHyperplaneIndex K F (n + 2),
          (hne : i ≠ j) →
          ¬ plowDimFixedCoreSection8OffDiagonalRelation
            (K := K) (F := F) (k := n + 2) localPolynomial i j →
            PlowDimFixedCoreSection8IntersectionChart (K := K) (F := F) i j,
        ∀ i j : PlowDimRepresentedHyperplaneIndex K F (n + 2),
          (hne : i ≠ j) →
          (hnonedge :
            ¬ plowDimFixedCoreSection8OffDiagonalRelation
              (K := K) (F := F) (k := n + 2) localPolynomial i j) →
            PlowDimFixedCoreSection8IntersectionChart.CommonNeighborLocalizedIncidenceFiberBadFibration.{uK, uF, uF}
              (chart i j hne hnonedge)
              (1 / (Fintype.card K : ℝ))) := by
  let chart :
      ∀ i j : PlowDimRepresentedHyperplaneIndex K F (n + 2),
        (hne : i ≠ j) →
        ¬ plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := n + 2) localPolynomial i j →
          PlowDimFixedCoreSection8IntersectionChart (K := K) (F := F) i j :=
    fun i j hne hnonedge =>
      Section8.DistinctNonedge.chart
        (K := K) (F := F) (n := n + 1)
        (Section8.DistinctNonedge.direction_ne_of_nonedge_of_sameCarrierConsistent
          (K := K) (F := F) (k := n + 2) (localPolynomial := localPolynomial)
          sameCarrier hne hnonedge)
  refine ⟨⟨chart, ?_⟩⟩
  intro i j hne hnonedge
  exact
    (chart i j hne hnonedge).regularIncidence_toLocalizedFiberBadFibration_of_paper
      (K := K) (F := F) hn

omit [Fintype Fˣ] in
/--
Lemma 7.1 of Moshkovitz–Raz, represented fixed-core form (for `1 ≤ n`).

If the local polynomials have total degree `≤ d` and satisfy `sameCarrier`, the off-diagonal
consistency graph is almost transitive with the paper's error `1 / |K| + d / |F|`.  The
hypothesis `sameCarrier` replaces the paper's quotient by actual affine hyperplanes: if two
representations have the same carrier, their local views are consistent.
-/
theorem almostTransitive_offDiagonalRelation
    {n d : ℕ}
    {localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F (n + 2) → MvPolynomial (Fin (n + 2)) F}
    (hn : 1 ≤ n)
    (sameCarrier :
      Section8.DistinctNonedge.sameCarrierConsistent
        (K := K) (F := F) (k := n + 2) localPolynomial)
    (hdegree :
      ∀ i : PlowDimRepresentedHyperplaneIndex K F (n + 2),
        (localPolynomial i).totalDegree ≤ d) :
    AlmostTransitive
      (plowDimFixedCoreSection8OffDiagonalRelation
        (K := K) (F := F) (k := n + 2) localPolynomial)
      (1 / (Fintype.card K : ℝ) + (d : ℝ) / (Fintype.card F : ℝ)) := by
  rcases
      localizedIncidenceFiberBadFibrationFamily_exists
        (K := K) (F := F) (n := n) (localPolynomial := localPolynomial)
        hn sameCarrier with
    ⟨⟨chart, fibration⟩⟩
  exact
    almostTransitive_of_chartLocalizedIncidenceFiberBadFibration
      (K := K) (F := F) (k := n + 2) (localPolynomial := localPolynomial)
      (β := 1 / (Fintype.card K : ℝ)) (d := d)
      sameCarrier hdegree chart fibration

omit [Fintype Fˣ] in
/-- Lemma 7.1 almost transitivity, represented fixed-core form, without the `1 ≤ n` restriction
of `almostTransitive_offDiagonalRelation`.  That restriction only feeds
`regularIncidence_toLocalizedFiberBadFibration_of_paper`, whose `hn` argument is unused; here
the `_any` fibration is used instead, so the bound also holds in the base case `n = 0`
(`k = 2`). -/
theorem almostTransitive_offDiagonalRelation_any
    {n d : ℕ}
    {localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F (n + 2) → MvPolynomial (Fin (n + 2)) F}
    (sameCarrier :
      Section8.DistinctNonedge.sameCarrierConsistent
        (K := K) (F := F) (k := n + 2) localPolynomial)
    (hdegree :
      ∀ i : PlowDimRepresentedHyperplaneIndex K F (n + 2),
        (localPolynomial i).totalDegree ≤ d) :
    AlmostTransitive
      (plowDimFixedCoreSection8OffDiagonalRelation
        (K := K) (F := F) (k := n + 2) localPolynomial)
      (1 / (Fintype.card K : ℝ) + (d : ℝ) / (Fintype.card F : ℝ)) := by
  let chart :
      ∀ i j : PlowDimRepresentedHyperplaneIndex K F (n + 2),
        (hne : i ≠ j) →
        ¬ plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := n + 2) localPolynomial i j →
          PlowDimFixedCoreSection8IntersectionChart (K := K) (F := F) i j :=
    fun i j hne hnonedge =>
      Section8.DistinctNonedge.chart
        (K := K) (F := F) (n := n + 1)
        (Section8.DistinctNonedge.direction_ne_of_nonedge_of_sameCarrierConsistent
          (K := K) (F := F) (k := n + 2) (localPolynomial := localPolynomial)
          sameCarrier hne hnonedge)
  exact
    almostTransitive_of_chartLocalizedIncidenceFiberBadFibration
      (K := K) (F := F) (k := n + 2) (localPolynomial := localPolynomial)
      (β := 1 / (Fintype.card K : ℝ)) (d := d)
      sameCarrier hdegree chart
      (fun i j hne hnonedge =>
        PlowDimFixedCoreSection8IntersectionChart.regularIncidence_toLocalizedFiberBadFibration_of_paper_any
          (K := K) (F := F) (chart i j hne hnonedge))

end Section8.CoreA

section ConcreteChart

variable {n : ℕ}
variable {i j : PlowDimRepresentedHyperplaneIndex K F (n + 2)}
variable (C : PlowDimFixedCoreSection8IntersectionChart (K := K) (F := F) i j)

/--
The per-chart incidence-fiber-bad fibration over the `regularIncidence` sampler, with
`spotPoint_mem_third` proved by the transverse-cut lemma
`regularIncidence_spotPoint_mem_third_of_thirdTransverse`.

The remaining hypotheses are geometric (every non-bad incidence sample is transverse to the
sampled third hyperplane), the view-regular counting data, the dominated chart-point marginal,
and the bad-event bound.
-/
def commonNeighborIncidenceFiberBadFibration_ofTransverse
    {β : ℝ}
    (viewFiberNonempty :
      ∀ view : PlowDimRepresentedHyperplaneIndex K F (n + 2),
        Nonempty (C.regularIncidence.ViewFiber view))
    (viewFiberCard : ℕ)
    (hViewCard :
      ∀ view : PlowDimRepresentedHyperplaneIndex K F (n + 2),
        Fintype.card (C.regularIncidence.ViewFiber view) =
          viewFiberCard)
    (spotPoint_marginal :
      PointMarginalDomination C.regularIncidence.viewSamplePoint)
    (bad : C.regularIncidence.ViewSample → Prop)
    (hbad : eventProb bad ≤ β)
    (htrans :
      ∀ sample : C.regularIncidence.ViewSample,
        ¬ bad sample → C.thirdTransverse sample.1) :
    C.CommonNeighborIncidenceFiberBadFibration β := by
  have : Nonempty (PlowDimRepresentedHyperplaneIndex K F (n + 2)) :=
    plowDimRepresentedHyperplaneIndex_nonempty (K := K) (F := F) (k := n + 2)
  exact
    PlowDimFixedCoreSection8IntersectionChart.CommonNeighborIncidenceFiberBadFibration.ofViewRegularIncidenceMarginal
      (C := C)
      C.regularIncidence
      viewFiberNonempty viewFiberCard hViewCard spotPoint_marginal bad hbad
      (by
        intro sample hgood
        exact
          C.regularIncidence_spotPoint_mem_third_of_thirdTransverse
            sample (htrans sample hgood))

end ConcreteChart

end

end
end PCP.MRLowDegree
