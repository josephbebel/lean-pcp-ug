import PCP.MRLowDegree.Section8.Incidence.CommonNeighbor
import PCP.MRLowDegree.Section8.Spotting.CommonNeighborZero
import PCP.MRLowDegree.Section8.Canonical.SamplerCounting
import Codes.Hadamard.Basic

/-!
# Chart-level incidence fibration for Lemma 7.1 of Moshkovitz–Raz

Lemma 7.1 (almost-transitivity) of Moshkovitz–Raz, *Sub-constant error low degree test of
almost-linear size*, samples a third hyperplane and then a point in its intersection with the
fixed codimension-two chart `a = s₁ ∩ s₂`.  This is an incidence sampler, not a deterministic
function from the third hyperplane to a chart point.

This file defines the finite incidence data the proof uses
(`CommonNeighborIncidenceFibration`, and its counting form
`CommonNeighborIncidenceFibrationCounting`, which implies it), and builds from a family of such
fibrations, one per chart, the incidence common-neighbor geometry
`PlowDimFixedCoreSection8CanonicalCommonNeighborIncidenceGeometry`
(`ofChartIncidenceFibration`).
-/

namespace PCP.MRLowDegree
section
open Probability PCP.MRLowDegree.ReedMuller Probability PCP.MRLowDegree.ReedMuller

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]
variable {k : ℕ}

namespace PlowDimFixedCoreSection8IntersectionChart

variable {i j : PlowDimRepresentedHyperplaneIndex K F k}
variable (C : PlowDimFixedCoreSection8IntersectionChart (K := K) (F := F) i j)

/--
Finite incidence fibration for the fixed chart `sᵢ ∩ sⱼ`.

The incidence sample represents the paper's choice of a third represented
hyperplane together with a chart point in its intersection with the fixed
codimension-two chart.  The `third_uniform` field is the uniform third
hyperplane marginal, `spotPoint_marginal` is the uniform/dominated chart-point
marginal needed for Schwartz--Zippel, and `spotPoint_mem_third` is the
geometric membership fact outside the bad tangency event.
-/
structure CommonNeighborIncidenceFibration (β : ℝ) where
  Incidence : Type*
  incidenceFintype : Fintype Incidence
  bad : PlowDimRepresentedHyperplaneIndex K F k → Prop
  third : Incidence → PlowDimRepresentedHyperplaneIndex K F k
  spotPoint : Incidence → ManifoldAmbient F (k - 1)
  third_uniform :
    ∀ E : PlowDimRepresentedHyperplaneIndex K F k → Prop,
      letI := incidenceFintype
      eventProb (fun ω : Incidence => E (third ω)) = eventProb E
  bad_event_bound : eventProb bad ≤ β
  spotPoint_marginal :
    letI := incidenceFintype
    PointMarginalDomination spotPoint
  spotPoint_mem_third :
    letI := incidenceFintype
    ∀ ω : Incidence, ¬ bad (third ω) →
      C.point (spotPoint ω) ∈
        (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) (third ω)).carrier

omit [DecidableEq F] [Fintype Fˣ] in
/--
Pull back the chart's bad-direction event along any incidence sampler whose
pair-fiber marginal is dominated by the uniform pair-fiber distribution.

This is the finite-probability form of the Section 7.2 estimate:
the exceptional third hyperplanes are those tangent to the fixed
codimension-two chart, and the chart geometry bounds their mass by
`1 / |K|`.
-/
theorem eventProb_incidenceFiberBadGeometry_le_inv_card
    {Ω : Type*} [Fintype Ω]
    (fiber : Ω → PlowDimFixedCoreSection8PairFiber K F k)
    (hfiber : PointMarginalDomination fiber) :
    eventProb (fun ω : Ω => C.fiberBadGeometry (fiber ω)) ≤
      1 / (Fintype.card K : ℝ) := by
  exact
    (hfiber C.fiberBadGeometry).trans
      (C.eventProb_fiberBadGeometry_le_inv_card (K := K) (F := F))

omit [Field K] [Field F] [Algebra K F] [Fintype K] [Fintype F] [DecidableEq F]
    [Fintype Fˣ] in
/--
Adding an independent nonempty multiplicity coordinate and projecting to the
first factor preserves uniform event probability.

This is the finite counting form of the uniform third-hyperplane marginal used
in Lemma 7.1 after the incidence sampler has been identified with
`third hyperplane × intersection point/multiplicity`.
-/
theorem eventProb_prod_fst_eq
    {A B : Type*} [Fintype A] [Fintype B] [Nonempty B] (E : A → Prop) :
    eventProb (fun sample : A × B => E sample.1) = eventProb E := by
  rw [eventProb_prod_eq_avg_right]
  unfold eventProb
  apply Probability.avg_eq_of_const
  intro a
  by_cases ha : E a
  · unfold Probability.avg
    have hcard : (Fintype.card B : ℝ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    simp [ha, Finset.sum_const, nsmul_eq_mul, hcard]
  · simp [ha, Probability.avg]

/--
Finite counting data for the chart-incidence sampler of Lemma 7.1.

The paper uses two finite-uniformity facts at this point:

* the third hyperplane marginal is uniform, because the incidence choices
  factor as a uniform third hyperplane times a fixed-size fiber (`thirdEquiv`);
* the chart-point marginal is dominated by the uniform point distribution,
  because every chart point has at most `pointMultiplicity` incidence preimages while the
  incidence set has exactly `|points| · pointMultiplicity` elements.

`toFibration` converts this data to a `CommonNeighborIncidenceFibration`.
-/
structure CommonNeighborIncidenceFibrationCounting (β : ℝ) where
  Incidence : Type*
  incidenceFintype : Fintype Incidence
  Multiplicity : Type
  multiplicityFintype : Fintype Multiplicity
  multiplicityNonempty : Nonempty Multiplicity
  bad : PlowDimRepresentedHyperplaneIndex K F k → Prop
  third : Incidence → PlowDimRepresentedHyperplaneIndex K F k
  spotPoint : Incidence → ManifoldAmbient F (k - 1)
  thirdEquiv :
    Incidence ≃ PlowDimRepresentedHyperplaneIndex K F k × Multiplicity
  third_eq_fst :
    ∀ ω : Incidence, third ω = (thirdEquiv ω).1
  pointMultiplicity : ℕ
  point_total_card :
    @Fintype.card Incidence incidenceFintype =
      Fintype.card (ManifoldAmbient F (k - 1)) * pointMultiplicity
  spotPoint_fiber_card_le :
    letI := incidenceFintype
    ∀ point : ManifoldAmbient F (k - 1),
      (finiteFiberPreimageFinset spotPoint point).card ≤ pointMultiplicity
  bad_event_bound : eventProb bad ≤ β
  spotPoint_mem_third :
    letI := incidenceFintype
    ∀ ω : Incidence, ¬ bad (third ω) →
      C.point (spotPoint ω) ∈
        (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) (third ω)).carrier

namespace CommonNeighborIncidenceFibrationCounting

variable {C}
variable {β : ℝ}

omit [DecidableEq F] [Fintype Fˣ] in
/--
The third hyperplane of a counting fibration is uniformly distributed: this follows from the
product factorization `thirdEquiv`.
-/
theorem third_uniform
    (Φ : C.CommonNeighborIncidenceFibrationCounting β)
    (E : PlowDimRepresentedHyperplaneIndex K F k → Prop) :
    letI := Φ.incidenceFintype
    eventProb (fun ω : Φ.Incidence => E (Φ.third ω)) = eventProb E := by
  classical
  let := Φ.incidenceFintype
  let := Φ.multiplicityFintype
  have := Φ.multiplicityNonempty
  calc
    eventProb (fun ω : Φ.Incidence => E (Φ.third ω))
        = eventProb
            (fun sample :
              PlowDimRepresentedHyperplaneIndex K F k × Φ.Multiplicity =>
              E sample.1) := by
          apply eventProb_equiv Φ.thirdEquiv
          intro ω
          simp [Φ.third_eq_fst ω]
    _ = eventProb E := by
          exact eventProb_prod_fst_eq E

omit [DecidableEq F] [Fintype Fˣ] in
/--
The chart point of a counting fibration has a marginal dominated by the uniform distribution,
as needed by the Schwartz–Zippel spotting step; this follows from the fiber-size bound.
-/
theorem spotPoint_marginal
    (Φ : C.CommonNeighborIncidenceFibrationCounting β) :
    letI := Φ.incidenceFintype
    PointMarginalDomination Φ.spotPoint := by
  classical
  let := Φ.incidenceFintype
  exact
    pointMarginalDomination_of_card_fiber_le_expected
      (sample := Φ.spotPoint)
      (N := Φ.pointMultiplicity)
      Φ.point_total_card.ge
      Φ.spotPoint_fiber_card_le

/--
The incidence fibration determined by finite incidence-counting data.
-/
def toFibration
    (Φ : C.CommonNeighborIncidenceFibrationCounting β) :
    C.CommonNeighborIncidenceFibration β where
  Incidence := Φ.Incidence
  incidenceFintype := Φ.incidenceFintype
  bad := Φ.bad
  third := Φ.third
  spotPoint := Φ.spotPoint
  third_uniform := Φ.third_uniform
  bad_event_bound := Φ.bad_event_bound
  spotPoint_marginal := Φ.spotPoint_marginal
  spotPoint_mem_third := Φ.spotPoint_mem_third

end CommonNeighborIncidenceFibrationCounting

end PlowDimFixedCoreSection8IntersectionChart

namespace PlowDimFixedCoreSection8CanonicalCommonNeighborIncidenceGeometry

variable {localPolynomial :
  PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F}

/--
The canonical incidence common-neighbor geometry built from a chart and an incidence fibration
for every distinct non-adjacent pair `i, j`.

This is the formal version of Lemma 7.1 once the intersection chart has been chosen: the
fibration supplies the third-hyperplane and chart-point marginals and the triple-intersection
point, and the deterministic zero lemma
`commonNeighbor_discrepancyPolynomial_eval_eq_zero_of_point_mem_third` shows that the
discrepancy polynomial vanishes at that point whenever the third hyperplane is a common
neighbor.
-/
def ofChartIncidenceFibration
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
          (chart i j hne hnonedge).CommonNeighborIncidenceFibration β) :
    PlowDimFixedCoreSection8CanonicalCommonNeighborIncidenceGeometry
      (K := K) (F := F) (k := k) localPolynomial β d where
  sameCarrierConsistent := sameCarrier
  Incidence := by
    intro i j hne hnonedge
    exact (fibration i j hne hnonedge).Incidence
  incidenceFintype := by
    intro i j hne hnonedge
    exact (fibration i j hne hnonedge).incidenceFintype
  bad := by
    intro i j hne hnonedge
    exact (fibration i j hne hnonedge).bad
  third := by
    intro i j hne hnonedge ω
    exact (fibration i j hne hnonedge).third ω
  spotPoint := by
    intro i j hne hnonedge ω
    exact (fibration i j hne hnonedge).spotPoint ω
  discrepancy := by
    intro i j hne hnonedge
    exact (chart i j hne hnonedge).discrepancyPolynomial localPolynomial
  third_uniform := by
    intro i j hne hnonedge E
    exact (fibration i j hne hnonedge).third_uniform E
  bad_event_bound := by
    intro i j hne hnonedge
    exact (fibration i j hne hnonedge).bad_event_bound
  spotPoint_marginal := by
    intro i j hne hnonedge
    exact (fibration i j hne hnonedge).spotPoint_marginal
  discrepancy_ne_zero := by
    intro i j hne hnonedge
    exact
      (chart i j hne hnonedge).discrepancyPolynomial_ne_zero_of_not_consistent
        ((not_plowDimFixedCoreSection8OffDiagonalRelation_iff_not_consistent_of_ne
          (K := K) (F := F) (k := k)
          (localPolynomial := localPolynomial) hne).1 hnonedge)
  discrepancy_totalDegree_le := by
    intro i j hne hnonedge
    exact
      (chart i j hne hnonedge).discrepancyPolynomial_totalDegree_le
        localPolynomial (hdegree i) (hdegree j)
  incidence_cover := by
    intro i j hne hnonedge ω hcommon hnotbad
    let Φ := fibration i j hne hnonedge
    exact
      ((chart i j hne hnonedge)
        |>.commonNeighbor_discrepancyPolynomial_eval_eq_zero_of_point_mem_third
          localPolynomial (Φ.spotPoint ω) (Φ.spotPoint_mem_third ω hnotbad)
          hcommon)

end PlowDimFixedCoreSection8CanonicalCommonNeighborIncidenceGeometry

end

end
end PCP.MRLowDegree
