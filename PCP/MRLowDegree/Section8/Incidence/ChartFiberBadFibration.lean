import PCP.MRLowDegree.Section8.Incidence.ChartFibration
import PCP.MRLowDegree.Section8.Incidence.CommonNeighborFiberBad

/-!
# Incidence fibrations of an intersection chart with incidence-level bad events

For the intersection chart `s_i ∩ s_j` of two represented hyperplanes, the common-neighbour
argument of Moshkovitz–Raz (MR), *Sub-constant error low degree test of almost-linear size*
(Lemma 7.1, Section 7.2) samples a third hyperplane and an incident chart point. Outside an
exceptional event the point lies on the third hyperplane, so a common neighbour forces the
discrepancy polynomial of the pair to vanish there.

`CommonNeighborIncidenceFiberBadFibration β` is such a sampler in which the exceptional event is
a predicate on incidence samples, of probability at most `β`, rather than on the third
hyperplane. `CommonNeighborIncidenceFiberBadFibrationCounting` gives it from counting data, and
`PlowDimFixedCoreSection8CanonicalCommonNeighborIncidenceFiberBadGeometry.ofChartIncidenceFiberBadFibration`
assembles such samplers over all distinct nonedges into the common-neighbour geometry.
-/

namespace PCP.MRLowDegree
section
open PCP.MRLowDegree.ReedMuller Probability PCP.MRLowDegree.ReedMuller Probability

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]
variable {k : ℕ}

namespace PlowDimFixedCoreSection8IntersectionChart

variable {i j : PlowDimRepresentedHyperplaneIndex K F k}
variable (C : PlowDimFixedCoreSection8IntersectionChart (K := K) (F := F) i j)

/--
A sampler of third hyperplanes and chart points for the chart `C`: a finite space `Incidence`
with maps `third` (uniform marginal) and `spotPoint` (dominated marginal), and an event `bad` of
probability at most `β` outside of which `C.point (spotPoint ω)` lies on the carrier of
`third ω`.

Unlike `CommonNeighborIncidenceFibration`, the event `bad` is a predicate on incidence samples,
not on the third hyperplane.
-/
structure CommonNeighborIncidenceFiberBadFibration (β : ℝ) where
  Incidence : Type*
  incidenceFintype : Fintype Incidence
  bad : Incidence → Prop
  third : Incidence → PlowDimRepresentedHyperplaneIndex K F k
  spotPoint : Incidence → ManifoldAmbient F (k - 1)
  third_uniform :
    ∀ E : PlowDimRepresentedHyperplaneIndex K F k → Prop,
      letI := incidenceFintype
      eventProb (fun ω : Incidence => E (third ω)) = eventProb E
  bad_event_bound :
    letI := incidenceFintype
    eventProb bad ≤ β
  spotPoint_marginal :
    letI := incidenceFintype
    PointMarginalDomination spotPoint
  spotPoint_mem_third :
    letI := incidenceFintype
    ∀ ω : Incidence, ¬ bad ω →
      C.point (spotPoint ω) ∈
        (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) (third ω)).carrier

omit [DecidableEq F] [Fintype Fˣ] in
/--
The sampler whose incidence space is the set of third hyperplanes, from a map `fiber` to pair
fibers with dominated marginal and a map `spotPoint` with dominated marginal such that, whenever
`fiber w` is not tangent to `C`, `C.point (spotPoint w)` lies on `w`. The bad event is tangency
of `fiber w`, with probability at most `1 / |K| ≤ β`.
-/
def CommonNeighborIncidenceFiberBadFibration.ofUniformThirdFiber
    {β : ℝ}
    (fiber :
      PlowDimRepresentedHyperplaneIndex K F k →
        PlowDimFixedCoreSection8PairFiber K F k)
    (hfiber : PointMarginalDomination fiber)
    (spotPoint :
      PlowDimRepresentedHyperplaneIndex K F k → ManifoldAmbient F (k - 1))
    (hspotPoint : PointMarginalDomination spotPoint)
    (hmem :
      ∀ w : PlowDimRepresentedHyperplaneIndex K F k,
        ¬ C.fiberBadGeometry (fiber w) →
          C.point (spotPoint w) ∈
            (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) w).carrier)
    (hβ : 1 / (Fintype.card K : ℝ) ≤ β) :
    C.CommonNeighborIncidenceFiberBadFibration β where
  Incidence := PlowDimRepresentedHyperplaneIndex K F k
  incidenceFintype := by infer_instance
  bad := fun w => C.fiberBadGeometry (fiber w)
  third := id
  spotPoint := spotPoint
  third_uniform := by
    intro E
    rfl
  bad_event_bound := by
    change eventProb (fun w : PlowDimRepresentedHyperplaneIndex K F k =>
      C.fiberBadGeometry (fiber w)) ≤ β
    have hbad := C.eventProb_incidenceFiberBadGeometry_le_inv_card
      (K := K) (F := F) (fiber := fiber) hfiber
    exact le_trans (b := 1 / (Fintype.card K : ℝ)) hbad hβ
  spotPoint_marginal := by
    change PointMarginalDomination spotPoint
    exact hspotPoint
  spotPoint_mem_third := hmem

/--
Counting data for the sampler: an incidence space equivalent to the product of the third
hyperplanes with a nonempty multiplicity type (so `third` is uniform), of total size
`|F|^(k-1) * pointMultiplicity` with every `spotPoint` fiber of size at most
`pointMultiplicity`, and a map `fiber` to pair fibers with dominated marginal; whenever
`fiber ω` is not tangent to `C`, the chart point lies on `third ω`. The bad event is tangency of
`fiber ω`, of probability at most `1 / |K| ≤ β`.
-/
structure CommonNeighborIncidenceFiberBadFibrationCounting (β : ℝ) where
  Incidence : Type*
  incidenceFintype : Fintype Incidence
  Multiplicity : Type*
  multiplicityFintype : Fintype Multiplicity
  multiplicityNonempty : Nonempty Multiplicity
  third : Incidence → PlowDimRepresentedHyperplaneIndex K F k
  spotPoint : Incidence → ManifoldAmbient F (k - 1)
  fiber : Incidence → PlowDimFixedCoreSection8PairFiber K F k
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
  fiber_marginal :
    letI := incidenceFintype
    PointMarginalDomination fiber
  bad_budget :
    1 / (Fintype.card K : ℝ) ≤ β
  spotPoint_mem_third :
    letI := incidenceFintype
    ∀ ω : Incidence, ¬ C.fiberBadGeometry (fiber ω) →
      C.point (spotPoint ω) ∈
        (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) (third ω)).carrier

namespace CommonNeighborIncidenceFiberBadFibrationCounting

variable {C}
variable {β : ℝ}

omit [DecidableEq F] [Fintype Fˣ] in
/--
The product decomposition of the incidence space makes the third-hyperplane marginal uniform.
-/
theorem third_uniform
    (Φ : C.CommonNeighborIncidenceFiberBadFibrationCounting β)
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
The bound on the `spotPoint` fibers gives `PointMarginalDomination spotPoint`.
-/
theorem spotPoint_marginal
    (Φ : C.CommonNeighborIncidenceFiberBadFibrationCounting β) :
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

omit [DecidableEq F] [Fintype Fˣ] in
/--
The tangency event pulled back to incidence samples has probability at most `β`: the map `fiber`
has dominated marginal, and chart tangency has probability at most `1 / |K|` on the pair fiber.
-/
theorem bad_event_bound
    (Φ : C.CommonNeighborIncidenceFiberBadFibrationCounting β) :
    letI := Φ.incidenceFintype
    eventProb (fun ω : Φ.Incidence => C.fiberBadGeometry (Φ.fiber ω)) ≤ β := by
  let := Φ.incidenceFintype
  exact
    (C.eventProb_incidenceFiberBadGeometry_le_inv_card
      (K := K) (F := F) (fiber := Φ.fiber) Φ.fiber_marginal).trans
      Φ.bad_budget

/--
The sampler `CommonNeighborIncidenceFiberBadFibration β` given by counting data.
-/
def toFibration
    (Φ : C.CommonNeighborIncidenceFiberBadFibrationCounting β) :
    C.CommonNeighborIncidenceFiberBadFibration β where
  Incidence := Φ.Incidence
  incidenceFintype := Φ.incidenceFintype
  bad := fun ω => C.fiberBadGeometry (Φ.fiber ω)
  third := Φ.third
  spotPoint := Φ.spotPoint
  third_uniform := Φ.third_uniform
  bad_event_bound := Φ.bad_event_bound
  spotPoint_marginal := Φ.spotPoint_marginal
  spotPoint_mem_third := Φ.spotPoint_mem_third

end CommonNeighborIncidenceFiberBadFibrationCounting

end PlowDimFixedCoreSection8IntersectionChart

namespace PlowDimFixedCoreSection8CanonicalCommonNeighborIncidenceFiberBadGeometry

variable {localPolynomial :
  PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F}

/--
The common-neighbour geometry
`PlowDimFixedCoreSection8CanonicalCommonNeighborIncidenceFiberBadGeometry` from an intersection
chart and a sampler for every distinct nonedge. The discrepancy polynomial is that of the chart;
it is nonzero because the pair is inconsistent and has degree at most `d` if the local
polynomials do. Outside the bad event the sampled chart point lies on the third hyperplane, and
consistency of the common neighbour with both endpoints makes the discrepancy vanish there.
-/
def ofChartIncidenceFiberBadFibration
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
    PlowDimFixedCoreSection8CanonicalCommonNeighborIncidenceFiberBadGeometry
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
    intro i j hne hnonedge
    exact (fibration i j hne hnonedge).third
  spotPoint := by
    intro i j hne hnonedge
    exact (fibration i j hne hnonedge).spotPoint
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

end PlowDimFixedCoreSection8CanonicalCommonNeighborIncidenceFiberBadGeometry

end

end
end PCP.MRLowDegree
