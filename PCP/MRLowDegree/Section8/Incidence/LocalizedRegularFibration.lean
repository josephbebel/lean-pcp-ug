import PCP.MRLowDegree.Section8.Incidence.RegularFibration
import PCP.MRLowDegree.Section8.Incidence.RegularFiberBadCounting
import PCP.MRLowDegree.Section8.Incidence.LocalizedFiberBad

/-!
# Localized chart fibrations from view-regular incidences

This file builds the localized chart fibration `CommonNeighborLocalizedIncidenceFiberBadFibration`
used in Lemma 7.1 (almost-transitivity) of Moshkovitz–Raz, *Sub-constant error low degree test
of almost-linear size*, from a view-regular incidence sampler.  View regularity gives the uniform
third-hyperplane marginal; the bad event on incidence samples is bounded directly, and the point
marginal only needs to be dominated after removing it.  The case of a fully dominated point
marginal and the case of regular fiber-bad counting data are derived from the general
constructor.
-/

namespace PCP.MRLowDegree
section
open Probability PCP.MRLowDegree.ReedMuller Probability PCP.MRLowDegree.ReedMuller Probability PCP.MRLowDegree.ReedMuller PCP.IncidenceSampler.Incidence Probability PCP.MRLowDegree.ReedMuller

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]
variable {k : ℕ}

namespace PlowDimFixedCoreSection8IntersectionChart

variable {i j : PlowDimRepresentedHyperplaneIndex K F k}
variable (C : PlowDimFixedCoreSection8IntersectionChart (K := K) (F := F) i j)

/--
A point marginal dominated by the uniform distribution is also dominated after restricting to
the samples that are not bad.
-/
theorem nonbadPointMarginalDomination_of_pointMarginalDomination
    {Ω Point : Type*} [Fintype Ω] [Fintype Point]
    {bad : Ω → Prop} {point : Ω → Point}
    (hpoint : PointMarginalDomination point) :
    NonbadPointMarginalDomination bad point := by
  intro E
  exact (eventProb_mono (fun ω hω => hω.2)).trans (hpoint E)

/--
The localized chart fibration built from a view-regular incidence relation, a bad event with
probability at most `β`, and a chart-point marginal dominated on the samples that are not bad.

This matches the setup of Lemma 7.1 of Moshkovitz–Raz: the third hyperplane is uniformly
distributed, the tangent (bad) event is bounded separately, and the sampled chart point is
controlled only on its complement.
-/
def CommonNeighborLocalizedIncidenceFiberBadFibration.ofViewRegularIncidenceNonbadMarginal
    {β : ℝ}
    (I :
      IncidenceSampler.Incidence
        (PlowDimRepresentedHyperplaneIndex K F k) (ManifoldAmbient F (k - 1)))
    [Nonempty (PlowDimRepresentedHyperplaneIndex K F k)]
    (viewFiberNonempty :
      ∀ view : PlowDimRepresentedHyperplaneIndex K F k,
        Nonempty (I.ViewFiber view))
    (viewFiberCard : ℕ)
    (hViewCard :
      ∀ view : PlowDimRepresentedHyperplaneIndex K F k,
        Fintype.card (I.ViewFiber view) = viewFiberCard)
    (bad : I.ViewSample → Prop)
    (hbad : eventProb bad ≤ β)
    (spotPoint_nonbad_marginal :
      NonbadPointMarginalDomination bad I.viewSamplePoint)
    (hmem :
      ∀ sample : I.ViewSample, ¬ bad sample →
        C.point (I.viewSamplePoint sample) ∈
          (plowDimFixedCoreSection8Hyperplane
            (K := K) (F := F) sample.1).carrier) :
    C.CommonNeighborLocalizedIncidenceFiberBadFibration β where
  Incidence := I.ViewSample
  incidenceFintype := by infer_instance
  bad := bad
  third := fun sample => sample.1
  spotPoint := I.viewSamplePoint
  third_uniform := by
    intro E
    exact
      IncidenceSampler.Incidence.viewSample_viewMarginalUniform I
        viewFiberNonempty
        (viewFiberCard := viewFiberCard) hViewCard E
  bad_event_bound := by
    exact hbad
  spotPoint_nonbad_marginal := by
    exact spotPoint_nonbad_marginal
  spotPoint_mem_third := hmem

/--
The localized chart fibration from a view-regular incidence relation whose point marginal is
dominated on all samples.
-/
def CommonNeighborLocalizedIncidenceFiberBadFibration.ofViewRegularIncidenceMarginal
    {β : ℝ}
    (I :
      IncidenceSampler.Incidence
        (PlowDimRepresentedHyperplaneIndex K F k) (ManifoldAmbient F (k - 1)))
    [Nonempty (PlowDimRepresentedHyperplaneIndex K F k)]
    (viewFiberNonempty :
      ∀ view : PlowDimRepresentedHyperplaneIndex K F k,
        Nonempty (I.ViewFiber view))
    (viewFiberCard : ℕ)
    (hViewCard :
      ∀ view : PlowDimRepresentedHyperplaneIndex K F k,
        Fintype.card (I.ViewFiber view) = viewFiberCard)
    (spotPoint_marginal : PointMarginalDomination I.viewSamplePoint)
    (bad : I.ViewSample → Prop)
    (hbad : eventProb bad ≤ β)
    (hmem :
      ∀ sample : I.ViewSample, ¬ bad sample →
        C.point (I.viewSamplePoint sample) ∈
          (plowDimFixedCoreSection8Hyperplane
            (K := K) (F := F) sample.1).carrier) :
    C.CommonNeighborLocalizedIncidenceFiberBadFibration β :=
  CommonNeighborLocalizedIncidenceFiberBadFibration.ofViewRegularIncidenceNonbadMarginal
      C I viewFiberNonempty viewFiberCard hViewCard
      bad hbad
      (nonbadPointMarginalDomination_of_pointMarginalDomination
        (bad := bad) spotPoint_marginal)
      hmem

namespace CommonNeighborRegularIncidenceFiberBadCounting

variable {C}

/--
The localized chart fibration determined by regular incidence/fiber-bad counting data, for any
`β ≥ 1 / |K|`.  The bad event is the chart's fiber-bad event pulled back along the counted
pair-fiber map; its probability is bounded by the `1 / |K|` tangency estimate, and the localized
point marginal follows from the fully dominated one.
-/
def toLocalizedFiberBadFibration
    {β : ℝ}
    (data : C.CommonNeighborRegularIncidenceFiberBadCounting)
    (hβ : 1 / (Fintype.card K : ℝ) ≤ β) :
    C.CommonNeighborLocalizedIncidenceFiberBadFibration β := by
  classical
  have : Nonempty (PlowDimRepresentedHyperplaneIndex K F k) :=
    data.thirdNonempty
  have hbad :
      eventProb (fun sample : data.I.ViewSample =>
        C.fiberBadGeometry (data.fiber sample)) ≤ β := by
    exact
      (C.eventProb_incidenceFiberBadGeometry_le_inv_card
        (K := K) (F := F) (fiber := data.fiber) data.fiber_marginal).trans hβ
  exact
    CommonNeighborLocalizedIncidenceFiberBadFibration.ofViewRegularIncidenceMarginal
      (C := C) data.I data.viewFiberNonempty data.viewFiberCard data.hViewCard
      data.spotPoint_marginal
      (fun sample : data.I.ViewSample => C.fiberBadGeometry (data.fiber sample))
      hbad data.spotPoint_mem_third

end CommonNeighborRegularIncidenceFiberBadCounting

end PlowDimFixedCoreSection8IntersectionChart

end

end
end PCP.MRLowDegree
