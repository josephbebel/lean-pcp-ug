import PCP.LDT.IncidenceSampler
import PCP.MRLowDegree.Section8.Incidence.ChartFiberBadFibration
import PCP.MRLowDegree.Section8.Incidence.RegularFibration

/-!
# Regular incidence fibrations with bad events on incidence samples

This file is the analogue, for bad events that are predicates on incidence samples, of
`CommonNeighborIncidenceFibration.ofRegularIncidence`
(`PCP.MRLowDegree.Section8.Incidence.RegularFibration`).  In Section 7.2 of Moshkovitz–Raz,
*Sub-constant error low degree test of almost-linear size*, the exceptional event is often
counted on the full incidence sample rather than on the sampled third hyperplane alone.  When
the third-hyperplane/point incidence relation is biregular (or view-regular with a dominated
point marginal) and that bad event is small, the constructors here give the chart fibration
`CommonNeighborIncidenceFiberBadFibration`.
-/

namespace PCP.MRLowDegree
section
open PCP.MRLowDegree.ReedMuller Probability PCP.MRLowDegree.ReedMuller Probability PCP.MRLowDegree.ReedMuller Probability PCP.IncidenceSampler.Incidence PCP.MRLowDegree.ReedMuller Probability

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]
variable {k : ℕ}

namespace PlowDimFixedCoreSection8IntersectionChart

variable {i j : PlowDimRepresentedHyperplaneIndex K F k}
variable (C : PlowDimFixedCoreSection8IntersectionChart (K := K) (F := F) i j)

/--
The chart fibration `CommonNeighborIncidenceFiberBadFibration` built from a biregular finite
incidence relation and a bad event on incidence samples with probability at most `β`.

The geometric input reduces to three facts:

* every represented third hyperplane has the same number of incident chart points;
* every chart point has the same number of incident represented third hyperplanes;
* outside the bad event, the sampled chart point lies in the sampled third hyperplane.
-/
def CommonNeighborIncidenceFiberBadFibration.ofRegularIncidence
    {β : ℝ}
    (I :
      IncidenceSampler.Incidence
        (PlowDimRepresentedHyperplaneIndex K F k) (ManifoldAmbient F (k - 1)))
    [Nonempty (PlowDimRepresentedHyperplaneIndex K F k)]
    (viewFiberNonempty :
      ∀ view : PlowDimRepresentedHyperplaneIndex K F k,
        Nonempty (I.ViewFiber view))
    [Nonempty (ManifoldAmbient F (k - 1))]
    (pointFiberNonempty :
      ∀ point : ManifoldAmbient F (k - 1),
        Nonempty (I.PointFiber point))
    (viewFiberCard pointFiberCard : ℕ)
    (hViewCard :
      ∀ view : PlowDimRepresentedHyperplaneIndex K F k,
        Fintype.card (I.ViewFiber view) = viewFiberCard)
    (hPointCard :
      ∀ point : ManifoldAmbient F (k - 1),
        Fintype.card (I.PointFiber point) = pointFiberCard)
    (bad : I.ViewSample → Prop)
    (hbad : eventProb bad ≤ β)
    (hmem :
      ∀ sample : I.ViewSample, ¬ bad sample →
        C.point (I.viewSamplePoint sample) ∈
          (plowDimFixedCoreSection8Hyperplane
            (K := K) (F := F) sample.1).carrier) :
    C.CommonNeighborIncidenceFiberBadFibration β where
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
  spotPoint_marginal := by
    exact
      IncidenceSampler.Incidence.viewSamplePoint_marginalDomination I
        pointFiberNonempty
        (pointFiberCard := pointFiberCard) hPointCard
  spotPoint_mem_third := hmem

/--
The chart fibration `CommonNeighborIncidenceFiberBadFibration` built from a view-regular
incidence relation and a dominated chart-point marginal.

The paper needs the sampled third hyperplane to be uniform and the sampled chart point to be
dominated by uniform; constant point-fiber cardinalities are not required, and they can fail
when non-transverse third hyperplanes are given a fixed default cut.
-/
def CommonNeighborIncidenceFiberBadFibration.ofViewRegularIncidenceMarginal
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
    C.CommonNeighborIncidenceFiberBadFibration β := by
  let spot : I.ViewSample → ManifoldAmbient F (k - 1) := I.viewSamplePoint
  exact
    { Incidence := I.ViewSample
      incidenceFintype := by infer_instance
      bad := bad
      third := fun sample => sample.1
      spotPoint := spot
      third_uniform := by
        intro E
        exact
          IncidenceSampler.Incidence.viewSample_viewMarginalUniform I
            viewFiberNonempty
            (viewFiberCard := viewFiberCard) hViewCard E
      bad_event_bound := by
        exact hbad
      spotPoint_marginal := by
        change PointMarginalDomination spot
        exact spotPoint_marginal
      spotPoint_mem_third := by
        change ∀ sample : I.ViewSample, ¬ bad sample →
          C.point (spot sample) ∈
            (plowDimFixedCoreSection8Hyperplane
              (K := K) (F := F) sample.1).carrier
        exact hmem }

end PlowDimFixedCoreSection8IntersectionChart

end

end
end PCP.MRLowDegree
