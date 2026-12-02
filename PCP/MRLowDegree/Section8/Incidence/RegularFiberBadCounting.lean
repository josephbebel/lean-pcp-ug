import PCP.MRLowDegree.Section8.Incidence.RegularFiberBadFibration

/-!
# Regular incidence counting with fiber-bad events

This file states the incidence step of Section 7.2 of Moshkovitz–Raz, *Sub-constant error low
degree test of almost-linear size*, in the form used for affine-Grassmann incidences.  The
incidence relation is regular on represented third hyperplanes, and the sampled chart point has
a dominated marginal.  The bad event is the chart's `fiberBadGeometry` pulled back along a
dominated map to the fixed pair fiber, so its probability bound is not a hypothesis: it follows
from the `1 / |K|` pair-fiber tangency bound.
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
Incidence data, regular on third hyperplanes, whose bad event is induced by a dominated
pair-fiber map.

This is the chart-level finite geometry of Lemma 7.1: the third-hyperplane fibers have a common
size, the chart point and pair-fiber maps have dominated marginals, and good samples have their
chart point in the third hyperplane.  The chart tangency estimate then bounds the bad event.
-/
structure CommonNeighborRegularIncidenceFiberBadCounting where
  I :
    IncidenceSampler.Incidence
      (PlowDimRepresentedHyperplaneIndex K F k) (ManifoldAmbient F (k - 1))
  thirdNonempty : Nonempty (PlowDimRepresentedHyperplaneIndex K F k)
  viewFiberNonempty :
    ∀ view : PlowDimRepresentedHyperplaneIndex K F k,
      Nonempty (I.ViewFiber view)
  viewFiberCard : ℕ
  hViewCard :
    ∀ view : PlowDimRepresentedHyperplaneIndex K F k,
      Fintype.card (I.ViewFiber view) = viewFiberCard
  spotPoint_marginal : PointMarginalDomination I.viewSamplePoint
  fiber : I.ViewSample → PlowDimFixedCoreSection8PairFiber K F k
  fiber_marginal : PointMarginalDomination fiber
  spotPoint_mem_third :
    ∀ sample : I.ViewSample, ¬ C.fiberBadGeometry (fiber sample) →
      C.point (I.viewSamplePoint sample) ∈
        (plowDimFixedCoreSection8Hyperplane
          (K := K) (F := F) sample.1).carrier

namespace CommonNeighborRegularIncidenceFiberBadCounting

variable {C}

/--
The fibration `CommonNeighborIncidenceFiberBadFibration` with bad-event bound `β`, for any
`β ≥ 1 / |K|`, determined by regular incidence/fiber-bad counting data.
-/
def toFiberBadFibration
    {β : ℝ}
    (data : C.CommonNeighborRegularIncidenceFiberBadCounting)
    (hβ : 1 / (Fintype.card K : ℝ) ≤ β) :
    C.CommonNeighborIncidenceFiberBadFibration β := by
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
    CommonNeighborIncidenceFiberBadFibration.ofViewRegularIncidenceMarginal (C := C)
      data.I
      data.viewFiberNonempty
      data.viewFiberCard
      data.hViewCard
      data.spotPoint_marginal
      (fun sample : data.I.ViewSample => C.fiberBadGeometry (data.fiber sample))
      hbad
      data.spotPoint_mem_third

end CommonNeighborRegularIncidenceFiberBadCounting

end PlowDimFixedCoreSection8IntersectionChart

end

end
end PCP.MRLowDegree
