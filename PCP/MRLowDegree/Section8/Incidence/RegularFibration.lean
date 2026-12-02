import PCP.LDT.IncidenceSampler
import PCP.MRLowDegree.Section8.Incidence.ChartFibration

/-!
# Regular incidence fibrations for the common-neighbor step

This file connects the generic finite incidence sampler theorem to the chart-level
common-neighbor fibration `CommonNeighborIncidenceFibration` of Lemma 7.1 of Moshkovitz–Raz,
*Sub-constant error low degree test of almost-linear size*.

The incidence step of Lemma 7.1 is proved by showing that the finite relation

* third represented hyperplane `w`,
* chart point `a`,
* `a` lies in the fixed chart's intersection with `w`,

has uniform third marginal and dominated chart-point marginal.  Its geometric content is the
constant-fiber count for that incidence relation;
`CommonNeighborIncidenceFibration.ofRegularIncidence` turns these counts into the fibration.
-/

namespace PCP.MRLowDegree
section
open DHK PCP.IncidenceSampler PCP.IncidenceSampler.Incidence

noncomputable section

open scoped BigOperators
open PCP.MRLowDegree.ReedMuller Probability

namespace IncidenceSampler
namespace Incidence

variable {View Point : Type*}
variable (I : Incidence View Point)

/--
For a biregular finite incidence relation, the point component of a uniform
view-first incidence sample is dominated by the uniform point distribution.
-/
theorem viewSamplePoint_marginalDomination
    [Fintype View] [Fintype Point] [Nonempty Point]
    (pointFiberNonempty : ∀ point : Point, Nonempty (I.PointFiber point))
    (pointFiberCard : ℕ)
    (hPointCard : ∀ point : Point, Fintype.card (I.PointFiber point) = pointFiberCard) :
    PCP.MRLowDegree.PointMarginalDomination I.viewSamplePoint := by
  have : ∀ point : Point, Nonempty (I.PointFiber point) := pointFiberNonempty
  intro E
  have h :=
    I.viewSample_pointMarginalDomination
      (pointFiberCard := pointFiberCard) hPointCard
      (fun _sample : I.ViewSample => True) E
  simpa using h

end Incidence
end IncidenceSampler


variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]
variable {k : ℕ}

namespace PlowDimFixedCoreSection8IntersectionChart

variable {i j : PlowDimRepresentedHyperplaneIndex K F k}
variable (C : PlowDimFixedCoreSection8IntersectionChart (K := K) (F := F) i j)

/--
The chart-incidence fibration `CommonNeighborIncidenceFibration` built from a biregular finite
incidence relation between represented third hyperplanes and chart points.

In the affine-Grassmann instance the relation is "the chart point lies in the third represented
hyperplane", and `bad` records the paper's tangency/parallel exceptions.
-/
def CommonNeighborIncidenceFibration.ofRegularIncidence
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
    (bad : PlowDimRepresentedHyperplaneIndex K F k → Prop)
    (hbad : eventProb bad ≤ β)
    (hmem :
      ∀ sample : I.ViewSample, ¬ bad sample.1 →
        C.point (I.viewSamplePoint sample) ∈
          (plowDimFixedCoreSection8Hyperplane
            (K := K) (F := F) sample.1).carrier) :
    C.CommonNeighborIncidenceFibration β where
  Incidence := I.ViewSample
  incidenceFintype := by infer_instance
  bad := bad
  third := fun sample => sample.1
  spotPoint := I.viewSamplePoint
  third_uniform := by
    intro E
    exact
      PCP.IncidenceSampler.Incidence.viewSample_viewMarginalUniform I
        viewFiberNonempty
        (viewFiberCard := viewFiberCard) hViewCard E
  bad_event_bound := hbad
  spotPoint_marginal := by
    exact
      IncidenceSampler.Incidence.viewSamplePoint_marginalDomination I
        pointFiberNonempty
        (pointFiberCard := pointFiberCard) hPointCard
  spotPoint_mem_third := hmem

end PlowDimFixedCoreSection8IntersectionChart

end
end
end PCP.MRLowDegree
