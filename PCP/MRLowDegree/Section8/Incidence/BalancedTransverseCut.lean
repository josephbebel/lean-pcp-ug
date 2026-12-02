import PCP.MRLowDegree.Section8.Incidence.TransverseCutCounting

/-!
# Balanced incidences of chart points and third hyperplanes

A counting step in the proof of Lemma 7.1 of Moshkovitz–Raz (MR), *Sub-constant error low degree
test of almost-linear size*. For an intersection chart `C` of two represented hyperplanes, an
incidence relation between third hyperplanes and chart points that is biregular (every third
hyperplane has the same number of incident chart points, and every chart point the same number of
incident hyperplanes) makes both marginals of a uniform incident pair exactly uniform.
`CommonNeighborBalancedTransverseCutIncidenceCounting` records such an incidence together with the
transverse-cut property of its sampled points, and gives the counting structure
`CommonNeighborRegularIncidenceFiberBadCounting`
(`PCP.MRLowDegree.Section8.Incidence.RegularFiberBadCounting`) and the bad fibration
`CommonNeighborIncidenceFiberBadFibration`
(`PCP.MRLowDegree.Section8.Incidence.ChartFiberBadFibration`).
-/

namespace PCP.MRLowDegree

open scoped BigOperators

noncomputable section

namespace IncidenceSampler
section
open PCP.IncidenceSampler

variable {View Point : Type*}
variable (I : Incidence View Point)

/--
If every point fiber of an incidence relation is nonempty and they all have the same size, the
point of a uniform incident pair satisfies `PointMarginalDomination` (its marginal is uniform).
-/
theorem _root_.PCP.IncidenceSampler.Incidence.viewSamplePoint_marginalDomination_of_balanced
    [Fintype View] [Fintype Point] [Nonempty Point]
    (pointFiberNonempty : ∀ point : Point, Nonempty (I.PointFiber point))
    (pointFiberCard : ℕ)
    (hPointCard : ∀ point : Point, Fintype.card (I.PointFiber point) = pointFiberCard) :
    PCP.MRLowDegree.PointMarginalDomination I.viewSamplePoint := by
  intro E
  exact
    le_of_eq
      (I.viewSamplePoint_marginalUniform pointFiberNonempty pointFiberCard hPointCard E)

end
end IncidenceSampler

end
end PCP.MRLowDegree

namespace PCP.MRLowDegree
section

open scoped BigOperators

noncomputable section

open PCP.MRLowDegree PCP.MRLowDegree.IncidenceSampler

open PCP.Graph PCP.MRLowDegree.ReedMuller Probability

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]
variable {n : ℕ}

namespace PlowDimFixedCoreSection8IntersectionChart

variable {i j : PlowDimRepresentedHyperplaneIndex K F (n + 2)}
variable (C : PlowDimFixedCoreSection8IntersectionChart (K := K) (F := F) i j)

/--
A biregular incidence between third represented hyperplanes and chart points, for the
intersection chart `C`: all view fibers have size `viewFiberCard` and all point fibers have size
`pointFiberCard` (both nonempty), a map `fiber` to pair fibers with dominated marginal
(`fiber_marginal`), and the transverse-cut property `spotPoint_mem_transverseCut`: whenever the
fiber is not tangent to `C`, the chart direction is not contained in the direction of the third
hyperplane and the sampled point lies on the corresponding coordinate cut.
-/
structure CommonNeighborBalancedTransverseCutIncidenceCounting where
  I :
    IncidenceSampler.Incidence
      (PlowDimRepresentedHyperplaneIndex K F (n + 2)) (ManifoldAmbient F (n + 1))
  thirdNonempty : Nonempty (PlowDimRepresentedHyperplaneIndex K F (n + 2))
  viewFiberNonempty :
    ∀ view : PlowDimRepresentedHyperplaneIndex K F (n + 2),
      Nonempty (I.ViewFiber view)
  pointNonempty : Nonempty (ManifoldAmbient F (n + 1))
  pointFiberNonempty :
    ∀ point : ManifoldAmbient F (n + 1),
      Nonempty (I.PointFiber point)
  viewFiberCard : ℕ
  pointFiberCard : ℕ
  hViewCard :
    ∀ view : PlowDimRepresentedHyperplaneIndex K F (n + 2),
      Fintype.card (I.ViewFiber view) = viewFiberCard
  hPointCard :
    ∀ point : ManifoldAmbient F (n + 1),
      Fintype.card (I.PointFiber point) = pointFiberCard
  fiber : I.ViewSample → PlowDimFixedCoreSection8PairFiber K F (n + 2)
  fiber_marginal : PointMarginalDomination fiber
  spotPoint_mem_transverseCut :
    ∀ sample : I.ViewSample, ¬ C.fiberBadGeometry (fiber sample) →
      ∃ htrans :
        ¬ C.chart.directionCarrier ⊆
          (plowDimFixedCoreSection8Hyperplane
            (K := K) (F := F) sample.1).directionCarrier,
        I.viewSamplePoint sample ∈
          (C.thirdCoordinateCutOfTransverseDirection
            (K := K) (F := F) sample.1 htrans).carrier

namespace CommonNeighborBalancedTransverseCutIncidenceCounting

variable {C}

omit [DecidableEq F] [Fintype Fˣ] in
/-- The third-hyperplane component of a uniform incident pair is uniformly distributed. -/
theorem third_uniform
    (data : C.CommonNeighborBalancedTransverseCutIncidenceCounting)
    (E : PlowDimRepresentedHyperplaneIndex K F (n + 2) → Prop) :
    eventProb (fun sample : data.I.ViewSample => E sample.1) = eventProb E := by
  classical
  have : Nonempty (PlowDimRepresentedHyperplaneIndex K F (n + 2)) :=
    data.thirdNonempty
  exact
    IncidenceSampler.Incidence.viewSample_viewMarginalUniform data.I
      data.viewFiberNonempty data.viewFiberCard data.hViewCard E

omit [DecidableEq F] [Fintype Fˣ] in
/-- The chart-point component of a uniform incident pair is uniformly distributed. -/
theorem spotPoint_uniform
    (data : C.CommonNeighborBalancedTransverseCutIncidenceCounting)
    (E : ManifoldAmbient F (n + 1) → Prop) :
    eventProb (fun sample : data.I.ViewSample => E (data.I.viewSamplePoint sample)) =
      eventProb E := by
  classical
  have : Nonempty (ManifoldAmbient F (n + 1)) := data.pointNonempty
  exact
    data.I.viewSamplePoint_marginalUniform
      data.pointFiberNonempty data.pointFiberCard data.hPointCard E

omit [DecidableEq F] [Fintype Fˣ] in
/--
The chart-point component of a uniform incident pair satisfies `PointMarginalDomination`.
-/
theorem spotPoint_marginal
    (data : C.CommonNeighborBalancedTransverseCutIncidenceCounting) :
    PointMarginalDomination data.I.viewSamplePoint := by
  classical
  have : Nonempty (ManifoldAmbient F (n + 1)) := data.pointNonempty
  exact
    data.I.viewSamplePoint_marginalDomination_of_balanced
      data.pointFiberNonempty data.pointFiberCard data.hPointCard

/--
The regular-incidence counting structure `CommonNeighborRegularIncidenceFiberBadCounting` given by
balanced incidence data (via `ofTransverseDirectionCuts`).
-/
def toRegularIncidenceFiberBadCounting
    (data : C.CommonNeighborBalancedTransverseCutIncidenceCounting) :
    C.CommonNeighborRegularIncidenceFiberBadCounting :=
  CommonNeighborRegularIncidenceFiberBadCounting.ofTransverseDirectionCuts C
    data.I
    data.thirdNonempty
    data.viewFiberNonempty
    data.viewFiberCard
    data.hViewCard
    data.spotPoint_marginal
    data.fiber
    data.fiber_marginal
    data.spotPoint_mem_transverseCut

/--
The bad fibration `CommonNeighborIncidenceFiberBadFibration β` given by balanced incidence data,
for any `β ≥ 1 / |K|`.
-/
def toFiberBadFibration
    {β : ℝ}
    (data : C.CommonNeighborBalancedTransverseCutIncidenceCounting)
    (hβ : 1 / (Fintype.card K : ℝ) ≤ β) :
    C.CommonNeighborIncidenceFiberBadFibration β :=
  data.toRegularIncidenceFiberBadCounting.toFiberBadFibration hβ

end CommonNeighborBalancedTransverseCutIncidenceCounting

end PlowDimFixedCoreSection8IntersectionChart

end
end
end PCP.MRLowDegree
