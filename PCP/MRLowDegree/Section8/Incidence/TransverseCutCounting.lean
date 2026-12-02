import PCP.MRLowDegree.Section8.Incidence.RegularFiberBadCounting
import PCP.MRLowDegree.Section8.Chart.AffineFunctionalIntersection

/-!
# Regular incidence counting from transverse third-coordinate cuts

This file proves a chart-level geometric reduction for the regular-incidence fiber-bad count in
the common-neighbor step (Lemma 7.1) of Moshkovitz–Raz, *Sub-constant error low degree test of
almost-linear size*.  After fixing the codimension-two chart `s_i ∩ s_j`, if a point lies in
the transverse third-coordinate cut associated to a third hyperplane, then the corresponding
ambient chart point lies in that third hyperplane.

`CommonNeighborRegularIncidenceFiberBadCounting.ofTransverseDirectionCuts` uses this to prove
the `spotPoint_mem_third` field of `CommonNeighborRegularIncidenceFiberBadCounting` from
cut membership; the other fields are taken as hypotheses.
-/

namespace PCP.MRLowDegree
section
open PCP.MRLowDegree.ReedMuller PCP.MRLowDegree.ReedMuller PCP.MRLowDegree.ReedMuller PCP.IncidenceSampler.Incidence PCP.MRLowDegree.ReedMuller

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]
variable {n : ℕ}

namespace PlowDimFixedCoreSection8IntersectionChart

variable {i j : PlowDimRepresentedHyperplaneIndex K F (n + 2)}
variable (C : PlowDimFixedCoreSection8IntersectionChart (K := K) (F := F) i j)

omit [DecidableEq F] [Fintype Fˣ] in
/--
If a chart point lies in the transverse third-coordinate cut of a third hyperplane `w`, then the
corresponding ambient point `C.point a` lies in `w`.  Here `a` is a coordinate in the fixed
chart, not in the smaller codimension-one cut.
-/
theorem point_mem_third_of_mem_thirdCoordinateCutOfTransverseDirection
    {w : PlowDimRepresentedHyperplaneIndex K F (n + 2)}
    {htrans :
      ¬ C.chart.directionCarrier ⊆
        (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) w).directionCarrier}
    {a : ManifoldAmbient F (n + 1)}
    (ha :
      a ∈
        (C.thirdCoordinateCutOfTransverseDirection
          (K := K) (F := F) w htrans).carrier) :
    C.point a ∈
      (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) w).carrier := by
  let R :=
    PlowDimFixedCoreSection8RightAmbientEquation.ofRepresentedHyperplane
      (K := K) (F := F) (n := n + 1) w
  exact
    (C.mem_thirdCoordinateCut_iff_point_mem_third
      (K := K) (F := F) (w := w)
      (R.chartFunctionalCoeff_ne_zero_of_not_directionCarrier_subset
        (K := K) (F := F) C.chart htrans)
      a).1
      (by
        simpa [thirdCoordinateCutOfTransverseDirection, R] using ha)

omit [DecidableEq F] [Fintype Fˣ] in
/--
The same statement with the transversality witness given existentially, as it is for each
sample that is not fiber-bad.
-/
theorem point_mem_third_of_exists_mem_thirdCoordinateCutOfTransverseDirection
    {w : PlowDimRepresentedHyperplaneIndex K F (n + 2)}
    {a : ManifoldAmbient F (n + 1)}
    (hcut :
      ∃ htrans :
        ¬ C.chart.directionCarrier ⊆
          (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) w).directionCarrier,
        a ∈
          (C.thirdCoordinateCutOfTransverseDirection
            (K := K) (F := F) w htrans).carrier) :
    C.point a ∈
      (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) w).carrier := by
  rcases hcut with ⟨htrans, ha⟩
  exact
    C.point_mem_third_of_mem_thirdCoordinateCutOfTransverseDirection
      (K := K) (F := F) (w := w) (htrans := htrans) ha

/--
Regular-incidence fiber-bad counting data from transverse-cut incidence geometry.

The inputs are a view-regular incidence relation, dominated marginals for the chart point and
the fixed pair fiber, and the fact that every incidence sample that is not fiber-bad lies in the
transverse third-coordinate cut of its third hyperplane.  The `spotPoint_mem_third` field
follows from the last fact.
-/
def CommonNeighborRegularIncidenceFiberBadCounting.ofTransverseDirectionCuts
    (I :
      IncidenceSampler.Incidence
        (PlowDimRepresentedHyperplaneIndex K F (n + 2)) (ManifoldAmbient F (n + 1)))
    (thirdNonempty : Nonempty (PlowDimRepresentedHyperplaneIndex K F (n + 2)))
    (viewFiberNonempty :
      ∀ view : PlowDimRepresentedHyperplaneIndex K F (n + 2),
        Nonempty (I.ViewFiber view))
    (viewFiberCard : ℕ)
    (hViewCard :
      ∀ view : PlowDimRepresentedHyperplaneIndex K F (n + 2),
        Fintype.card (I.ViewFiber view) = viewFiberCard)
    (spotPoint_marginal : PointMarginalDomination I.viewSamplePoint)
    (fiber : I.ViewSample → PlowDimFixedCoreSection8PairFiber K F (n + 2))
    (fiber_marginal : PointMarginalDomination fiber)
    (hcut :
      ∀ sample : I.ViewSample, ¬ C.fiberBadGeometry (fiber sample) →
        ∃ htrans :
          ¬ C.chart.directionCarrier ⊆
            (plowDimFixedCoreSection8Hyperplane
              (K := K) (F := F) sample.1).directionCarrier,
          I.viewSamplePoint sample ∈
            (C.thirdCoordinateCutOfTransverseDirection
              (K := K) (F := F) sample.1 htrans).carrier) :
    C.CommonNeighborRegularIncidenceFiberBadCounting where
  I := I
  thirdNonempty := thirdNonempty
  viewFiberNonempty := viewFiberNonempty
  viewFiberCard := viewFiberCard
  hViewCard := hViewCard
  spotPoint_marginal := spotPoint_marginal
  fiber := fiber
  fiber_marginal := fiber_marginal
  spotPoint_mem_third := by
    intro sample hgood
    exact
      C.point_mem_third_of_exists_mem_thirdCoordinateCutOfTransverseDirection
        (K := K) (F := F) (w := sample.1) (a := I.viewSamplePoint sample)
        (hcut sample hgood)

end PlowDimFixedCoreSection8IntersectionChart

end

end
end PCP.MRLowDegree
