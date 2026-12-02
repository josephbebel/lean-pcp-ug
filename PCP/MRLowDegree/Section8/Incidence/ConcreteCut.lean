import PCP.LDT.IncidenceSampler
import PCP.MRLowDegree.Section8.Chart.AffineFunctionalIntersection

/-!
# Chart-incidence cuts for the common-neighbor sampler

This file defines the chart-incidence objects for the fixed codimension-two chart used in the
common-neighbor step of Moshkovitz–Raz, *Sub-constant error low degree test of almost-linear
size*: the transversality condition on a third hyperplane, the third-incidence cut (made total
by a fixed cut on non-transverse hyperplanes), and the resulting incidence relation, whose
third-hyperplane fibers all have cardinality `|F|^n`.
-/

namespace PCP.MRLowDegree
section
open PCP.MRLowDegree.ReedMuller PCP.MRLowDegree.ReedMuller

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]

namespace PlowDimFixedCoreSection8IntersectionChart

variable {n : ℕ}
variable {i j : PlowDimRepresentedHyperplaneIndex K F (n + 2)}
variable (C : PlowDimFixedCoreSection8IntersectionChart (K := K) (F := F) i j)

/--
The paper's non-bad third-hyperplane condition for the fixed chart: the
sampled represented hyperplane cuts the chart direction transversely instead
of containing the whole codimension-two chart direction.
-/
def thirdTransverse
    (C : PlowDimFixedCoreSection8IntersectionChart (K := K) (F := F) i j)
    (w : PlowDimRepresentedHyperplaneIndex K F (n + 2)) : Prop :=
  ¬ C.chart.directionCarrier ⊆
    (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) w).directionCarrier

/--
The fixed `n`-flat `x₀ = 0` in the `(n+1)`-dimensional chart, used as the incidence cut of
non-transverse third hyperplanes.  Non-transverse hyperplanes are the paper's bad case, so
arguments about good third hyperplanes never use this cut.
-/
def defaultChartCut : SubfieldAffineFlat K F n (n + 1) :=
  SubfieldAffineFlat.affineFunctionalKernel
    (K := K) (F := F)
    (fun i : Fin (n + 1) => if i = (0 : Fin (n + 1)) then 1 else 0)
    (0 : Fin (n + 1)) 0

/--
The chart cut of a third hyperplane `w`.  For transverse `w` this is the intersection `a ∩ s₃`
in chart coordinates; otherwise it is `defaultChartCut`, which has the same cardinality.
-/
def thirdIncidenceCut
    (C : PlowDimFixedCoreSection8IntersectionChart (K := K) (F := F) i j)
    (w : PlowDimRepresentedHyperplaneIndex K F (n + 2)) :
    SubfieldAffineFlat K F n (n + 1) := by
  classical
  exact if htrans : C.thirdTransverse w then
    C.thirdCoordinateCutOfTransverseDirection (K := K) (F := F) w htrans
  else
    defaultChartCut (K := K) (F := F) (n := n)

/--
The incidence relation between third hyperplanes and chart points: `w` contains `a` when `a`
lies in `thirdIncidenceCut C w`.
-/
def regularIncidence :
    IncidenceSampler.Incidence
      (PlowDimRepresentedHyperplaneIndex K F (n + 2))
      (ManifoldAmbient F (n + 1)) where
  contains w a := a ∈ (thirdIncidenceCut (K := K) (F := F) C w).carrier

omit [DecidableEq F] [Fintype Fˣ] in
/--
On a transverse third hyperplane, a point of `thirdIncidenceCut` lies in the transverse chart
cut `thirdCoordinateCutOfTransverseDirection`.
-/
theorem mem_thirdCoordinateCutOfTransverseDirection_of_mem_thirdIncidenceCut
    {w : PlowDimRepresentedHyperplaneIndex K F (n + 2)}
    (htrans : C.thirdTransverse w)
    {a : ManifoldAmbient F (n + 1)}
    (ha : a ∈ (thirdIncidenceCut (K := K) (F := F) C w).carrier) :
    a ∈ (C.thirdCoordinateCutOfTransverseDirection
      (K := K) (F := F) w htrans).carrier := by
  simpa [thirdIncidenceCut, htrans] using ha

omit [DecidableEq F] [Fintype Fˣ] in
/--
Each third-hyperplane view fiber of the totalized incidence sampler is
nonempty: every represented chart cut contains its zero-coordinate point.
-/
theorem regularIncidence_viewFiberNonempty
    (w : PlowDimRepresentedHyperplaneIndex K F (n + 2)) :
    Nonempty ((regularIncidence (K := K) (F := F) C).ViewFiber w) := by
  refine ⟨⟨(thirdIncidenceCut (K := K) (F := F) C w).point 0, ?_⟩⟩
  change (thirdIncidenceCut (K := K) (F := F) C w).point 0 ∈
    (thirdIncidenceCut (K := K) (F := F) C w).carrier
  exact (thirdIncidenceCut (K := K) (F := F) C w).point_mem_carrier 0

/-- The common third-hyperplane view-fiber cardinality in the totalized sampler. -/
def regularIncidenceViewFiberCard : ℕ :=
  Fintype.card F ^ n

omit [DecidableEq F] [Fintype Fˣ] in
/--
All third-hyperplane view fibers have cardinality `|F|^n`, because both the transverse cut and
`defaultChartCut` are represented `n`-flats in the fixed `(n+1)`-dimensional chart.
-/
theorem regularIncidence_hViewCard
    (w : PlowDimRepresentedHyperplaneIndex K F (n + 2)) :
    Fintype.card ((regularIncidence (K := K) (F := F) C).ViewFiber w) =
      regularIncidenceViewFiberCard (F := F) (n := n) := by
  let e :
      ((regularIncidence (K := K) (F := F) C).ViewFiber w) ≃
        {a : ManifoldAmbient F (n + 1) //
          a ∈ (thirdIncidenceCut (K := K) (F := F) C w).carrier} :=
    Equiv.refl _
  calc
    Fintype.card ((regularIncidence (K := K) (F := F) C).ViewFiber w)
        = Fintype.card
          {a : ManifoldAmbient F (n + 1) //
            a ∈ (thirdIncidenceCut (K := K) (F := F) C w).carrier} :=
      Fintype.card_congr e
    _ = Fintype.card F ^ n :=
      (thirdIncidenceCut (K := K) (F := F) C w).card_carrier

end PlowDimFixedCoreSection8IntersectionChart

end

end
end PCP.MRLowDegree
