import PCP.MRLowDegree.Section8.Chart.Nonparallel

/-!
# Intersections of charts with hyperplanes given by affine functionals (Section 8)

Affine-linear geometry used for Lemma 7.1 of Moshkovitz–Raz (MR), *Sub-constant error low degree
test of almost-linear size*: restricting the equation of a represented ambient hyperplane to a
represented chart gives a subfield-valued affine functional on chart coordinates. When the
restricted coefficient vector is nonzero, its kernel is a represented codimension-one cut of
the chart (`SubfieldAffineFlat.preimageFunctionalKernel`), and a chart point lies in that cut
exactly when its image lies in the ambient hyperplane.

For the codimension-two intersection chart of two hyperplanes and a third hyperplane `w`, this
gives the cut `PlowDimFixedCoreSection8IntersectionChart.thirdCoordinateCut`, with `|F|^n` points,
which exists whenever the chart has a direction not lying in the direction of `w`. The counting
and marginal arguments of the common-neighbor sampler are in the modules under
`PCP.MRLowDegree.Section8.Incidence`.
-/

namespace PCP.MRLowDegree
section
open DHK

open PCP.Graph

open scoped BigOperators
open PCP.MRLowDegree.ReedMuller

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

namespace SubfieldAffineFlat

variable {n k m : ℕ}

/-- Evaluating an ambient subfield-valued functional on a represented chart
direction vector gives the restricted chart functional applied to the chart
coordinate. -/
theorem subfieldLinearFunctionalValue_directionVector_eq_chartFunctionalCoeff
    (ambientCoeff : Fin m → K) (s : SubfieldAffineFlat K F k m)
    (a : ManifoldAmbient F k) :
    subfieldLinearFunctionalValue (K := K) (F := F) ambientCoeff (s.directionVector a) =
      subfieldLinearFunctionalValue (K := K) (F := F)
        (chartFunctionalCoeff (K := K) ambientCoeff s) a := by
  let LF := subfieldLinearFunctionalLinearMap (K := K) (F := F) ambientCoeff
  have hlinear :
      subfieldLinearFunctionalValue (K := K) (F := F) ambientCoeff (s.point a) =
        subfieldLinearFunctionalValue (K := K) (F := F) ambientCoeff s.base +
          subfieldLinearFunctionalValue (K := K) (F := F) ambientCoeff
            (s.directionVector a) := by
    change LF (s.point a) = LF s.base + LF (s.directionVector a)
    rw [point]
    exact map_add LF s.base (s.directionVector a)
  have hpoint :=
    subfieldLinearFunctionalValue_point_eq_base_add_chart
      (K := K) (F := F) ambientCoeff s a
  exact add_left_cancel (hlinear.symm.trans hpoint)

/-- A pivot coordinate for a nonzero coefficient vector on `Fin (n + 1)`. -/
def nonzeroPivot (coeff : Fin (n + 1) → K) (hcoeff : coeff ≠ 0) : Fin (n + 1) :=
  Classical.choose (by
    classical
    by_contra hno
    apply hcoeff
    funext i
    by_contra hi
    exact hno ⟨i, hi⟩)

/-- The selected pivot coordinate of a nonzero coefficient vector is nonzero. -/
theorem nonzeroPivot_spec (coeff : Fin (n + 1) → K) (hcoeff : coeff ≠ 0) :
    coeff (nonzeroPivot (K := K) coeff hcoeff) ≠ 0 :=
  Classical.choose_spec (by
    classical
    by_contra hno
    apply hcoeff
    funext i
    by_contra hi
    exact hno ⟨i, hi⟩)

/--
The cut of chart coordinates defined by an ambient subfield-valued affine equation on a
represented `(n+1)`-flat `s`, when the restricted coefficient vector is nonzero.

The result is a represented `n`-flat in the chart coordinate space `F^(n+1)`. Its points are
exactly the chart coordinates whose image under `s.point` satisfies the affine equation
`ambientCoeff · x = ambientValue`.
-/
def preimageFunctionalKernel
    (s : SubfieldAffineFlat K F (n + 1) m)
    (ambientCoeff : Fin m → K) (ambientValue : F)
    (hchart :
      chartFunctionalCoeff (K := K) ambientCoeff s ≠ 0) :
    SubfieldAffineFlat K F n (n + 1) :=
  affineFunctionalKernel
    (K := K) (F := F)
    (chartFunctionalCoeff (K := K) ambientCoeff s)
    (nonzeroPivot (K := K)
      (chartFunctionalCoeff (K := K) ambientCoeff s) hchart)
    (ambientValue -
      subfieldLinearFunctionalValue (K := K) (F := F) ambientCoeff s.base)

/--
A chart coordinate lies in the kernel cut exactly when its image under `s.point` satisfies the
ambient affine equation.
-/
theorem mem_preimageFunctionalKernel_iff
    (s : SubfieldAffineFlat K F (n + 1) m)
    (ambientCoeff : Fin m → K) (ambientValue : F)
    (hchart :
      chartFunctionalCoeff (K := K) ambientCoeff s ≠ 0)
    (a : ManifoldAmbient F (n + 1)) :
    a ∈ (preimageFunctionalKernel
          (K := K) (F := F) s ambientCoeff ambientValue hchart).carrier ↔
      subfieldLinearFunctionalValue (K := K) (F := F) ambientCoeff (s.point a) =
        ambientValue := by
  classical
  rw [preimageFunctionalKernel]
  rw [affineFunctionalKernel_mem_carrier_iff
    (K := K) (F := F)
    (nonzeroPivot_spec (K := K)
      (chartFunctionalCoeff (K := K) ambientCoeff s) hchart)]
  rw [subfieldLinearFunctionalValue_point_eq_base_add_chart
    (K := K) (F := F) ambientCoeff s a]
  constructor
  · intro h
    rw [h]
    ring
  · intro h
    rw [← h]
    ring

end SubfieldAffineFlat

variable [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]

namespace PlowDimFixedCoreSection8RightAmbientEquation

variable {n l : ℕ}
variable {j : PlowDimRepresentedHyperplaneIndex K F (n + 1)}
variable (R : PlowDimFixedCoreSection8RightAmbientEquation (K := K) (F := F) j)

omit [DecidableEq F] [Fintype Fˣ] in
/--
If the ambient equation of a represented hyperplane restricts to the zero
functional on a represented chart, then every direction of the chart lies in
the represented hyperplane direction carrier.
-/
theorem directionCarrier_subset_of_chartFunctionalCoeff_eq_zero
    (s : SubfieldAffineFlat K F l (n + 2))
    (hzero :
      SubfieldAffineFlat.chartFunctionalCoeff (K := K) R.ambientCoeff s = 0) :
    s.directionCarrier ⊆
      (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) j).directionCarrier := by
  rintro v ⟨a, rfl⟩
  have hvalue :
      SubfieldAffineFlat.subfieldLinearFunctionalValue
          (K := K) (F := F) R.ambientCoeff (s.directionVector a) = 0 := by
    rw [SubfieldAffineFlat.subfieldLinearFunctionalValue_directionVector_eq_chartFunctionalCoeff
      (K := K) (F := F) R.ambientCoeff s a]
    simp [hzero, SubfieldAffineFlat.subfieldLinearFunctionalValue]
  exact (R.direction_mem_right_iff (s.directionVector a)).1 hvalue

omit [DecidableEq F] [Fintype Fˣ] in
/--
Contrapositive form: if a represented chart has some direction outside the direction carrier of
the hyperplane `j`, the equation of `j` restricts to a nonzero chart functional.
-/
theorem chartFunctionalCoeff_ne_zero_of_not_directionCarrier_subset
    (s : SubfieldAffineFlat K F l (n + 2))
    (htrans :
      ¬ s.directionCarrier ⊆
        (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) j).directionCarrier) :
    SubfieldAffineFlat.chartFunctionalCoeff (K := K) R.ambientCoeff s ≠ 0 := by
  intro hzero
  exact htrans (R.directionCarrier_subset_of_chartFunctionalCoeff_eq_zero
    (K := K) (F := F) s hzero)

end PlowDimFixedCoreSection8RightAmbientEquation

namespace PlowDimFixedCoreSection8IntersectionChart

variable {n : ℕ}
variable {i j w : PlowDimRepresentedHyperplaneIndex K F (n + 2)}
variable (C : PlowDimFixedCoreSection8IntersectionChart (K := K) (F := F) i j)

/--
The represented chart cut obtained by intersecting the fixed
codimension-two chart `C` with a third represented hyperplane `w`, under the
non-tangency condition that the third hyperplane equation restricts to a
nonzero chart functional on `C.chart`.
-/
def thirdCoordinateCut
    (w : PlowDimRepresentedHyperplaneIndex K F (n + 2))
    (hchart :
      SubfieldAffineFlat.chartFunctionalCoeff (K := K)
        (PlowDimFixedCoreSection8RightAmbientEquation.ofRepresentedHyperplane
          (K := K) (F := F) (n := n + 1) w).ambientCoeff
        C.chart ≠ 0) :
    SubfieldAffineFlat K F n (n + 1) :=
  SubfieldAffineFlat.preimageFunctionalKernel
    (K := K) (F := F) C.chart
    (PlowDimFixedCoreSection8RightAmbientEquation.ofRepresentedHyperplane
      (K := K) (F := F) (n := n + 1) w).ambientCoeff
    (PlowDimFixedCoreSection8RightAmbientEquation.ofRepresentedHyperplane
      (K := K) (F := F) (n := n + 1) w).ambientValue
    hchart

omit [DecidableEq F] [Fintype Fˣ] in
/--
The third-coordinate cut is exactly the intersection of the fixed chart with
the represented third hyperplane, stated in chart coordinates.
-/
theorem mem_thirdCoordinateCut_iff_point_mem_third
    (hchart :
      SubfieldAffineFlat.chartFunctionalCoeff (K := K)
        (PlowDimFixedCoreSection8RightAmbientEquation.ofRepresentedHyperplane
          (K := K) (F := F) (n := n + 1) w).ambientCoeff
        C.chart ≠ 0)
    (a : ManifoldAmbient F (n + 1)) :
    a ∈ (C.thirdCoordinateCut (K := K) (F := F) w hchart).carrier ↔
      C.point a ∈
        (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) w).carrier := by
  let R :=
    PlowDimFixedCoreSection8RightAmbientEquation.ofRepresentedHyperplane
      (K := K) (F := F) (n := n + 1) w
  rw [thirdCoordinateCut]
  rw [SubfieldAffineFlat.mem_preimageFunctionalKernel_iff
    (K := K) (F := F) C.chart R.ambientCoeff R.ambientValue hchart a]
  exact (R.point_mem_right_iff (C.point a)).symm

omit [DecidableEq F] [Fintype Fˣ] in
/--
Every point of the third-coordinate cut maps to an ambient point of the third
represented hyperplane.
-/
theorem point_thirdCoordinateCut_mem_third
    (hchart :
      SubfieldAffineFlat.chartFunctionalCoeff (K := K)
        (PlowDimFixedCoreSection8RightAmbientEquation.ofRepresentedHyperplane
          (K := K) (F := F) (n := n + 1) w).ambientCoeff
        C.chart ≠ 0)
    (a : ManifoldAmbient F n) :
    C.point ((C.thirdCoordinateCut (K := K) (F := F) w hchart).point a) ∈
      (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) w).carrier := by
  exact
    (C.mem_thirdCoordinateCut_iff_point_mem_third
      (K := K) (F := F) (w := w) hchart
      ((C.thirdCoordinateCut (K := K) (F := F) w hchart).point a)).1
      ((C.thirdCoordinateCut (K := K) (F := F) w hchart).point_mem_carrier a)

omit [DecidableEq F] [Fintype Fˣ] in
/-- The third-coordinate cut has `|F|^n` points, as a codimension-one cut of `F^(n+1)`. -/
theorem card_thirdCoordinateCut
    (hchart :
      SubfieldAffineFlat.chartFunctionalCoeff (K := K)
        (PlowDimFixedCoreSection8RightAmbientEquation.ofRepresentedHyperplane
          (K := K) (F := F) (n := n + 1) w).ambientCoeff
        C.chart ≠ 0) :
    Fintype.card
        {a : ManifoldAmbient F (n + 1) //
          a ∈ (C.thirdCoordinateCut (K := K) (F := F) w hchart).carrier} =
      Fintype.card F ^ n :=
  (C.thirdCoordinateCut (K := K) (F := F) w hchart).card_carrier

omit [DecidableEq F] [Fintype Fˣ] in
/--
The third-coordinate cut under the paper's transverse-direction condition: the intersection chart
has at least one direction not lying in the direction carrier of the third hyperplane `w`, which
makes the restricted functional nonzero.
-/
def thirdCoordinateCutOfTransverseDirection
    (w : PlowDimRepresentedHyperplaneIndex K F (n + 2))
    (htrans :
      ¬ C.chart.directionCarrier ⊆
        (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) w).directionCarrier) :
    SubfieldAffineFlat K F n (n + 1) :=
  let R :=
    PlowDimFixedCoreSection8RightAmbientEquation.ofRepresentedHyperplane
      (K := K) (F := F) (n := n + 1) w
  C.thirdCoordinateCut (K := K) (F := F) w
    (R.chartFunctionalCoeff_ne_zero_of_not_directionCarrier_subset
      (K := K) (F := F) C.chart htrans)

omit [DecidableEq F] [Fintype Fˣ] in
/--
Every point of the transverse-direction third-coordinate cut maps into the
third represented hyperplane.
-/
theorem point_thirdCoordinateCutOfTransverseDirection_mem_third
    (htrans :
      ¬ C.chart.directionCarrier ⊆
        (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) w).directionCarrier)
    (a : ManifoldAmbient F n) :
    C.point ((C.thirdCoordinateCutOfTransverseDirection
        (K := K) (F := F) w htrans).point a) ∈
      (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) w).carrier := by
  let R :=
    PlowDimFixedCoreSection8RightAmbientEquation.ofRepresentedHyperplane
      (K := K) (F := F) (n := n + 1) w
  exact
    C.point_thirdCoordinateCut_mem_third
      (K := K) (F := F) (w := w)
      (R.chartFunctionalCoeff_ne_zero_of_not_directionCarrier_subset
        (K := K) (F := F) C.chart htrans)
      a

end PlowDimFixedCoreSection8IntersectionChart

end

end
end PCP.MRLowDegree
