import PCP.MRLowDegree.Section8.Chart.CoordinateCut

/-!
# Right-preimage functionals from affine equations

In Section 8 of Moshkovitz–Raz, *Sub-constant error low degree test of almost-linear size*, a
represented hyperplane `j` in `F^(n+2)` given by an affine equation `∑ c q * x q = v` with
coefficients `c` in `K` (`PlowDimFixedCoreSection8RightAmbientEquation`) can be pulled back to
the chart coordinates of another represented hyperplane `i`. The pullback is again an affine
equation, with coefficients `leftChartCoeff` and value `leftChartValue`. When the restricted
coefficients are nonzero, it is a right-preimage functional for the pair `(i, j)`
(`rightPreimageFunctionalOfNonzeroChart`).
-/

namespace PCP.MRLowDegree
section
open DHK

open scoped BigOperators
open PCP.MRLowDegree.ReedMuller

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

namespace SubfieldAffineFlat

variable {k m : ℕ}

/-- The coefficients of the functional `x ↦ ∑ ambientCoeff q * x q` restricted to a represented
flat `s`: the `i`-th coefficient is the value of the functional on the `i`-th direction of `s`. -/
def chartFunctionalCoeff
    (ambientCoeff : Fin m → K) (s : SubfieldAffineFlat K F k m) :
    Fin k → K :=
  fun i => ∑ q : Fin m, ambientCoeff q * s.direction i q

/-- On the point of `s` with chart coordinates `a`, the ambient functional takes its value at the
base point of `s` plus the restricted functional evaluated at `a`. -/
theorem subfieldLinearFunctionalValue_point_eq_base_add_chart
    (ambientCoeff : Fin m → K) (s : SubfieldAffineFlat K F k m)
    (a : Fin k → F) :
    subfieldLinearFunctionalValue (K := K) (F := F) ambientCoeff (s.point a) =
      subfieldLinearFunctionalValue (K := K) (F := F) ambientCoeff s.base +
        subfieldLinearFunctionalValue (K := K) (F := F)
          (chartFunctionalCoeff (K := K) ambientCoeff s) a := by
  classical
  unfold subfieldLinearFunctionalValue chartFunctionalCoeff point directionVector
    subfieldCoordinateCombination
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  congr 1
  calc
    (∑ q : Fin m,
        algebraMap K F (ambientCoeff q) *
          ∑ i : Fin k, a i * algebraMap K F (s.direction i q))
        =
        ∑ q : Fin m, ∑ i : Fin k,
          algebraMap K F (ambientCoeff q) *
            (a i * algebraMap K F (s.direction i q)) := by
          apply Finset.sum_congr rfl
          intro q _hq
          rw [Finset.mul_sum]
    _ =
        ∑ i : Fin k, ∑ q : Fin m,
          algebraMap K F (ambientCoeff q) *
            (a i * algebraMap K F (s.direction i q)) := by
          rw [Finset.sum_comm]
    _ =
        ∑ i : Fin k,
          algebraMap K F (∑ q : Fin m, ambientCoeff q * s.direction i q) * a i := by
          apply Finset.sum_congr rfl
          intro i _hi
          calc
            (∑ q : Fin m,
                algebraMap K F (ambientCoeff q) *
                  (a i * algebraMap K F (s.direction i q)))
                =
                a i * ∑ q : Fin m,
                  algebraMap K F (ambientCoeff q) *
                    algebraMap K F (s.direction i q) := by
                  rw [Finset.mul_sum]
                  apply Finset.sum_congr rfl
                  intro q _hq
                  ring
            _ =
                (∑ q : Fin m,
                  algebraMap K F (ambientCoeff q) *
                    algebraMap K F (s.direction i q)) * a i := by
                  ring
            _ =
                algebraMap K F (∑ q : Fin m, ambientCoeff q * s.direction i q) *
                  a i := by
                  congr 1
                  rw [map_sum]
                  apply Finset.sum_congr rfl
                  intro q _hq
                  rw [map_mul]

end SubfieldAffineFlat

variable [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]

/--
An affine equation for the represented hyperplane `j` in `F^(n+2)` with coefficients in `K`:
the carrier of `j` is `{x | ∑ ambientCoeff q * x q = ambientValue}` (`point_mem_right_iff`), and
its direction carrier is the kernel of the same functional (`direction_mem_right_iff`).
-/
structure PlowDimFixedCoreSection8RightAmbientEquation
    {n : ℕ}
    (j : PlowDimRepresentedHyperplaneIndex K F (n + 1)) where
  ambientCoeff : Fin (n + 2) → K
  ambientValue : F
  point_mem_right_iff :
    ∀ x : ManifoldAmbient F (n + 2),
      x ∈ (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) j).carrier ↔
        SubfieldAffineFlat.subfieldLinearFunctionalValue
          (K := K) (F := F) ambientCoeff x = ambientValue
  direction_mem_right_iff :
    ∀ u : ManifoldAmbient F (n + 2),
      SubfieldAffineFlat.subfieldLinearFunctionalValue
          (K := K) (F := F) ambientCoeff u = 0 ↔
        u ∈ (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) j).directionCarrier

namespace PlowDimFixedCoreSection8RightAmbientEquation

variable {n : ℕ}
variable {i j : PlowDimRepresentedHyperplaneIndex K F (n + 1)}
variable (R : PlowDimFixedCoreSection8RightAmbientEquation (K := K) (F := F) j)

/-- The coefficients of the equation of `j` restricted to the chart of `i`. -/
def leftChartCoeff : Fin (n + 1) → K :=
  SubfieldAffineFlat.chartFunctionalCoeff (K := K) R.ambientCoeff
    (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i)

/-- The value of the restricted equation: `ambientValue` minus the value of the functional at
the base point of `i`. -/
def leftChartValue : F :=
  R.ambientValue -
    SubfieldAffineFlat.subfieldLinearFunctionalValue (K := K) (F := F) R.ambientCoeff
      (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).base

omit [DecidableEq F] [Fintype Fˣ] in
/-- The point of `i` with chart coordinates `a` lies on `j` if and only if `a` satisfies the
restricted equation. -/
theorem point_mem_right_iff_leftChartFunctional
    (a : ManifoldAmbient F (n + 1)) :
    (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).point a ∈
        (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) j).carrier ↔
      SubfieldAffineFlat.subfieldLinearFunctionalValue
          (K := K) (F := F) (R.leftChartCoeff (K := K) (F := F) (i := i)) a =
        R.leftChartValue (K := K) (F := F) (i := i) := by
  rw [R.point_mem_right_iff]
  rw [SubfieldAffineFlat.subfieldLinearFunctionalValue_point_eq_base_add_chart
    (K := K) (F := F) R.ambientCoeff
    (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i) a]
  unfold leftChartCoeff leftChartValue
  constructor
  · intro h
    rw [← h]
    ring
  · intro h
    rw [h]
    ring

omit [DecidableEq F] [Fintype Fˣ] in
/--
The right-preimage functional of `(i, j)` given by the restricted equation, with a chosen pivot
coordinate where the restricted coefficient is nonzero.

Inconsistency of the local polynomials does not give such a pivot: if `i` and `j` are parallel,
the preimage of `j` in the chart of `i` is empty or everything, not a codimension-one cut.
-/
def rightPreimageFunctionalOfPivot
    (pivot : Fin (n + 1))
    (hpivot :
      R.leftChartCoeff (K := K) (F := F) (i := i) pivot ≠ 0) :
    PlowDimFixedCoreSection8RightPreimageFunctional (K := K) (F := F) i j where
  coeff := R.leftChartCoeff (K := K) (F := F) (i := i)
  pivot := pivot
  pivot_ne_zero := hpivot
  value := R.leftChartValue (K := K) (F := F) (i := i)
  point_mem_right_iff := by
    intro a
    exact R.point_mem_right_iff_leftChartFunctional (K := K) (F := F) (i := i) a

omit [DecidableEq F] [Fintype Fˣ] in
/--
The right-preimage functional of `(i, j)` given by the restricted equation, when the restricted
coefficients are not all zero.
-/
def rightPreimageFunctionalOfNonzeroChart
    (htrans :
      R.leftChartCoeff (K := K) (F := F) (i := i) ≠ 0) :
    PlowDimFixedCoreSection8RightPreimageFunctional (K := K) (F := F) i j := by
  classical
  have hpivot_exists :
      ∃ pivot : Fin (n + 1),
        R.leftChartCoeff (K := K) (F := F) (i := i) pivot ≠ 0 := by
    by_contra hno
    apply htrans
    funext pivot
    by_contra hpivot
    exact hno ⟨pivot, hpivot⟩
  exact R.rightPreimageFunctionalOfPivot
    (K := K) (F := F) (i := i)
    (Classical.choose hpivot_exists)
    (Classical.choose_spec hpivot_exists)

end PlowDimFixedCoreSection8RightAmbientEquation

end

end
end PCP.MRLowDegree
