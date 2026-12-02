import PCP.MRLowDegree.Section8.Chart.Construction
import PCP.MRLowDegree.Section7.Propagation.QuotientCoordinates
import PCP.MRLowDegree.Section7.Propagation.Transversality

/-!
# Coordinate cuts for Section 8 intersection charts

Linear algebra behind the intersection charts of Section 8 of Moshkovitz–Raz, *Sub-constant
error low degree test of almost-linear size*.

A nonzero affine functional `x ↦ ∑ coeff i * x i` on `F^(n+1)` with coefficients in the subfield
`K` has, as level set, a represented `n`-flat (`SubfieldAffineFlat.affineFunctionalKernel`): a
base point together with `n` linearly independent `K`-valued directions, obtained by solving for
a pivot coordinate with nonzero coefficient. Its carrier is exactly the level set
(`SubfieldAffineFlat.affineFunctionalKernel_mem_carrier_iff`).

For a pair `(i, j)` of represented hyperplanes, a
`PlowDimFixedCoreSection8RightPreimageFunctional` is such a functional whose level set, in the
chart coordinates of hyperplane `i`, is the preimage of hyperplane `j`. Its level set is then a
left-coordinate cut in the sense of `PCP.MRLowDegree.Section8.Chart.Construction`, so a family
of such functionals, one for each distinct inconsistent pair, yields the intersection charts of
`PlowDimFixedCoreSection8OffDiagonalIntersectionChartExistence`.
-/

namespace PCP.MRLowDegree
section
open DHK

open scoped BigOperators
open PCP.MRLowDegree.ReedMuller

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

namespace SubfieldAffineFlat

variable {n : ℕ}

/-- A subfield-valued linear functional on `F^m`, evaluated after embedding its
coefficients into the large field. -/
def subfieldLinearFunctionalValue {m : ℕ} (coeff : Fin m → K) (x : Fin m → F) : F :=
  ∑ i : Fin m, algebraMap K F (coeff i) * x i

/-- The `j`-th direction vector of the level set of `coeff`: the unit vector at the `j`-th
non-pivot coordinate, corrected at the pivot coordinate by `-coeff (pivot.succAbove j) /
coeff pivot` so that the functional vanishes on it. -/
def affineFunctionalKernelDirection
    (coeff : Fin (n + 1) → K) (pivot : Fin (n + 1)) (j : Fin n) :
    Fin (n + 1) → K :=
  Pi.single (pivot.succAbove j) (1 : K) +
    Pi.single pivot (-(coeff (pivot.succAbove j) / coeff pivot))

/-- A point of the level set `{x | ∑ coeff i * x i = value}`: the vector supported at the pivot
coordinate with entry `value / coeff pivot`. -/
def affineFunctionalKernelBase
    (coeff : Fin (n + 1) → K) (pivot : Fin (n + 1)) (value : F) :
    Fin (n + 1) → F :=
  Pi.single pivot (value / algebraMap K F (coeff pivot))

theorem affineFunctionalKernelDirection_apply_pivot
    (coeff : Fin (n + 1) → K) (pivot : Fin (n + 1)) (j : Fin n) :
    affineFunctionalKernelDirection (K := K) coeff pivot j pivot =
      -(coeff (pivot.succAbove j) / coeff pivot) := by
  simp [affineFunctionalKernelDirection]

@[simp]
theorem affineFunctionalKernelDirection_apply_succAbove_self
    (coeff : Fin (n + 1) → K) (pivot : Fin (n + 1)) (j : Fin n) :
    affineFunctionalKernelDirection (K := K) coeff pivot j (pivot.succAbove j) = 1 := by
  simp [affineFunctionalKernelDirection, Fin.succAbove_ne]

theorem affineFunctionalKernelDirection_apply_succAbove_ne
    (coeff : Fin (n + 1) → K) (pivot : Fin (n + 1)) {j l : Fin n} (hjl : j ≠ l) :
    affineFunctionalKernelDirection (K := K) coeff pivot j (pivot.succAbove l) = 0 := by
  have hne : pivot.succAbove j ≠ pivot.succAbove l := by
    intro h
    exact hjl (Fin.succAbove_right_inj.mp h)
  simp [affineFunctionalKernelDirection, hne, Fin.succAbove_ne]

theorem linearIndependent_affineFunctionalKernelDirection
    (coeff : Fin (n + 1) → K) (pivot : Fin (n + 1)) :
    LinearIndependent F (fun j : Fin n =>
      embeddedSubfieldVector (K := K) (F := F)
        (affineFunctionalKernelDirection (K := K) coeff pivot j)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro a hsum j
  have hcoord := congrFun hsum (pivot.succAbove j)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcoord
  rw [Finset.sum_eq_single j] at hcoord
  · simpa [embeddedSubfieldVector, affineFunctionalKernelDirection] using hcoord
  · intro l _hl hlj
    have hne : l ≠ j := by
      intro h
      exact hlj h
    simp [embeddedSubfieldVector, affineFunctionalKernelDirection, hne, Fin.succAbove_ne]
  · intro hj
    simp at hj

/-- The level set `{x | ∑ coeff i * x i = value}` as a represented `n`-flat in `F^(n+1)`, with
base `affineFunctionalKernelBase` and directions `affineFunctionalKernelDirection`. It is the
level set only when `coeff pivot ≠ 0`. -/
def affineFunctionalKernel
    (coeff : Fin (n + 1) → K) (pivot : Fin (n + 1)) (value : F) :
    SubfieldAffineFlat K F n (n + 1) where
  base := affineFunctionalKernelBase (K := K) (F := F) coeff pivot value
  direction := affineFunctionalKernelDirection (K := K) coeff pivot
  independent := linearIndependent_affineFunctionalKernelDirection
    (K := K) (F := F) coeff pivot

@[simp]
theorem affineFunctionalKernel_point_apply_succAbove
    (coeff : Fin (n + 1) → K) (pivot : Fin (n + 1)) (value : F)
    (a : Fin n → F) (j : Fin n) :
    (affineFunctionalKernel (K := K) (F := F) coeff pivot value).point a
        (pivot.succAbove j) = a j := by
  unfold affineFunctionalKernel point directionVector subfieldCoordinateCombination
    affineFunctionalKernelBase affineFunctionalKernelDirection
  simp only [Pi.add_apply]
  have hbase :
      (Pi.single pivot (value / algebraMap K F (coeff pivot)) : Fin (n + 1) → F)
        (pivot.succAbove j) = 0 := by
    rw [Pi.single_eq_of_ne]
    exact Fin.succAbove_ne pivot j
  rw [hbase, zero_add]
  rw [Finset.sum_eq_single j]
  · simp
  · intro l _hl hlj
    have hne : pivot.succAbove l ≠ pivot.succAbove j := by
      intro h
      exact hlj (Fin.succAbove_right_inj.mp h)
    simp [hne, Fin.succAbove_ne]
  · intro hj
    simp at hj

theorem subfieldLinearFunctionalValue_affineFunctionalKernelDirection
    {coeff : Fin (n + 1) → K} {pivot : Fin (n + 1)} (hpivot : coeff pivot ≠ 0)
    (j : Fin n) :
    subfieldLinearFunctionalValue (K := K) (F := F) coeff
        (embeddedSubfieldVector (K := K) (F := F)
          (affineFunctionalKernelDirection (K := K) coeff pivot j)) = 0 := by
  classical
  unfold subfieldLinearFunctionalValue embeddedSubfieldVector
  have hsum :
      (∑ i : Fin (n + 1),
          algebraMap K F (coeff i) *
            algebraMap K F (affineFunctionalKernelDirection (K := K) coeff pivot j i)) =
        algebraMap K F (coeff pivot) *
            algebraMap K F (-(coeff (pivot.succAbove j) / coeff pivot)) +
          algebraMap K F (coeff (pivot.succAbove j)) := by
    rw [Fin.sum_univ_succAbove _ pivot]
    congr 1
    · rw [affineFunctionalKernelDirection_apply_pivot]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro l _hl hlj
        have hne : l ≠ j := by
          intro h
          exact hlj h
        rw [affineFunctionalKernelDirection_apply_succAbove_ne (K := K) coeff pivot hne.symm]
        simp
      · intro hj
        simp at hj
  rw [hsum]
  have hpivotF : algebraMap K F (coeff pivot) ≠ 0 := by
    exact (map_ne_zero (algebraMap K F)).2 hpivot
  rw [map_neg, map_div₀]
  field_simp [hpivot, hpivotF]
  ring

theorem subfieldLinearFunctionalValue_affineFunctionalKernel_base
    {coeff : Fin (n + 1) → K} {pivot : Fin (n + 1)} (hpivot : coeff pivot ≠ 0)
    (value : F) :
    subfieldLinearFunctionalValue (K := K) (F := F) coeff
      (affineFunctionalKernelBase (K := K) (F := F) coeff pivot value) = value := by
  classical
  unfold subfieldLinearFunctionalValue affineFunctionalKernelBase
  rw [Finset.sum_eq_single pivot]
  · have hpivotF : algebraMap K F (coeff pivot) ≠ 0 := by
      exact (map_ne_zero (algebraMap K F)).2 hpivot
    rw [Pi.single_eq_same]
    field_simp [hpivotF]
  · intro i _hi hip
    rw [Pi.single_eq_of_ne hip]
    simp
  · intro hp
    simp at hp

/-- Every point of the represented affine-functional kernel satisfies the
functional equation. -/
theorem subfieldLinearFunctionalValue_affineFunctionalKernel_point
    {coeff : Fin (n + 1) → K} {pivot : Fin (n + 1)} (hpivot : coeff pivot ≠ 0)
    (value : F) (a : Fin n → F) :
    subfieldLinearFunctionalValue (K := K) (F := F) coeff
        ((affineFunctionalKernel (K := K) (F := F) coeff pivot value).point a) =
      value := by
  classical
  unfold affineFunctionalKernel point directionVector subfieldCoordinateCombination
  rw [show
      subfieldLinearFunctionalValue (K := K) (F := F) coeff
        (affineFunctionalKernelBase (K := K) (F := F) coeff pivot value +
          fun j_1 : Fin (n + 1) =>
            ∑ i : Fin n,
              a i * algebraMap K F (affineFunctionalKernelDirection (K := K) coeff pivot i j_1)) =
        subfieldLinearFunctionalValue (K := K) (F := F) coeff
          (affineFunctionalKernelBase (K := K) (F := F) coeff pivot value) +
          ∑ i : Fin n, a i *
            subfieldLinearFunctionalValue (K := K) (F := F) coeff
              (embeddedSubfieldVector (K := K) (F := F)
                (affineFunctionalKernelDirection (K := K) coeff pivot i)) by
    unfold subfieldLinearFunctionalValue embeddedSubfieldVector
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    congr 1
    calc
      (∑ x : Fin (n + 1),
          algebraMap K F (coeff x) *
            ∑ i : Fin n,
              a i * algebraMap K F (affineFunctionalKernelDirection (K := K) coeff pivot i x))
          =
          ∑ x : Fin (n + 1), ∑ i : Fin n,
            algebraMap K F (coeff x) *
              (a i * algebraMap K F
                (affineFunctionalKernelDirection (K := K) coeff pivot i x)) := by
            apply Finset.sum_congr rfl
            intro x _hx
            rw [Finset.mul_sum]
      _ = ∑ i : Fin n, ∑ x : Fin (n + 1),
            algebraMap K F (coeff x) *
              (a i * algebraMap K F
                (affineFunctionalKernelDirection (K := K) coeff pivot i x)) := by
            rw [Finset.sum_comm]
      _ = ∑ i : Fin n,
            a i *
              ∑ x : Fin (n + 1),
                algebraMap K F (coeff x) *
                  algebraMap K F
                    (affineFunctionalKernelDirection (K := K) coeff pivot i x) := by
            apply Finset.sum_congr rfl
            intro i _hi
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro x _hx
            ring]
  simp [subfieldLinearFunctionalValue_affineFunctionalKernel_base (K := K) (F := F) hpivot,
    subfieldLinearFunctionalValue_affineFunctionalKernelDirection (K := K) (F := F) hpivot]

/-- If `coeff pivot ≠ 0`, a point lies in the carrier of `affineFunctionalKernel coeff pivot value`
if and only if `∑ coeff i * x i = value`. -/
theorem affineFunctionalKernel_mem_carrier_iff
    {coeff : Fin (n + 1) → K} {pivot : Fin (n + 1)} (hpivot : coeff pivot ≠ 0)
    (value : F) (x : Fin (n + 1) → F) :
    x ∈ (affineFunctionalKernel (K := K) (F := F) coeff pivot value).carrier ↔
      subfieldLinearFunctionalValue (K := K) (F := F) coeff x = value := by
  classical
  constructor
  · rintro ⟨a, rfl⟩
    exact subfieldLinearFunctionalValue_affineFunctionalKernel_point
      (K := K) (F := F) hpivot value a
  · intro hx
    refine ⟨fun j : Fin n => x (pivot.succAbove j), ?_⟩
    ext q
    by_cases hq : q = pivot
    · subst q
      have hpivotF : algebraMap K F (coeff pivot) ≠ 0 := by
        exact (map_ne_zero (algebraMap K F)).2 hpivot
      have hsplit :
          subfieldLinearFunctionalValue (K := K) (F := F) coeff x =
            algebraMap K F (coeff pivot) * x pivot +
              ∑ j : Fin n, algebraMap K F (coeff (pivot.succAbove j)) *
                x (pivot.succAbove j) := by
        unfold subfieldLinearFunctionalValue
        rw [Fin.sum_univ_succAbove _ pivot]
      rw [hsplit] at hx
      have hpivot_value :
          x pivot =
            (value - ∑ j : Fin n, algebraMap K F (coeff (pivot.succAbove j)) *
              x (pivot.succAbove j)) / algebraMap K F (coeff pivot) := by
        rw [eq_div_iff hpivotF]
        calc
          x pivot * algebraMap K F (coeff pivot) =
              algebraMap K F (coeff pivot) * x pivot := by ring
          _ =
              algebraMap K F (coeff pivot) * x pivot +
                ∑ j : Fin n, algebraMap K F (coeff (pivot.succAbove j)) *
                  x (pivot.succAbove j) -
                ∑ j : Fin n, algebraMap K F (coeff (pivot.succAbove j)) *
                  x (pivot.succAbove j) := by ring
          _ =
              value -
                ∑ j : Fin n, algebraMap K F (coeff (pivot.succAbove j)) *
                  x (pivot.succAbove j) := by rw [hx]
      rw [hpivot_value]
      unfold affineFunctionalKernel point directionVector subfieldCoordinateCombination
        affineFunctionalKernelBase affineFunctionalKernelDirection
      simp only [Pi.add_apply]
      rw [Pi.single_eq_same]
      have hsum_kernel :
          (∑ j : Fin n,
              x (pivot.succAbove j) *
                algebraMap K F
                  (((Pi.single (pivot.succAbove j) (1 : K) : Fin (n + 1) → K) pivot) +
                    ((Pi.single pivot (-(coeff (pivot.succAbove j) / coeff pivot)) :
                      Fin (n + 1) → K) pivot))) =
            -((∑ j : Fin n,
              algebraMap K F (coeff (pivot.succAbove j)) * x (pivot.succAbove j)) /
                algebraMap K F (coeff pivot)) := by
        calc
          (∑ j : Fin n,
              x (pivot.succAbove j) *
                algebraMap K F
                  (((Pi.single (pivot.succAbove j) (1 : K) : Fin (n + 1) → K) pivot) +
                    ((Pi.single pivot (-(coeff (pivot.succAbove j) / coeff pivot)) :
                      Fin (n + 1) → K) pivot)))
              =
              ∑ j : Fin n,
                x (pivot.succAbove j) *
                  (-(algebraMap K F (coeff (pivot.succAbove j)) /
                    algebraMap K F (coeff pivot))) := by
                apply Finset.sum_congr rfl
                intro j _hj
                simp [map_div₀]
          _ = -((∑ j : Fin n,
                algebraMap K F (coeff (pivot.succAbove j)) * x (pivot.succAbove j)) /
                  algebraMap K F (coeff pivot)) := by
                rw [div_eq_mul_inv]
                calc
                  (∑ j : Fin n,
                      x (pivot.succAbove j) *
                        -((algebraMap K F) (coeff (pivot.succAbove j)) /
                          (algebraMap K F) (coeff pivot)))
                      =
                      ∑ j : Fin n,
                        x (pivot.succAbove j) *
                          -((algebraMap K F) (coeff (pivot.succAbove j)) *
                            ((algebraMap K F) (coeff pivot))⁻¹) := by
                        simp [div_eq_mul_inv]
                  _ =
                      ∑ j : Fin n,
                        -(((algebraMap K F) (coeff (pivot.succAbove j)) *
                          x (pivot.succAbove j)) *
                            ((algebraMap K F) (coeff pivot))⁻¹) := by
                        apply Finset.sum_congr rfl
                        intro j _hj
                        ring
                  _ =
                      -(∑ j : Fin n,
                        ((algebraMap K F) (coeff (pivot.succAbove j)) *
                          x (pivot.succAbove j)) *
                            ((algebraMap K F) (coeff pivot))⁻¹) := by
                        rw [Finset.sum_neg_distrib]
                  _ =
                      -((∑ j : Fin n,
                        (algebraMap K F) (coeff (pivot.succAbove j)) *
                          x (pivot.succAbove j)) *
                            ((algebraMap K F) (coeff pivot))⁻¹) := by
                        rw [Finset.sum_mul]
      rw [hsum_kernel]
      field_simp [hpivotF]
      ring
    · rcases Fin.exists_succAbove_eq hq with ⟨j, rfl⟩
      simp [affineFunctionalKernel_point_apply_succAbove]

end SubfieldAffineFlat

variable [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]

/--
A subfield-valued affine functional on the chart coordinates of hyperplane `i` whose level set is
the preimage of hyperplane `j`: a pivot with nonzero coefficient, and a value such that the point
of `i` with coordinates `a` lies in `j` if and only if `∑ coeff l * a l = value`.
-/
structure PlowDimFixedCoreSection8RightPreimageFunctional
    {n : ℕ}
    (i j : PlowDimRepresentedHyperplaneIndex K F (n + 1)) where
  coeff : Fin (n + 1) → K
  pivot : Fin (n + 1)
  pivot_ne_zero : coeff pivot ≠ 0
  value : F
  point_mem_right_iff :
    ∀ a : ManifoldAmbient F (n + 1),
      (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).point a ∈
          (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) j).carrier ↔
        SubfieldAffineFlat.subfieldLinearFunctionalValue (K := K) (F := F) coeff a = value

namespace PlowDimFixedCoreSection8RightPreimageFunctional

variable {n : ℕ}
variable {i j : PlowDimRepresentedHyperplaneIndex K F (n + 1)}
variable (G : PlowDimFixedCoreSection8RightPreimageFunctional (K := K) (F := F) i j)

/-- The level set of the functional, as a represented `n`-flat in the chart coordinates of `i`. -/
def cut : SubfieldAffineFlat K F n (n + 1) :=
  SubfieldAffineFlat.affineFunctionalKernel (K := K) (F := F) G.coeff G.pivot G.value

omit [DecidableEq F] [Fintype Fˣ] in
theorem mem_cut_iff_point_mem_right (a : ManifoldAmbient F (n + 1)) :
    a ∈ G.cut.carrier ↔
      (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).point a ∈
        (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) j).carrier := by
  rw [cut]
  rw [SubfieldAffineFlat.affineFunctionalKernel_mem_carrier_iff
    (K := K) (F := F) G.pivot_ne_zero]
  exact (G.point_mem_right_iff a).symm

omit [DecidableEq F] [Fintype Fˣ] in
/--
The level set of a right-preimage functional is a left-coordinate cut for the pair `(i, j)`.
-/
def leftCoordinateCut :
    PlowDimFixedCoreSection8LeftCoordinateCut (K := K) (F := F) i j where
  cut := G.cut
  mem_cut_iff_point_mem_right := G.mem_cut_iff_point_mem_right

end PlowDimFixedCoreSection8RightPreimageFunctional

/--
A right-preimage functional for every pair `i ≠ j` of represented hyperplanes in `F^(n+2)` whose
local polynomials are not consistent on the intersection.

The dimension is written as a successor `n + 1` so that the cut is an `n`-flat without a cast
from `k - 1`.
-/
structure PlowDimFixedCoreSection8RawInconsistentPreimageFunctionalFamily
    {n : ℕ}
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F (n + 1) → MvPolynomial (Fin (n + 1)) F) where
  rightPreimageFunctional :
    ∀ i j : PlowDimRepresentedHyperplaneIndex K F (n + 1), i ≠ j →
      ¬ plowDimFixedCoreSection8Consistent
        (K := K) (F := F) (k := n + 1) localPolynomial i j →
        PlowDimFixedCoreSection8RightPreimageFunctional (K := K) (F := F) i j

namespace PlowDimFixedCoreSection8RawInconsistentPreimageFunctionalFamily

variable {n : ℕ}
variable {localPolynomial :
  PlowDimRepresentedHyperplaneIndex K F (n + 1) → MvPolynomial (Fin (n + 1)) F}
variable (G :
  PlowDimFixedCoreSection8RawInconsistentPreimageFunctionalFamily
    (K := K) (F := F) localPolynomial)

omit [DecidableEq F] [Fintype Fˣ] in
/-- A family of right-preimage functionals gives the coordinate-cut family of
`PCP.MRLowDegree.Section8.Chart.Construction`. -/
def coordinateCutFamily :
    PlowDimFixedCoreSection8RawInconsistentCoordinateCutFamily
      (K := K) (F := F) (k := n + 1) localPolynomial where
  leftCoordinateCut := by
    intro i j hne hnon
    exact (G.rightPreimageFunctional i j hne hnon).leftCoordinateCut

omit [DecidableEq F] [Fintype Fˣ] in
/-- A family of right-preimage functionals gives an intersection chart for every distinct
inconsistent pair. -/
def offDiagonalIntersectionChartExistence :
    PlowDimFixedCoreSection8OffDiagonalIntersectionChartExistence
      (K := K) (F := F) (k := n + 1) localPolynomial :=
  G.coordinateCutFamily.offDiagonalIntersectionChartExistence

end PlowDimFixedCoreSection8RawInconsistentPreimageFunctionalFamily

end

end
end PCP.MRLowDegree
