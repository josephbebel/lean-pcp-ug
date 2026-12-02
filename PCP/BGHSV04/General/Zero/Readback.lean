import PCP.BGHSV04.General.Identity.Readback
import PCP.BGHSV04.Bundle.Physical.Edge

/-!
# The two-line Zero-Propagation reads in general ambient dimension

In Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan, *Robust PCPs of Proximity*, the Robust Zero
Propagation Test (§6.3) compares two consecutive stages of the same constraint polynomial along one
line: the previous stage `P^{(b)}_{i,j}` and the current stage `P^{(b)}_{i,j+1}`, together with the
`h` interpolation-node values of the previous stage.

Equation (5) (§8.2) stores `P^{(b)}_{i,j}` inside the bundle at the shifted point
`S^{j + ⌊i/h⌋}(x)`.  Consecutive stages are therefore stored one rotation apart, so in ambient
dimension `m ≥ 2` reading both at the same query point compares values at two different points.
The paper's fix (§8.2) is the two-line device of the Edge test: query `Π` on the line `L` for the
previous stage and on `S^{-1}(L)` for the current stage.  This file proves that then both reads
land on the common point `S^{j + ⌊i/h⌋}(x)` (`bundledPhysicalZeroLine_fieldOracle_eq_paper`), and
that the three query families are restrictions to one common axis-parallel line
(`bundledPhysicalZeroLine_views_eq_paper`).

In ambient dimension one, `leftCyclicShift` is the identity and the two lines coincide.  The `m = 1`
Zero-Propagation query point is `bundledPhysicalAlgebraicPoint`; `bundledPhysicalZeroLinePoint` is
its general-`m` counterpart.
-/

namespace PCP.BGHSV04
section

open PCP.MRLowDegree

noncomputable section

/-- **The query point of the general-`m` two-line Zero-Propagation test.**

`side = 0` is the current stage `j + 1`, read on `S^{-1}(L)` (the point is `leftCyclicShift x`);
`side = 1` is the previous stage `j`, read on `L` itself.  The side convention is that of
`algebraicTestFieldAccepts` and `bundledPhysicalAlgebraicFieldView`: side `0` selects
`r.zeroLine.1.succ` and side `1` selects `r.zeroLine.1.castSucc`.

This is the Zero-Propagation analogue of `bundledPhysicalEdgeLinePoint`. -/
def bundledPhysicalZeroLinePoint
    {F : Type*} {m : ℕ} (side : Fin 2) (x : Fin m → F) : Fin m → F :=
  if side = 0 then leftCyclicShift x else x

/-- The stage that side `side` of the Zero-Propagation test reads at stage index `j`: `j + 1` for
side `0`, `j` for side `1`. -/
def bundledPhysicalZeroStage {n : ℕ} (side : Fin 2) (j : Fin (n + 1)) : Fin (n + 2) :=
  if side = 0 then j.succ else j.castSucc

/-- **The general-`m` Zero-Propagation reads land on a common point.**

Both sides of the two-line test read the paper's stage polynomial at the same ambient point
`S^{j + ⌊i/h⌋}(x)`: the current stage `j + 1` is stored one rotation further along, and the
`S^{-1}` on the line cancels that rotation.  For `m = 1` the statement is trivial because
`S = id`. -/
theorem bundledPhysicalZeroLine_fieldOracle_eq_paper
    {F : Type*} {l n h : ℕ}
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (i : Fin l) (j : Fin (n + 1)) (b side : Fin 2) (x : Fin (n + 1) → F) :
    bundledPhysicalFieldOracle h assignment constraint
        (bundledPhysicalZeroLinePoint side x)
        (constraintSlot i (bundledPhysicalZeroStage side j) b) =
      constraint i (bundledPhysicalZeroStage side j) b
        (rightCyclicShiftIterate (j.val + i.val / h) x) := by
  by_cases hside : side = 0
  · rw [show bundledPhysicalZeroStage side j = Fin.succ j by
          simp [bundledPhysicalZeroStage, hside],
        show bundledPhysicalZeroLinePoint side x = leftCyclicShift x by
          simp [bundledPhysicalZeroLinePoint, hside]]
    have hval : (Fin.succ j).val + i.val / h = (j.val + i.val / h) + 1 := by
      simp [Fin.val_succ]
      omega
    change constraint i (Fin.succ j) b
        (rightCyclicShiftIterate ((Fin.succ j).val + i.val / h)
          (leftCyclicShift x)) = _
    rw [hval, rightCyclicShiftIterate_succ_leftCyclicShift]
  · rw [show bundledPhysicalZeroStage side j = Fin.castSucc j by
          simp [bundledPhysicalZeroStage, hside],
        show bundledPhysicalZeroLinePoint side x = x by
          simp [bundledPhysicalZeroLinePoint, hside]]
    have hval : (Fin.castSucc j).val + i.val / h = j.val + i.val / h := by
      simp
    change constraint i (Fin.castSucc j) b
        (rightCyclicShiftIterate ((Fin.castSucc j).val + i.val / h) x) = _
    rw [hval]

/-- **Equation (5)'s shift maps an axis-parallel line to an axis-parallel line.**

`S^k` permutes the coordinates, so it maps the line free in coordinate `q₀` to the line free in
coordinate `(finRotate m)^[k] q₀`, with base point `S^k(base)`.  Hence in ambient dimension
`m ≥ 2` the reads of the §6.3 test are still restrictions of the constraint polynomials to an
axis-parallel line, so univariate of the same degree. -/
def shiftedAxisLineBase
    {F : Type*} [Field F] {m : ℕ} (k : ℕ) (q₀ : Fin m)
    (base : axisLineBase F m q₀) : axisLineBase F m ((finRotate m)^[k] q₀) :=
  ⟨rightCyclicShiftIterate k base.1, by
    rw [rightCyclicShiftIterate_eval_rotate]
    exact base.2⟩

theorem rightCyclicShiftIterate_axisLinePoint
    {F : Type*} [Field F] {m : ℕ} (k : ℕ) (q₀ : Fin m)
    (base : axisLineBase F m q₀) (t : F) :
    rightCyclicShiftIterate k (axisLinePoint q₀ base t) =
      axisLinePoint ((finRotate m)^[k] q₀) (shiftedAxisLineBase k q₀ base) t := by
  unfold axisLinePoint shiftedAxisLineBase
  exact rightCyclicShiftIterate_update k base.1 q₀ t

/-- **The general-`m` §6.3 Zero-Propagation view.**

The three query families of `zeroPropagationQueryAccepts` (the previous stage's line, the current
stage's line, and the previous stage's interpolation nodes), read at the points
`bundledPhysicalZeroLinePoint`, are the restrictions of `P^{(b)}_{i,j}` and `P^{(b)}_{i,j+1}` to one
common axis-parallel line, the `S^{j + ⌊i/h⌋}`-image of the sampled line.

In ambient dimension one the shift is trivial and this is the single-line reading of
`bundledPhysicalAlgebraicFieldView_n0_eq_algebraicTestFieldView_of_decoded`. -/
theorem bundledPhysicalZeroLine_views_eq_paper
    {F : Type*} [Field F] {l n h : ℕ}
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (i : Fin l) (j : Fin (n + 1)) (b : Fin 2)
    (q₀ : Fin (n + 1)) (base : axisLineBase F (n + 1) q₀) (t : F) :
    bundledPhysicalFieldOracle h assignment constraint
        (bundledPhysicalZeroLinePoint (1 : Fin 2) (axisLinePoint q₀ base t))
        (constraintSlot i (bundledPhysicalZeroStage (1 : Fin 2) j) b) =
      constraint i j.castSucc b
        (axisLinePoint ((finRotate (n + 1))^[j.val + i.val / h] q₀)
          (shiftedAxisLineBase (j.val + i.val / h) q₀ base) t) ∧
      bundledPhysicalFieldOracle h assignment constraint
        (bundledPhysicalZeroLinePoint (0 : Fin 2) (axisLinePoint q₀ base t))
        (constraintSlot i (bundledPhysicalZeroStage (0 : Fin 2) j) b) =
      constraint i j.succ b
        (axisLinePoint ((finRotate (n + 1))^[j.val + i.val / h] q₀)
          (shiftedAxisLineBase (j.val + i.val / h) q₀ base) t) := by
  have hline := rightCyclicShiftIterate_axisLinePoint (j.val + i.val / h) q₀ base t
  constructor
  · have h1 := bundledPhysicalZeroLine_fieldOracle_eq_paper (h := h) assignment constraint i j b
      (1 : Fin 2) (axisLinePoint q₀ base t)
    rw [hline] at h1
    simpa [bundledPhysicalZeroStage] using h1
  · have h0 := bundledPhysicalZeroLine_fieldOracle_eq_paper (h := h) assignment constraint i j b
      (0 : Fin 2) (axisLinePoint q₀ base t)
    rw [hline] at h0
    simpa [bundledPhysicalZeroStage] using h0

end

end
end PCP.BGHSV04
