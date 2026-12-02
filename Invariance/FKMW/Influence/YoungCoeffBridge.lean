import Invariance.FKMW.Influence.Coeff.DiffGeneral
import Invariance.FKMW.Influence.PairwiseGeneralBridge
import Invariance.FKMW.Influence.SliceCoeff
open Finset

namespace Invariance.FKMW
open Boolean Slice Probability

open BigOperators

/-!
# From `bcTwo` coefficient sums to slice influence

This file rewrites the sum of squared swap coefficient differences of a multilinear polynomial `p`
at coordinate `i` as a sum over `j` of `bcTwo` coefficient-square sums, and rewrites
`(m+2) * sliceInfluence` as a sum over `j` of slice averages of `(bcTwo p i j)²`. Combining the two,
a termwise bound of each coefficient-square sum by its slice average gives
`diffSum ≤ (m+2) * sliceInfluence`, an inequality used in Lemma 5.4 of Filmus–Kindler–Mossel–Wimmer,
*Invariance principle on the slice*.
-/

section CoeffBridge

variable {m r : ℕ} [DecidableEq (Fin (m + 2))]

lemma diffSum_eq_sum_bcTwo_coeff_sq_sum
    (p : MultilinearPoly (m + 2)) (i : Fin (m + 2)) :
    (∑ S : Finset (Fin (m + 2)),
        if _h : i ∈ S then
          ∑ j : Fin (m + 2), if j ∈ S then 0 else
            (p.coeff S - p.coeff (insert j (S.erase i))) ^ 2
        else 0) =
      ∑ j : Fin (m + 2),
        if _hji : j = i then (0 : ℝ)
        else
          ∑ T : Finset (Fin m),
            (bcTwo (p := p) i j ).coeff T ^ 2 := by
  simpa using
    (sum_coeff_diff_sum_eq_sum_bcTwo_coeff_sq_sum (m := m) (p := p) (i := i))

lemma mul_sliceInfluence_eq_avg_bcTwo_sq_sum'
    (p : MultilinearPoly (m + 2)) (i : Fin (m + 2)) (hr : 0 < r) :
    (m + 2 : ℝ) * sliceInfluence (f := restrictSlice (n := m + 2) (r := r) p) i =
      ∑ j : Fin (m + 2),
        if _hji : j = i then (0 : ℝ)
        else
          (2 * (Nat.choose m (r - 1) : ℝ) / (Nat.choose (m + 2) r : ℝ)) *
            avg (fun T : Slice m (r - 1) =>
              ((bcTwo (p := p) i j).eval
                (indicatorVec T.1)) ^ 2) := by
  have hslice :=
    sliceInfluence_eq_avg_bcTwo_sq_sum (m := m) (r := r) (p := p) i hr
  have hm : (m + 2 : ℝ) ≠ 0 := by
    positivity
  calc
    (m + 2 : ℝ) * sliceInfluence (f := restrictSlice (n := m + 2) (r := r) p) i =
      (m + 2 : ℝ) *
        ((1 / (m + 2 : ℝ)) *
          ∑ j : Fin (m + 2),
            if _hji : j = i then (0 : ℝ)
            else
              (2 * (Nat.choose m (r - 1) : ℝ) / (Nat.choose (m + 2) r : ℝ)) *
                avg (fun T : Slice m (r - 1) =>
                  ((bcTwo (p := p) i j).eval (indicatorVec T.1)) ^ 2)) := by
            rw [hslice]
    _ =
      ∑ j : Fin (m + 2),
        if _hji : j = i then (0 : ℝ)
        else
          (2 * (Nat.choose m (r - 1) : ℝ) / (Nat.choose (m + 2) r : ℝ)) *
            avg (fun T : Slice m (r - 1) =>
              ((bcTwo (p := p) i j).eval (indicatorVec T.1)) ^ 2) := by
            field_simp [hm]

/-- If for every `j` the coefficient-square sum of `bcTwo p i j` is at most the corresponding
weighted slice average of `(bcTwo p i j)²`, then the swap-difference sum of `p` at `i` is at most
`(m+2)` times the slice influence of coordinate `i` of `p` restricted to the slice `r`
(for `0 < r`). -/
lemma diffSum_le_mul_sliceInfluence_of_bcTwo_coeff_sq_le_avg
    (p : MultilinearPoly (m + 2)) (i : Fin (m + 2)) (hr : 0 < r)
    (hbound :
      ∀ j : Fin (m + 2),
        (∑ T : Finset (Fin m),
            (bcTwo (p := p) i j).coeff T ^ 2) ≤
          (2 * (Nat.choose m (r - 1) : ℝ) / (Nat.choose (m + 2) r : ℝ)) *
            avg (fun T : Slice m (r - 1) =>
              ((bcTwo (p := p) i j).eval
                (indicatorVec T.1)) ^ 2)) :
    (∑ S : Finset (Fin (m + 2)),
        if _h : i ∈ S then
          ∑ j : Fin (m + 2), if j ∈ S then 0 else
            (p.coeff S - p.coeff (insert j (S.erase i))) ^ 2
        else 0) ≤
      (m + 2 : ℝ) * sliceInfluence (f := restrictSlice (n := m + 2) (r := r) p) i := by
  classical
  have hdiff :=
    diffSum_eq_sum_bcTwo_coeff_sq_sum (m := m) (p := p) (i := i)
  have hslice :=
    mul_sliceInfluence_eq_avg_bcTwo_sq_sum' (m := m) (r := r) (p := p) i hr
  calc
    (∑ S : Finset (Fin (m + 2)),
        if h : i ∈ S then
          ∑ j : Fin (m + 2), if j ∈ S then 0 else
            (p.coeff S - p.coeff (insert j (S.erase i))) ^ 2
        else 0) =
        ∑ j : Fin (m + 2),
          if hji : j = i then (0 : ℝ)
          else
            ∑ T : Finset (Fin m),
              (bcTwo (p := p) i j).coeff T ^ 2 := hdiff
    _ ≤ ∑ j : Fin (m + 2),
          if hji : j = i then (0 : ℝ)
          else
            (2 * (Nat.choose m (r - 1) : ℝ) / (Nat.choose (m + 2) r : ℝ)) *
              avg (fun T : Slice m (r - 1) =>
                ((bcTwo (p := p) i j).eval
                  (indicatorVec T.1)) ^ 2) := by
          refine Finset.sum_le_sum ?_
          intro j _
          by_cases hji : j = i
          · simp [hji]
          · rw [dite_eq_right hji, dite_eq_right hji]
            exact hbound j
    _ = (m + 2 : ℝ) * sliceInfluence (f := restrictSlice (n := m + 2) (r := r) p) i := by
          simp [hslice]

end CoeffBridge

end Invariance.FKMW
