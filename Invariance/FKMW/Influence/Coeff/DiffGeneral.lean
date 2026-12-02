import Invariance.FKMW.Influence.Coeff.DiffPermute

/-!
# Swap coefficient differences for an arbitrary pair

For `i ≠ j`, the sum of squared swap coefficient differences equals the sum of squared
coefficients of `bcTwo p i j` (`sum_coeff_diff_eq_sum_bcTwo_coeff_sq`), and the version summed over
`j`.
-/

open Slice.MultilinearPoly
open Finset

namespace Invariance.FKMW
open Boolean

open BigOperators

section CoeffDiffGeneral

variable {m : ℕ} [DecidableEq (Fin (m + 2))]

/-- For `i ≠ j`, `∑_{S ∋ i, j ∉ S} (p̂(S) - p̂((S \ {i}) ∪ {j}))² = ∑_T (bcTwo p i j)̂(T)²`. -/
lemma sum_coeff_diff_eq_sum_bcTwo_coeff_sq
    (p : MultilinearPoly (m + 2)) (i j : Fin (m + 2)) (hij : i ≠ j) :
    (∑ S : Finset (Fin (m + 2)),
        if _h : i ∈ S then
          if j ∉ S then
            (p.coeff S - p.coeff (insert j (S.erase i))) ^ 2
          else 0
        else 0) =
      ∑ T : Finset (Fin m), (bcTwo (p := p) i j).coeff T ^ 2 := by
  classical
  let σ := permToLastTwo (m := m) i j
  have hsum :=
    sum_coeff_diff_eq_sum_coeff_diff_last_two_permute (m := m) (p := p) (i := i) (j := j) hij
  have hlast :=
    sum_coeff_diff_last_two_eq_sum_bcLastTwo_coeff_sq (m := m)
      (p := MultilinearPoly.permute σ p)
  have hbc :
      (∑ T : Finset (Fin m), (bcLastTwo m (MultilinearPoly.permute σ p)).coeff T ^ 2) =
        ∑ T : Finset (Fin m), (bcTwo (p := p) i j).coeff T ^ 2 := by
    simp [bcTwo, σ]
  calc
    (∑ S : Finset (Fin (m + 2)),
        if _h : i ∈ S then
          if j ∉ S then
            (p.coeff S - p.coeff (insert j (S.erase i))) ^ 2
          else 0
        else 0) =
      ∑ S' : Finset (Fin (m + 2)),
        if _h : secondLast m ∈ S' then
          if last m ∉ S' then
            ((MultilinearPoly.permute σ p).coeff S' -
              (MultilinearPoly.permute σ p).coeff
                (insert (last m) (S'.erase (secondLast m)))) ^ 2
          else 0
        else 0 := hsum
    _ = ∑ T : Finset (Fin m), (bcLastTwo m (MultilinearPoly.permute σ p)).coeff T ^ 2 := by
          simpa using hlast
    _ = ∑ T : Finset (Fin m), (bcTwo (p := p) i j).coeff T ^ 2 := hbc

/-- The sum over `j` of `sum_coeff_diff_eq_sum_bcTwo_coeff_sq`: the total squared swap coefficient
difference at `i` equals `∑_{j ≠ i} ∑_T (bcTwo p i j)̂(T)²`. -/
lemma sum_coeff_diff_sum_eq_sum_bcTwo_coeff_sq_sum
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
            (bcTwo (p := p) i j).coeff T ^ 2 := by
  classical
  have hsum :
      (∑ S : Finset (Fin (m + 2)),
          if h : i ∈ S then
            ∑ j : Fin (m + 2), if j ∈ S then 0 else
              (p.coeff S - p.coeff (insert j (S.erase i))) ^ 2
          else 0) =
        ∑ j : Fin (m + 2),
          ∑ S : Finset (Fin (m + 2)),
            if h : i ∈ S then
              if j ∉ S then (p.coeff S - p.coeff (insert j (S.erase i))) ^ 2 else 0
            else 0 := by
    simp [Finset.sum_comm]
  rw [hsum]
  refine Finset.sum_congr rfl ?_
  intro j _
  by_cases hji : j = i
  · subst hji
    have hzero :
        (∑ S : Finset (Fin (m + 2)),
            if h : j ∈ S then
              if j ∈ S then (0 : ℝ)
              else (p.coeff S - p.coeff (insert j (S.erase j))) ^ 2
            else 0) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro S _
      by_cases hS : j ∈ S <;> simp [hS]
    simpa using hzero
  · have hij : i ≠ j := by
      simpa [eq_comm] using hji
    simpa [hji] using
      (sum_coeff_diff_eq_sum_bcTwo_coeff_sq (m := m) (p := p) (i := i) (j := j) hij)

end CoeffDiffGeneral

end Invariance.FKMW
