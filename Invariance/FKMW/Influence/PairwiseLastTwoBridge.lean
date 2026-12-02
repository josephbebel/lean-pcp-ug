import Slice.Harmonic.Dunkl.LastTwoCoeff
import Invariance.FKMW.Influence.Coeff.Basic
import Invariance.FKMW.Influence.SliceCoeff
import Invariance.FKMW.Influence.SliceLiftLastTwo
import Slice.PermAction
import Slice.Influence.Coordinate

/-!
# Pairwise slice influence of the last two coordinates

The pairwise slice influence of `restrictSlice p` at `(secondLast n, last n)` equals a normalized
average over `Slice n (r - 1)` of the squared swap difference, and hence of
`((bcLastTwo n p).eval ·)²` (`pairwiseSliceInfluence_last_two_eq_avg_bcLastTwo_sq`).
-/

open Slice.MultilinearPoly
open Finset

namespace Invariance.FKMW
open Boolean Slice Probability

open BigOperators

section PairwiseLastTwo

variable {n r : ℕ}

local instance : DecidableEq (Fin (n + 2)) := instDecidableEqFin (n + 2)

/-- The slices `S` with `secondLast n ∈ S` and `last n ∉ S`. -/
private def pairwiseLastTwoPred1 (n r : ℕ) :
    Slice (n + 2) r → Prop := fun S => secondLast n ∈ S.1 ∧ last n ∉ S.1

/-- The slices `S` with `last n ∈ S` and `secondLast n ∉ S`. -/
private def pairwiseLastTwoPred2 (n r : ℕ) :
    Slice (n + 2) r → Prop := fun S => last n ∈ S.1 ∧ secondLast n ∉ S.1

-- Both predicates are conjunctions of finset memberships, hence decidable; unfold the
-- `def` so instance resolution can see through it.
private instance pairwiseLastTwoPred1Decidable (S : Slice (n + 2) r) :
    Decidable (pairwiseLastTwoPred1 n r S) := by
  unfold pairwiseLastTwoPred1
  infer_instance

private instance pairwiseLastTwoPred2Decidable (S : Slice (n + 2) r) :
    Decidable (pairwiseLastTwoPred2 n r S) := by
  unfold pairwiseLastTwoPred2
  infer_instance

/-- The squared swap difference `(f S - f (S with secondLast n and last n swapped))²` on slices
satisfying `pairwiseLastTwoPred1`, and `0` elsewhere. -/
private noncomputable def pairwiseLastTwoSummand1
    (n r : ℕ) (f : Slice (n + 2) r → ℝ) :
    Slice (n + 2) r → ℝ := fun S =>
  if h : pairwiseLastTwoPred1 n r S then
    (f S - f (Slice.swap S (secondLast n) h.1 (last n) h.2)) ^ 2
  else 0

/-- The squared swap difference `(f S - f (S with last n and secondLast n swapped))²` on slices
satisfying `pairwiseLastTwoPred2`, and `0` elsewhere. -/
private noncomputable def pairwiseLastTwoSummand2
    (n r : ℕ) (f : Slice (n + 2) r → ℝ) :
    Slice (n + 2) r → ℝ := fun S =>
  if h : pairwiseLastTwoPred2 n r S then
    (f S - f (Slice.swap S (last n) h.1 (secondLast n) h.2)) ^ 2
  else 0

private lemma pairwiseLastTwo_sum_split
    (f : Slice (n + 2) r → ℝ) :
    (∑ S : Slice (n + 2) r,
        if h : pairwiseLastTwoPred1 n r S then
          (f S - f (Slice.swap S (secondLast n) h.1 (last n) h.2)) ^ 2
        else if h : pairwiseLastTwoPred2 n r S then
          (f S - f (Slice.swap S (last n) h.1 (secondLast n) h.2)) ^ 2
        else 0) =
      (∑ S : Slice (n + 2) r, pairwiseLastTwoSummand1 n r f S) +
        (∑ S : Slice (n + 2) r, pairwiseLastTwoSummand2 n r f S) := by
  have hsum :
      (∑ S : Slice (n + 2) r,
          if h : pairwiseLastTwoPred1 n r S then
            (f S - f (Slice.swap S (secondLast n) h.1 (last n) h.2)) ^ 2
          else if h : pairwiseLastTwoPred2 n r S then
            (f S - f (Slice.swap S (last n) h.1 (secondLast n) h.2)) ^ 2
          else 0) =
        ∑ S : Slice (n + 2) r,
          (pairwiseLastTwoSummand1 n r f S + pairwiseLastTwoSummand2 n r f S) := by
    refine Finset.sum_congr rfl ?_
    intro S _
    by_cases h1 : pairwiseLastTwoPred1 n r S
    · have h12 : ¬ pairwiseLastTwoPred2 n r S := by
        intro h2
        exact h2.2 h1.1
      rw [pairwiseLastTwoSummand1, pairwiseLastTwoSummand2]
      simp [h1, h12]
    · by_cases h2 : pairwiseLastTwoPred2 n r S
      · rw [pairwiseLastTwoSummand1, pairwiseLastTwoSummand2]
        simp [h1, h2]
      · rw [pairwiseLastTwoSummand1, pairwiseLastTwoSummand2]
        simp [h1, h2]
  simpa [Finset.sum_add_distrib] using hsum

private lemma sq_sub_eq_sq_sub_rev (a b : ℝ) : (a - b) ^ 2 = (b - a) ^ 2 := by
  ring

private lemma pairwiseLastTwo_sum_g1
    (p : MultilinearPoly (n + 2)) (hr : 0 < r) :
    (∑ S : Slice (n + 2) r,
        pairwiseLastTwoSummand1 n r (restrictSlice (n := n + 2) (r := r) p) S) =
      ∑ T : Slice n (r - 1),
        (swapDiffLastTwo (n := n) (r := r) p hr T) ^ 2 := by
  classical
  let f : Slice (n + 2) r → ℝ := restrictSlice (n := n + 2) (r := r) p
  have hfilter :
      Finset.sum (Finset.univ.filter (pairwiseLastTwoPred1 n r))
          (pairwiseLastTwoSummand1 n r f) =
        ∑ S : Slice (n + 2) r, pairwiseLastTwoSummand1 n r f S := by
    calc
      Finset.sum (Finset.univ.filter (pairwiseLastTwoPred1 n r))
          (pairwiseLastTwoSummand1 n r f) =
        ∑ S : Slice (n + 2) r,
          if pairwiseLastTwoPred1 n r S then pairwiseLastTwoSummand1 n r f S else 0 := by
            simpa using
              (Finset.sum_filter
                (s := (Finset.univ : Finset (Slice (n + 2) r)))
                (p := pairwiseLastTwoPred1 n r)
                (f := pairwiseLastTwoSummand1 n r f))
      _ = ∑ S : Slice (n + 2) r, pairwiseLastTwoSummand1 n r f S := by
            refine Finset.sum_congr rfl ?_
            intro S _
            by_cases h1 : pairwiseLastTwoPred1 n r S
            · simp [pairwiseLastTwoSummand1, h1]
            · simp [pairwiseLastTwoSummand1, h1]
  have hbij' :
      Finset.sum (Finset.univ : Finset (Slice n (r - 1)))
          (fun T => (swapDiffLastTwo (n := n) (r := r) p hr T) ^ 2) =
        Finset.sum (Finset.univ.filter (pairwiseLastTwoPred1 n r))
          (pairwiseLastTwoSummand1 n r f) := by
    refine (Finset.sum_bij
      (s := (Finset.univ : Finset (Slice n (r - 1))))
      (t := (Finset.univ.filter (pairwiseLastTwoPred1 n r)))
      (i := fun T _ => liftSliceSecondLast (n := n) (r := r) hr T)
      (f := fun T => (swapDiffLastTwo (n := n) (r := r) p hr T) ^ 2)
      (g := fun S => pairwiseLastTwoSummand1 n r f S)) ?_ ?_ ?_ ?_
    · intro T hT
      have hcond : pairwiseLastTwoPred1 n r (liftSliceSecondLast (n := n) (r := r) hr T) := by
        exact ⟨liftSliceSecondLast_secondLast_mem (n := n) (r := r) hr T,
          liftSliceSecondLast_last_not_mem (n := n) (r := r) hr T⟩
      exact (Finset.mem_filter).2 ⟨by simp, hcond⟩
    · intro T₁ h₁ T₂ h₂ hEq
      exact liftSliceSecondLast_injective (n := n) (r := r) hr hEq
    · intro S hS
      have hmem := (Finset.mem_filter.mp hS).2
      rcases
        exists_liftSliceSecondLast_of_secondLast_mem_not_last
          (n := n) (r := r) hr S hmem.1 hmem.2 with ⟨T, hT⟩
      exact ⟨T, by simp, by simp [hT]⟩
    · intro T hT
      have hcond : pairwiseLastTwoPred1 n r (liftSliceSecondLast (n := n) (r := r) hr T) := by
        exact ⟨liftSliceSecondLast_secondLast_mem (n := n) (r := r) hr T,
          liftSliceSecondLast_last_not_mem (n := n) (r := r) hr T⟩
      have hswap :
          Slice.swap (liftSliceSecondLast (n := n) (r := r) hr T)
            (secondLast n) hcond.1 (last n) hcond.2 =
            liftSliceLast (n := n) (r := r) hr T := by
        simpa using (swap_liftSliceSecondLast_eq_liftSliceLast (n := n) (r := r) hr T)
      have hrewrite :
          (restrictSlice p (liftSliceSecondLast (n := n) (r := r) hr T) -
              restrictSlice p
                (Slice.swap (liftSliceSecondLast (n := n) (r := r) hr T)
                  (secondLast n) hcond.1 (last n) hcond.2)) ^ 2 =
            (restrictSlice p (liftSliceSecondLast (n := n) (r := r) hr T) -
              restrictSlice p (liftSliceLast (n := n) (r := r) hr T)) ^ 2 := by
        simp [hswap]
      simpa [pairwiseLastTwoSummand1, hcond, swapDiffLastTwo, f] using hrewrite.symm
  have hbij :
      Finset.sum (Finset.univ.filter (pairwiseLastTwoPred1 n r))
          (pairwiseLastTwoSummand1 n r f) =
        ∑ T : Slice n (r - 1),
          (swapDiffLastTwo (n := n) (r := r) p hr T) ^ 2 := by
    simpa using hbij'.symm
  calc
    (∑ S : Slice (n + 2) r, pairwiseLastTwoSummand1 n r f S) =
        Finset.sum (Finset.univ.filter (pairwiseLastTwoPred1 n r))
          (pairwiseLastTwoSummand1 n r f) := hfilter.symm
    _ = ∑ T : Slice n (r - 1),
          (swapDiffLastTwo (n := n) (r := r) p hr T) ^ 2 := by
          simpa using hbij

private lemma pairwiseLastTwo_sum_g2
    (p : MultilinearPoly (n + 2)) (hr : 0 < r) :
    (∑ S : Slice (n + 2) r,
        pairwiseLastTwoSummand2 n r (restrictSlice (n := n + 2) (r := r) p) S) =
      ∑ T : Slice n (r - 1),
        (swapDiffLastTwo (n := n) (r := r) p hr T) ^ 2 := by
  classical
  let f : Slice (n + 2) r → ℝ := restrictSlice (n := n + 2) (r := r) p
  have hfilter :
      Finset.sum (Finset.univ.filter (pairwiseLastTwoPred2 n r))
          (pairwiseLastTwoSummand2 n r f) =
        ∑ S : Slice (n + 2) r, pairwiseLastTwoSummand2 n r f S := by
    calc
      Finset.sum (Finset.univ.filter (pairwiseLastTwoPred2 n r))
          (pairwiseLastTwoSummand2 n r f) =
        ∑ S : Slice (n + 2) r,
          if pairwiseLastTwoPred2 n r S then pairwiseLastTwoSummand2 n r f S else 0 := by
            simpa using
              (Finset.sum_filter
                (s := (Finset.univ : Finset (Slice (n + 2) r)))
                (p := pairwiseLastTwoPred2 n r)
                (f := pairwiseLastTwoSummand2 n r f))
      _ = ∑ S : Slice (n + 2) r, pairwiseLastTwoSummand2 n r f S := by
            refine Finset.sum_congr rfl ?_
            intro S _
            by_cases h1 : pairwiseLastTwoPred2 n r S
            · simp [pairwiseLastTwoSummand2, h1]
            · simp [pairwiseLastTwoSummand2, h1]
  have hbij' :
      Finset.sum (Finset.univ : Finset (Slice n (r - 1)))
          (fun T => (swapDiffLastTwo (n := n) (r := r) p hr T) ^ 2) =
        Finset.sum (Finset.univ.filter (pairwiseLastTwoPred2 n r))
          (pairwiseLastTwoSummand2 n r f) := by
    refine (Finset.sum_bij
      (s := (Finset.univ : Finset (Slice n (r - 1))))
      (t := (Finset.univ.filter (pairwiseLastTwoPred2 n r)))
      (i := fun T _ => liftSliceLast (n := n) (r := r) hr T)
      (f := fun T => (swapDiffLastTwo (n := n) (r := r) p hr T) ^ 2)
      (g := fun S => pairwiseLastTwoSummand2 n r f S)) ?_ ?_ ?_ ?_
    · intro T hT
      have hcond : pairwiseLastTwoPred2 n r (liftSliceLast (n := n) (r := r) hr T) := by
        exact ⟨liftSliceLast_last_mem (n := n) (r := r) hr T,
          liftSliceLast_secondLast_not_mem (n := n) (r := r) hr T⟩
      exact (Finset.mem_filter).2 ⟨by simp, hcond⟩
    · intro T₁ h₁ T₂ h₂ hEq
      exact liftSliceLast_injective (n := n) (r := r) hr hEq
    · intro S hS
      have hmem := (Finset.mem_filter.mp hS).2
      rcases
        exists_liftSliceLast_of_last_mem_not_secondLast
          (n := n) (r := r) hr S hmem.1 hmem.2 with ⟨T, hT⟩
      exact ⟨T, by simp, by simp [hT]⟩
    · intro T hT
      have hcond : pairwiseLastTwoPred2 n r (liftSliceLast (n := n) (r := r) hr T) := by
        exact ⟨liftSliceLast_last_mem (n := n) (r := r) hr T,
          liftSliceLast_secondLast_not_mem (n := n) (r := r) hr T⟩
      have hswap :
          Slice.swap (liftSliceLast (n := n) (r := r) hr T)
            (last n) hcond.1 (secondLast n) hcond.2 =
            liftSliceSecondLast (n := n) (r := r) hr T := by
        simpa using (swap_liftSliceLast_eq_liftSliceSecondLast (n := n) (r := r) hr T)
      have hsq :
          (f (liftSliceLast (n := n) (r := r) hr T) -
              f (liftSliceSecondLast (n := n) (r := r) hr T)) ^ 2 =
            (swapDiffLastTwo (n := n) (r := r) p hr T) ^ 2 := by
        simpa [swapDiffLastTwo, f] using
          (sq_sub_eq_sq_sub_rev
            (f (liftSliceSecondLast (n := n) (r := r) hr T))
            (f (liftSliceLast (n := n) (r := r) hr T))).symm
      have hrewrite :
          (f (liftSliceLast (n := n) (r := r) hr T) -
              f ((liftSliceLast (n := n) (r := r) hr T).swap
                (last n) hcond.1 (secondLast n) hcond.2)) ^ 2 =
            (f (liftSliceLast (n := n) (r := r) hr T) -
              f (liftSliceSecondLast (n := n) (r := r) hr T)) ^ 2 := by
        simp [hswap]
      simpa [pairwiseLastTwoSummand2, hcond, swapDiffLastTwo, f] using
        (hsq.symm.trans hrewrite.symm)
  have hbij :
      Finset.sum (Finset.univ.filter (pairwiseLastTwoPred2 n r))
          (pairwiseLastTwoSummand2 n r f) =
        ∑ T : Slice n (r - 1),
          (swapDiffLastTwo (n := n) (r := r) p hr T) ^ 2 := by
    simpa using hbij'.symm
  calc
    (∑ S : Slice (n + 2) r, pairwiseLastTwoSummand2 n r f S) =
        Finset.sum (Finset.univ.filter (pairwiseLastTwoPred2 n r))
          (pairwiseLastTwoSummand2 n r f) := hfilter.symm
    _ = ∑ T : Slice n (r - 1),
          (swapDiffLastTwo (n := n) (r := r) p hr T) ^ 2 := by
          simpa using hbij

set_option maxHeartbeats 30000 in
private lemma pairwiseLastTwo_normalize_raw
    (p : MultilinearPoly (n + 2)) (hr : 0 < r)
    (hsum :
      (∑ S : Slice (n + 2) r,
          if h : pairwiseLastTwoPred1 n r S then
            (restrictSlice p S - restrictSlice p (Slice.swap S (secondLast n) h.1 (last n) h.2)) ^ 2
          else if h : pairwiseLastTwoPred2 n r S then
            (restrictSlice p S - restrictSlice p (Slice.swap S (last n) h.1 (secondLast n) h.2)) ^ 2
          else 0) =
        2 * ∑ T : Slice n (r - 1),
          (swapDiffLastTwo (n := n) (r := r) p hr T) ^ 2) :
    (∑ S : Slice (n + 2) r,
        if h : pairwiseLastTwoPred1 n r S then
          (restrictSlice p S - restrictSlice p (Slice.swap S (secondLast n) h.1 (last n) h.2)) ^ 2
        else if h : pairwiseLastTwoPred2 n r S then
          (restrictSlice p S - restrictSlice p (Slice.swap S (last n) h.1 (secondLast n) h.2)) ^ 2
        else 0) / (Fintype.card (Slice (n + 2) r) : ℝ) =
      (2 * (Nat.choose n (r - 1) : ℝ) / (Nat.choose (n + 2) r : ℝ)) *
        ((∑ T : Slice n (r - 1),
            (swapDiffLastTwo (n := n) (r := r) p hr T) ^ 2) /
          (Fintype.card (Slice n (r - 1)) : ℝ)) := by
  have hcard_slice : (Fintype.card (Slice (n + 2) r) : ℝ) = Nat.choose (n + 2) r := by
    simp
  have hcard_small : (Fintype.card (Slice n (r - 1)) : ℝ) = Nat.choose n (r - 1) := by
    simp
  classical
  by_cases hb : (Nat.choose (n + 2) r : ℝ) = 0
  · simp [hb, mul_comm, mul_left_comm, div_eq_mul_inv]
  · by_cases ha : (Nat.choose n (r - 1) : ℝ) = 0
    · have hcard0' : Fintype.card (Slice n (r - 1)) = 0 := by
        have : (Fintype.card (Slice n (r - 1)) : ℝ) = 0 := by
          simp [ha]
        exact Nat.cast_eq_zero.mp this
      have : IsEmpty (Slice n (r - 1)) := Fintype.card_eq_zero_iff.mp hcard0'
      have hsum0 :
          (∑ T : Slice n (r - 1),
              (swapDiffLastTwo (n := n) (r := r) p hr T) ^ 2) = 0 := by
        simp
      have hsum0' :
          (∑ x : Slice (n + 2) r,
              if h : pairwiseLastTwoPred1 n r x then
                (restrictSlice p x - restrictSlice p (Slice.swap x (secondLast n) h.1 (last n) h.2)) ^ 2
              else if h : pairwiseLastTwoPred2 n r x then
                (restrictSlice p x - restrictSlice p (Slice.swap x (last n) h.1 (secondLast n) h.2)) ^ 2
              else 0) = 0 := by
        simp [hsum]
      have hconst :
          (2 * (Nat.choose n (r - 1) : ℝ) / (Nat.choose (n + 2) r : ℝ)) = 0 := by
        simp [ha]
      have h0 :
          (∑ S : Slice (n + 2) r,
              if h : pairwiseLastTwoPred1 n r S then
                (restrictSlice p S - restrictSlice p (Slice.swap S (secondLast n) h.1 (last n) h.2)) ^ 2
              else if h : pairwiseLastTwoPred2 n r S then
                (restrictSlice p S - restrictSlice p (Slice.swap S (last n) h.1 (secondLast n) h.2)) ^ 2
              else 0) / (Fintype.card (Slice (n + 2) r) : ℝ) = 0 := by
        rw [hsum0', zero_div]
      rw [hconst, zero_mul]
      exact h0
    · rw [hsum, hcard_slice]
      have hC : (Nat.choose n (r - 1) : ℝ) ≠ 0 := ha
      have hCS :
          (Nat.choose n (r - 1) : ℝ) *
              ((∑ T : Slice n (r - 1),
                  (swapDiffLastTwo (n := n) (r := r) p hr T) ^ 2) /
                (Nat.choose n (r - 1) : ℝ)) =
            (∑ T : Slice n (r - 1),
                (swapDiffLastTwo (n := n) (r := r) p hr T) ^ 2) := by
        rw [mul_div_assoc', mul_div_cancel_left₀ _ hC]
      have hstep :
          (2 * ∑ T : Slice n (r - 1),
              (swapDiffLastTwo (n := n) (r := r) p hr T) ^ 2) /
              (Nat.choose (n + 2) r : ℝ) =
            (2 * (Nat.choose n (r - 1) : ℝ) / (Nat.choose (n + 2) r : ℝ)) *
              ((∑ T : Slice n (r - 1),
                  (swapDiffLastTwo (n := n) (r := r) p hr T) ^ 2) /
                (Nat.choose n (r - 1) : ℝ)) := by
        calc
          (2 * ∑ T : Slice n (r - 1),
              (swapDiffLastTwo (n := n) (r := r) p hr T) ^ 2) /
                (Nat.choose (n + 2) r : ℝ) =
            (2 / (Nat.choose (n + 2) r : ℝ)) *
              (∑ T : Slice n (r - 1),
                (swapDiffLastTwo (n := n) (r := r) p hr T) ^ 2) := by
              simp [div_eq_mul_inv, mul_assoc, mul_comm]
          _ =
            (2 / (Nat.choose (n + 2) r : ℝ)) *
              ((Nat.choose n (r - 1) : ℝ) *
                ((∑ T : Slice n (r - 1),
                    (swapDiffLastTwo (n := n) (r := r) p hr T) ^ 2) /
                  (Nat.choose n (r - 1) : ℝ))) := by
                simp [hCS]
          _ =
            (2 * (Nat.choose n (r - 1) : ℝ) / (Nat.choose (n + 2) r : ℝ)) *
              ((∑ T : Slice n (r - 1),
                  (swapDiffLastTwo (n := n) (r := r) p hr T) ^ 2) /
                (Nat.choose n (r - 1) : ℝ)) := by
                simp [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
      rw [hcard_small]
      exact hstep

set_option maxHeartbeats 30000 in
/-- The pairwise slice influence of `restrictSlice p` at `(secondLast n, last n)` is
`2 * C(n, r-1) / C(n+2, r)` times the average over `Slice n (r - 1)` of the squared swap
difference `swapDiffLastTwo p hr`. -/
lemma pairwiseSliceInfluence_last_two_eq_avg_swapDiffLastTwo_sq
    (p : MultilinearPoly (n + 2)) (hr : 0 < r) :
    pairwiseSliceInfluence (f := restrictSlice (n := n + 2) (r := r) p)
        (secondLast n) (last n) =
      (2 * (Nat.choose n (r - 1) : ℝ) / (Nat.choose (n + 2) r : ℝ)) *
        avg (fun T : Slice n (r - 1) => (swapDiffLastTwo (n := n) (r := r) p hr T) ^ 2) := by
  classical
  have hsum :
      (∑ S : Slice (n + 2) r,
          if h : pairwiseLastTwoPred1 n r S then
            (restrictSlice p S - restrictSlice p (Slice.swap S (secondLast n) h.1 (last n) h.2)) ^ 2
          else if h : pairwiseLastTwoPred2 n r S then
            (restrictSlice p S - restrictSlice p (Slice.swap S (last n) h.1 (secondLast n) h.2)) ^ 2
          else 0) =
        2 * ∑ T : Slice n (r - 1),
          (swapDiffLastTwo (n := n) (r := r) p hr T) ^ 2 := by
    calc
      (∑ S : Slice (n + 2) r,
          if h : pairwiseLastTwoPred1 n r S then
            (restrictSlice p S - restrictSlice p (Slice.swap S (secondLast n) h.1 (last n) h.2)) ^ 2
          else if h : pairwiseLastTwoPred2 n r S then
            (restrictSlice p S - restrictSlice p (Slice.swap S (last n) h.1 (secondLast n) h.2)) ^ 2
          else 0) =
        (∑ S : Slice (n + 2) r,
          pairwiseLastTwoSummand1 n r (restrictSlice (n := n + 2) (r := r) p) S) +
          (∑ S : Slice (n + 2) r,
            pairwiseLastTwoSummand2 n r (restrictSlice (n := n + 2) (r := r) p) S) := by
              exact pairwiseLastTwo_sum_split
                (f := restrictSlice (n := n + 2) (r := r) p)
      _ = 2 * ∑ T : Slice n (r - 1),
            (swapDiffLastTwo (n := n) (r := r) p hr T) ^ 2 := by
            rw [pairwiseLastTwo_sum_g1 (p := p) hr,
              pairwiseLastTwo_sum_g2 (p := p) hr]
            ring
  unfold pairwiseSliceInfluence Probability.avg
  -- `simp [pairwiseLastTwoPred1, pairwiseLastTwoPred2]` unfolds the *conditions* of the
  -- `dite`s but keeps the `Decidable` instance that was synthesized for the folded predicate,
  -- so the simplified goal and the simplified statement of `pairwiseLastTwo_normalize_raw`
  -- differ by `instDecidableAnd` vs `pairwiseLastTwoPred2Decidable`.  Those instances are
  -- definitionally equal, so we go through `convert` and close the residual goal by `congr!`.
  convert (pairwiseLastTwo_normalize_raw (p := p) hr hsum) using 2
  congr!

/-- The pairwise slice influence of `restrictSlice p` at `(secondLast n, last n)` is
`2 * C(n, r-1) / C(n+2, r)` times the average over `T : Slice n (r - 1)` of
`((bcLastTwo n p).eval (indicatorVec T))²`. -/
lemma pairwiseSliceInfluence_last_two_eq_avg_bcLastTwo_sq
    (p : MultilinearPoly (n + 2)) (hr : 0 < r) :
    pairwiseSliceInfluence (f := restrictSlice (n := n + 2) (r := r) p)
        (secondLast n) (last n) =
      (2 * (Nat.choose n (r - 1) : ℝ) / (Nat.choose (n + 2) r : ℝ)) *
        avg (fun T : Slice n (r - 1) =>
          ((bcLastTwo n p).eval (indicatorVec T.1)) ^ 2) := by
  have h :=
    pairwiseSliceInfluence_last_two_eq_avg_swapDiffLastTwo_sq p hr
  simpa [swapDiffLastTwo_eq_bcLastTwo_eval] using h

end PairwiseLastTwo

end Invariance.FKMW
