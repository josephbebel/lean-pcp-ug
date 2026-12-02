import Boolean.Polynomial.Basic
import Boolean.Polynomial.Influence
import Boolean.Polynomial.L2Norm

/-!
# Variance and total-influence bounds for multilinear polynomials

The variance `polyVariance p = Σ_{S ≠ ∅} c_S²`, the identity `I[p] = Σ_S |S| c_S²` for the
total influence, and the bounds `I[p] ≤ d · Σ_S c_S²` and `I[p] ≤ d · Var(p)` for polynomials of
degree at most `d`. The file ends with the weak single-coordinate bound
`Inf_i(p) ≤ (d/(n-d)) · Var(p) + Σ_S c_S²` (`influence_le_variance_plus_slice`).
-/

namespace Boolean
/-- The variance `Σ_{S ≠ ∅} c_S²` of a multilinear polynomial: the variance of `p(X)` when the
coordinates `Xᵢ` are independent with mean 0 and variance 1. -/
noncomputable def polyVariance {n : ℕ} (p : MultilinearPoly n) : ℝ :=
  ∑ S : Finset (Fin n), if S.Nonempty then (p.coeff S)^2 else 0

lemma polyVariance_eq_polyL2NormSq_sub_const {n : ℕ} (p : MultilinearPoly n) :
    polyVariance p = polyL2NormSq p - (p.constantTerm)^2 := by
  unfold polyVariance polyL2NormSq MultilinearPoly.constantTerm
  have h_split : ∑ S : Finset (Fin n), (p.coeff S)^2 =
      ∑ S : Finset (Fin n), (if S.Nonempty then (p.coeff S)^2 else 0) +
      ∑ S : Finset (Fin n), (if ¬S.Nonempty then (p.coeff S)^2 else 0) := by
    rw [← Finset.sum_add_distrib]
    congr 1
    ext S
    by_cases hS : S.Nonempty <;> simp [hS]
  have h_empty_sum : ∑ S : Finset (Fin n), (if ¬S.Nonempty then (p.coeff S)^2 else 0) =
      (p.coeff ∅)^2 := by
    have : ∀ S : Finset (Fin n), (if ¬S.Nonempty then (p.coeff S)^2 else 0) =
        if S = ∅ then (p.coeff S)^2 else 0 := by
      intro S
      simp only [Finset.not_nonempty_iff_eq_empty]
    simp_rw [this]
    rw [Finset.sum_ite_eq' Finset.univ ∅ (fun S => (p.coeff S)^2)]
    simp
  rw [h_split, h_empty_sum]
  ring

/-! ### Total Influence Identity -/

/-- Total influence equals sum of degrees weighted by coefficients squared.
  I[p] = Σᵢ Inf_i[p] = Σ_S |S| · c_S² -/
lemma totalInfluence_eq_weighted_sum {n : ℕ} (p : MultilinearPoly n) :
    totalInfluence p = ∑ S : Finset (Fin n), S.card * (p.coeff S)^2 := by
  unfold totalInfluence influence
  rw [Finset.sum_comm]
  congr 1
  ext S
  simp only [← Finset.sum_filter]
  have h : Finset.filter (fun i => i ∈ S) Finset.univ = S := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [h, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- For degree ≤ d polynomials, total influence is bounded by d times the L² norm squared.

Since totalInfluence p = Σ_S |S| · c_S² and |S| ≤ d for nonzero terms, we have
  totalInfluence p ≤ d · Σ_S c_S² = d · polyL2NormSq p -/
lemma totalInfluence_le_degree_mul_L2NormSq {n : ℕ} (p : MultilinearPoly n)
    (d : ℕ) (hd : p.hasDegreeAtMost d) :
    totalInfluence p ≤ d * polyL2NormSq p := by
  rw [totalInfluence_eq_weighted_sum]
  unfold polyL2NormSq
  rw [Finset.mul_sum]
  -- Each term |S| * c_S² ≤ d * c_S² when |S| ≤ d (i.e., when c_S ≠ 0)
  apply Finset.sum_le_sum
  intro S _
  by_cases hS : p.coeff S = 0
  · simp [hS]
  · -- When c_S ≠ 0, we have |S| ≤ d by degree bound
    have h_card_le : S.card ≤ d := by
      by_contra h_neg
      push Not at h_neg
      have := hd S h_neg
      exact hS this
    apply mul_le_mul_of_nonneg_right
    · exact Nat.cast_le.mpr h_card_le
    · exact sq_nonneg _

/-- For degree ≤ d polynomials, total influence is bounded by d times the **variance**.

This is tighter than `totalInfluence_le_degree_mul_L2NormSq` because it excludes the constant term.
Since all nonempty S with c_S ≠ 0 have 1 ≤ |S| ≤ d:
  totalInfluence p = Σ_S |S| · c_S² ≤ d · Σ_{S nonempty} c_S² = d · polyVariance p -/
lemma totalInfluence_le_degree_mul_variance {n : ℕ} (p : MultilinearPoly n)
    (d : ℕ) (hd : p.hasDegreeAtMost d) :
    totalInfluence p ≤ d * polyVariance p := by
  rw [totalInfluence_eq_weighted_sum]
  unfold polyVariance
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro S _
  by_cases hS_empty : S = ∅
  · -- Empty set contributes 0 to totalInfluence (|∅| = 0)
    simp [hS_empty]
  · -- Nonempty S: |S| * c_S² ≤ d * c_S² when |S| ≤ d and c_S ≠ 0
    have hS_nonempty : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS_empty
    simp only [hS_nonempty, ↓reduceIte]
    by_cases hcoeff : p.coeff S = 0
    · simp [hcoeff]
    · -- When c_S ≠ 0, degree bound gives |S| ≤ d
      have h_card_le : S.card ≤ d := by
        by_contra h_neg
        push Not at h_neg
        have := hd S h_neg
        exact hcoeff this
      apply mul_le_mul_of_nonneg_right
      · exact Nat.cast_le.mpr h_card_le
      · exact sq_nonneg _

/-- For `d < n`, `Inf_i(p) ≤ (d/(n-d)) · Var(p) + Σ_S c_S²`. This is a weak bound: the
influence is already at most `Σ_S c_S²`, and the first term is nonnegative. -/
lemma influence_le_variance_plus_slice {n : ℕ} (p : MultilinearPoly n) (d : ℕ) (hd_small : d < n) (i : Fin n) :
    influence p i ≤ (d : ℝ) / (n - d) * polyVariance p + polyL2NormSq p := by
  -- `influence p i` sums a subset of the terms of `polyL2NormSq p`, and the variance term is
  -- nonnegative.
  have h_influence_le : influence p i ≤ polyL2NormSq p := by
    unfold influence polyL2NormSq
    apply Finset.sum_le_sum
    intro S _
    by_cases hi : i ∈ S
    · simp [hi]
    · simp [hi]
      exact sq_nonneg (p.coeff S)
  calc influence p i
      ≤ polyL2NormSq p := h_influence_le
    _ ≤ (d : ℝ) / (n - d) * polyVariance p + polyL2NormSq p := by
        have h_nonneg : 0 ≤ (d : ℝ) / (n - d) * polyVariance p := by
          apply mul_nonneg
          · apply div_nonneg (Nat.cast_nonneg _)
            simp only [sub_nonneg, Nat.cast_le]
            exact le_of_lt hd_small
          · unfold polyVariance
            apply Finset.sum_nonneg
            intro S _
            by_cases hS : S.Nonempty <;> simp [hS, sq_nonneg]
        linarith
end Boolean
