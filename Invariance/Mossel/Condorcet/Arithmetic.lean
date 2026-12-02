import Mathlib.Tactic

/-!
# Arithmetic for Mossel's Condorcet correlation computation

This file proves the finite sum calculation in Lemma 7.3 of Mossel, "Gaussian bounds for noise
correlation of functions". If `s` is uniform on `{0, ..., r-1}`, the conditional expectation in
the proof is `(2s+1-r)/(r+1)`, and its second moment is `(r-1)/(3(r+1))`.
-/

namespace Invariance.Mossel

open scoped BigOperators

noncomputable section

namespace Condorcet

theorem sum_range_id_real (n : ℕ) :
    (∑ i ∈ Finset.range n, (i : ℝ)) =
      (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      norm_num
      ring

theorem sum_range_sq_real (n : ℕ) :
    (∑ i ∈ Finset.range n, (i : ℝ) ^ (2 : ℕ)) =
      (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) / 6 := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      norm_num
      ring

/-- The unnormalized square sum `∑_{s<r} (2s+1-r)² = r(r²-1)/3` in the proof of Mossel's
Lemma 7.3. -/
theorem linearSquareSum (r : ℕ) :
    (∑ s ∈ Finset.range r, (2 * (s : ℝ) + 1 - (r : ℝ)) ^ (2 : ℕ)) =
      (r : ℝ) * ((r : ℝ) ^ (2 : ℕ) - 1) / 3 := by
  have hsq := sum_range_sq_real r
  have hid := sum_range_id_real r
  calc
    (∑ s ∈ Finset.range r, (2 * (s : ℝ) + 1 - (r : ℝ)) ^ (2 : ℕ))
        =
      ∑ s ∈ Finset.range r,
        (4 * (s : ℝ) ^ (2 : ℕ) +
          (4 - 4 * (r : ℝ)) * (s : ℝ) +
            (1 - (r : ℝ)) ^ (2 : ℕ)) := by
        refine Finset.sum_congr rfl ?_
        intro s _hs
        ring
    _ =
      4 * (∑ s ∈ Finset.range r, (s : ℝ) ^ (2 : ℕ)) +
        (4 - 4 * (r : ℝ)) * (∑ s ∈ Finset.range r, (s : ℝ)) +
          (r : ℝ) * (1 - (r : ℝ)) ^ (2 : ℕ) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        rw [← Finset.mul_sum, ← Finset.mul_sum]
        simp [Finset.sum_const, nsmul_eq_mul]
    _ = (r : ℝ) * ((r : ℝ) ^ (2 : ℕ) - 1) / 3 := by
        rw [hsq, hid]
        ring

/-- The normalized second moment of the conditional expectation in Mossel's Lemma 7.3. -/
theorem conditionalExpectationSquareAverage
    {r : ℕ} (hr : 0 < r) :
    (1 / ((r : ℝ) * ((r : ℝ) + 1) ^ (2 : ℕ))) *
        (∑ s ∈ Finset.range r,
          (2 * (s : ℝ) + 1 - (r : ℝ)) ^ (2 : ℕ))
      =
    ((r : ℝ) - 1) / (3 * ((r : ℝ) + 1)) := by
  have hr_ne : (r : ℝ) ≠ 0 := by positivity
  have hrp_ne : (r : ℝ) + 1 ≠ 0 := by positivity
  rw [linearSquareSum r]
  field_simp [hr_ne, hrp_ne]
  ring

theorem conditionalExpectationSquareAverage_nonneg
    {r : ℕ} (hr : 0 < r) :
    0 ≤ ((r : ℝ) - 1) / (3 * ((r : ℝ) + 1)) := by
  have hr_ge_one : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hden : 0 < 3 * ((r : ℝ) + 1) := by positivity
  exact div_nonneg (sub_nonneg.mpr hr_ge_one) (le_of_lt hden)

theorem conditionalExpectationSquareAverage_le_one_third
    {r : ℕ} (hr : 0 < r) :
    ((r : ℝ) - 1) / (3 * ((r : ℝ) + 1)) ≤ 1 / 3 := by
  have hscaled :
      ((r : ℝ) - 1) / (((r : ℝ) + 1)) ≤ 1 := by
    have hrp_pos : 0 < (r : ℝ) + 1 := by positivity
    field_simp [hrp_pos.ne']
    nlinarith
  calc
    ((r : ℝ) - 1) / (3 * ((r : ℝ) + 1))
        = (((r : ℝ) - 1) / ((r : ℝ) + 1)) / 3 := by
        have hrp_ne : (r : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hrp_ne]
    _ ≤ 1 / 3 :=
        div_le_div_of_nonneg_right hscaled (by norm_num)

/-- The square root of the Condorcet second moment `(r-1)/(3(r+1))` is at most `1 / √3`. -/
theorem sqrt_conditionalExpectationSquareAverage_le_inv_sqrt_three
    {r : ℕ} (hr : 0 < r) :
    Real.sqrt (((r : ℝ) - 1) / (3 * ((r : ℝ) + 1)))
      ≤ 1 / Real.sqrt 3 := by
  have hle := conditionalExpectationSquareAverage_le_one_third (r := r) hr
  have hsqrt :=
    Real.sqrt_le_sqrt hle
  have hsqrt_one_third : Real.sqrt ((1 : ℝ) / 3) = 1 / Real.sqrt 3 := by
    rw [Real.sqrt_div, Real.sqrt_one]
    simp
  simpa [hsqrt_one_third] using hsqrt

end Condorcet

end

end Invariance.Mossel
