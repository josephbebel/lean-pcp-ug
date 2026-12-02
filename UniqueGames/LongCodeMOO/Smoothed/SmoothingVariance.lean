import UniqueGames.LongCodeMOO.Zeta.TruncationDeterministic

/-!
# Noise does not increase long-code variance

Variance contraction for the long-code noise operator `T_ρ`, `0 ≤ ρ ≤ 1`: since `T_ρ`
multiplies the Fourier coefficient at `α` by `ρ^|α|`, the variance of `T_ρ f` is at most that of
`f`. In the one-coordinate replacement argument for the Mossel–O'Donnell–Oleszkiewicz (MOO)
long-code test, the functions being compared are `T_ρ f` and `T_ρ g`, and the martingale-increment
bound is controlled by their variances; this file supplies that bound, including the total
`1 - 1/q` bound for a smoothed balanced `q`-ary partition.
-/

namespace UniqueGames
section

open scoped BigOperators

noncomputable section

/-- Fourier coefficients of the real long-code noise operator. -/
theorem longCodeFourierCoeffReal_noise_eq
    {q R : ℕ} [NeZero q] (ρ : ℝ) (h : LongCodeRealFunc q R)
    (α : LongCodePoint q R) :
    longCodeFourierCoeffReal (q := q) (R := R)
        (longCodeNoise (q := q) (R := R) ρ h) α
      =
    ((ρ : ℂ) ^ longCodeDegree (q := q) α) *
      longCodeFourierCoeffReal (q := q) (R := R) h α := by
  unfold longCodeFourierCoeffReal
  rw [← longCodeNoiseC_complexify_eq (q := q) (R := R) ρ h]
  rw [longCodeNoiseC_fourierCoeff_eq]

/-- Squared norm of a real noise eigenvalue. -/
theorem complex_normSq_real_pow
    (ρ : ℝ) (n : ℕ) :
    Complex.normSq ((ρ : ℂ) ^ n) = ρ ^ (2 * n) := by
  rw [← Complex.ofReal_pow]
  rw [Complex.normSq_ofReal]
  rw [← pow_two]
  rw [← pow_mul]
  congr 1
  omega

/-- Exact nonconstant Fourier-mass formula for the variance after smoothing. -/
theorem longCodeVariance_noise_eq_weighted_nonzero_fourierMass
    {q R : ℕ} [NeZero q] (ρ : ℝ) (h : LongCodeRealFunc q R) :
    longCodeVariance (longCodeNoise (q := q) (R := R) ρ h)
      =
    Finset.sum
      (Finset.univ.filter fun α : LongCodePoint q R => α ≠ 0)
      (fun α =>
        ρ ^ (2 * longCodeDegree (q := q) α) *
          Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α)) := by
  rw [longCodeVariance_eq_sum_nonzero_fourierMass
    (q := q) (R := R) (longCodeNoise (q := q) (R := R) ρ h)]
  refine Finset.sum_congr rfl ?_
  intro α _hα
  rw [longCodeFourierCoeffReal_noise_eq]
  rw [Complex.normSq_mul]
  rw [complex_normSq_real_pow]

/-- The long-code noise operator is a variance contraction for `0 ≤ ρ ≤ 1`. -/
theorem longCodeVariance_noise_le_variance
    {q R : ℕ} [NeZero q] {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (h : LongCodeRealFunc q R) :
    longCodeVariance (longCodeNoise (q := q) (R := R) ρ h)
      ≤ longCodeVariance h := by
  rw [longCodeVariance_noise_eq_weighted_nonzero_fourierMass (q := q) (R := R) ρ h]
  rw [longCodeVariance_eq_sum_nonzero_fourierMass (q := q) (R := R) h]
  refine Finset.sum_le_sum ?_
  intro α _hα
  have hpow :
      ρ ^ (2 * longCodeDegree (q := q) α) ≤ 1 :=
    pow_le_one₀ hρ0 hρ1
  simpa using
    mul_le_mul_of_nonneg_right hpow
      (Complex.normSq_nonneg (longCodeFourierCoeffReal (q := q) (R := R) h α))

/-- Smoothed unit-interval functions still have variance at most one. -/
theorem longCodeVariance_noise_le_one_of_unitInterval
    {q R : ℕ} [NeZero q] {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    {h : LongCodeRealFunc q R}
    (hh0 : ∀ x, 0 ≤ h x) (hh1 : ∀ x, h x ≤ 1) :
    longCodeVariance (longCodeNoise (q := q) (R := R) ρ h) ≤ 1 := by
  exact (longCodeVariance_noise_le_variance (q := q) (R := R) hρ0 hρ1 h).trans
    (longCodeVariance_le_one_of_unitInterval (q := q) (R := R) hh0 hh1)

/--
For a balanced `q`-ary partition (nonnegative fibers `h a` summing to `1` pointwise, each of mean
`1/q`), the variances of the smoothed fibers `T_ρ (h a)` sum to at most `1 - 1/q`.
-/
theorem sum_longCodeVariance_noise_le_one_sub_inv
    {q R : ℕ} [NeZero q] {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    {h : LongCodeValue q → LongCodeRealFunc q R}
    (hnonneg : ∀ a x, 0 ≤ h a x)
    (hsum : ∀ x : LongCodePoint q R, ∑ a : LongCodeValue q, h a x = 1)
    (havg : ∀ a : LongCodeValue q, longCodeMean (h a) = 1 / q) :
    ∑ a : LongCodeValue q,
        longCodeVariance (longCodeNoise (q := q) (R := R) ρ (h a))
      ≤ 1 - 1 / q := by
  calc
    ∑ a : LongCodeValue q,
        longCodeVariance (longCodeNoise (q := q) (R := R) ρ (h a))
        ≤ ∑ a : LongCodeValue q, longCodeVariance (h a) := by
          exact Finset.sum_le_sum fun a _ha =>
            longCodeVariance_noise_le_variance (q := q) (R := R) hρ0 hρ1 (h a)
    _ ≤ 1 - 1 / q :=
          sum_longCodeVariance_le_one_sub_inv
            (q := q) (R := R) hnonneg hsum havg

end

end
end UniqueGames
