import UniqueGames.LongCodeMOO.Zeta.TruncationDeterministic

/-!
# The smoothed low-degree truncation preserves the mean

This file proves that `longCodeSmoothedLowDegreePart γ d h`, the smoothed degree-`≤ d` part of a
long-code function, has the same uniform mean as `h`: the mean is the real part of the Fourier
coefficient at `0`, which neither the truncation nor the smoothing changes. The file imports only
`UniqueGames.LongCodeMOO.Zeta.TruncationDeterministic`, where the truncation is defined.
-/

namespace UniqueGames
section
open Boolean

open scoped BigOperators

noncomputable section

lemma real_mul_natCast_pow_inv_eq_natCast_pow_mul_sq_inv_deterministic
    {q R : ℕ} [NeZero q] (A : ℝ) :
    A * (((q : ℝ) ^ R)⁻¹) = (q : ℝ) ^ R * ((((q : ℝ) * q) ^ R)⁻¹) * A := by
  have hq0 : (q : ℝ) ≠ 0 := by
    exact_mod_cast (NeZero.ne q)
  have hpow0 : (q : ℝ) ^ R ≠ 0 := by
    exact pow_ne_zero R hq0
  have hpow20 : (((q : ℝ) * q) ^ R) ≠ 0 := by
    positivity
  field_simp [hpow0, hpow20]
  ring

lemma complex_natCast_pow_re_deterministic (q R : ℕ) :
    (((q : ℂ) ^ R).re) = (q : ℝ) ^ R := by
  induction R with
  | zero =>
      simp
  | succ R ih =>
      simp [pow_succ, ih, mul_comm]

lemma complex_natCast_pow_im_deterministic (q R : ℕ) :
    (((q : ℂ) ^ R).im) = 0 := by
  induction R with
  | zero =>
      simp
  | succ R ih =>
      simp [pow_succ, ih, mul_comm]

theorem longCodeMean_re_eq_re_longCodeFourierCoeff_zero_deterministic
    {q R : ℕ} [NeZero q] (h : LongCodeComplexFunc q R) :
    longCodeMean (fun x : LongCodePoint q R => Complex.re (h x)) =
      Complex.re (longCodeFourierCoeff (q := q) (R := R) h 0) := by
  unfold longCodeMean longCodeFourierCoeff Probability.avg
  simp [longCodeChar, stdLinearAddCharPi, div_eq_mul_inv]
  rw [complex_natCast_pow_re_deterministic q R, complex_natCast_pow_im_deterministic q R]
  rw [real_mul_natCast_pow_inv_eq_natCast_pow_mul_sq_inv_deterministic]
  ring

/-- The smoothed low-degree truncation preserves the long-code mean. -/
theorem longCodeMean_smoothedLowDegreePart_eq_mean_deterministic
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R) :
    longCodeMean (longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h) = longCodeMean h := by
  calc
    longCodeMean (longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h)
      =
    Complex.re
      (longCodeFourierCoeff (q := q) (R := R)
        (longCodeNoiseC (q := q) (R := R) (1 - γ)
          (longCodeLowDegreePartC (q := q) (R := R) d (longCodeComplexify h))) 0) := by
          exact longCodeMean_re_eq_re_longCodeFourierCoeff_zero_deterministic
            (q := q) (R := R)
            (h := longCodeNoiseC (q := q) (R := R) (1 - γ)
              (longCodeLowDegreePartC (q := q) (R := R) d (longCodeComplexify h)))
    _ = Complex.re (longCodeFourierCoeffReal (q := q) (R := R) h 0) := by
          rw [longCodeNoiseC_fourierCoeff_eq (q := q) (R := R) (1 - γ)]
          simp [longCodeFourierCoeff_lowDegreePartC, longCodeDegree, longCodeSupport,
            longCodeFourierCoeffReal]
    _ = longCodeMean h := by
          have hzero := congrArg Complex.re
            (longCodeFourierCoeffReal_zero_eq_mean (q := q) (R := R) h)
          simpa using hzero

end

end
end UniqueGames
