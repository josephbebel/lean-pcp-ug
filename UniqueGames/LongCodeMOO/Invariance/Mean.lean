import UniqueGames.LongCodeMOO.Invariance.Assembly

/-!
# Mean preservation for the primitive invariance witness

The smoothed low-degree truncation `longCodeSmoothedLowDegreePart γ d h` has the same mean as
`h`, because noise and low-degree projection both fix the constant Fourier coefficient.
Applying the primitive comparison to the test function `Ψ(t) = t` (third derivative `0`) then
shows that every primitive witness has Gaussian mean exactly `longCodeMean h`, which gives the
mean law `MooUniformQaryPrimitiveMeanLaw` with no extra hypothesis.
-/

namespace UniqueGames
section
open Boolean

open scoped BigOperators

noncomputable section

lemma real_mul_natCast_pow_inv_eq_natCast_pow_mul_sq_inv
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

lemma complex_natCast_pow_re (q R : ℕ) :
    (((q : ℂ) ^ R).re) = (q : ℝ) ^ R := by
  induction R with
  | zero =>
      simp
  | succ R ih =>
      simp [pow_succ, ih, mul_comm]

lemma complex_natCast_pow_im (q R : ℕ) :
    (((q : ℂ) ^ R).im) = 0 := by
  induction R with
  | zero =>
      simp
  | succ R ih =>
      simp [pow_succ, ih, mul_comm]

/-- The mean of the real part of a complex long-code function is the real part of its Fourier
coefficient at `0`. -/
theorem longCodeMean_re_eq_re_longCodeFourierCoeff_zero
    {q R : ℕ} [NeZero q] (h : LongCodeComplexFunc q R) :
    longCodeMean (fun x : LongCodePoint q R => Complex.re (h x)) =
      Complex.re (longCodeFourierCoeff (q := q) (R := R) h 0) := by
  unfold longCodeMean longCodeFourierCoeff Probability.avg
  simp [longCodeChar, stdLinearAddCharPi, div_eq_mul_inv]
  rw [complex_natCast_pow_re q R, complex_natCast_pow_im q R]
  rw [real_mul_natCast_pow_inv_eq_natCast_pow_mul_sq_inv]
  ring

/-- The smoothed low-degree part of `h` has the same mean as `h`. -/
theorem longCodeMean_smoothedLowDegreePart_eq_mean
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R) :
    longCodeMean (longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h) = longCodeMean h := by
  calc
    longCodeMean (longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h)
      =
    Complex.re
      (longCodeFourierCoeff (q := q) (R := R)
        (longCodeNoiseC (q := q) (R := R) (1 - γ)
          (longCodeLowDegreePartC (q := q) (R := R) d (longCodeComplexify h))) 0) := by
          exact longCodeMean_re_eq_re_longCodeFourierCoeff_zero
            (q := q) (R := R)
            (h := longCodeNoiseC (q := q) (R := R) (1 - γ)
              (longCodeLowDegreePartC (q := q) (R := R) d (longCodeComplexify h)))
    _ = Complex.re (longCodeFourierCoeffReal (q := q) (R := R) h 0) := by
          rw [longCodeNoiseC_fourierCoeff_eq (q := q) (R := R) (1 - γ)]
          simp [longCodeFourierCoeff_lowDegreePartC, longCodeDegree, longCodeSupport,
            longCodeFourierCoeffReal]
    _ = longCodeMean h := by
          simpa using (longCodeMean_re_eq_re_longCodeFourierCoeff_zero
            (q := q) (R := R) (h := longCodeComplexify h)).symm

lemma mooUniformThirdDerivBound_id_zero :
    MooUniformThirdDerivBound (fun t : ℝ => t) 0 := by
  constructor
  · change ContDiff ℝ 3 id
    exact contDiff_id
  · intro t
    change |iteratedDeriv 3 id t| ≤ 0
    simpa using congrArg abs (iteratedDeriv_id (n := 3) (x := t))

/-- The mean law holds for every `q`: a primitive witness has Gaussian mean exactly `1 / q`. -/
theorem mooUniformQaryPrimitiveMeanLaw_of_primitive
    {q : ℕ} [NeZero q] :
    MooUniformQaryPrimitiveMeanLaw q := by
  intro γ d τ hγ0 hγ1 hτ0 hτ1 R _ h hh0 hh1 hmean hinf W hW
  have htest := hW (fun t : ℝ => t) 0 mooUniformThirdDerivBound_id_zero
  have hzero : mooUniformQaryPaperTestError q d τ 0 = 0 := by
    unfold mooUniformQaryPaperTestError mooUniformQaryPaperScalarError
    ring
  rw [hzero] at htest
  have hdiff :
      Probability.avg (fun x : LongCodePoint q R => longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h x) -
        gaussianMean W.n W.s = 0 := by
    apply abs_eq_zero.mp
    linarith [abs_nonneg
      (Probability.avg (fun x : LongCodePoint q R => longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h x) -
        gaussianMean W.n W.s), htest]
  have hsMean : gaussianMean W.n W.s =
      longCodeMean (longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h) := by
    exact (sub_eq_zero.mp hdiff).symm
  rw [longCodeMean_smoothedLowDegreePart_eq_mean (q := q) (R := R) γ d h, hmean] at hsMean
  have hdist : |gaussianMean W.n W.s - 1 / q| = 0 := by
    rw [hsMean]
    simp
  rw [hdist]
  have hnonneg : 0 ≤ mooUniformQaryPaperScalarError q d τ := by
    unfold mooUniformQaryPaperScalarError
    positivity
  simpa using hnonneg

/-- The primitive comparison and the stability law at `ρ` give the invariance bound
`MooUniformQaryThirdDerivInvariancePaperBound q ρ`; the mean law is supplied by
`mooUniformQaryPrimitiveMeanLaw_of_primitive`. -/
theorem mooUniformQaryThirdDerivInvariancePaperBound_of_primitive_and_stability
    {q : ℕ} [NeZero q] (ρ : ℝ)
    (hprim : MooUniformQaryThirdDerivInvariancePrimitive q)
    (hstabLaw : MooUniformQaryPrimitiveStabilityLaw q ρ) :
    MooUniformQaryThirdDerivInvariancePaperBound q ρ := by
  exact mooUniformQaryThirdDerivInvariancePaperBound_of_primitive (q := q) ρ
    hprim (mooUniformQaryPrimitiveMeanLaw_of_primitive (q := q)) hstabLaw

end

end
end UniqueGames
