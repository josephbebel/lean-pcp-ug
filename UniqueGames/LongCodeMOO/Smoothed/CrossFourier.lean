import UniqueGames.LongCodeMOO.Core.CrossFourier
import UniqueGames.LongCodeMOO.Coordinates.LowDegreeProjection

/-!
# Fourier identities for a smoothed low-degree pair

This file computes, in the complex Fourier basis, the correlation of the smoothed low-degree
polynomials `T_λ f^{≤ d}` and `T_ρ' T_λ g^{≤ d}` of two long-code functions: it is the
low-degree cross Fourier sum with weight `ρ' λ^2`. With `ρ = ρ' λ^2`, the noisy correlation
`⟪f, T_ρ g⟫` of two `[0, 1]`-valued functions is therefore at most the real part of this smoothed
correlation plus any `ε ≥ ρ^{d+1}` bounding the high-degree tail. This is the reduction to
smoothed low-degree polynomials used before applying the invariance principle to a pair of
functions.
-/

namespace UniqueGames
section

open scoped BigOperators
open scoped ComplexConjugate

noncomputable section

/-- Complex uniform inner product on the long-code cube. -/
def longCodeComplexInner
    {q R : ℕ} [NeZero q]
    (f g : LongCodeComplexFunc q R) : ℂ :=
  ((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
    ∑ x : LongCodePoint q R, f x * conj (g x)

/-- The complex smoothed low-degree long-code polynomial `T_λ f^{≤ d}`. -/
def longCodeSmoothedLowDegreeByScaleC
    {q R : ℕ} [NeZero q] (lam : ℝ) (d : ℕ)
    (h : LongCodeRealFunc q R) : LongCodeComplexFunc q R :=
  longCodeNoiseC (q := q) (R := R) lam
    (longCodeLowDegreePartC (q := q) (R := R) d (longCodeComplexify h))

/-- Parseval in terms of the named complex inner product. -/
theorem longCodeComplexInner_eq_fourierCoeffSum
    {q R : ℕ} [NeZero q]
    (f g : LongCodeComplexFunc q R) :
    longCodeComplexInner (q := q) (R := R) f g
      =
    ∑ α : LongCodePoint q R,
      longCodeFourierCoeff (q := q) (R := R) f α *
        conj (longCodeFourierCoeff (q := q) (R := R) g α) := by
  unfold longCodeComplexInner
  exact longCodeParseval (q := q) (R := R) f g

/-- The Fourier coefficients of `T_λ f^{≤ d}`. -/
theorem longCodeFourierCoeff_smoothedLowDegreeByScaleC
    {q R : ℕ} [NeZero q] (lam : ℝ) (d : ℕ)
    (h : LongCodeRealFunc q R) (β : LongCodePoint q R) :
    longCodeFourierCoeff (q := q) (R := R)
        (longCodeSmoothedLowDegreeByScaleC (q := q) (R := R) lam d h) β
      =
    if longCodeDegree (q := q) β ≤ d then
      ((lam : ℂ) ^ longCodeDegree (q := q) β) *
        longCodeFourierCoeffReal (q := q) (R := R) h β
    else 0 := by
  unfold longCodeSmoothedLowDegreeByScaleC longCodeFourierCoeffReal
  rw [longCodeNoiseC_fourierCoeff_eq]
  rw [longCodeFourierCoeff_lowDegreePartC]
  by_cases hdeg : longCodeDegree (q := q) β ≤ d
  · simp [hdeg]
  · simp [hdeg]

/-- Algebraic weight identity for a smoothed pair followed by `ρ`-noise. -/
theorem complex_smoothing_cross_weight
    (rho lam : ℝ) (k : ℕ) (a b : ℂ) :
    ((lam : ℂ) ^ k * a) *
        conj (((rho : ℂ) ^ k) * ((lam : ℂ) ^ k * b))
      =
    ((rho * lam ^ 2 : ℝ) : ℂ) ^ k * a * conj b := by
  have hpow :
      ((rho * lam ^ 2 : ℝ) : ℂ) ^ k
        =
      (rho : ℂ) ^ k * (lam : ℂ) ^ k * (lam : ℂ) ^ k := by
    have hbase :
        ((rho * lam ^ 2 : ℝ) : ℂ) = (rho : ℂ) * ((lam : ℂ) * (lam : ℂ)) := by
      simp [pow_two]
    rw [hbase, mul_pow, mul_pow]
    ring
  rw [hpow]
  simp [mul_assoc, mul_comm, mul_left_comm]

/--
Cross identity for the smoothed low-degree pair:

`⟪T_lam f^{≤ d}, T_rho T_lam g^{≤ d}⟫` is the low-degree cross Fourier
sum with combined weight `rho * lam^2`.
-/
theorem longCodeComplexInner_smoothedLowDegreeByScaleC_noiseC_eq_lowDegreeCrossWeightedFourierSumC
    {q R : ℕ} [NeZero q] (rho lam : ℝ) (d : ℕ)
    (f g : LongCodeRealFunc q R) :
    longCodeComplexInner (q := q) (R := R)
        (longCodeSmoothedLowDegreeByScaleC (q := q) (R := R) lam d f)
        (longCodeNoiseC (q := q) (R := R) rho
          (longCodeSmoothedLowDegreeByScaleC (q := q) (R := R) lam d g))
      =
    longCodeLowDegreeCrossWeightedFourierSumC (q := q) (R := R)
      (rho * lam ^ 2) d f g := by
  rw [longCodeComplexInner_eq_fourierCoeffSum]
  unfold longCodeLowDegreeCrossWeightedFourierSumC
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl ?_
  intro α _hα
  by_cases hdeg : longCodeDegree (q := q) α ≤ d
  · have hweight :=
      complex_smoothing_cross_weight rho lam (longCodeDegree (q := q) α)
        (longCodeFourierCoeffReal (q := q) (R := R) f α)
        (longCodeFourierCoeffReal (q := q) (R := R) g α)
    simpa [longCodeFourierCoeff_smoothedLowDegreeByScaleC,
      longCodeNoiseC_fourierCoeff_eq, hdeg] using hweight
  · simp [longCodeFourierCoeff_smoothedLowDegreeByScaleC,
      longCodeNoiseC_fourierCoeff_eq, hdeg]

/--
Reduction of a noisy correlation to the smoothed low-degree polynomials: if
`rho = rhoPrime * lam^2` with `0 ≤ rho ≤ 1` and `rho^(d+1) ≤ ε`, then for `[0, 1]`-valued `f` and
`g`, `⟪f, T_rho g⟫` is at most the real part of
`⟪T_lam f^{≤ d}, T_rhoPrime T_lam g^{≤ d}⟫` plus `ε`.
-/
theorem longCodeInner_le_re_complexInner_smoothedLowDegreeByScaleC_noiseC_add_eps
    {q R : ℕ} [NeZero q] {rho rhoPrime lam ε : ℝ}
    (hrho : rho = rhoPrime * lam ^ 2)
    (hrho0 : 0 ≤ rho) (hrho1 : rho ≤ 1)
    {d : ℕ} (htail : rho ^ (d + 1) ≤ ε)
    {f g : LongCodeRealFunc q R}
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1) :
    longCodeInner (q := q) (R := R) f
        (longCodeNoise (q := q) (R := R) rho g)
      ≤
    (longCodeComplexInner (q := q) (R := R)
        (longCodeSmoothedLowDegreeByScaleC (q := q) (R := R) lam d f)
        (longCodeNoiseC (q := q) (R := R) rhoPrime
          (longCodeSmoothedLowDegreeByScaleC (q := q) (R := R) lam d g))).re
      + ε := by
  have htrunc :=
    longCodeInner_le_re_lowDegreeCrossWeightedFourierSumC_add_eps_of_unitInterval
      (q := q) (R := R) (ρ := rho) (ε := ε)
      hrho0 hrho1 htail hf0 hf1 hg0 hg1
  have hrepr :
      (longCodeLowDegreeCrossWeightedFourierSumC (q := q) (R := R) rho d f g).re
        =
      (longCodeComplexInner (q := q) (R := R)
          (longCodeSmoothedLowDegreeByScaleC (q := q) (R := R) lam d f)
          (longCodeNoiseC (q := q) (R := R) rhoPrime
            (longCodeSmoothedLowDegreeByScaleC (q := q) (R := R) lam d g))).re := by
    rw [hrho]
    rw [longCodeComplexInner_smoothedLowDegreeByScaleC_noiseC_eq_lowDegreeCrossWeightedFourierSumC]
  rw [hrepr] at htrunc
  exact htrunc

end

end
end UniqueGames
