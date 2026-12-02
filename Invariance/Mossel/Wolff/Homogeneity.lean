import Invariance.Mossel.Wolff.NoisySquare

/-!
# Removing the normalization in Wolff's two-point inequality

This is the homogeneity step in the Latała–Oleszkiewicz exercise of Chapter 11 of O'Donnell's
*Analysis of Boolean Functions*.  Every
nonnegative two-atom function is written in the paper's normalized form with
scale `c` and parameter `y ∈ [-1,1]`; the closed normalized contraction then
gives the sharp unnormalized inequality.
-/

namespace Invariance.Mossel

open Set

noncomputable section

lemma wolffLo_nonnegative_parameterization
    {lambda p u v : ℝ} (hlambda : 0 < lambda) (hlambda1 : lambda < 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ∃ c y : ℝ, 0 ≤ c ∧ y ∈ Icc (-1 : ℝ) 1 ∧
      u = c * ((1 + y) / wolffLoAlphaRoot lambda p) ∧
      v = c * ((1 - y) / wolffLoBetaRoot lambda p) := by
  let alpha := wolffLoAlphaRoot lambda p
  let beta := wolffLoBetaRoot lambda p
  have halpha : 0 < alpha := by
    dsimp [alpha, wolffLoAlphaRoot]
    exact Real.rpow_pos_of_pos hlambda _
  have hbeta : 0 < beta := by
    dsimp [beta, wolffLoBetaRoot]
    exact Real.rpow_pos_of_pos (by linarith) _
  by_cases hs : alpha * u + beta * v = 0
  · have hau : alpha * u = 0 := by
      have hau0 : 0 ≤ alpha * u := mul_nonneg halpha.le hu
      have hbv0 : 0 ≤ beta * v := mul_nonneg hbeta.le hv
      linarith
    have hbv : beta * v = 0 := by linarith
    have hu0 : u = 0 := (mul_eq_zero.mp hau).resolve_left halpha.ne'
    have hv0 : v = 0 := (mul_eq_zero.mp hbv).resolve_left hbeta.ne'
    refine ⟨0, 0, le_rfl, by constructor <;> norm_num, ?_, ?_⟩
    · rw [hu0]
      ring
    · rw [hv0]
      ring
  · have hs0 : 0 < alpha * u + beta * v := by
      exact lt_of_le_of_ne
        (add_nonneg (mul_nonneg halpha.le hu) (mul_nonneg hbeta.le hv))
        (Ne.symm hs)
    refine ⟨(alpha * u + beta * v) / 2,
      (alpha * u - beta * v) / (alpha * u + beta * v), by positivity, ?_, ?_, ?_⟩
    · constructor
      · rw [le_div_iff₀ hs0]
        linarith [mul_nonneg halpha.le hu]
      · rw [div_le_one hs0]
        linarith [mul_nonneg hbeta.le hv]
    · have hone :
          1 + (alpha * u - beta * v) / (alpha * u + beta * v) =
            (2 * alpha * u) / (alpha * u + beta * v) := by
        field_simp [hs]
        ring
      change u = ((alpha * u + beta * v) / 2) *
        ((1 + (alpha * u - beta * v) / (alpha * u + beta * v)) / alpha)
      rw [hone]
      have hs' : u * alpha + beta * v ≠ 0 := by simpa [mul_comm] using hs
      field_simp [halpha.ne', hs']
    · have hone :
          1 - (alpha * u - beta * v) / (alpha * u + beta * v) =
            (2 * beta * v) / (alpha * u + beta * v) := by
        field_simp [hs]
        ring
      change v = ((alpha * u + beta * v) / 2) *
        ((1 - (alpha * u - beta * v) / (alpha * u + beta * v)) / beta)
      rw [hone]
      have hs' : alpha * u + v * beta ≠ 0 := by simpa [mul_comm] using hs
      field_simp [hbeta.ne', hs']

lemma wolffLo_normalized_pMoment
    {lambda p y : ℝ} (hlambda : 0 < lambda) (hlambda1 : lambda < 1)
    (hp : 0 < p) (hyLower : -1 ≤ y) (hyUpper : y ≤ 1) :
    lambda * ((1 + y) / wolffLoAlphaRoot lambda p) ^ p +
        (1 - lambda) * ((1 - y) / wolffLoBetaRoot lambda p) ^ p =
      (1 + y) ^ p + (1 - y) ^ p := by
  let alpha := wolffLoAlphaRoot lambda p
  let beta := wolffLoBetaRoot lambda p
  have halpha : 0 < alpha := by
    dsimp [alpha, wolffLoAlphaRoot]
    exact Real.rpow_pos_of_pos hlambda _
  have hbeta : 0 < beta := by
    dsimp [beta, wolffLoBetaRoot]
    exact Real.rpow_pos_of_pos (by linarith) _
  have halphaPow : alpha ^ p = lambda := by
    dsimp [alpha]
    exact wolffLoAlphaRoot_rpow hlambda hp
  have hbetaPow : beta ^ p = 1 - lambda := by
    dsimp [beta]
    exact wolffLoBetaRoot_rpow hlambda1 hp
  have hyAdd : 0 ≤ 1 + y := by linarith
  have hySub : 0 ≤ 1 - y := by linarith
  change lambda * ((1 + y) / alpha) ^ p +
      (1 - lambda) * ((1 - y) / beta) ^ p = _
  calc
    lambda * ((1 + y) / alpha) ^ p +
        (1 - lambda) * ((1 - y) / beta) ^ p =
      alpha ^ p * ((1 + y) / alpha) ^ p +
        beta ^ p * ((1 - y) / beta) ^ p := by
      rw [halphaPow, hbetaPow]
    _ = (alpha * ((1 + y) / alpha)) ^ p +
        (beta * ((1 - y) / beta)) ^ p := by
      rw [Real.mul_rpow halpha.le (div_nonneg hyAdd halpha.le),
        Real.mul_rpow hbeta.le (div_nonneg hySub hbeta.le)]
    _ = _ := by
      congr 1 <;> field_simp [halpha.ne', hbeta.ne']

/-- Mean `λ u + (1 - λ) v` of the two-point function with value `u` on an atom of mass `λ` and
value `v` on an atom of mass `1 - λ`. -/
def wolffLoTwoPointMean (lambda u v : ℝ) : ℝ :=
  lambda * u + (1 - lambda) * v

/-- Variance `λ (1 - λ) (v - u)^2` of the two-point function with values `u`, `v` on atoms of
masses `λ`, `1 - λ`. -/
def wolffLoTwoPointDeltaSq (lambda u v : ℝ) : ℝ :=
  lambda * (1 - lambda) * (v - u) ^ (2 : ℕ)

/--
Squared `L²` norm of the noisy two-point function: the squared mean plus `wolffLoRStar λ p` times
the variance, i.e. `‖T_ρ f‖₂²` with `ρ² = r*`.
-/
def wolffLoTwoPointNoisySquare (lambda p u v : ℝ) : ℝ :=
  wolffLoTwoPointMean lambda u v ^ (2 : ℕ) +
    wolffLoRStar lambda p * wolffLoTwoPointDeltaSq lambda u v

/-- The `p`-th moment `λ u^p + (1 - λ) v^p` of the two-point function with values `u`, `v`. -/
def wolffLoTwoPointPMoment (lambda p u v : ℝ) : ℝ :=
  lambda * u ^ p + (1 - lambda) * v ^ p

/--
Wolff's sharp two-point inequality for nonnegative functions: for `0 < λ < 1/2`, `1 ≤ p ≤ 2` and
`u, v ≥ 0`, the noisy square `wolffLoTwoPointNoisySquare λ p u v` is at most
`(λ u^p + (1 - λ) v^p)^(2/p)`. The proof writes `(u, v)` in normalized form with a scale `c` and
applies the normalized inequality.
-/
lemma wolffLo_nonnegative_contraction
    {lambda p u v : ℝ} (hlambda : 0 < lambda) (hhalf : lambda < 1 / 2)
    (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    wolffLoTwoPointNoisySquare lambda p u v ≤
      wolffLoTwoPointPMoment lambda p u v ^ (2 / p) := by
  have hlambda1 : lambda < 1 := by linarith
  obtain ⟨c, y, hc, hy, huEq, hvEq⟩ :=
    wolffLo_nonnegative_parameterization (p := p) hlambda hlambda1 hu hv
  have hmean :
      wolffLoTwoPointMean lambda u v = c * wolffLoNormalizedMean lambda p y := by
    unfold wolffLoTwoPointMean wolffLoNormalizedMean
    rw [huEq, hvEq]
    ring
  have hdelta :
      wolffLoTwoPointDeltaSq lambda u v =
        c ^ (2 : ℕ) * wolffLoNormalizedDeltaSq lambda p y := by
    unfold wolffLoTwoPointDeltaSq wolffLoNormalizedDeltaSq
    rw [huEq, hvEq]
    ring
  have hnoisy :
      wolffLoTwoPointNoisySquare lambda p u v =
        c ^ (2 : ℕ) * wolffLoNormalizedNoisySquare lambda p y := by
    unfold wolffLoTwoPointNoisySquare wolffLoNormalizedNoisySquare
    rw [hmean, hdelta]
    ring
  have hyAdd : 0 ≤ 1 + y := by linarith [hy.1]
  have hySub : 0 ≤ 1 - y := by linarith [hy.2]
  have halphaRoot : 0 ≤ wolffLoAlphaRoot lambda p := by
    unfold wolffLoAlphaRoot
    positivity
  have hbetaRoot : 0 ≤ wolffLoBetaRoot lambda p := by
    unfold wolffLoBetaRoot
    positivity
  have hsmallRatio : 0 ≤ (1 + y) / wolffLoAlphaRoot lambda p :=
    div_nonneg hyAdd halphaRoot
  have hlargeRatio : 0 ≤ (1 - y) / wolffLoBetaRoot lambda p :=
    div_nonneg hySub hbetaRoot
  have hmoment :
      wolffLoTwoPointPMoment lambda p u v =
        c ^ p * ((1 + y) ^ p + (1 - y) ^ p) := by
    unfold wolffLoTwoPointPMoment
    rw [huEq, hvEq,
      Real.mul_rpow hc hsmallRatio,
      Real.mul_rpow hc hlargeRatio]
    rw [← wolffLo_normalized_pMoment hlambda hlambda1
      (zero_lt_one.trans_le hp1) hy.1 hy.2]
    ring
  have hnormalized := wolffLo_normalized_contraction_closed
    hlambda hhalf hp1 hp2 hy.1 hy.2
  have hsumNonneg : 0 ≤ (1 + y) ^ p + (1 - y) ^ p :=
    add_nonneg (Real.rpow_nonneg hyAdd p) (Real.rpow_nonneg hySub p)
  calc
    wolffLoTwoPointNoisySquare lambda p u v =
        c ^ (2 : ℕ) * wolffLoNormalizedNoisySquare lambda p y := hnoisy
    _ ≤ c ^ (2 : ℕ) * (((1 + y) ^ p + (1 - y) ^ p) ^ (2 / p)) :=
      mul_le_mul_of_nonneg_left hnormalized (sq_nonneg c)
    _ = (c ^ p * ((1 + y) ^ p + (1 - y) ^ p)) ^ (2 / p) := by
      rw [Real.mul_rpow (Real.rpow_nonneg hc p) hsumNonneg]
      rw [← Real.rpow_mul hc]
      have hp0 : 0 < p := zero_lt_one.trans_le hp1
      rw [show p * (2 / p) = 2 by field_simp [hp0.ne'], Real.rpow_two]
    _ = wolffLoTwoPointPMoment lambda p u v ^ (2 / p) := by rw [hmoment]

end

end Invariance.Mossel
