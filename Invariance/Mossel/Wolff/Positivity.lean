import Invariance.Mossel.Wolff.Homogeneity

/-!
# Positivity reduction for Wolff's asymmetric two-point inequality

On the two-point space with masses `λ, 1 - λ` (`0 < λ < 1/2`), this file completes the
Latała–Oleszkiewicz two-point inequality `‖T f‖₂² ≤ ‖f‖_p²` for `1 ≤ p ≤ 2`, where `T` is the noise
operator with squared parameter `r*` (`wolffLoRStar`), from the case of nonnegative values
(`wolffLo_nonnegative_contraction`). The parameter is rewritten as a ratio
`(x^(2-p) - x^p) / (1 - x²)` with `x = (λ/(1-λ))^(1/p) ∈ (0,1)`, which gives `0 ≤ r* ≤ 1`. The
noisy square is `r*` times the second moment plus `1 - r*` times the squared mean; replacing
`u, v` by `|u|, |v|` preserves the former and does not decrease the latter, which removes the
nonnegativity assumption (`wolffLo_contraction`).
-/

namespace Invariance.Mossel

open Set

noncomputable section

/-- For `0 < λ < 1/2` and `p > 0`, `r* = (x^(2-p) - x^p) / (1 - x²)` with `x = α/β`, the ratio
of the two-point roots `α = λ^(1/p)`, `β = (1-λ)^(1/p)`. -/
lemma wolffLoRStar_ratio
    {lambda p : ℝ} (hlambda : 0 < lambda) (hhalf : lambda < 1 / 2)
    (hp : 0 < p) :
    wolffLoRStar lambda p =
      let x := wolffLoAlphaRoot lambda p / wolffLoBetaRoot lambda p
      (x ^ (2 - p) - x ^ p) / (1 - x ^ (2 : ℕ)) := by
  let alpha := wolffLoAlphaRoot lambda p
  let beta := wolffLoBetaRoot lambda p
  let x := alpha / beta
  have halpha : 0 < alpha := by
    dsimp [alpha, wolffLoAlphaRoot]
    exact Real.rpow_pos_of_pos hlambda _
  have hbeta : 0 < beta := by
    dsimp [beta, wolffLoBetaRoot]
    exact Real.rpow_pos_of_pos (by linarith) _
  have hx : 0 < x := div_pos halpha hbeta
  have hx1 : x < 1 := by
    rw [div_lt_one hbeta]
    exact wolffLoAlphaRoot_lt_betaRoot hlambda hhalf hp
  have halphaEq : alpha = beta * x := by
    dsimp [x]
    field_simp [hbeta.ne']
  have hbetaPow : beta ^ p * beta ^ (2 - p) = beta ^ (2 : ℝ) := by
    rw [← Real.rpow_add hbeta]
    congr 1
    ring
  unfold wolffLoRStar
  change
    (alpha ^ p * beta ^ (2 - p) - alpha ^ (2 - p) * beta ^ p) /
        (alpha ^ (2 : ℕ) - beta ^ (2 : ℕ)) =
      (x ^ (2 - p) - x ^ p) / (1 - x ^ (2 : ℕ))
  rw [halphaEq,
    Real.mul_rpow hbeta.le hx.le,
    Real.mul_rpow hbeta.le hx.le]
  rw [show (beta * x) ^ (2 : ℕ) = beta ^ (2 : ℕ) * x ^ (2 : ℕ) by ring]
  rw [show beta ^ p * x ^ p * beta ^ (2 - p) =
      beta ^ (2 : ℝ) * x ^ p by rw [← hbetaPow]; ring,
    show beta ^ (2 - p) * x ^ (2 - p) * beta ^ p =
      beta ^ (2 : ℝ) * x ^ (2 - p) by rw [← hbetaPow]; ring,
    Real.rpow_two]
  have hbetaSq : beta ^ (2 : ℕ) ≠ 0 := pow_ne_zero _ hbeta.ne'
  have hdenPos : 0 < 1 - x ^ (2 : ℕ) := by
    nlinarith [mul_pos (sub_pos.mpr hx1) (add_pos hx zero_lt_one)]
  have hxDen : 1 - x ^ (2 : ℕ) ≠ 0 := hdenPos.ne'
  have hxDen' : x ^ (2 : ℕ) - 1 ≠ 0 := by linarith
  rw [show beta ^ (2 : ℕ) * x ^ p - beta ^ (2 : ℕ) * x ^ (2 - p) =
      beta ^ (2 : ℕ) * (x ^ p - x ^ (2 - p)) by ring,
    show beta ^ (2 : ℕ) * x ^ (2 : ℕ) - beta ^ (2 : ℕ) =
      beta ^ (2 : ℕ) * (x ^ (2 : ℕ) - 1) by ring]
  rw [div_eq_div_iff (mul_ne_zero hbetaSq hxDen') hxDen]
  ring

/-- For `0 < λ < 1/2` and `1 ≤ p ≤ 2`, the squared parameter satisfies `0 ≤ r* ≤ 1`. -/
lemma wolffLoRStar_mem_Icc
    {lambda p : ℝ} (hlambda : 0 < lambda) (hhalf : lambda < 1 / 2)
    (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    wolffLoRStar lambda p ∈ Icc (0 : ℝ) 1 := by
  let x := wolffLoAlphaRoot lambda p / wolffLoBetaRoot lambda p
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  have halpha : 0 < wolffLoAlphaRoot lambda p := by
    unfold wolffLoAlphaRoot
    exact Real.rpow_pos_of_pos hlambda _
  have hbeta : 0 < wolffLoBetaRoot lambda p := by
    unfold wolffLoBetaRoot
    exact Real.rpow_pos_of_pos (by linarith) _
  have hx : 0 < x := by
    dsimp [x]
    exact div_pos halpha hbeta
  have hx1 : x < 1 := by
    dsimp [x]
    rw [div_lt_one hbeta]
    exact wolffLoAlphaRoot_lt_betaRoot hlambda hhalf hp0
  have hxp : x ^ p ≤ x ^ (2 - p) :=
    Real.rpow_le_rpow_of_exponent_ge hx hx1.le (by linarith)
  have hxtOne : x ^ (2 - p) ≤ 1 :=
    Real.rpow_le_one hx.le hx1.le (by linarith)
  have hxTwo : x ^ (2 : ℕ) ≤ x ^ p := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge hx hx1.le hp2
  have hden : 0 < 1 - x ^ (2 : ℕ) := by
    nlinarith [sq_nonneg (1 - x)]
  rw [wolffLoRStar_ratio hlambda hhalf hp0]
  dsimp [x]
  constructor
  · exact div_nonneg (sub_nonneg.mpr hxp) hden.le
  · rw [div_le_one hden]
    linarith

/-- The noisy square is `r* E[f²] + (1 - r*) (E f)²`. -/
lemma wolffLoTwoPointNoisySquare_decomposition
    (lambda p u v : ℝ) :
    wolffLoTwoPointNoisySquare lambda p u v =
      wolffLoRStar lambda p *
          (lambda * u ^ (2 : ℕ) + (1 - lambda) * v ^ (2 : ℕ)) +
        (1 - wolffLoRStar lambda p) *
          wolffLoTwoPointMean lambda u v ^ (2 : ℕ) := by
  unfold wolffLoTwoPointNoisySquare wolffLoTwoPointDeltaSq
    wolffLoTwoPointMean
  ring

lemma wolffLoTwoPointMean_abs_le
    {lambda u v : ℝ} (hlambda : 0 ≤ lambda) (hlambda1 : lambda ≤ 1) :
    |wolffLoTwoPointMean lambda u v| ≤
      wolffLoTwoPointMean lambda |u| |v| := by
  unfold wolffLoTwoPointMean
  calc
    |lambda * u + (1 - lambda) * v| ≤
        |lambda * u| + |(1 - lambda) * v| := abs_add_le _ _
    _ = lambda * |u| + (1 - lambda) * |v| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hlambda,
        abs_of_nonneg (sub_nonneg.mpr hlambda1)]

/-- Since `r* ≤ 1`, replacing the values `u, v` by `|u|, |v|` does not decrease the noisy
square. -/
lemma wolffLoTwoPointNoisySquare_abs_le
    {lambda p u v : ℝ} (hlambda : 0 ≤ lambda) (hlambda1 : lambda ≤ 1)
    (hr1 : wolffLoRStar lambda p ≤ 1) :
    wolffLoTwoPointNoisySquare lambda p u v ≤
      wolffLoTwoPointNoisySquare lambda p |u| |v| := by
  have hmean := wolffLoTwoPointMean_abs_le (u := u) (v := v) hlambda hlambda1
  have hmeanAbs : 0 ≤ wolffLoTwoPointMean lambda |u| |v| := by
    unfold wolffLoTwoPointMean
    exact add_nonneg (mul_nonneg hlambda (abs_nonneg u))
      (mul_nonneg (sub_nonneg.mpr hlambda1) (abs_nonneg v))
  have hmeanSq : wolffLoTwoPointMean lambda u v ^ (2 : ℕ) ≤
      wolffLoTwoPointMean lambda |u| |v| ^ (2 : ℕ) := by
    rw [← sq_abs (wolffLoTwoPointMean lambda u v)]
    nlinarith [mul_nonneg
      (sub_nonneg.mpr hmean)
      (add_nonneg (abs_nonneg (wolffLoTwoPointMean lambda u v)) hmeanAbs)]
  rw [wolffLoTwoPointNoisySquare_decomposition,
    wolffLoTwoPointNoisySquare_decomposition]
  simp only [sq_abs]
  exact add_le_add (le_refl _)
    (mul_le_mul_of_nonneg_left hmeanSq (sub_nonneg.mpr hr1))

/-- Latała–Oleszkiewicz two-point inequality: for `0 < λ < 1/2` and `1 ≤ p ≤ 2`, the noisy square
of the two-point function with values `u, v` is at most `(λ |u|^p + (1-λ) |v|^p)^(2/p)`. -/
lemma wolffLo_contraction
    {lambda p u v : ℝ} (hlambda : 0 < lambda) (hhalf : lambda < 1 / 2)
    (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    wolffLoTwoPointNoisySquare lambda p u v ≤
      wolffLoTwoPointPMoment lambda p |u| |v| ^ (2 / p) := by
  have hr := wolffLoRStar_mem_Icc hlambda hhalf hp1 hp2
  exact (wolffLoTwoPointNoisySquare_abs_le hlambda.le (by linarith) hr.2).trans
    (wolffLo_nonnegative_contraction hlambda hhalf hp1 hp2 (abs_nonneg u) (abs_nonneg v))

end

end Invariance.Mossel
