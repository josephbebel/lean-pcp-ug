import Invariance.Mossel.Wolff.Convexity

/-!
# The sharp tangent line in Wolff's asymmetric two-point inequality

This formalizes the tangent calculation in the Latała–Oleszkiewicz exercise of Chapter 11 of
O'Donnell's *Analysis of Boolean Functions*.  For `alpha = lambda^(1/p)` and
`beta = (1-lambda)^(1/p)`, the power mean is tangent at
`y = (beta-alpha)/(beta+alpha)` to the affine noisy-square expression whose
slope is `A = 2 (beta^(p-1) - alpha^(p-1)) / (beta - alpha)`.
-/

namespace Invariance.Mossel

open Set

noncomputable section

/-- The root `α = lambda^(1/p)`, so that `α^p = lambda`. -/
def wolffLoAlphaRoot (lambda p : ℝ) : ℝ :=
  lambda ^ (1 / p)

/-- The root `β = (1-lambda)^(1/p)`, so that `β^p = 1 - lambda`. -/
def wolffLoBetaRoot (lambda p : ℝ) : ℝ :=
  (1 - lambda) ^ (1 / p)

/-- The tangency point `y* = (β - α) / (β + α)`, which lies in `(0, 1)` when
`0 < lambda < 1/2`. -/
def wolffLoTangentY (lambda p : ℝ) : ℝ :=
  (wolffLoBetaRoot lambda p - wolffLoAlphaRoot lambda p) /
    (wolffLoBetaRoot lambda p + wolffLoAlphaRoot lambda p)

/-- The slope `A = 2 (β^(p-1) - α^(p-1)) / (β - α)` of the tangent line, as a function of `y²`. -/
def wolffLoTangentA (lambda p : ℝ) : ℝ :=
  2 * (wolffLoBetaRoot lambda p ^ (p - 1) -
      wolffLoAlphaRoot lambda p ^ (p - 1)) /
    (wolffLoBetaRoot lambda p - wolffLoAlphaRoot lambda p)

lemma wolffLoAlphaRoot_rpow
    {lambda p : ℝ} (hlambda : 0 < lambda) (hp : 0 < p) :
    wolffLoAlphaRoot lambda p ^ p = lambda := by
  unfold wolffLoAlphaRoot
  rw [← Real.rpow_mul hlambda.le]
  have hpne : p ≠ 0 := hp.ne'
  rw [show 1 / p * p = 1 by field_simp]
  exact Real.rpow_one lambda

lemma wolffLoBetaRoot_rpow
    {lambda p : ℝ} (hlambda1 : lambda < 1) (hp : 0 < p) :
    wolffLoBetaRoot lambda p ^ p = 1 - lambda := by
  unfold wolffLoBetaRoot
  rw [← Real.rpow_mul (by linarith : 0 ≤ 1 - lambda)]
  have hpne : p ≠ 0 := hp.ne'
  rw [show 1 / p * p = 1 by field_simp]
  exact Real.rpow_one (1 - lambda)

lemma wolffLo_roots_rpow_sum
    {lambda p : ℝ} (hlambda : 0 < lambda) (hlambda1 : lambda < 1)
    (hp : 0 < p) :
    wolffLoAlphaRoot lambda p ^ p + wolffLoBetaRoot lambda p ^ p = 1 := by
  rw [wolffLoAlphaRoot_rpow hlambda hp,
    wolffLoBetaRoot_rpow hlambda1 hp]
  ring

lemma wolffLoAlphaRoot_lt_betaRoot
    {lambda p : ℝ} (hlambda : 0 < lambda) (hhalf : lambda < 1 / 2)
    (hp : 0 < p) :
    wolffLoAlphaRoot lambda p < wolffLoBetaRoot lambda p := by
  unfold wolffLoAlphaRoot wolffLoBetaRoot
  apply Real.rpow_lt_rpow
  · exact hlambda.le
  · linarith
  · exact one_div_pos.mpr hp

lemma wolffLoTangentY_mem_Ioo
    {lambda p : ℝ} (hlambda : 0 < lambda) (hhalf : lambda < 1 / 2)
    (hp : 0 < p) :
    wolffLoTangentY lambda p ∈ Ioo (0 : ℝ) 1 := by
  have halpha0 : 0 < wolffLoAlphaRoot lambda p := by
    unfold wolffLoAlphaRoot
    exact Real.rpow_pos_of_pos hlambda _
  have hbeta0 : 0 < wolffLoBetaRoot lambda p := by
    unfold wolffLoBetaRoot
    exact Real.rpow_pos_of_pos (by linarith) _
  have hlt := wolffLoAlphaRoot_lt_betaRoot hlambda hhalf hp
  unfold wolffLoTangentY
  constructor
  · positivity
  · rw [div_lt_one (by positivity)]
    linarith

lemma sqrt_sq_wolffLoTangentY
    {lambda p : ℝ} (hlambda : 0 < lambda) (hhalf : lambda < 1 / 2)
    (hp : 0 < p) :
    Real.sqrt (wolffLoTangentY lambda p ^ (2 : ℕ)) =
      wolffLoTangentY lambda p := by
  rw [Real.sqrt_sq_eq_abs, abs_of_pos
    (wolffLoTangentY_mem_Ioo hlambda hhalf hp).1]

lemma wolffLoTangentY_one_add
    {lambda p : ℝ} (hlambda : 0 < lambda) (hhalf : lambda < 1 / 2) :
    1 + wolffLoTangentY lambda p =
      2 * wolffLoBetaRoot lambda p /
        (wolffLoBetaRoot lambda p + wolffLoAlphaRoot lambda p) := by
  have halpha0 : 0 < wolffLoAlphaRoot lambda p := by
    unfold wolffLoAlphaRoot
    exact Real.rpow_pos_of_pos hlambda _
  have hbeta0 : 0 < wolffLoBetaRoot lambda p := by
    unfold wolffLoBetaRoot
    exact Real.rpow_pos_of_pos (by linarith) _
  unfold wolffLoTangentY
  field_simp [ne_of_gt (add_pos hbeta0 halpha0)]
  ring

lemma wolffLoTangentY_one_sub
    {lambda p : ℝ} (hlambda : 0 < lambda) (hhalf : lambda < 1 / 2) :
    1 - wolffLoTangentY lambda p =
      2 * wolffLoAlphaRoot lambda p /
        (wolffLoBetaRoot lambda p + wolffLoAlphaRoot lambda p) := by
  have halpha0 : 0 < wolffLoAlphaRoot lambda p := by
    unfold wolffLoAlphaRoot
    exact Real.rpow_pos_of_pos hlambda _
  have hbeta0 : 0 < wolffLoBetaRoot lambda p := by
    unfold wolffLoBetaRoot
    exact Real.rpow_pos_of_pos (by linarith) _
  unfold wolffLoTangentY
  field_simp [ne_of_gt (add_pos hbeta0 halpha0)]
  ring

lemma wolffEvenPowerSum_tangent_value
    {lambda p : ℝ} (hlambda : 0 < lambda) (hhalf : lambda < 1 / 2)
    (hp : 0 < p) :
    wolffEvenPowerSum p (wolffLoTangentY lambda p ^ (2 : ℕ)) =
      (2 / (wolffLoBetaRoot lambda p +
        wolffLoAlphaRoot lambda p)) ^ p := by
  let alpha := wolffLoAlphaRoot lambda p
  let beta := wolffLoBetaRoot lambda p
  let s := beta + alpha
  have halpha0 : 0 < alpha := by
    dsimp [alpha, wolffLoAlphaRoot]
    exact Real.rpow_pos_of_pos hlambda _
  have hbeta0 : 0 < beta := by
    dsimp [beta, wolffLoBetaRoot]
    exact Real.rpow_pos_of_pos (by linarith) _
  have hs0 : 0 < s := add_pos hbeta0 halpha0
  have hrootSum : alpha ^ p + beta ^ p = 1 := by
    dsimp [alpha, beta]
    exact wolffLo_roots_rpow_sum hlambda (by linarith) hp
  unfold wolffEvenPowerSum
  rw [sqrt_sq_wolffLoTangentY hlambda hhalf hp,
    wolffLoTangentY_one_add hlambda hhalf,
    wolffLoTangentY_one_sub hlambda hhalf]
  change (2 * beta / s) ^ p + (2 * alpha / s) ^ p = (2 / s) ^ p
  have hbetaFactor : 2 * beta / s = (2 / s) * beta := by
    field_simp [hs0.ne']
  have halphaFactor : 2 * alpha / s = (2 / s) * alpha := by
    field_simp [hs0.ne']
  rw [hbetaFactor, halphaFactor,
    Real.mul_rpow (by positivity : 0 ≤ 2 / s) hbeta0.le,
    Real.mul_rpow (by positivity : 0 ≤ 2 / s) halpha0.le]
  calc
    (2 / s) ^ p * beta ^ p + (2 / s) ^ p * alpha ^ p =
        (2 / s) ^ p * (alpha ^ p + beta ^ p) := by ring
    _ = (2 / s) ^ p := by rw [hrootSum]; ring

lemma wolffEvenPowerMean_tangent_value
    {lambda p : ℝ} (hlambda : 0 < lambda) (hhalf : lambda < 1 / 2)
    (hp : 0 < p) :
    wolffEvenPowerMean p (wolffLoTangentY lambda p ^ (2 : ℕ)) =
      4 / (wolffLoBetaRoot lambda p +
        wolffLoAlphaRoot lambda p) ^ (2 : ℕ) := by
  let alpha := wolffLoAlphaRoot lambda p
  let beta := wolffLoBetaRoot lambda p
  let s := beta + alpha
  have halpha0 : 0 < alpha := by
    dsimp [alpha, wolffLoAlphaRoot]
    exact Real.rpow_pos_of_pos hlambda _
  have hbeta0 : 0 < beta := by
    dsimp [beta, wolffLoBetaRoot]
    exact Real.rpow_pos_of_pos (by linarith) _
  have hs0 : 0 < s := add_pos hbeta0 halpha0
  have hrootSum : alpha ^ p + beta ^ p = 1 := by
    dsimp [alpha, beta]
    exact wolffLo_roots_rpow_sum hlambda (by linarith) hp
  have hpowerSum :
      (1 + wolffLoTangentY lambda p) ^ p +
          (1 - wolffLoTangentY lambda p) ^ p =
        (2 / s) ^ p := by
    rw [wolffLoTangentY_one_add hlambda hhalf,
      wolffLoTangentY_one_sub hlambda hhalf]
    change (2 * beta / s) ^ p + (2 * alpha / s) ^ p = (2 / s) ^ p
    have hbetaFactor : 2 * beta / s = (2 / s) * beta := by
      field_simp [hs0.ne']
    have halphaFactor : 2 * alpha / s = (2 / s) * alpha := by
      field_simp [hs0.ne']
    rw [hbetaFactor, halphaFactor,
      Real.mul_rpow (by positivity : 0 ≤ 2 / s) hbeta0.le,
      Real.mul_rpow (by positivity : 0 ≤ 2 / s) halpha0.le]
    calc
      (2 / s) ^ p * beta ^ p + (2 / s) ^ p * alpha ^ p =
          (2 / s) ^ p * (alpha ^ p + beta ^ p) := by ring
      _ = (2 / s) ^ p := by rw [hrootSum]; ring
  unfold wolffEvenPowerMean wolffEvenPowerSum
  rw [sqrt_sq_wolffLoTangentY hlambda hhalf hp, hpowerSum]
  change ((2 / s) ^ p) ^ (2 / p) = 4 / s ^ (2 : ℕ)
  rw [← Real.rpow_mul (by positivity : 0 ≤ 2 / s)]
  have hpne : p ≠ 0 := hp.ne'
  rw [show p * (2 / p) = 2 by field_simp]
  rw [Real.rpow_two]
  field_simp [hs0.ne']
  ring

lemma wolffEvenPowerMeanDeriv_tangent
    {lambda p : ℝ} (hlambda : 0 < lambda) (hhalf : lambda < 1 / 2)
    (hp : 0 < p) :
    wolffEvenPowerMeanDeriv p (wolffLoTangentY lambda p ^ (2 : ℕ)) =
      wolffLoTangentA lambda p := by
  let alpha := wolffLoAlphaRoot lambda p
  let beta := wolffLoBetaRoot lambda p
  let s := beta + alpha
  let y := wolffLoTangentY lambda p
  have halpha0 : 0 < alpha := by
    dsimp [alpha, wolffLoAlphaRoot]
    exact Real.rpow_pos_of_pos hlambda _
  have hbeta0 : 0 < beta := by
    dsimp [beta, wolffLoBetaRoot]
    exact Real.rpow_pos_of_pos (by linarith) _
  have hs0 : 0 < s := add_pos hbeta0 halpha0
  have hab : alpha < beta := by
    dsimp [alpha, beta]
    exact wolffLoAlphaRoot_lt_betaRoot hlambda hhalf hp
  have hy0 : 0 < y := by
    dsimp [y]
    exact (wolffLoTangentY_mem_Ioo hlambda hhalf hp).1
  have hbase0 : 0 < 2 / s := by positivity
  have hsum : wolffEvenPowerSum p (y ^ (2 : ℕ)) = (2 / s) ^ p := by
    dsimp [y, s, alpha, beta]
    exact wolffEvenPowerSum_tangent_value hlambda hhalf hp
  have hsumPower :
      wolffEvenPowerSum p (y ^ (2 : ℕ)) ^ (2 / p - 1) =
        (2 / s) ^ (2 - p) := by
    rw [hsum, ← Real.rpow_mul hbase0.le]
    congr 1
    field_simp [hp.ne']
  have hdiff :
      (1 + y) ^ (p - 1) - (1 - y) ^ (p - 1) =
        (2 / s) ^ (p - 1) *
          (beta ^ (p - 1) - alpha ^ (p - 1)) := by
    dsimp [y]
    rw [wolffLoTangentY_one_add hlambda hhalf,
      wolffLoTangentY_one_sub hlambda hhalf]
    change (2 * beta / s) ^ (p - 1) - (2 * alpha / s) ^ (p - 1) = _
    have hbetaFactor : 2 * beta / s = (2 / s) * beta := by
      field_simp [hs0.ne']
    have halphaFactor : 2 * alpha / s = (2 / s) * alpha := by
      field_simp [hs0.ne']
    rw [hbetaFactor, halphaFactor,
      Real.mul_rpow hbase0.le hbeta0.le,
      Real.mul_rpow hbase0.le halpha0.le]
    ring
  have hpowerProduct :
      (2 / s) ^ (2 - p) * (2 / s) ^ (p - 1) = 2 / s := by
    rw [← Real.rpow_add hbase0]
    rw [show 2 - p + (p - 1) = 1 by ring, Real.rpow_one]
  have hyEq : y = (beta - alpha) / s := by rfl
  unfold wolffEvenPowerMeanDeriv wolffEvenPowerSumDeriv wolffLoTangentA
  change
    (2 / p) * wolffEvenPowerSum p (y ^ (2 : ℕ)) ^ (2 / p - 1) *
        (p / (2 * Real.sqrt (y ^ (2 : ℕ))) *
          ((1 + Real.sqrt (y ^ (2 : ℕ))) ^ (p - 1) -
            (1 - Real.sqrt (y ^ (2 : ℕ))) ^ (p - 1))) =
      2 * (beta ^ (p - 1) - alpha ^ (p - 1)) / (beta - alpha)
  rw [Real.sqrt_sq_eq_abs, abs_of_pos hy0, hsumPower, hdiff]
  calc
    (2 / p) * (2 / s) ^ (2 - p) *
          (p / (2 * y) *
            ((2 / s) ^ (p - 1) *
              (beta ^ (p - 1) - alpha ^ (p - 1)))) =
        (2 / p) * (p / (2 * y)) *
          (((2 / s) ^ (2 - p) * (2 / s) ^ (p - 1)) *
            (beta ^ (p - 1) - alpha ^ (p - 1))) := by ring
    _ = (2 / p) * (p / (2 * y)) *
          ((2 / s) * (beta ^ (p - 1) - alpha ^ (p - 1))) := by
      rw [hpowerProduct]
    _ = 2 * (beta ^ (p - 1) - alpha ^ (p - 1)) / (beta - alpha) := by
      rw [hyEq]
      field_simp [hp.ne', hs0.ne', ne_of_gt (sub_pos.mpr hab)]

/-- The tangent-line bound: for `0 < lambda < 1/2`, `1 ≤ p ≤ 2` and `0 ≤ y < 1`,
`4 / (β + α)² + A (y² - y*²) ≤ ((1+y)^p + (1-y)^p)^(2/p)`. This is convexity of
`z ↦ ((1+√z)^p + (1-√z)^p)^(2/p)` on `[0, 1)` applied at the tangency point `z = y*²`. -/
lemma wolffLo_tangent_bound
    {lambda p y : ℝ} (hlambda : 0 < lambda) (hhalf : lambda < 1 / 2)
    (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hy0 : 0 ≤ y) (hy1 : y < 1) :
    4 / (wolffLoBetaRoot lambda p + wolffLoAlphaRoot lambda p) ^ (2 : ℕ) +
        wolffLoTangentA lambda p *
          (y ^ (2 : ℕ) - wolffLoTangentY lambda p ^ (2 : ℕ)) ≤
      ((1 + y) ^ p + (1 - y) ^ p) ^ (2 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  have hySq : y ^ (2 : ℕ) ∈ Ico (0 : ℝ) 1 := by
    constructor
    · positivity
    · nlinarith [sq_nonneg (1 - y)]
  have hyStar := wolffLoTangentY_mem_Ioo hlambda hhalf hp0
  have hyStarSq : wolffLoTangentY lambda p ^ (2 : ℕ) ∈ Ioo (0 : ℝ) 1 := by
    constructor
    · exact sq_pos_of_pos hyStar.1
    · have hyStarPos := hyStar.1
      have hyStarLt := hyStar.2
      nlinarith [sq_nonneg (1 - wolffLoTangentY lambda p)]
  have htangent := wolffEvenPowerMean_tangent_le hp1 hp2 hySq hyStarSq
  rw [wolffEvenPowerMean_tangent_value hlambda hhalf hp0,
    wolffEvenPowerMeanDeriv_tangent hlambda hhalf hp0] at htangent
  unfold wolffEvenPowerMean wolffEvenPowerSum at htangent
  rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hy0] at htangent
  exact htangent

end

end Invariance.Mossel
