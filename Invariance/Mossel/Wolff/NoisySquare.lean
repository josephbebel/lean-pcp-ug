import Invariance.Mossel.Wolff.Tangent

/-!
# The exact noisy-square identity in Wolff's asymmetric two-point inequality

This formalizes the quadratic calculation in the Latała–Oleszkiewicz exercise of Chapter 11 of
O'Donnell's *Analysis of Boolean Functions*.
For the normalized two-atom function, Wolff's sharp squared noise parameter
kills the linear term and makes the weighted noisy `L^2` square exactly the
tangent line proved in `Invariance.Mossel.Wolff.Tangent`.
-/

namespace Invariance.Mossel

open Set

noncomputable section

/-- The polynomial identity behind the noisy-square calculation: after the substitution
`r = (alphaP² - betaP²) / (alpha² - beta²)` the noisy `L^2` square is affine in `y²`, with the
constant and slope displayed on the right. -/
lemma wolffLo_quadratic_cancellation
    {alpha beta alphaP betaP y : ℝ}
    (hab : alpha ≠ beta) (habSum : beta + alpha ≠ 0) :
    ((alphaP + betaP) + (alphaP - betaP) * y) ^ (2 : ℕ) +
        ((alphaP ^ (2 : ℕ) - betaP ^ (2 : ℕ)) /
          (alpha ^ (2 : ℕ) - beta ^ (2 : ℕ))) *
          ((alpha - beta) - (alpha + beta) * y) ^ (2 : ℕ) =
      4 * (alpha * alphaP + beta * betaP) ^ (2 : ℕ) /
          (beta + alpha) ^ (2 : ℕ) +
        (2 * (betaP - alphaP) * (alpha * alphaP + beta * betaP) /
          (beta - alpha)) *
          (y ^ (2 : ℕ) - ((beta - alpha) / (beta + alpha)) ^ (2 : ℕ)) := by
  have hba : beta - alpha ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  have hsum' : alpha + beta ≠ 0 := by simpa [add_comm] using habSum
  have hsq : alpha ^ (2 : ℕ) - beta ^ (2 : ℕ) ≠ 0 := by
    rw [show alpha ^ (2 : ℕ) - beta ^ (2 : ℕ) =
      (alpha - beta) * (alpha + beta) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr hab) hsum'
  field_simp [hab, hba, habSum, hsq]
  ring

/-- Wolff's sharp squared noise parameter `r* = (α^p β^(2-p) - α^(2-p) β^p) / (α² - β²)` for the
two-point space with masses `lambda, 1 - lambda`, where `α = lambda^(1/p)` and
`β = (1-lambda)^(1/p)`. -/
def wolffLoRStar (lambda p : ℝ) : ℝ :=
  (wolffLoAlphaRoot lambda p ^ p * wolffLoBetaRoot lambda p ^ (2 - p) -
      wolffLoAlphaRoot lambda p ^ (2 - p) * wolffLoBetaRoot lambda p ^ p) /
    (wolffLoAlphaRoot lambda p ^ (2 : ℕ) -
      wolffLoBetaRoot lambda p ^ (2 : ℕ))

/-- The mean of the normalized two-atom function taking the value `(1+y)/α` with probability
`lambda` and `(1-y)/β` with probability `1 - lambda`. -/
def wolffLoNormalizedMean (lambda p y : ℝ) : ℝ :=
  lambda * ((1 + y) / wolffLoAlphaRoot lambda p) +
    (1 - lambda) * ((1 - y) / wolffLoBetaRoot lambda p)

/-- The variance `lambda (1-lambda) (f₀ - f₁)²` of the normalized two-atom function of
`wolffLoNormalizedMean`. -/
def wolffLoNormalizedDeltaSq (lambda p y : ℝ) : ℝ :=
  lambda * (1 - lambda) *
    (((1 - y) / wolffLoBetaRoot lambda p -
      (1 + y) / wolffLoAlphaRoot lambda p) ^ (2 : ℕ))

/-- The squared `L^2` norm of the noisy normalized two-atom function, `(E f)² + r* Var f`, where
`r* = wolffLoRStar lambda p` is the squared noise parameter. -/
def wolffLoNormalizedNoisySquare (lambda p y : ℝ) : ℝ :=
  wolffLoNormalizedMean lambda p y ^ (2 : ℕ) +
    wolffLoRStar lambda p * wolffLoNormalizedDeltaSq lambda p y

lemma wolffLo_rpow_div_self
    {x p : ℝ} (hx : 0 < x) : x ^ p / x = x ^ (p - 1) := by
  have hpow : x ^ p = x ^ (p - 1) * x := by
    calc
      x ^ p = x ^ ((p - 1) + 1) := by ring_nf
      _ = x ^ (p - 1) * x ^ (1 : ℝ) := Real.rpow_add hx _ _
      _ = x ^ (p - 1) * x := by rw [Real.rpow_one]
  rw [hpow]
  field_simp [hx.ne']

lemma wolffLo_rpow_complement_mul
    {x p : ℝ} (hx : 0 < x) : x ^ (2 - p) * x ^ (p - 1) = x := by
  calc
    x ^ (2 - p) * x ^ (p - 1) = x ^ ((2 - p) + (p - 1)) :=
      (Real.rpow_add hx _ _).symm
    _ = x ^ (1 : ℝ) := by ring_nf
    _ = x := Real.rpow_one x

lemma wolffLo_rstar_weight_factor
    {alpha beta alphaP betaP alphaC betaC p : ℝ}
    (halpha : 0 < alpha) (hbeta : 0 < beta)
    (halphaP : alphaP = alpha ^ (p - 1))
    (hbetaP : betaP = beta ^ (p - 1))
    (halphaC : alphaC = alpha ^ (2 - p))
    (hbetaC : betaC = beta ^ (2 - p)) :
    ((alpha ^ p * betaC - alphaC * beta ^ p) /
        (alpha ^ (2 : ℕ) - beta ^ (2 : ℕ))) *
        ((alpha ^ p * beta ^ p) /
          (alpha ^ (2 : ℕ) * beta ^ (2 : ℕ))) =
      (alphaP ^ (2 : ℕ) - betaP ^ (2 : ℕ)) /
        (alpha ^ (2 : ℕ) - beta ^ (2 : ℕ)) := by
  have halphaPow : alpha ^ p = alpha * alphaP := by
    rw [halphaP, mul_comm]
    symm
    calc
      alpha ^ (p - 1) * alpha = alpha ^ (p - 1) * alpha ^ (1 : ℝ) := by
        rw [Real.rpow_one]
      _ = alpha ^ ((p - 1) + 1) := (Real.rpow_add halpha _ _).symm
      _ = alpha ^ p := by ring_nf
  have hbetaPow : beta ^ p = beta * betaP := by
    rw [hbetaP, mul_comm]
    symm
    calc
      beta ^ (p - 1) * beta = beta ^ (p - 1) * beta ^ (1 : ℝ) := by
        rw [Real.rpow_one]
      _ = beta ^ ((p - 1) + 1) := (Real.rpow_add hbeta _ _).symm
      _ = beta ^ p := by ring_nf
  have halphaComp : alphaC * alphaP = alpha := by
    rw [halphaC, halphaP]
    exact wolffLo_rpow_complement_mul halpha
  have hbetaComp : betaC * betaP = beta := by
    rw [hbetaC, hbetaP]
    exact wolffLo_rpow_complement_mul hbeta
  rw [halphaPow, hbetaPow]
  by_cases hab : alpha = beta
  · have hP : alphaP = betaP := by rw [halphaP, hbetaP, hab]
    have hC : alphaC = betaC := by rw [halphaC, hbetaC, hab]
    rw [hab, hP, hC]
    ring
  have hsum : alpha + beta ≠ 0 := ne_of_gt (add_pos halpha hbeta)
  have hsq : alpha ^ (2 : ℕ) - beta ^ (2 : ℕ) ≠ 0 := by
    rw [show alpha ^ (2 : ℕ) - beta ^ (2 : ℕ) =
      (alpha - beta) * (alpha + beta) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr hab) hsum
  field_simp [halpha.ne', hbeta.ne', hsq]
  rw [← halphaComp, ← hbetaComp]
  ring

lemma wolffLoNormalizedMean_eq
    {lambda p y : ℝ} (hlambda : 0 < lambda) (hlambda1 : lambda < 1)
    (hp : 0 < p) :
    wolffLoNormalizedMean lambda p y =
      (wolffLoAlphaRoot lambda p ^ (p - 1) +
          wolffLoBetaRoot lambda p ^ (p - 1)) +
        (wolffLoAlphaRoot lambda p ^ (p - 1) -
          wolffLoBetaRoot lambda p ^ (p - 1)) * y := by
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
  unfold wolffLoNormalizedMean
  change lambda * ((1 + y) / alpha) + (1 - lambda) * ((1 - y) / beta) =
    (alpha ^ (p - 1) + beta ^ (p - 1)) +
      (alpha ^ (p - 1) - beta ^ (p - 1)) * y
  calc
    lambda * ((1 + y) / alpha) + (1 - lambda) * ((1 - y) / beta) =
        alpha ^ p * ((1 + y) / alpha) + beta ^ p * ((1 - y) / beta) := by
      rw [halphaPow, hbetaPow]
    _ = (alpha ^ p / alpha) * (1 + y) +
        (beta ^ p / beta) * (1 - y) := by ring
    _ = _ := by
      rw [wolffLo_rpow_div_self halpha, wolffLo_rpow_div_self hbeta]
      ring

lemma wolffLoNormalizedDeltaSq_eq
    {lambda p y : ℝ} (hlambda : 0 < lambda) (hlambda1 : lambda < 1)
    (hp : 0 < p) :
    wolffLoNormalizedDeltaSq lambda p y =
      (wolffLoAlphaRoot lambda p ^ p * wolffLoBetaRoot lambda p ^ p) /
          (wolffLoAlphaRoot lambda p ^ (2 : ℕ) *
            wolffLoBetaRoot lambda p ^ (2 : ℕ)) *
        ((wolffLoAlphaRoot lambda p - wolffLoBetaRoot lambda p) -
          (wolffLoAlphaRoot lambda p + wolffLoBetaRoot lambda p) * y) ^
            (2 : ℕ) := by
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
  unfold wolffLoNormalizedDeltaSq
  change lambda * (1 - lambda) * (((1 - y) / beta - (1 + y) / alpha) ^
    (2 : ℕ)) =
      (alpha ^ p * beta ^ p) / (alpha ^ (2 : ℕ) * beta ^ (2 : ℕ)) *
        ((alpha - beta) - (alpha + beta) * y) ^ (2 : ℕ)
  calc
    lambda * (1 - lambda) * (((1 - y) / beta - (1 + y) / alpha) ^
        (2 : ℕ)) =
      alpha ^ p * beta ^ p * (((1 - y) / beta - (1 + y) / alpha) ^
        (2 : ℕ)) := by rw [halphaPow, hbetaPow]
    _ = _ := by
      field_simp [halpha.ne', hbeta.ne']
      ring

lemma wolffLo_root_shift_sum
    {lambda p : ℝ} (hlambda : 0 < lambda) (hlambda1 : lambda < 1)
    (hp : 0 < p) :
    wolffLoAlphaRoot lambda p * wolffLoAlphaRoot lambda p ^ (p - 1) +
        wolffLoBetaRoot lambda p * wolffLoBetaRoot lambda p ^ (p - 1) = 1 := by
  have halpha : 0 < wolffLoAlphaRoot lambda p := by
    unfold wolffLoAlphaRoot
    exact Real.rpow_pos_of_pos hlambda _
  have hbeta : 0 < wolffLoBetaRoot lambda p := by
    unfold wolffLoBetaRoot
    exact Real.rpow_pos_of_pos (by linarith) _
  rw [show wolffLoAlphaRoot lambda p *
      wolffLoAlphaRoot lambda p ^ (p - 1) =
        wolffLoAlphaRoot lambda p ^ p by
      calc
        wolffLoAlphaRoot lambda p * wolffLoAlphaRoot lambda p ^ (p - 1) =
            wolffLoAlphaRoot lambda p ^ (p - 1) *
              wolffLoAlphaRoot lambda p := by ring
        _ = wolffLoAlphaRoot lambda p ^ (p - 1) *
            wolffLoAlphaRoot lambda p ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = wolffLoAlphaRoot lambda p ^ ((p - 1) + 1) :=
          (Real.rpow_add halpha _ _).symm
        _ = wolffLoAlphaRoot lambda p ^ p := by ring_nf,
    show wolffLoBetaRoot lambda p *
      wolffLoBetaRoot lambda p ^ (p - 1) =
        wolffLoBetaRoot lambda p ^ p by
      calc
        wolffLoBetaRoot lambda p * wolffLoBetaRoot lambda p ^ (p - 1) =
            wolffLoBetaRoot lambda p ^ (p - 1) *
              wolffLoBetaRoot lambda p := by ring
        _ = wolffLoBetaRoot lambda p ^ (p - 1) *
            wolffLoBetaRoot lambda p ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = wolffLoBetaRoot lambda p ^ ((p - 1) + 1) :=
          (Real.rpow_add hbeta _ _).symm
        _ = wolffLoBetaRoot lambda p ^ p := by ring_nf]
  exact wolffLo_roots_rpow_sum hlambda hlambda1 hp

/-- The noisy square of the normalized two-atom function equals the tangent line of
`Invariance.Mossel.wolffLo_tangent_bound`:
`4 / (β + α)² + A (y² - y*²)`. -/
lemma wolffLoNormalizedNoisySquare_eq_tangent
    {lambda p y : ℝ} (hlambda : 0 < lambda) (hhalf : lambda < 1 / 2)
    (hp : 0 < p) :
    wolffLoNormalizedNoisySquare lambda p y =
      4 / (wolffLoBetaRoot lambda p + wolffLoAlphaRoot lambda p) ^ (2 : ℕ) +
        wolffLoTangentA lambda p *
          (y ^ (2 : ℕ) - wolffLoTangentY lambda p ^ (2 : ℕ)) := by
  let alpha := wolffLoAlphaRoot lambda p
  let beta := wolffLoBetaRoot lambda p
  let alphaP := alpha ^ (p - 1)
  let betaP := beta ^ (p - 1)
  have hlambda1 : lambda < 1 := by linarith
  have halpha : 0 < alpha := by
    dsimp [alpha, wolffLoAlphaRoot]
    exact Real.rpow_pos_of_pos hlambda _
  have hbeta : 0 < beta := by
    dsimp [beta, wolffLoBetaRoot]
    exact Real.rpow_pos_of_pos (by linarith) _
  have hab : alpha ≠ beta := ne_of_lt
    (wolffLoAlphaRoot_lt_betaRoot hlambda hhalf hp)
  have habSum : beta + alpha ≠ 0 := ne_of_gt (add_pos hbeta halpha)
  have hsum : alpha * alphaP + beta * betaP = 1 := by
    dsimp [alphaP, betaP, alpha, beta]
    exact wolffLo_root_shift_sum hlambda hlambda1 hp
  have hfactor :
      wolffLoRStar lambda p *
          ((alpha ^ p * beta ^ p) /
            (alpha ^ (2 : ℕ) * beta ^ (2 : ℕ))) =
        (alphaP ^ (2 : ℕ) - betaP ^ (2 : ℕ)) /
          (alpha ^ (2 : ℕ) - beta ^ (2 : ℕ)) := by
    unfold wolffLoRStar
    change
      ((alpha ^ p * beta ^ (2 - p) - alpha ^ (2 - p) * beta ^ p) /
          (alpha ^ (2 : ℕ) - beta ^ (2 : ℕ))) *
          ((alpha ^ p * beta ^ p) /
            (alpha ^ (2 : ℕ) * beta ^ (2 : ℕ))) = _
    exact wolffLo_rstar_weight_factor halpha hbeta rfl rfl rfl rfl
  have hquad := wolffLo_quadratic_cancellation
    (alpha := alpha) (beta := beta) (alphaP := alphaP) (betaP := betaP)
    (y := y) hab habSum
  unfold wolffLoNormalizedNoisySquare
  rw [wolffLoNormalizedMean_eq hlambda hlambda1 hp,
    wolffLoNormalizedDeltaSq_eq hlambda hlambda1 hp]
  change
    ((alphaP + betaP) + (alphaP - betaP) * y) ^ (2 : ℕ) +
        wolffLoRStar lambda p *
          (((alpha ^ p * beta ^ p) /
            (alpha ^ (2 : ℕ) * beta ^ (2 : ℕ))) *
              ((alpha - beta) - (alpha + beta) * y) ^ (2 : ℕ)) = _
  rw [← mul_assoc, hfactor]
  rw [hquad, hsum]
  dsimp [wolffLoTangentA, wolffLoTangentY, alphaP, betaP, alpha, beta]
  ring


lemma wolffLo_normalized_contraction_nonneg
    {lambda p y : ℝ} (hlambda : 0 < lambda) (hhalf : lambda < 1 / 2)
    (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hy0 : 0 ≤ y) (hy1 : y < 1) :
    wolffLoNormalizedNoisySquare lambda p y ≤
      ((1 + y) ^ p + (1 - y) ^ p) ^ (2 / p) := by
  rw [wolffLoNormalizedNoisySquare_eq_tangent hlambda hhalf
    (zero_lt_one.trans_le hp1)]
  exact wolffLo_tangent_bound hlambda hhalf hp1 hp2 hy0 hy1

lemma wolffLoNormalizedNoisySquare_neg
    {lambda p y : ℝ} (hlambda : 0 < lambda) (hhalf : lambda < 1 / 2)
    (hp : 0 < p) :
    wolffLoNormalizedNoisySquare lambda p (-y) =
      wolffLoNormalizedNoisySquare lambda p y := by
  rw [wolffLoNormalizedNoisySquare_eq_tangent hlambda hhalf hp,
    wolffLoNormalizedNoisySquare_eq_tangent hlambda hhalf hp]
  ring

lemma wolffLo_normalized_contraction
    {lambda p y : ℝ} (hlambda : 0 < lambda) (hhalf : lambda < 1 / 2)
    (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hyLower : -1 < y) (hyUpper : y < 1) :
    wolffLoNormalizedNoisySquare lambda p y ≤
      ((1 + y) ^ p + (1 - y) ^ p) ^ (2 / p) := by
  by_cases hy0 : 0 ≤ y
  · exact wolffLo_normalized_contraction_nonneg hlambda hhalf hp1 hp2 hy0 hyUpper
  · have hneg0 : 0 ≤ -y := by linarith
    have hneg1 : -y < 1 := by linarith
    have h := wolffLo_normalized_contraction_nonneg
      hlambda hhalf hp1 hp2 hneg0 hneg1
    rw [wolffLoNormalizedNoisySquare_neg hlambda hhalf
      (zero_lt_one.trans_le hp1)] at h
    convert h using 1
    ring_nf


/-- The two-point contraction inequality in normalized form: for `0 < lambda < 1/2`,
`1 ≤ p ≤ 2` and `-1 ≤ y ≤ 1`, the noisy square is at most `((1+y)^p + (1-y)^p)^(2/p)`. -/
lemma wolffLo_normalized_contraction_closed
    {lambda p y : ℝ} (hlambda : 0 < lambda) (hhalf : lambda < 1 / 2)
    (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hyLower : -1 ≤ y) (hyUpper : y ≤ 1) :
    wolffLoNormalizedNoisySquare lambda p y ≤
      ((1 + y) ^ p + (1 - y) ^ p) ^ (2 / p) := by
  let lhs := fun y : ℝ => wolffLoNormalizedNoisySquare lambda p y
  let rhs := fun y : ℝ => ((1 + y) ^ p + (1 - y) ^ p) ^ (2 / p)
  have hp0 : 0 ≤ p := zero_le_one.trans hp1
  have htwoDiv : 0 ≤ 2 / p := div_nonneg (by norm_num) hp0
  have hlhs : Continuous lhs := by
    dsimp [lhs]
    unfold wolffLoNormalizedNoisySquare wolffLoNormalizedMean
      wolffLoNormalizedDeltaSq
    fun_prop
  have hrhs : Continuous rhs := by
    dsimp [rhs]
    exact (Real.continuous_rpow_const htwoDiv).comp
      (((Real.continuous_rpow_const hp0).comp
          (continuous_const.add continuous_id)).add
        ((Real.continuous_rpow_const hp0).comp
          (continuous_const.sub continuous_id)))
  apply le_on_closure (s := Ioo (-1 : ℝ) 1)
  · intro x hx
    exact wolffLo_normalized_contraction hlambda hhalf hp1 hp2 hx.1 hx.2
  · exact hlhs.continuousOn
  · exact hrhs.continuousOn
  · rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]
    exact ⟨hyLower, hyUpper⟩


end

end Invariance.Mossel
