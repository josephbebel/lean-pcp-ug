import Grassmann.BilinearForms.Stage24.GapPinning
import Probability.Average.L2Triangle

/-!
# Row width two: the cross-rounding lemma

This file proves the cross-rounding lemma `stage24_crossRoundingEstimate`, used in the case of one
active ruling component of the explicit-constant stability theorem in row width two
(`exists_cross_hammingDistance_le_stage24`). The real model `stage24CrossModel` on a product
`X × Y` is `F x + λ χ(y)` on a reinforcement event of density one half in `X` and `F x + μ χ(y)`
off it, where `χ` is a balanced sign function on `Y`, `λ = β + sign(β) sign(γ) γ` is the
reinforcement coefficient and `μ = β - sign(β) sign(γ) γ` the cancellation coefficient. If
`|2|β| - 1| ≤ ρ`, `|2|γ| - 1| ≤ ρ`, `ρ ≤ 1/4`, `|F| ≤ 7`, and a sign function `g` has mean squared
distance at most `E²` from the model with `E ≤ 1`, then `g` has Hamming distance at most `8E + ρ`
from the cross `stage24RoundedCross`, which is `sign(β) χ(y)` on the reinforcement event and
`sign(F x)` off it.

The main step is on the reinforcement event: the nearest-sign errors of `F x + λ` and `F x - λ`
force either `(F x)²` or `(1 - ρ)²` to be small (`stage24_reinforcementDistance_lower_bound`),
which bounds the mean of `|F|` there (`stage24_avg_crossReinforcementOffset_le`).
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- A real number is its weak sign times its magnitude. -/
theorem roundSign_coe_mul_abs (r : ℝ) :
    (((roundSign r : Sign) : ℝ) * |r|) = r := by
  by_cases hr : 0 ≤ r
  · simp [roundSign, hr, abs_of_nonneg hr]
  · have hrneg : r < 0 := lt_of_not_ge hr
    simp [roundSign, hr, abs_of_neg hrneg]

/-- The cancellation coefficient is exactly the difference of the two magnitudes. -/
theorem abs_crossCancellationCoefficient (beta gamma : ℝ) :
    |beta - (((roundSign beta : Sign) : ℝ) *
      ((roundSign gamma : Sign) : ℝ)) * gamma| =
      abs (|beta| - |gamma|) := by
  let sb : ℝ := ((roundSign beta : Sign) : ℝ)
  let sg : ℝ := ((roundSign gamma : Sign) : ℝ)
  have hb : sb * |beta| = beta := roundSign_coe_mul_abs beta
  have hg : sg * |gamma| = gamma := roundSign_coe_mul_abs gamma
  have hsgAbs : |sg| = 1 := Sign.abs_coe (roundSign gamma)
  have hsgSq : sg ^ 2 = 1 := by
    rw [← sq_abs]
    norm_num [hsgAbs]
  have hsgGamma : sg * gamma = |gamma| := by
    calc
      sg * gamma = sg * (sg * |gamma|) := by rw [hg]
      _ = sg ^ 2 * |gamma| := by ring
      _ = |gamma| := by rw [hsgSq, one_mul]
  have hfactor : beta - sb * sg * gamma = sb * (|beta| - |gamma|) := by
    calc
      beta - sb * sg * gamma = sb * |beta| - sb * (sg * gamma) := by
        rw [hb]
        ring
      _ = sb * (|beta| - |gamma|) := by rw [hsgGamma]; ring
  rw [hfactor, abs_mul]
  simp [sb]

/-- The reinforcement coefficient differs from the leading sign by exactly the
sum-of-magnitudes error. -/
theorem abs_crossReinforcementCoefficient_sub_sign (beta gamma : ℝ) :
    |beta + (((roundSign beta : Sign) : ℝ) *
      ((roundSign gamma : Sign) : ℝ)) * gamma -
        ((roundSign beta : Sign) : ℝ)| =
      abs (|beta| + |gamma| - 1) := by
  let sb : ℝ := ((roundSign beta : Sign) : ℝ)
  let sg : ℝ := ((roundSign gamma : Sign) : ℝ)
  have hb : sb * |beta| = beta := roundSign_coe_mul_abs beta
  have hg : sg * |gamma| = gamma := roundSign_coe_mul_abs gamma
  have hsgAbs : |sg| = 1 := Sign.abs_coe (roundSign gamma)
  have hsgSq : sg ^ 2 = 1 := by
    rw [← sq_abs]
    norm_num [hsgAbs]
  have hsgGamma : sg * gamma = |gamma| := by
    calc
      sg * gamma = sg * (sg * |gamma|) := by rw [hg]
      _ = sg ^ 2 * |gamma| := by ring
      _ = |gamma| := by rw [hsgSq, one_mul]
  have hfactor : beta + sb * sg * gamma - sb =
      sb * (|beta| + |gamma| - 1) := by
    calc
      beta + sb * sg * gamma - sb =
          sb * |beta| + sb * (sg * gamma) - sb := by
        rw [hb]
        ring
      _ = sb * (|beta| + |gamma| - 1) := by rw [hsgGamma]; ring
  rw [hfactor, abs_mul]
  simp [sb]

/-- If `|2|β| - 1| ≤ ρ` and `|2|γ| - 1| ≤ ρ`, then the cancellation coefficient
`β - sign(β) sign(γ) γ` has magnitude at most `ρ` and the reinforcement coefficient
`β + sign(β) sign(γ) γ` is within `ρ` of `sign(β)`. -/
theorem stage24_crossCoefficients_pinned (beta gamma rho : ℝ)
    (hbeta : |2 * |beta| - 1| ≤ rho)
    (hgamma : |2 * |gamma| - 1| ≤ rho) :
    |beta - (((roundSign beta : Sign) : ℝ) *
      ((roundSign gamma : Sign) : ℝ)) * gamma| ≤ rho ∧
    |beta + (((roundSign beta : Sign) : ℝ) *
      ((roundSign gamma : Sign) : ℝ)) * gamma -
        ((roundSign beta : Sign) : ℝ)| ≤ rho := by
  rw [abs_crossCancellationCoefficient,
    abs_crossReinforcementCoefficient_sub_sign]
  rw [abs_le] at hbeta hgamma
  constructor
  · rw [abs_le]
    constructor <;> linarith
  · rw [abs_le]
    constructor <;> linarith

/-- If `|2|β| - 1| ≤ ρ` and `|2|γ| - 1| ≤ ρ`, the reinforcement coefficient
`β + sign(β) sign(γ) γ` has magnitude at least `1 - rho`. -/
theorem stage24_crossReinforcementCoefficient_abs_ge (beta gamma rho : ℝ)
    (hbeta : |2 * |beta| - 1| ≤ rho)
    (hgamma : |2 * |gamma| - 1| ≤ rho) :
    1 - rho ≤
      |beta + (((roundSign beta : Sign) : ℝ) *
        ((roundSign gamma : Sign) : ℝ)) * gamma| := by
  let sb : ℝ := ((roundSign beta : Sign) : ℝ)
  let lambda : ℝ := beta + sb * ((roundSign gamma : Sign) : ℝ) * gamma
  have hpinned := (stage24_crossCoefficients_pinned beta gamma rho hbeta hgamma).2
  have hpinned' : |lambda - sb| ≤ rho := by
    exact hpinned
  have hsb : |sb| = 1 := Sign.abs_coe (roundSign beta)
  have hreverse : 1 - |lambda| ≤ |lambda - sb| := by
    calc
      1 - |lambda| ≤ abs (1 - |lambda|) := le_abs_self _
      _ = abs (|lambda| - |sb|) := by rw [hsb, abs_sub_comm]
      _ ≤ |lambda - sb| := abs_abs_sub_abs_le_abs_sub lambda sb
  dsimp [lambda, sb] at hpinned' hreverse ⊢
  linarith

/-- Reinforcement dichotomy: if `ρ ≤ 1` and `|λ| ≥ 1 - ρ`, then
`min (a², (1 - ρ)²) ≤ (d(a + λ)² + d(a - λ)²) / 2`, where `d` is the distance to `{-1, 1}`.

If the nearest signs of `a + λ` and `a - λ` disagree, their sum cancels and the errors control
`a`; if they agree, their difference cancels and the errors control `λ`. -/
theorem stage24_reinforcementDistance_lower_bound (a lambda rho : ℝ)
    (hrho : rho ≤ 1) (hlambda : 1 - rho ≤ |lambda|) :
    min (a ^ 2) ((1 - rho) ^ 2) ≤
      (distanceToSign (a + lambda) ^ 2 +
        distanceToSign (a - lambda) ^ 2) / 2 := by
  let sPlus := roundSign (a + lambda)
  let sMinus := roundSign (a - lambda)
  let ePlus := (sPlus : ℝ) - (a + lambda)
  let eMinus := (sMinus : ℝ) - (a - lambda)
  have hdistancePlus : distanceToSign (a + lambda) ^ 2 = ePlus ^ 2 := by
    rw [show distanceToSign (a + lambda) = |ePlus| by rfl, sq_abs]
  have hdistanceMinus : distanceToSign (a - lambda) ^ 2 = eMinus ^ 2 := by
    rw [show distanceToSign (a - lambda) = |eMinus| by rfl, sq_abs]
  rw [hdistancePlus, hdistanceMinus]
  by_cases hsign : sPlus = sMinus
  · have hcoe : (sPlus : ℝ) = (sMinus : ℝ) := congrArg Subtype.val hsign
    have hlamSq : lambda ^ 2 ≤ (ePlus ^ 2 + eMinus ^ 2) / 2 := by
      dsimp [ePlus, eMinus]
      rw [hcoe]
      nlinarith [sq_nonneg ((sMinus : ℝ) - a)]
    have hbaseNonneg : 0 ≤ 1 - rho := sub_nonneg.mpr hrho
    have habsNonneg : 0 ≤ |lambda| := abs_nonneg _
    have hbaseSq : (1 - rho) ^ 2 ≤ lambda ^ 2 := by
      rw [← sq_abs lambda]
      nlinarith
    exact (min_le_right (a ^ 2) ((1 - rho) ^ 2)).trans
      (hbaseSq.trans hlamSq)
  · have hsignSum := Sign.coe_add_eq_zero_of_ne sPlus sMinus hsign
    have haSq : a ^ 2 ≤ (ePlus ^ 2 + eMinus ^ 2) / 2 := by
      have hminus : (sMinus : ℝ) = -(sPlus : ℝ) := by linarith
      dsimp [ePlus, eMinus]
      rw [hminus]
      nlinarith [sq_nonneg ((sPlus : ℝ) - lambda)]
    exact (min_le_left (a ^ 2) ((1 - rho) ^ 2)).trans haSq

/-- The reinforcement dichotomy for `λ = β + sign(β) sign(γ) γ` when `|2|β| - 1| ≤ ρ` and
`|2|γ| - 1| ≤ ρ`. -/
theorem stage24_crossReinforcementDistance_lower_bound
    (a beta gamma rho : ℝ) (hrho : rho ≤ 1)
    (hbeta : |2 * |beta| - 1| ≤ rho)
    (hgamma : |2 * |gamma| - 1| ≤ rho) :
    min (a ^ 2) ((1 - rho) ^ 2) ≤
      (distanceToSign
          (a + (beta + (((roundSign beta : Sign) : ℝ) *
            ((roundSign gamma : Sign) : ℝ)) * gamma)) ^ 2 +
        distanceToSign
          (a - (beta + (((roundSign beta : Sign) : ℝ) *
            ((roundSign gamma : Sign) : ℝ)) * gamma)) ^ 2) / 2 := by
  apply stage24_reinforcementDistance_lower_bound a _ rho hrho
  exact stage24_crossReinforcementCoefficient_abs_ge beta gamma rho hbeta hgamma

/-- The product of two signs, as a sign. -/
def signMul (s t : Sign) : Sign :=
  ⟨(s : ℝ) * (t : ℝ), by
    rcases s.2 with hs | hs <;> rcases t.2 with ht | ht
    · right
      rw [hs, ht]
      norm_num
    · left
      rw [hs, ht]
      norm_num
    · left
      rw [hs, ht]
      norm_num
    · right
      rw [hs, ht]
      norm_num⟩

@[simp] theorem signMul_coe (s t : Sign) : ((signMul s t : Sign) : ℝ) = s * t := by
  rfl

/-- The cancellation coefficient `β - sign(β) sign(γ) γ`. -/
def stage24CancellationCoefficient (beta gamma : ℝ) : ℝ :=
  beta - (((roundSign beta : Sign) : ℝ) *
    ((roundSign gamma : Sign) : ℝ)) * gamma

/-- The reinforcement coefficient `β + sign(β) sign(γ) γ`. -/
def stage24ReinforcementCoefficient (beta gamma : ℝ) : ℝ :=
  beta + (((roundSign beta : Sign) : ℝ) *
    ((roundSign gamma : Sign) : ℝ)) * gamma

/-- The real model of the cross-rounding lemma: `F x + λ χ(y)` on the reinforcement event and
`F x + μ χ(y)` off it, with `λ`, `μ` the reinforcement and cancellation coefficients of `β`,
`γ`. -/
def stage24CrossModel {X Y : Type*}
    (reinforcement : X → Prop) [DecidablePred reinforcement]
    (F : X → ℝ) (chi : Y → Sign) (beta gamma : ℝ) (pair : X × Y) : ℝ :=
  if reinforcement pair.1 then
    F pair.1 + stage24ReinforcementCoefficient beta gamma * (chi pair.2 : ℝ)
  else F pair.1 + stage24CancellationCoefficient beta gamma * (chi pair.2 : ℝ)

/-- The sign function produced by cross rounding: `sign(β) χ(y)` on the reinforcement event and
`sign(F x)` off it. -/
def stage24RoundedCross {X Y : Type*}
    (reinforcement : X → Prop) [DecidablePred reinforcement]
    (F : X → ℝ) (chi : Y → Sign) (beta : ℝ) (pair : X × Y) : Sign :=
  if reinforcement pair.1 then signMul (roundSign beta) (chi pair.2)
  else roundSign (F pair.1)

/-- The mismatch indicator of two signs is half their real absolute difference. -/
theorem signMismatchIndicator_eq_half_abs_sub (s t : Sign) :
    (if s = t then (0 : ℝ) else 1) = |(s : ℝ) - (t : ℝ)| / 2 := by
  by_cases hst : s = t
  · simp [hst]
  · rw [ite_eq_right hst]
    rcases s.2 with hs | hs <;> rcases t.2 with ht | ht
    · exfalso
      apply hst
      apply Subtype.ext
      rw [hs, ht]
    · rw [hs, ht]
      norm_num
    · rw [hs, ht]
      norm_num
    · exfalso
      apply hst
      apply Subtype.ext
      rw [hs, ht]

/-- Cauchy--Schwarz restricted to an event of uniform mass one half. -/
theorem avg_abs_on_half_le_sqrt_half_mul
    {X : Type*} [Fintype X] [Nonempty X]
    (P : X → Prop) [DecidablePred P] (f : X → ℝ) (E : ℝ)
    (hE : 0 ≤ E)
    (hhalf : Probability.avg (fun x ↦ if P x then (1 : ℝ) else 0) = 1 / 2)
    (hsq : Probability.avg (fun x ↦ f x ^ 2) ≤ E ^ 2) :
    Probability.avg (fun x ↦ if P x then |f x| else 0) ≤ Real.sqrt (1 / 2) * E := by
  let indicator : X → ℝ := fun x ↦ if P x then 1 else 0
  let restricted : X → ℝ := fun x ↦ if P x then |f x| else 0
  have hindicatorSq : Probability.avg (fun x ↦ indicator x ^ 2) = 1 / 2 := by
    calc
      Probability.avg (fun x ↦ indicator x ^ 2) =
          Probability.avg (fun x ↦ if P x then (1 : ℝ) else 0) := by
        apply congrArg Probability.avg
        funext x
        simp [indicator]
      _ = 1 / 2 := hhalf
  have hrestrictedSq : Probability.avg (fun x ↦ restricted x ^ 2) ≤ E ^ 2 := by
    apply le_trans (Probability.avg_le_avg (fun x ↦ ?_)) hsq
    by_cases hPx : P x
    · simp [restricted, hPx, sq_abs]
    · simp [restricted, hPx, sq_nonneg (f x)]
  have hsqrtNonneg : 0 ≤ Real.sqrt (1 / 2) := Real.sqrt_nonneg _
  have hsqrtSq : Real.sqrt (1 / 2) ^ 2 = (1 : ℝ) / 2 := by
    rw [Real.sq_sqrt]
    norm_num
  have hindicatorBound : Probability.avg (fun x ↦ indicator x ^ 2) ≤
      Real.sqrt (1 / 2) ^ 2 := by
    rw [hindicatorSq, hsqrtSq]
  calc
    Probability.avg (fun x ↦ if P x then |f x| else 0) = Probability.avg restricted := rfl
    _ = Probability.avg (fun x ↦ indicator x * restricted x) := by
      apply congrArg Probability.avg
      funext x
      by_cases hPx : P x <;> simp [indicator, restricted, hPx]
    _ ≤ Real.sqrt (1 / 2) * E :=
      Probability.avg_mul_le_mul_of_avg_sq_le indicator restricted
        (Real.sqrt (1 / 2)) E hsqrtNonneg hE hindicatorBound hrestrictedSq

/-- For a balanced sign function `χ`, the mean of `d(a + λ χ(y))²` is
`(d(a + λ)² + d(a - λ)²) / 2`, where `d` is the distance to `{-1, 1}`. -/
theorem avg_sq_distanceToSign_affine_balancedSign
    {Y : Type*} [Fintype Y] [Nonempty Y]
    (chi : Y → Sign) (hbalanced : Probability.avg (fun y ↦ (chi y : ℝ)) = 0)
    (a lambda : ℝ) :
    Probability.avg (fun y ↦ distanceToSign (a + lambda * (chi y : ℝ)) ^ 2) =
      (distanceToSign (a + lambda) ^ 2 +
        distanceToSign (a - lambda) ^ 2) / 2 := by
  let plusValue := distanceToSign (a + lambda) ^ 2
  let minusValue := distanceToSign (a - lambda) ^ 2
  have hpointwise : ∀ y,
      distanceToSign (a + lambda * (chi y : ℝ)) ^ 2 =
        (plusValue + minusValue) / 2 +
          (chi y : ℝ) * ((plusValue - minusValue) / 2) := by
    intro y
    rcases (chi y).2 with hy | hy
    · rw [hy]
      dsimp [plusValue, minusValue]
      ring_nf
    · rw [hy]
      dsimp [plusValue, minusValue]
      ring_nf
  calc
    Probability.avg (fun y ↦ distanceToSign (a + lambda * (chi y : ℝ)) ^ 2) =
        Probability.avg (fun y ↦ (plusValue + minusValue) / 2 +
          (chi y : ℝ) * ((plusValue - minusValue) / 2)) := by
      apply congrArg Probability.avg
      funext y
      exact hpointwise y
    _ = (plusValue + minusValue) / 2 +
        ((plusValue - minusValue) / 2) * Probability.avg (fun y ↦ (chi y : ℝ)) := by
      rw [Probability.avg_const_add]
      congr 1
      rw [show (fun y ↦ (chi y : ℝ) * ((plusValue - minusValue) / 2)) =
          (fun y ↦ ((plusValue - minusValue) / 2) * (chi y : ℝ)) by
        funext y
        ring]
      rw [Probability.avg_mul_left]
    _ = (plusValue + minusValue) / 2 := by rw [hbalanced, mul_zero, add_zero]
    _ = (distanceToSign (a + lambda) ^ 2 +
        distanceToSign (a - lambda) ^ 2) / 2 := rfl

/-- For balanced `χ`, the mean over `x` of `(d(F x + λ)² + d(F x - λ)²) / 2` times the indicator
of the reinforcement event is at most the mean squared distance from `g` to the cross
model, where `λ` is the reinforcement coefficient and `d` the distance to `{-1, 1}`. -/
theorem stage24_avg_reinforcementDistance_le_modelError
    {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (reinforcement : X → Prop) [DecidablePred reinforcement]
    (chi : Y → Sign) (g : X × Y → Sign) (F : X → ℝ) (beta gamma : ℝ)
    (hbalanced : Probability.avg (fun y ↦ (chi y : ℝ)) = 0) :
    Probability.avg (fun x ↦ if reinforcement x then
      (distanceToSign (F x + stage24ReinforcementCoefficient beta gamma) ^ 2 +
        distanceToSign (F x - stage24ReinforcementCoefficient beta gamma) ^ 2) / 2
      else 0) ≤
    Probability.avg (fun pair : X × Y ↦
      ((g pair : ℝ) -
        stage24CrossModel reinforcement F chi beta gamma pair) ^ 2) := by
  let Q : X × Y → ℝ := stage24CrossModel reinforcement F chi beta gamma
  have hpointwise : ∀ pair : X × Y,
      (if reinforcement pair.1 then distanceToSign (Q pair) ^ 2 else 0) ≤
        ((g pair : ℝ) - Q pair) ^ 2 := by
    intro pair
    by_cases hreinforcement : reinforcement pair.1
    · rw [ite_eq_left hreinforcement]
      rw [distanceToSign, sq_abs]
      exact sq_sub_roundSign_le_sq_sub_sign (g pair) (Q pair)
    · rw [ite_eq_right hreinforcement]
      exact sq_nonneg _
  have hFubini : Probability.avg (fun pair : X × Y ↦
      if reinforcement pair.1 then distanceToSign (Q pair) ^ 2 else 0) =
      Probability.avg (fun x : X ↦ Probability.avg (fun y : Y ↦
        if reinforcement x then distanceToSign (Q (x, y)) ^ 2 else 0)) := by
    exact Probability.avg_prod_eq_avg_avg (fun x : X ↦ fun y : Y ↦
      if reinforcement x then distanceToSign (Q (x, y)) ^ 2 else 0)
  calc
    Probability.avg (fun x ↦ if reinforcement x then
        (distanceToSign (F x + stage24ReinforcementCoefficient beta gamma) ^ 2 +
          distanceToSign (F x - stage24ReinforcementCoefficient beta gamma) ^ 2) / 2
        else 0) =
        Probability.avg (fun pair : X × Y ↦
          if reinforcement pair.1 then distanceToSign (Q pair) ^ 2 else 0) := by
      rw [hFubini]
      apply congrArg Probability.avg
      funext x
      by_cases hreinforcement : reinforcement x
      · rw [ite_eq_left hreinforcement]
        have hbalancedAverage := avg_sq_distanceToSign_affine_balancedSign chi hbalanced
          (F x) (stage24ReinforcementCoefficient beta gamma)
        rw [show (fun y ↦ if reinforcement x then
            distanceToSign (Q (x, y)) ^ 2 else 0) =
            (fun y ↦ distanceToSign (F x +
              stage24ReinforcementCoefficient beta gamma * (chi y : ℝ)) ^ 2) by
          funext y
          simp [Q, stage24CrossModel, hreinforcement]]
        exact hbalancedAverage.symm
      · rw [ite_eq_right hreinforcement]
        simp [hreinforcement]
        rw [Probability.avg_const]
    _ ≤ Probability.avg (fun pair : X × Y ↦ ((g pair : ℝ) - Q pair) ^ 2) :=
      Probability.avg_le_avg hpointwise
    _ = Probability.avg (fun pair : X × Y ↦
        ((g pair : ℝ) -
          stage24CrossModel reinforcement F chi beta gamma pair) ^ 2) := rfl

/-- Pointwise bound off the reinforcement event: if `|μ| ≤ ρ`, the indicator of
`s ≠ sign(F)` is at most `|s - (F + μ χ)| + ρ`. -/
theorem stage24_cancellationMismatch_le
    (s : Sign) (F coefficient rho : ℝ) (chi : Sign)
    (hrho : 0 ≤ rho) (hcoefficient : |coefficient| ≤ rho) :
    (if s = roundSign F then (0 : ℝ) else 1) ≤
      |(s : ℝ) - (F + coefficient * (chi : ℝ))| + rho := by
  by_cases hsame : s = roundSign F
  · rw [ite_eq_left hsame]
    positivity
  · rw [ite_eq_right hsame]
    have hgap := one_le_abs_sub_roundSign_of_ne s F hsame
    have htriangle : |(s : ℝ) - F| ≤
        |(s : ℝ) - (F + coefficient * (chi : ℝ))| + |coefficient| := by
      calc
        |(s : ℝ) - F| =
            |((s : ℝ) - (F + coefficient * (chi : ℝ))) +
              coefficient * (chi : ℝ)| := by ring_nf
        _ ≤ |(s : ℝ) - (F + coefficient * (chi : ℝ))| +
            |coefficient * (chi : ℝ)| := abs_add_le _ _
        _ = |(s : ℝ) - (F + coefficient * (chi : ℝ))| +
            |coefficient| := by rw [abs_mul, Sign.abs_coe, mul_one]
    linarith

/-- Pointwise bound on the reinforcement event: if `|λ - ℓ| ≤ ρ` for a sign `ℓ`, the indicator of
`s ≠ ℓ χ` is at most `(|s - (F + λ χ)| + |F| + ρ) / 2`. -/
theorem stage24_reinforcementMismatch_le
    (s leading chi : Sign) (F coefficient rho : ℝ)
    (hcoefficient : |coefficient - (leading : ℝ)| ≤ rho) :
    (if s = signMul leading chi then (0 : ℝ) else 1) ≤
      (|(s : ℝ) - (F + coefficient * (chi : ℝ))| + |F| + rho) / 2 := by
  rw [signMismatchIndicator_eq_half_abs_sub]
  have htriangle : |(s : ℝ) - (signMul leading chi : ℝ)| ≤
      |(s : ℝ) - (F + coefficient * (chi : ℝ))| +
        |F| + |coefficient - (leading : ℝ)| := by
    rw [signMul_coe]
    calc
      |(s : ℝ) - (leading : ℝ) * (chi : ℝ)| =
          |((s : ℝ) - (F + coefficient * (chi : ℝ))) + F +
            (coefficient - (leading : ℝ)) * (chi : ℝ)| := by ring_nf
      _ ≤ |((s : ℝ) - (F + coefficient * (chi : ℝ))) + F| +
          |(coefficient - (leading : ℝ)) * (chi : ℝ)| := abs_add_le _ _
      _ ≤ |(s : ℝ) - (F + coefficient * (chi : ℝ))| + |F| +
          |(coefficient - (leading : ℝ)) * (chi : ℝ)| := by
        gcongr
        exact abs_add_le _ _
      _ = |(s : ℝ) - (F + coefficient * (chi : ℝ))| + |F| +
          |coefficient - (leading : ℝ)| := by
        rw [abs_mul, Sign.abs_coe, mul_one]
  linarith

/-- Truncation estimate on an event `P` of density one half: if `|F| ≤ M` and
`min (F², L²) ≤ R` pointwise, and the mean of `R · 1_P` is at most `E²`, then the mean of
`|F| · 1_P` is at most `√(1/2) E + (M / L²) E²` (a Cauchy–Schwarz term for small values and a tail
term for values of size at least `L`). -/
theorem avg_abs_on_half_le_sqrt_half_mul_add_tail
    {X : Type*} [Fintype X] [Nonempty X]
    (P : X → Prop) [DecidablePred P] (F R : X → ℝ) (E L M : ℝ)
    (hE : 0 ≤ E) (hL : 0 < L) (hM : 0 ≤ M)
    (hhalf : Probability.avg (fun x ↦ if P x then (1 : ℝ) else 0) = 1 / 2)
    (hbounded : ∀ x, |F x| ≤ M)
    (hlower : ∀ x, min (F x ^ 2) (L ^ 2) ≤ R x)
    (hRavg : Probability.avg (fun x ↦ if P x then R x else 0) ≤ E ^ 2) :
    Probability.avg (fun x ↦ if P x then |F x| else 0) ≤
      Real.sqrt (1 / 2) * E + (M / L ^ 2) * E ^ 2 := by
  classical
  let indicator : X → ℝ := fun x ↦ if P x then 1 else 0
  let smallPart : X → ℝ := fun x ↦
    if P x ∧ |F x| < L then |F x| else 0
  let largePart : X → ℝ := fun x ↦
    if P x ∧ L ≤ |F x| then |F x| else 0
  have hsplit : ∀ x, (if P x then |F x| else 0) =
      smallPart x + largePart x := by
    intro x
    by_cases hPx : P x
    · by_cases hsmall : |F x| < L
      · simp [smallPart, largePart, hPx, hsmall, not_le.mpr hsmall]
      · have hlarge : L ≤ |F x| := le_of_not_gt hsmall
        simp [smallPart, largePart, hPx, hsmall, hlarge]
    · simp [smallPart, largePart, hPx]
  have hindicatorSq : Probability.avg (fun x ↦ indicator x ^ 2) = 1 / 2 := by
    calc
      Probability.avg (fun x ↦ indicator x ^ 2) =
          Probability.avg (fun x ↦ if P x then (1 : ℝ) else 0) := by
        apply congrArg Probability.avg
        funext x
        simp [indicator]
      _ = 1 / 2 := hhalf
  have hsmallSqPoint : ∀ x, smallPart x ^ 2 ≤ if P x then R x else 0 := by
    intro x
    have hRnonneg : 0 ≤ R x := by
      exact (le_min (sq_nonneg (F x)) (sq_nonneg L)).trans (hlower x)
    by_cases hPx : P x
    · by_cases hsmall : |F x| < L
      · have habsNonneg : 0 ≤ |F x| := abs_nonneg _
        have hsq : F x ^ 2 ≤ L ^ 2 := by
          rw [← sq_abs (F x)]
          nlinarith
        have hmin : min (F x ^ 2) (L ^ 2) = F x ^ 2 := min_eq_left hsq
        simp only [smallPart, hPx, hsmall, and_self, ite_true]
        rw [sq_abs, ← hmin]
        exact hlower x
      · simp [smallPart, hPx, hsmall, hRnonneg]
    · simp [smallPart, hPx]
  have hsmallSq : Probability.avg (fun x ↦ smallPart x ^ 2) ≤ E ^ 2 := by
    exact (Probability.avg_le_avg hsmallSqPoint).trans hRavg
  have hsqrtNonneg : 0 ≤ Real.sqrt (1 / 2) := Real.sqrt_nonneg _
  have hsqrtSq : Real.sqrt (1 / 2) ^ 2 = (1 : ℝ) / 2 := by
    rw [Real.sq_sqrt]
    norm_num
  have hindicatorBound : Probability.avg (fun x ↦ indicator x ^ 2) ≤
      Real.sqrt (1 / 2) ^ 2 := by
    rw [hindicatorSq, hsqrtSq]
  have hsmall : Probability.avg smallPart ≤ Real.sqrt (1 / 2) * E := by
    calc
      Probability.avg smallPart = Probability.avg (fun x ↦ indicator x * smallPart x) := by
        apply congrArg Probability.avg
        funext x
        by_cases hPx : P x
        · simp [indicator, smallPart, hPx]
        · simp [indicator, smallPart, hPx]
      _ ≤ Real.sqrt (1 / 2) * E :=
        Probability.avg_mul_le_mul_of_avg_sq_le indicator smallPart
          (Real.sqrt (1 / 2)) E hsqrtNonneg hE hindicatorBound hsmallSq
  have hLSqPos : 0 < L ^ 2 := sq_pos_of_pos hL
  have hcoefNonneg : 0 ≤ M / L ^ 2 := div_nonneg hM hLSqPos.le
  have hlargePoint : ∀ x, largePart x ≤
      (M / L ^ 2) * (if P x then R x else 0) := by
    intro x
    by_cases hPx : P x
    · by_cases hlarge : L ≤ |F x|
      · have habsNonneg : 0 ≤ |F x| := abs_nonneg _
        have hsq : L ^ 2 ≤ F x ^ 2 := by
          rw [← sq_abs (F x)]
          nlinarith
        have hmin : min (F x ^ 2) (L ^ 2) = L ^ 2 := min_eq_right hsq
        have hLR : L ^ 2 ≤ R x := by
          rw [← hmin]
          exact hlower x
        have hMscale : M ≤ (M / L ^ 2) * R x := by
          calc
            M = (M / L ^ 2) * L ^ 2 := by field_simp
            _ ≤ (M / L ^ 2) * R x :=
              mul_le_mul_of_nonneg_left hLR hcoefNonneg
        simp only [largePart, hPx, hlarge, and_self, ite_true]
        exact (hbounded x).trans hMscale
      · have hsmall : |F x| < L := lt_of_not_ge hlarge
        have hRnonneg : 0 ≤ R x := by
          exact (le_min (sq_nonneg (F x)) (sq_nonneg L)).trans (hlower x)
        simp [largePart, hPx, hlarge, mul_nonneg hcoefNonneg hRnonneg]
    · simp [largePart, hPx]
  have hlarge : Probability.avg largePart ≤ (M / L ^ 2) * E ^ 2 := by
    calc
      Probability.avg largePart ≤
          Probability.avg (fun x ↦ (M / L ^ 2) * (if P x then R x else 0)) :=
        Probability.avg_le_avg hlargePoint
      _ = (M / L ^ 2) * Probability.avg (fun x ↦ if P x then R x else 0) := by
        rw [Probability.avg_mul_left]
      _ ≤ (M / L ^ 2) * E ^ 2 :=
        mul_le_mul_of_nonneg_left hRavg hcoefNonneg
  calc
    Probability.avg (fun x ↦ if P x then |F x| else 0) =
        Probability.avg (fun x ↦ smallPart x + largePart x) := by
      apply congrArg Probability.avg
      funext x
      exact hsplit x
    _ = Probability.avg smallPart + Probability.avg largePart := Probability.avg_add _ _
    _ ≤ Real.sqrt (1 / 2) * E + (M / L ^ 2) * E ^ 2 := add_le_add hsmall hlarge

/-- For an event `P` of density one half, the mean of `|F| · 1_P` is at most
`√(1/2) E + (112/9) E²` when `|F| ≤ 7`, `ρ ≤ 1/4`, `|2|β| - 1| ≤ ρ`, `|2|γ| - 1| ≤ ρ`, and the
mean of `(d(F + λ)² + d(F - λ)²) / 2 · 1_P` is at most `E²`, where `λ = β + sign(β) sign(γ) γ` and
`d` is the distance to `{-1, 1}`. -/
theorem stage24_avg_crossReinforcementOffset_le
    {X : Type*} [Fintype X] [Nonempty X]
    (P : X → Prop) [DecidablePred P] (F : X → ℝ)
    (beta gamma rho E : ℝ)
    (hE : 0 ≤ E) (hrho : rho ≤ 1 / 4)
    (hhalf : Probability.avg (fun x ↦ if P x then (1 : ℝ) else 0) = 1 / 2)
    (hbounded : ∀ x, |F x| ≤ 7)
    (hbeta : |2 * |beta| - 1| ≤ rho)
    (hgamma : |2 * |gamma| - 1| ≤ rho)
    (hRavg : Probability.avg (fun x ↦ if P x then
      (distanceToSign
          (F x + (beta + (((roundSign beta : Sign) : ℝ) *
            ((roundSign gamma : Sign) : ℝ)) * gamma)) ^ 2 +
        distanceToSign
          (F x - (beta + (((roundSign beta : Sign) : ℝ) *
            ((roundSign gamma : Sign) : ℝ)) * gamma)) ^ 2) / 2 else 0) ≤ E ^ 2) :
    Probability.avg (fun x ↦ if P x then |F x| else 0) ≤
      Real.sqrt (1 / 2) * E + (112 / 9) * E ^ 2 := by
  let lambda : ℝ := beta + (((roundSign beta : Sign) : ℝ) *
    ((roundSign gamma : Sign) : ℝ)) * gamma
  let R : X → ℝ := fun x ↦
    (distanceToSign (F x + lambda) ^ 2 +
      distanceToSign (F x - lambda) ^ 2) / 2
  have hL : 0 < 1 - rho := by linarith
  have hrhoOne : rho ≤ 1 := by linarith
  have hlower : ∀ x, min (F x ^ 2) ((1 - rho) ^ 2) ≤ R x := by
    intro x
    exact stage24_crossReinforcementDistance_lower_bound
      (F x) beta gamma rho hrhoOne hbeta hgamma
  have hRavg' : Probability.avg (fun x ↦ if P x then R x else 0) ≤ E ^ 2 := by
    exact hRavg
  have htrunc := avg_abs_on_half_le_sqrt_half_mul_add_tail
    P F R E (1 - rho) 7 hE hL (by norm_num) hhalf hbounded hlower hRavg'
  have hdenom : (9 : ℝ) / 16 ≤ (1 - rho) ^ 2 := by
    nlinarith [sq_nonneg ((1 - rho) - 3 / 4)]
  have hdenomPos : 0 < (1 - rho) ^ 2 := sq_pos_of_pos hL
  have hcoef : (7 : ℝ) / (1 - rho) ^ 2 ≤ 112 / 9 := by
    rw [div_le_iff₀ hdenomPos]
    nlinarith
  calc
    Probability.avg (fun x ↦ if P x then |F x| else 0) ≤
        Real.sqrt (1 / 2) * E + (7 / (1 - rho) ^ 2) * E ^ 2 := htrunc
    _ ≤ Real.sqrt (1 / 2) * E + (112 / 9) * E ^ 2 := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hcoef (sq_nonneg E))

/-- The final numerical simplification in the cross-rounding lemma:
`2 √(1/2) E + (56/9) E² + 3ρ/4 ≤ 8E + ρ` for `0 ≤ E ≤ 1`, `0 ≤ ρ`. -/
theorem stage24_crossRounding_numeric (E rho : ℝ)
    (hE : 0 ≤ E) (hEOne : E ≤ 1) (hrho : 0 ≤ rho) :
    2 * Real.sqrt (1 / 2) * E + (56 / 9) * E ^ 2 + 3 * rho / 4 ≤
      8 * E + rho := by
  have hsqrtNonneg : 0 ≤ Real.sqrt (1 / 2) := Real.sqrt_nonneg _
  have hsqrtSq : Real.sqrt (1 / 2) ^ 2 = (1 : ℝ) / 2 := by
    rw [Real.sq_sqrt]
    norm_num
  have hsqrtLe : Real.sqrt (1 / 2) ≤ 8 / 9 := by
    nlinarith [sq_nonneg (Real.sqrt (1 / 2) - 8 / 9)]
  have hEsq : E ^ 2 ≤ E := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hsqrtLe hE]

/-- The cross-rounding lemma: under the hypotheses on `β`, `γ`, `ρ`, `F` and `χ` described in the
module docstring, if `g` has mean squared distance at most `E²` from `stage24CrossModel`, then its
Hamming distance from `stage24RoundedCross` is at most `8E + ρ`. -/
theorem stage24_crossRoundingEstimate
    {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (reinforcement : X → Prop) [DecidablePred reinforcement]
    (chi : Y → Sign) (g : X × Y → Sign) (F : X → ℝ)
    (beta gamma rho E : ℝ)
    (hE : 0 ≤ E) (hEOne : E ≤ 1) (hrhoNonneg : 0 ≤ rho)
    (hrho : rho ≤ 1 / 4)
    (hhalf : Probability.avg (fun x ↦ if reinforcement x then (1 : ℝ) else 0) = 1 / 2)
    (hbalanced : Probability.avg (fun y ↦ (chi y : ℝ)) = 0)
    (hbounded : ∀ x, |F x| ≤ 7)
    (hbeta : |2 * |beta| - 1| ≤ rho)
    (hgamma : |2 * |gamma| - 1| ≤ rho)
    (herror : Probability.avg (fun pair : X × Y ↦
      ((g pair : ℝ) - stage24CrossModel reinforcement F chi beta gamma pair) ^ 2) ≤
        E ^ 2) :
    hammingDistance g (stage24RoundedCross reinforcement F chi beta) ≤ 8 * E + rho := by
  let Q : X × Y → ℝ := stage24CrossModel reinforcement F chi beta gamma
  let h : X × Y → Sign := stage24RoundedCross reinforcement F chi beta
  let error : X × Y → ℝ := fun pair ↦ (g pair : ℝ) - Q pair
  let mismatch : X × Y → ℝ := fun pair ↦ if g pair = h pair then 0 else 1
  have herror' : Probability.avg (fun pair : X × Y ↦ error pair ^ 2) ≤ E ^ 2 := herror
  have hpinned := stage24_crossCoefficients_pinned beta gamma rho hbeta hgamma
  have hcancelCoefficient : |stage24CancellationCoefficient beta gamma| ≤ rho := by
    exact hpinned.1
  have hreinforceCoefficient :
      |stage24ReinforcementCoefficient beta gamma -
        ((roundSign beta : Sign) : ℝ)| ≤ rho := by
    exact hpinned.2
  have hhalfComplement : Probability.avg
      (fun x ↦ if ¬reinforcement x then (1 : ℝ) else 0) = 1 / 2 := by
    calc
      Probability.avg (fun x ↦ if ¬reinforcement x then (1 : ℝ) else 0) =
          Probability.avg (fun x ↦ (1 : ℝ) - if reinforcement x then 1 else 0) := by
        apply congrArg Probability.avg
        funext x
        by_cases hx : reinforcement x <;> simp [hx]
      _ = Probability.avg (fun _x : X ↦ (1 : ℝ)) -
          Probability.avg (fun x ↦ if reinforcement x then (1 : ℝ) else 0) :=
        Probability.avg_sub _ _
      _ = 1 - 1 / 2 := by rw [Probability.avg_const, hhalf]
      _ = 1 / 2 := by norm_num
  have hhalfProduct : Probability.avg
      (fun pair : X × Y ↦ if reinforcement pair.1 then (1 : ℝ) else 0) = 1 / 2 := by
    calc
      Probability.avg (fun pair : X × Y ↦
          if reinforcement pair.1 then (1 : ℝ) else 0) =
          Probability.avg (fun x : X ↦ Probability.avg (fun _y : Y ↦
            if reinforcement x then (1 : ℝ) else 0)) :=
        Probability.avg_prod_eq_avg_avg (fun (x : X) (_y : Y) ↦
          if reinforcement x then (1 : ℝ) else 0)
      _ = Probability.avg (fun x ↦ if reinforcement x then (1 : ℝ) else 0) := by
        apply congrArg Probability.avg
        funext x
        rw [Probability.avg_const]
      _ = 1 / 2 := hhalf
  have hhalfComplementProduct : Probability.avg
      (fun pair : X × Y ↦ if ¬reinforcement pair.1 then (1 : ℝ) else 0) =
        1 / 2 := by
    calc
      Probability.avg (fun pair : X × Y ↦
          if ¬reinforcement pair.1 then (1 : ℝ) else 0) =
          Probability.avg (fun x : X ↦ Probability.avg (fun _y : Y ↦
            if ¬reinforcement x then (1 : ℝ) else 0)) :=
        Probability.avg_prod_eq_avg_avg (fun (x : X) (_y : Y) ↦
          if ¬reinforcement x then (1 : ℝ) else 0)
      _ = Probability.avg (fun x ↦ if ¬reinforcement x then (1 : ℝ) else 0) := by
        apply congrArg Probability.avg
        funext x
        rw [Probability.avg_const]
      _ = 1 / 2 := hhalfComplement
  have herrorReinforcement : Probability.avg (fun pair : X × Y ↦
      if reinforcement pair.1 then |error pair| else 0) ≤ Real.sqrt (1 / 2) * E :=
    avg_abs_on_half_le_sqrt_half_mul
      (fun pair : X × Y ↦ reinforcement pair.1) error E hE hhalfProduct herror'
  have herrorCancellation : Probability.avg (fun pair : X × Y ↦
      if ¬reinforcement pair.1 then |error pair| else 0) ≤ Real.sqrt (1 / 2) * E :=
    avg_abs_on_half_le_sqrt_half_mul
      (fun pair : X × Y ↦ ¬reinforcement pair.1) error E hE
        hhalfComplementProduct herror'
  have hRavgNamed := (stage24_avg_reinforcementDistance_le_modelError
    reinforcement chi g F beta gamma hbalanced).trans herror
  have hRavg : Probability.avg (fun x ↦ if reinforcement x then
      (distanceToSign
          (F x + (beta + (((roundSign beta : Sign) : ℝ) *
            ((roundSign gamma : Sign) : ℝ)) * gamma)) ^ 2 +
        distanceToSign
          (F x - (beta + (((roundSign beta : Sign) : ℝ) *
            ((roundSign gamma : Sign) : ℝ)) * gamma)) ^ 2) / 2 else 0) ≤ E ^ 2 := by
    exact hRavgNamed
  have hFReinforcement : Probability.avg (fun x ↦
      if reinforcement x then |F x| else 0) ≤
      Real.sqrt (1 / 2) * E + (112 / 9) * E ^ 2 :=
    stage24_avg_crossReinforcementOffset_le reinforcement F beta gamma rho E
      hE hrho hhalf hbounded hbeta hgamma hRavg
  have hFProduct : Probability.avg (fun pair : X × Y ↦
      if reinforcement pair.1 then |F pair.1| else 0) =
      Probability.avg (fun x ↦ if reinforcement x then |F x| else 0) := by
    calc
      Probability.avg (fun pair : X × Y ↦ if reinforcement pair.1 then |F pair.1| else 0) =
          Probability.avg (fun x : X ↦ Probability.avg (fun _y : Y ↦
            if reinforcement x then |F x| else 0)) :=
        Probability.avg_prod_eq_avg_avg (fun (x : X) (_y : Y) ↦
          if reinforcement x then |F x| else 0)
      _ = Probability.avg (fun x ↦ if reinforcement x then |F x| else 0) := by
        apply congrArg Probability.avg
        funext x
        rw [Probability.avg_const]
  have hcancelPoint : ∀ pair : X × Y,
      (if ¬reinforcement pair.1 then mismatch pair else 0) ≤
        (if ¬reinforcement pair.1 then |error pair| else 0) +
          rho * (if ¬reinforcement pair.1 then 1 else 0) := by
    intro pair
    by_cases hreinforcement : reinforcement pair.1
    · simp [hreinforcement]
    · have hpoint := stage24_cancellationMismatch_le
        (g pair) (F pair.1) (stage24CancellationCoefficient beta gamma) rho
        (chi pair.2) hrhoNonneg hcancelCoefficient
      simp [mismatch, h, error, Q, stage24RoundedCross, stage24CrossModel,
        hreinforcement] at hpoint ⊢
      exact hpoint
  have hcancelAvg : Probability.avg (fun pair : X × Y ↦
      if ¬reinforcement pair.1 then mismatch pair else 0) ≤
      Real.sqrt (1 / 2) * E + rho / 2 := by
    calc
      Probability.avg (fun pair : X × Y ↦
          if ¬reinforcement pair.1 then mismatch pair else 0) ≤
          Probability.avg (fun pair : X × Y ↦
            (if ¬reinforcement pair.1 then |error pair| else 0) +
              rho * (if ¬reinforcement pair.1 then 1 else 0)) :=
        Probability.avg_le_avg hcancelPoint
      _ = Probability.avg (fun pair : X × Y ↦
            if ¬reinforcement pair.1 then |error pair| else 0) +
          rho * Probability.avg (fun pair : X × Y ↦
            if ¬reinforcement pair.1 then 1 else 0) := by
        rw [Probability.avg_add, Probability.avg_mul_left]
      _ ≤ Real.sqrt (1 / 2) * E + rho * (1 / 2) := by
        rw [hhalfComplementProduct]
        exact add_le_add herrorCancellation le_rfl
      _ = Real.sqrt (1 / 2) * E + rho / 2 := by ring
  have hreinforcePoint : ∀ pair : X × Y,
      (if reinforcement pair.1 then mismatch pair else 0) ≤
        ((if reinforcement pair.1 then |error pair| else 0) +
          (if reinforcement pair.1 then |F pair.1| else 0) +
          rho * (if reinforcement pair.1 then 1 else 0)) / 2 := by
    intro pair
    by_cases hreinforcement : reinforcement pair.1
    · have hpoint := stage24_reinforcementMismatch_le
        (g pair) (roundSign beta) (chi pair.2) (F pair.1)
        (stage24ReinforcementCoefficient beta gamma) rho hreinforceCoefficient
      simp [mismatch, h, error, Q, stage24RoundedCross, stage24CrossModel,
        hreinforcement] at hpoint ⊢
      exact hpoint
    · simp [hreinforcement]
  have hreinforceAvg : Probability.avg (fun pair : X × Y ↦
      if reinforcement pair.1 then mismatch pair else 0) ≤
      Real.sqrt (1 / 2) * E + (56 / 9) * E ^ 2 + rho / 4 := by
    calc
      Probability.avg (fun pair : X × Y ↦
          if reinforcement pair.1 then mismatch pair else 0) ≤
          Probability.avg (fun pair : X × Y ↦
            ((if reinforcement pair.1 then |error pair| else 0) +
              (if reinforcement pair.1 then |F pair.1| else 0) +
              rho * (if reinforcement pair.1 then 1 else 0)) / 2) :=
        Probability.avg_le_avg hreinforcePoint
      _ = (Probability.avg (fun pair : X × Y ↦
              if reinforcement pair.1 then |error pair| else 0) +
            Probability.avg (fun pair : X × Y ↦
              if reinforcement pair.1 then |F pair.1| else 0) +
            rho * Probability.avg (fun pair : X × Y ↦
              if reinforcement pair.1 then 1 else 0)) / 2 := by
        rw [show (fun pair : X × Y ↦
            ((if reinforcement pair.1 then |error pair| else 0) +
              (if reinforcement pair.1 then |F pair.1| else 0) +
              rho * (if reinforcement pair.1 then 1 else 0)) / 2) =
            (fun pair ↦ (1 / 2 : ℝ) *
              ((if reinforcement pair.1 then |error pair| else 0) +
                (if reinforcement pair.1 then |F pair.1| else 0) +
                rho * (if reinforcement pair.1 then 1 else 0))) by
          funext pair
          ring]
        rw [Probability.avg_mul_left, Probability.avg_add, Probability.avg_add, Probability.avg_mul_left]
        ring
      _ ≤ (Real.sqrt (1 / 2) * E +
            (Real.sqrt (1 / 2) * E + (112 / 9) * E ^ 2) + rho * (1 / 2)) / 2 := by
        rw [hFProduct, hhalfProduct]
        gcongr
      _ = Real.sqrt (1 / 2) * E + (56 / 9) * E ^ 2 + rho / 4 := by ring
  unfold hammingDistance
  change Probability.avg mismatch ≤ 8 * E + rho
  calc
    Probability.avg mismatch = Probability.avg (fun pair : X × Y ↦
        (if ¬reinforcement pair.1 then mismatch pair else 0) +
          (if reinforcement pair.1 then mismatch pair else 0)) := by
      apply congrArg Probability.avg
      funext pair
      by_cases hreinforcement : reinforcement pair.1 <;> simp [hreinforcement]
    _ = Probability.avg (fun pair : X × Y ↦
          if ¬reinforcement pair.1 then mismatch pair else 0) +
        Probability.avg (fun pair : X × Y ↦
          if reinforcement pair.1 then mismatch pair else 0) := Probability.avg_add _ _
    _ ≤ (Real.sqrt (1 / 2) * E + rho / 2) +
        (Real.sqrt (1 / 2) * E + (56 / 9) * E ^ 2 + rho / 4) :=
      add_le_add hcancelAvg hreinforceAvg
    _ = 2 * Real.sqrt (1 / 2) * E + (56 / 9) * E ^ 2 + 3 * rho / 4 := by ring
    _ ≤ 8 * E + rho := stage24_crossRounding_numeric E rho hE hEOne hrhoNonneg

end
end Grassmann.BilinearForms
