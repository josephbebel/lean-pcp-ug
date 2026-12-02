import Gaussian.RobustBorell.TimeReversal.NormNoiseSens.Basics
import Gaussian.RobustBorell.TimeReversal.NormNoiseSens.Plackett
import Gaussian.RobustBorell.TimeReversal.NormNoiseSens.PaperHalfspace
import Gaussian.RobustBorell.TimeReversal.OUInnerProductHalfspace
import Gaussian.NoiseStability.Squared
import Gaussian.Bivariate.Coupling.TwoCoeff
import Gaussian.Isoperimetry.Euclidean.LinearFunctional
import Gaussian.OU.Range
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Time reversal: the time-shift bound for a halfspace

The upper bound displayed in the proof of the norm/noise-sensitivity lemma of Mossel–Neeman,
*Robust optimality of Gaussian noise stability*: for a halfspace `B`, the `L²` time-shift
distance of `P_t 1_B` satisfies

`E (P_t 1_B - P_{t+s} 1_B)^2 ≤ 2 s^2 * F''(2t)`

where `F(t) = E 1_B P_t 1_B` is the noise stability of `B` at time `t`. For
`B = {x | ⟪a, x⟫ ≥ b}` this is the diagonal orthant probability
`rectProbExpNeg (b/|a|) (b/|a|) t` of a bivariate Gaussian with correlation `exp(-t)`.

The proof follows the paper:

1. express `E (P_t 1_B - P_{t+s} 1_B)^2` as a second finite difference of `F`;
2. bound this finite difference using two applications of the mean value theorem; and
3. bound `F''` uniformly in the halfspace threshold by an explicit function `FppUb t` of `t`.

## Main results

* `rectProbExpNeg_diag_secondDiff_le`: the second-difference bound of step 2–3.
* `integral_sq_ornsteinUhlenbeck'_halfspace_timeShift_eq_rectProbExpNeg_diag_secondDiff`: the
  identity of step 1.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory Filter
open scoped Topology

noncomputable section

namespace NormNoiseSensPaper

local notation3 "Rn(" n ")" => (Fin n → ℝ)

/-! ## A uniform upper bound for the diagonal second derivative -/

/--
An explicit upper bound, uniform in the threshold parameter, for the diagonal second derivative
`F''(t)` in the time-shift bound `E (P_t 1_B - P_{t+s} 1_B)^2 ≤ 2 s^2 F''(2t)`.

The paper does not state this as a separate lemma; it makes the final constant `C(t)`
independent of the halfspace threshold.
-/
noncomputable def FppUb (t : ℝ) : ℝ :=
  (Real.exp (2 * t)) / (2 * Real.pi * (Real.exp (2 * t) - 1) ^ (3 / 2 : ℝ)) +
    (Real.exp (-1)) / (4 * Real.pi * Real.sqrt (Real.exp (2 * t) - 1))

lemma FppUb_nonneg (t : ℝ) (ht : 0 < t) : 0 ≤ FppUb t := by
  have hden_pos : 0 < Real.exp (2 * t) - 1 := exp_two_t_sub_one_pos t ht
  have hsqrt_pos : 0 < Real.sqrt (Real.exp (2 * t) - 1) := Real.sqrt_pos.2 hden_pos
  have hpow_pos : 0 < (Real.exp (2 * t) - 1) ^ (3 / 2 : ℝ) := by
    have : 0 < (Real.exp (2 * t) - 1) := hden_pos
    exact Real.rpow_pos_of_pos this _
  unfold FppUb
  have h1 : 0 ≤ (Real.exp (2 * t)) / (2 * Real.pi * (Real.exp (2 * t) - 1) ^ (3 / 2 : ℝ)) := by
    have hnum : 0 ≤ Real.exp (2 * t) := (Real.exp_pos _).le
    have hden : 0 < 2 * Real.pi * (Real.exp (2 * t) - 1) ^ (3 / 2 : ℝ) := by
      have : 0 < (2 * Real.pi : ℝ) := by positivity
      exact mul_pos this hpow_pos
    exact div_nonneg hnum hden.le
  have h2 :
      0 ≤ (Real.exp (-1)) / (4 * Real.pi * Real.sqrt (Real.exp (2 * t) - 1)) := by
    have hnum : 0 ≤ Real.exp (-1) := (Real.exp_pos _).le
    have hden : 0 < 4 * Real.pi * Real.sqrt (Real.exp (2 * t) - 1) := by
      have : 0 < (4 * Real.pi : ℝ) := by positivity
      exact mul_pos this hsqrt_pos
    exact div_nonneg hnum hden.le
  linarith

lemma exp_two_t_sub_one_le_of_le {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    Real.exp (2 * t₁) - 1 ≤ Real.exp (2 * t₂) - 1 := by
  have hexp : Real.exp (2 * t₁) ≤ Real.exp (2 * t₂) := by
    refine Real.exp_le_exp.2 ?_
    nlinarith
  linarith

lemma one_div_sqrt_le_one_div_sqrt_of_le {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    (1 / Real.sqrt y) ≤ (1 / Real.sqrt x) := by
  have hsqrt : Real.sqrt x ≤ Real.sqrt y := by
    exact Real.sqrt_le_sqrt hxy
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have := (one_div_le_one_div_of_le hsqrt_pos hsqrt)
  simpa [one_div] using this

lemma one_div_rpow_three_halves_le_one_div_rpow_three_halves_of_le {x y : ℝ}
    (hx : 0 < x) (hxy : x ≤ y) :
    (1 / y ^ (3 / 2 : ℝ)) ≤ (1 / x ^ (3 / 2 : ℝ)) := by
  have hp : (0 : ℝ) ≤ (3 / 2 : ℝ) := by norm_num
  have hpow : x ^ (3 / 2 : ℝ) ≤ y ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow hx.le hxy hp
  have hxpow_pos : 0 < x ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hx _
  have := (one_div_le_one_div_of_le hxpow_pos hpow)
  simpa [one_div] using this

lemma FppUb_term1_eq (t : ℝ) (ht : 0 < t) :
    (Real.exp (2 * t)) / (2 * Real.pi * (Real.exp (2 * t) - 1) ^ (3 / 2 : ℝ)) =
      (1 / (2 * Real.pi)) * (1 / Real.sqrt (Real.exp (2 * t) - 1) +
        1 / (Real.exp (2 * t) - 1) ^ (3 / 2 : ℝ)) := by
  set d : ℝ := Real.exp (2 * t) - 1
  have hd_pos : 0 < d := by simpa [d] using exp_two_t_sub_one_pos t ht
  have hd_ne : d ≠ 0 := ne_of_gt hd_pos
  have hexp : Real.exp (2 * t) = d + 1 := by
    simp [d]
  have hpow : d ^ (3 / 2 : ℝ) = d * Real.sqrt d := by
    calc
      d ^ (3 / 2 : ℝ) = d ^ ((1 : ℝ) + (1 / 2 : ℝ)) := by norm_num
      _ = d ^ (1 : ℝ) * d ^ (1 / 2 : ℝ) := by
            simpa using (Real.rpow_add hd_pos (1 : ℝ) (1 / 2 : ℝ))
      _ = d * d ^ (1 / 2 : ℝ) := by simp [Real.rpow_one]
      _ = d * Real.sqrt d := by simp [Real.sqrt_eq_rpow]
  have hdiv : d / (d ^ (3 / 2 : ℝ)) = 1 / Real.sqrt d := by
    calc
      d / (d ^ (3 / 2 : ℝ)) = d / (d * Real.sqrt d) := by simp [hpow]
      _ = d / d / Real.sqrt d := by
            simpa using (div_mul_eq_div_div d d (Real.sqrt d))
      _ = 1 / Real.sqrt d := by simp [div_self hd_ne]
  calc
    (Real.exp (2 * t)) / (2 * Real.pi * d ^ (3 / 2 : ℝ))
        = (d + 1) / (2 * Real.pi * d ^ (3 / 2 : ℝ)) := by simp [hexp]
    _ = (1 / (2 * Real.pi)) * ((d + 1) / (d ^ (3 / 2 : ℝ))) := by
          ring_nf
    _ = (1 / (2 * Real.pi)) * (d / (d ^ (3 / 2 : ℝ)) + 1 / (d ^ (3 / 2 : ℝ))) := by
          ring
    _ = (1 / (2 * Real.pi)) * (1 / Real.sqrt d + 1 / (d ^ (3 / 2 : ℝ))) := by
          simp [hdiv]
    _ = (1 / (2 * Real.pi)) * (1 / Real.sqrt (Real.exp (2 * t) - 1) +
          1 / (Real.exp (2 * t) - 1) ^ (3 / 2 : ℝ)) := by
          simp [d]

lemma FppUb_antitoneOn_Ioi : AntitoneOn FppUb (Set.Ioi (0 : ℝ)) := by
  intro t₁ ht₁ t₂ ht₂ ht₁₂
  have hd_le : Real.exp (2 * t₁) - 1 ≤ Real.exp (2 * t₂) - 1 :=
    exp_two_t_sub_one_le_of_le (t₁ := t₁) (t₂ := t₂) ht₁₂
  have hd_pos : 0 < Real.exp (2 * t₁) - 1 := exp_two_t_sub_one_pos t₁ ht₁
  have hsqrt_le :
      (1 / Real.sqrt (Real.exp (2 * t₂) - 1)) ≤ (1 / Real.sqrt (Real.exp (2 * t₁) - 1)) :=
    one_div_sqrt_le_one_div_sqrt_of_le hd_pos hd_le
  have hrpow_le :
      (1 / (Real.exp (2 * t₂) - 1) ^ (3 / 2 : ℝ)) ≤ (1 / (Real.exp (2 * t₁) - 1) ^ (3 / 2 : ℝ)) :=
    one_div_rpow_three_halves_le_one_div_rpow_three_halves_of_le hd_pos hd_le
  have hterm1 :
      (Real.exp (2 * t₂)) / (2 * Real.pi * (Real.exp (2 * t₂) - 1) ^ (3 / 2 : ℝ)) ≤
        (Real.exp (2 * t₁)) / (2 * Real.pi * (Real.exp (2 * t₁) - 1) ^ (3 / 2 : ℝ)) := by
    have ht₁' : 0 < t₁ := ht₁
    have ht₂' : 0 < t₂ := ht₂
    rw [FppUb_term1_eq (t := t₂) ht₂', FppUb_term1_eq (t := t₁) ht₁']
    have hcoeff : 0 ≤ (1 / (2 * Real.pi) : ℝ) := by positivity
    exact mul_le_mul_of_nonneg_left (add_le_add hsqrt_le hrpow_le) hcoeff
  have hterm2 :
      (Real.exp (-1)) / (4 * Real.pi * Real.sqrt (Real.exp (2 * t₂) - 1)) ≤
        (Real.exp (-1)) / (4 * Real.pi * Real.sqrt (Real.exp (2 * t₁) - 1)) := by
    have hcoeff : 0 ≤ (Real.exp (-1) / (4 * Real.pi) : ℝ) := by positivity
    have hrewrite (u : ℝ) :
        (Real.exp (-1)) / (4 * Real.pi * Real.sqrt u) =
          (Real.exp (-1) / (4 * Real.pi)) * (1 / Real.sqrt u) := by
      simp [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
    calc
      (Real.exp (-1)) / (4 * Real.pi * Real.sqrt (Real.exp (2 * t₂) - 1))
          = (Real.exp (-1) / (4 * Real.pi)) * (1 / Real.sqrt (Real.exp (2 * t₂) - 1)) := by
              simp [hrewrite]
      _ ≤ (Real.exp (-1) / (4 * Real.pi)) * (1 / Real.sqrt (Real.exp (2 * t₁) - 1)) := by
            exact mul_le_mul_of_nonneg_left hsqrt_le hcoeff
      _ = (Real.exp (-1)) / (4 * Real.pi * Real.sqrt (Real.exp (2 * t₁) - 1)) := by
            simp [hrewrite]
  unfold FppUb
  linarith

/-! ## The diagonal derivative closed form and its derivative -/

/-- The closed form of `d/dt rectProbExpNeg(a,a,t)` for `t > 0`:
`-(k_t t / (2π)) * exp(-a² / (1 + exp(-t)))` (see `deriv_rectProbExpNeg_diag_eq`). -/
private noncomputable def diagDeriv (a t : ℝ) : ℝ :=
  -((k_t t / (2 * Real.pi)) * Real.exp (-(a ^ 2) / (1 + Real.exp (-t))))

/-- The derivative in `t` of `diagDeriv a t` for `t > 0`, i.e. the diagonal second derivative
`F''(t)` of `F(t) = rectProbExpNeg(a,a,t)` (see `hasDerivAt_diagDeriv`). For `t > 0` both
summands are nonnegative. -/
private noncomputable def diagDerivDeriv (a t : ℝ) : ℝ :=
  (Real.exp (2 * t)) / (2 * Real.pi * (Real.exp (2 * t) - 1) ^ (3 / 2 : ℝ)) *
      Real.exp (-(a ^ 2) / (1 + Real.exp (-t))) +
    (k_t t / (2 * Real.pi)) *
        ((a ^ 2 * Real.exp (-t)) / (1 + Real.exp (-t)) ^ 2) *
          Real.exp (-(a ^ 2) / (1 + Real.exp (-t)))

lemma exp_neg_two_mul (t : ℝ) :
    Real.exp (-(2 * t)) = (Real.exp (-t)) ^ 2 := by
  calc
    Real.exp (-(2 * t)) = Real.exp ((-t) + (-t)) := by ring_nf
    _ = Real.exp (-t) * Real.exp (-t) := by simp [Real.exp_add]
    _ = (Real.exp (-t)) ^ 2 := by simp [pow_two]

lemma one_sub_exp_neg_two_mul (t : ℝ) :
    1 - Real.exp (-(2 * t)) = (1 - Real.exp (-t)) * (1 + Real.exp (-t)) := by
  rw [exp_neg_two_mul (t := t)]
  ring

lemma diag_fraction_eq (a t : ℝ) (ht : 0 < t) :
    (a ^ 2 - 2 * Real.exp (-t) * a * a + a ^ 2) / (2 * (1 - Real.exp (-(2 * t)))) =
      (a ^ 2) / (1 + Real.exp (-t)) := by
  set ρ : ℝ := Real.exp (-t)
  have hρ_lt1 : ρ < 1 := by
    simpa [ρ] using (Real.exp_lt_one_iff.2 (neg_lt_zero.2 ht))
  have hne : (1 - ρ) ≠ 0 := by linarith
  have hden_ne : (1 + ρ) ≠ 0 := by
    have : 0 < 1 + ρ := by positivity
    exact ne_of_gt this
  have hρ2 : Real.exp (-(2 * t)) = ρ ^ 2 := by
    simpa [ρ] using (exp_neg_two_mul (t := t))
  have hnum : a ^ 2 - 2 * ρ * a * a + a ^ 2 = 2 * a ^ 2 * (1 - ρ) := by ring
  have hden : 1 - ρ ^ 2 = (1 - ρ) * (1 + ρ) := by ring
  calc
    (a ^ 2 - 2 * Real.exp (-t) * a * a + a ^ 2) / (2 * (1 - Real.exp (-(2 * t))))
        = (a ^ 2 - 2 * ρ * a * a + a ^ 2) / (2 * (1 - ρ ^ 2)) := by
            simp [ρ, hρ2]
    _ = (2 * a ^ 2 * (1 - ρ)) / (2 * (1 - ρ ^ 2)) := by simp [hnum]
    _ = (2 * (a ^ 2 * (1 - ρ))) / (2 * (1 - ρ ^ 2)) := by ring
    _ = (a ^ 2 * (1 - ρ)) / (1 - ρ ^ 2) := by
          simpa [mul_assoc] using
            (mul_div_mul_left (c := (2 : ℝ)) (a := (a ^ 2 * (1 - ρ))) (b := (1 - ρ ^ 2))
              (by norm_num))
    _ = (a ^ 2 * (1 - ρ)) / ((1 - ρ) * (1 + ρ)) := by simp [hden]
    _ = (a ^ 2 * (1 - ρ)) / ((1 + ρ) * (1 - ρ)) := by ring
    _ = a ^ 2 / (1 + ρ) := by
          simpa [mul_assoc, mul_left_comm, mul_comm] using
            (mul_div_mul_right (c := (1 - ρ)) (a := (a ^ 2)) (b := (1 + ρ)) hne)
    _ = a ^ 2 / (1 + Real.exp (-t)) := by simp [ρ]

lemma deriv_rectProbExpNeg_diag_eq (a t : ℝ) (ht : 0 < t) :
    deriv (fun τ => rectProbExpNeg (u := a) (v := a) τ) t = diagDeriv a t := by
  have hderiv := NormNoiseSensPaper.deriv_rectProbExpNeg (u := a) (v := a) (t := t) ht
  rw [hderiv]
  unfold diagDeriv
  have hneg : -(2 * t) = -2 * t := by ring_nf
  have hExp : (Real.exp (-t)) ^ 2 = Real.exp (-(2 * t)) := by
    simpa using (exp_neg_two_mul (t := t)).symm
  have hsqrt :
      Real.sqrt (1 - (Real.exp (-t)) ^ 2) = Real.sqrt (1 - Real.exp (-2 * t)) := by
    rw [hExp]
    have hexp : Real.exp (-(2 * t)) = Real.exp (-2 * t) := by
      simp
    rw [hexp]
  have hfrac :
      (a ^ 2 - 2 * Real.exp (-t) * a * a + a ^ 2) / (2 * (1 - (Real.exp (-t)) ^ 2)) =
        a ^ 2 / (1 + Real.exp (-t)) := by
    have h := diag_fraction_eq (a := a) (t := t) ht
    simpa [hExp] using h
  have hnorm :
      Real.exp (-t) / Real.sqrt (1 - (Real.exp (-t)) ^ 2) = k_t t := by
    have := exp_neg_div_sqrt_one_sub_exp_neg_two_eq_k_t (t := t) ht
    simpa [hsqrt] using this
  -- The bivariate PDF on the diagonal, with the exponent simplified.
  have hpdf :
      bivariateGaussianPDF (Real.exp (-t)) a a =
        (2 * Real.pi * Real.sqrt (1 - (Real.exp (-t)) ^ 2))⁻¹ *
          Real.exp (-(a ^ 2) / (1 + Real.exp (-t))) := by
    unfold bivariateGaussianPDF
    dsimp
    have hexp :
        Real.exp (-(a ^ 2 - 2 * Real.exp (-t) * a * a + a ^ 2) / (2 * (1 - (Real.exp (-t)) ^ 2))) =
          Real.exp (-(a ^ 2) / (1 + Real.exp (-t))) := by
      set Q : ℝ := (a ^ 2 - 2 * Real.exp (-t) * a * a + a ^ 2)
      set den : ℝ := (2 * (1 - (Real.exp (-t)) ^ 2))
      have hneg : -(Q / den) = -(a ^ 2 / (1 + Real.exp (-t))) := by
        simpa [Q, den] using congrArg Neg.neg hfrac
      calc
        Real.exp (-Q / den) = Real.exp (-(Q / den)) := by
          simpa [Q, den] using congrArg Real.exp (neg_div den Q)
        _ = Real.exp (-(a ^ 2 / (1 + Real.exp (-t)))) := by
          exact congrArg Real.exp hneg
        _ = Real.exp (-(a ^ 2) / (1 + Real.exp (-t))) := by
          simp [neg_div]
    rw [hexp]
  -- match the closed form `diagDeriv`
  have hfactor :
      Real.exp (-t) * (2 * Real.pi * Real.sqrt (1 - (Real.exp (-t)) ^ 2))⁻¹ =
        (Real.exp (-t) / Real.sqrt (1 - (Real.exp (-t)) ^ 2)) / (2 * Real.pi) := by
    calc
      Real.exp (-t) * (2 * Real.pi * Real.sqrt (1 - (Real.exp (-t)) ^ 2))⁻¹
          = Real.exp (-t) / (2 * Real.pi * Real.sqrt (1 - (Real.exp (-t)) ^ 2)) := by
              simp [div_eq_mul_inv]
      _ = Real.exp (-t) / (Real.sqrt (1 - (Real.exp (-t)) ^ 2) * (2 * Real.pi)) := by
            simp [mul_assoc, mul_comm]
      _ = Real.exp (-t) / Real.sqrt (1 - (Real.exp (-t)) ^ 2) / (2 * Real.pi) := by
            simpa using
              (div_mul_eq_div_div (Real.exp (-t)) (Real.sqrt (1 - (Real.exp (-t)) ^ 2)) (2 * Real.pi))
      _ = (Real.exp (-t) / Real.sqrt (1 - (Real.exp (-t)) ^ 2)) / (2 * Real.pi) := by
            simp [div_div]
  calc
    (-(Real.exp (-t)) * bivariateGaussianPDF (Real.exp (-t)) a a)
        = -((Real.exp (-t)) * bivariateGaussianPDF (Real.exp (-t)) a a) := by ring
    _ = -((Real.exp (-t)) * ((2 * Real.pi * Real.sqrt (1 - (Real.exp (-t)) ^ 2))⁻¹ *
          Real.exp (-(a ^ 2) / (1 + Real.exp (-t))))) := by simp [hpdf]
    _ = -(((Real.exp (-t) / Real.sqrt (1 - (Real.exp (-t)) ^ 2)) / (2 * Real.pi)) *
          Real.exp (-(a ^ 2) / (1 + Real.exp (-t)))) := by
          calc
            -(Real.exp (-t) * ((2 * Real.pi * Real.sqrt (1 - (Real.exp (-t)) ^ 2))⁻¹ *
                  Real.exp (-(a ^ 2) / (1 + Real.exp (-t)))))
                = -(Real.exp (-t) * (2 * Real.pi * Real.sqrt (1 - (Real.exp (-t)) ^ 2))⁻¹ *
                    Real.exp (-(a ^ 2) / (1 + Real.exp (-t)))) := by
                      simp [mul_assoc]
            _ = -(Real.exp (-t) / Real.sqrt (1 - (Real.exp (-t)) ^ 2) / (2 * Real.pi) *
                    Real.exp (-(a ^ 2) / (1 + Real.exp (-t)))) := by
                      calc
                        -(Real.exp (-t) * (2 * Real.pi * Real.sqrt (1 - (Real.exp (-t)) ^ 2))⁻¹ *
                              Real.exp (-(a ^ 2) / (1 + Real.exp (-t))))
                            =
                            -((Real.exp (-t) * (2 * Real.pi * Real.sqrt (1 - (Real.exp (-t)) ^ 2))⁻¹) *
                                Real.exp (-(a ^ 2) / (1 + Real.exp (-t)))) := by
                                  simp [mul_assoc]
                        _ = -((Real.exp (-t) / Real.sqrt (1 - (Real.exp (-t)) ^ 2) / (2 * Real.pi)) *
                                Real.exp (-(a ^ 2) / (1 + Real.exp (-t)))) := by
                                  rw [hfactor]
                        _ =
                            -(Real.exp (-t) / Real.sqrt (1 - (Real.exp (-t)) ^ 2) / (2 * Real.pi) *
                                Real.exp (-(a ^ 2) / (1 + Real.exp (-t)))) := by
                                  simp
    _ = -(((k_t t) / (2 * Real.pi)) * Real.exp (-(a ^ 2) / (1 + Real.exp (-t)))) := by
          simp [hnorm, mul_comm]

/-! ### Derivative facts for the diagonal Plackett expression -/

lemma hasDerivAt_k_t (t : ℝ) (ht : 0 < t) :
    HasDerivAt k_t (-(Real.exp (2 * t)) / (Real.exp (2 * t) - 1) ^ (3 / 2 : ℝ)) t := by
  -- Work locally on `Ioi 0` so the `if`-branch in `k_t` is stable.
  have hEq :
      (fun τ : ℝ => k_t τ) =ᶠ[𝓝 t] (fun τ : ℝ => 1 / Real.sqrt (Real.exp (2 * τ) - 1)) := by
    have hmem : Set.Ioi (0 : ℝ) ∈ 𝓝 t := Ioi_mem_nhds ht
    filter_upwards [hmem] with τ hτ
    have hτ0 : ¬ τ ≤ 0 := not_le.mpr hτ
    simp [k_t, k_t', hτ0]
  have hpos : 0 < Real.exp (2 * t) - 1 := exp_two_t_sub_one_pos t ht
  have hne : Real.exp (2 * t) - 1 ≠ 0 := (ne_of_gt hpos)
  -- Derivative of the smooth branch `τ ↦ 1 / sqrt(exp(2τ) - 1)`.
  have hsmooth :
      HasDerivAt (fun τ : ℝ => 1 / Real.sqrt (Real.exp (2 * τ) - 1))
        (-(Real.exp (2 * t)) / (Real.exp (2 * t) - 1) ^ (3 / 2 : ℝ)) t := by
    -- inner derivative `τ ↦ exp(2τ) - 1`
    have hmul : HasDerivAt (fun τ : ℝ => 2 * τ) (2 : ℝ) t := by
      simpa using (hasDerivAt_const_mul (2 : ℝ) : HasDerivAt (fun y : ℝ => 2 * y) 2 t)
    have hexp : HasDerivAt (fun τ : ℝ => Real.exp (2 * τ)) (Real.exp (2 * t) * 2) t := by
      have h := (Real.hasDerivAt_exp (2 * t)).comp t hmul
      change HasDerivAt (fun τ : ℝ => Real.exp (2 * τ)) (Real.exp (2 * t) * 2) t at h
      simpa [mul_assoc] using h
    have hg : HasDerivAt (fun τ : ℝ => Real.exp (2 * τ) - 1) (Real.exp (2 * t) * 2) t := by
      simpa using (hexp.sub_const (1 : ℝ))
    -- derivative of `sqrt` at a positive point
    have hsqrt :
        HasDerivAt (fun τ : ℝ => Real.sqrt (Real.exp (2 * τ) - 1))
          ((1 / (2 * Real.sqrt (Real.exp (2 * t) - 1))) * (Real.exp (2 * t) * 2)) t := by
      have h_sqrt0 : (Real.exp (2 * t) - 1) ≠ 0 := hne
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hg.sqrt h_sqrt0
    -- derivative of the reciprocal
    have hsqrt_ne : Real.sqrt (Real.exp (2 * t) - 1) ≠ 0 := by
      have : 0 < Real.sqrt (Real.exp (2 * t) - 1) := Real.sqrt_pos.2 hpos
      exact ne_of_gt this
    have hinv :
        HasDerivAt (fun τ : ℝ => (Real.sqrt (Real.exp (2 * τ) - 1))⁻¹)
          (-( (1 / (2 * Real.sqrt (Real.exp (2 * t) - 1))) * (Real.exp (2 * t) * 2)) /
            (Real.sqrt (Real.exp (2 * t) - 1)) ^ 2) t := by
      have h := hsqrt.inv hsqrt_ne
      change HasDerivAt (fun τ : ℝ => (Real.sqrt (Real.exp (2 * τ) - 1))⁻¹)
        (-((1 / (2 * Real.sqrt (Real.exp (2 * t) - 1))) * (Real.exp (2 * t) * 2)) /
          (Real.sqrt (Real.exp (2 * t) - 1)) ^ 2) t at h
      simpa using h
    have hpow :
        (Real.exp (2 * t) - 1) ^ (3 / 2 : ℝ) =
          (Real.exp (2 * t) - 1) * Real.sqrt (Real.exp (2 * t) - 1) := by
      have : 0 < Real.exp (2 * t) - 1 := hpos
      calc
        (Real.exp (2 * t) - 1) ^ (3 / 2 : ℝ)
            = (Real.exp (2 * t) - 1) ^ ((1 : ℝ) + (1 / 2 : ℝ)) := by norm_num
        _ = (Real.exp (2 * t) - 1) ^ (1 : ℝ) * (Real.exp (2 * t) - 1) ^ (1 / 2 : ℝ) := by
              simpa using (Real.rpow_add this (1 : ℝ) (1 / 2 : ℝ))
        _ = (Real.exp (2 * t) - 1) * (Real.exp (2 * t) - 1) ^ (1 / 2 : ℝ) := by
              simp [Real.rpow_one]
        _ = (Real.exp (2 * t) - 1) * Real.sqrt (Real.exp (2 * t) - 1) := by
              simp [Real.sqrt_eq_rpow]
    have hsqrt_sq :
        (Real.sqrt (Real.exp (2 * t) - 1)) ^ 2 = Real.exp (2 * t) - 1 := by
      simpa [pow_two] using (Real.sq_sqrt (show 0 ≤ Real.exp (2 * t) - 1 by linarith [hpos]))
    have hstep1 :
        (1 / (2 * Real.sqrt (Real.exp (2 * t) - 1))) * (Real.exp (2 * t) * 2) =
          Real.exp (2 * t) / Real.sqrt (Real.exp (2 * t) - 1) := by
      -- Cancel the factor `2` without `ring_nf` (avoids `Nat.rawCast` artifacts).
      have h2 : (2 : ℝ) ≠ 0 := by norm_num
      calc
        (1 / (2 * Real.sqrt (Real.exp (2 * t) - 1))) * (Real.exp (2 * t) * 2)
            = (Real.exp (2 * t) * 2) / (2 * Real.sqrt (Real.exp (2 * t) - 1)) := by
                simp [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
        _ = (2 * Real.exp (2 * t)) / (2 * Real.sqrt (Real.exp (2 * t) - 1)) := by
              simp [mul_comm]
        _ = Real.exp (2 * t) / Real.sqrt (Real.exp (2 * t) - 1) := by
              simpa using (mul_div_mul_left (a := Real.exp (2 * t))
                (b := Real.sqrt (Real.exp (2 * t) - 1)) (c := (2 : ℝ)) h2)
    have hder_simplify :
        -((1 / (2 * Real.sqrt (Real.exp (2 * t) - 1))) * (Real.exp (2 * t) * 2) /
            (Real.sqrt (Real.exp (2 * t) - 1)) ^ 2)
          = (-(Real.exp (2 * t)) / (Real.exp (2 * t) - 1) ^ (3 / 2 : ℝ)) := by
      set g : ℝ := Real.exp (2 * t) - 1
      have hg_pos : 0 < g := by simpa [g] using hpos
      have hsqrt_sq' : (Real.sqrt g) ^ 2 = g := by
        simpa [g, pow_two] using (Real.sq_sqrt (show 0 ≤ g by linarith [hg_pos]))
      have hpow' : g ^ (3 / 2 : ℝ) = g * Real.sqrt g := by
        simpa [g] using hpow
      calc
        -((1 / (2 * Real.sqrt g)) * (Real.exp (2 * t) * 2) / (Real.sqrt g) ^ 2)
            = -(Real.exp (2 * t) / (Real.sqrt g * (Real.sqrt g) ^ 2)) := by
                ring_nf
        _ = -(Real.exp (2 * t) / (g * Real.sqrt g)) := by
              simp [hsqrt_sq', mul_comm]
        _ = (-(Real.exp (2 * t)) / (g * Real.sqrt g)) := by
              simp [div_eq_mul_inv, mul_comm]
        _ = (-(Real.exp (2 * t)) / (g ^ (3 / 2 : ℝ))) := by
              simp [hpow']
        _ = (-(Real.exp (2 * t)) / (Real.exp (2 * t) - 1) ^ (3 / 2 : ℝ)) := by
              simp [g]
    have : HasDerivAt (fun τ : ℝ => 1 / Real.sqrt (Real.exp (2 * τ) - 1))
        (-(Real.exp (2 * t)) / (Real.exp (2 * t) - 1) ^ (3 / 2 : ℝ)) t := by
      have htmp :
          HasDerivAt (fun τ : ℝ => 1 / Real.sqrt (Real.exp (2 * τ) - 1))
            (-(1 / (2 * Real.sqrt (Real.exp (2 * t) - 1)) * (Real.exp (2 * t) * 2)) /
              (Real.sqrt (Real.exp (2 * t) - 1)) ^ 2) t := by
        simpa [div_eq_mul_inv, one_mul] using hinv
      convert htmp using 1
      · simpa [neg_div] using hder_simplify.symm
    exact this
  exact (hsmooth.congr_of_eventuallyEq hEq)

lemma hasDerivAt_exp_neg_a2_div_one_add_exp_neg (a t : ℝ) :
    HasDerivAt (fun τ : ℝ => Real.exp (-(a ^ 2) / (1 + Real.exp (-τ))))
      (-(a ^ 2 * Real.exp (-t)) / (1 + Real.exp (-t)) ^ 2 *
        Real.exp (-(a ^ 2) / (1 + Real.exp (-t)))) t := by
  have hneg : HasDerivAt (fun τ : ℝ => -τ) (-1 : ℝ) t := by
    simpa using (hasDerivAt_neg t)
  have hexpneg : HasDerivAt (fun τ : ℝ => Real.exp (-τ)) (-Real.exp (-t)) t := by
    simpa using hneg.exp
  have hadd : HasDerivAt (fun τ : ℝ => 1 + Real.exp (-τ)) (-Real.exp (-t)) t := by
    simpa using (hexpneg.const_add (1 : ℝ))
  have hne : (1 + Real.exp (-t)) ≠ 0 := by
    have : 0 < (1 + Real.exp (-t)) := by positivity
    exact ne_of_gt this
  have hinv :
      HasDerivAt (fun τ : ℝ => (1 + Real.exp (-τ))⁻¹)
        (Real.exp (-t) / (1 + Real.exp (-t)) ^ 2) t := by
    have h := hadd.inv hne
    change HasDerivAt (fun τ : ℝ => (1 + Real.exp (-τ))⁻¹)
      (-(-Real.exp (-t)) / (1 + Real.exp (-t)) ^ 2) t at h
    simpa [div_eq_mul_inv, pow_two, mul_assoc, mul_left_comm, mul_comm] using h
  have hu :
      HasDerivAt (fun τ : ℝ => -(a ^ 2) / (1 + Real.exp (-τ)))
        (-(a ^ 2) * (Real.exp (-t) / (1 + Real.exp (-t)) ^ 2)) t := by
    simpa [div_eq_mul_inv, mul_assoc] using hinv.const_mul (-(a ^ 2))
  have hcomp :
      HasDerivAt (fun τ : ℝ => Real.exp (-(a ^ 2) / (1 + Real.exp (-τ))))
        (Real.exp (-(a ^ 2) / (1 + Real.exp (-t))) *
          (-(a ^ 2) * (Real.exp (-t) / (1 + Real.exp (-t)) ^ 2))) t := by
    simpa using hu.exp
  convert hcomp using 1
  · -- the derivative values agree
    ring_nf

lemma hasDerivAt_diagDeriv (a t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun τ => diagDeriv a τ) (diagDerivDeriv a t) t := by
  -- Product rule.
  unfold diagDeriv diagDerivDeriv
  have hk : HasDerivAt (fun τ : ℝ => k_t τ / (2 * Real.pi))
      (-(Real.exp (2 * t)) / (Real.exp (2 * t) - 1) ^ (3 / 2 : ℝ) / (2 * Real.pi)) t := by
    simpa using (hasDerivAt_k_t (t := t) ht).div_const (2 * Real.pi)
  have hE :
      HasDerivAt (fun τ : ℝ => Real.exp (-(a ^ 2) / (1 + Real.exp (-τ))))
        (-(a ^ 2 * Real.exp (-t)) / (1 + Real.exp (-t)) ^ 2 *
          Real.exp (-(a ^ 2) / (1 + Real.exp (-t)))) t :=
    hasDerivAt_exp_neg_a2_div_one_add_exp_neg (a := a) (t := t)
  have hprod :
      HasDerivAt
          (fun τ : ℝ => (k_t τ / (2 * Real.pi)) * Real.exp (-(a ^ 2) / (1 + Real.exp (-τ))))
        ((-(Real.exp (2 * t)) / (Real.exp (2 * t) - 1) ^ (3 / 2 : ℝ) / (2 * Real.pi)) *
            Real.exp (-(a ^ 2) / (1 + Real.exp (-t))) +
          (k_t t / (2 * Real.pi)) *
            (-(a ^ 2 * Real.exp (-t)) / (1 + Real.exp (-t)) ^ 2 *
              Real.exp (-(a ^ 2) / (1 + Real.exp (-t))))) t := by
    have h := hk.mul hE
    change HasDerivAt
      (fun τ : ℝ => (k_t τ / (2 * Real.pi)) *
        Real.exp (-(a ^ 2) / (1 + Real.exp (-τ))))
      ((-(Real.exp (2 * t)) / (Real.exp (2 * t) - 1) ^ (3 / 2 : ℝ) / (2 * Real.pi)) *
          Real.exp (-(a ^ 2) / (1 + Real.exp (-t))) +
        (k_t t / (2 * Real.pi)) *
          (-(a ^ 2 * Real.exp (-t)) / (1 + Real.exp (-t)) ^ 2 *
            Real.exp (-(a ^ 2) / (1 + Real.exp (-t))))) t at h
    simpa [mul_assoc, mul_left_comm, mul_comm, add_comm, add_left_comm, add_assoc] using h
  have hneg :
      HasDerivAt
          (fun τ : ℝ => -((k_t τ / (2 * Real.pi)) *
            Real.exp (-(a ^ 2) / (1 + Real.exp (-τ)))))
          (-((-(Real.exp (2 * t)) / (Real.exp (2 * t) - 1) ^ (3 / 2 : ℝ) / (2 * Real.pi)) *
              Real.exp (-(a ^ 2) / (1 + Real.exp (-t))) +
            (k_t t / (2 * Real.pi)) *
              (-(a ^ 2 * Real.exp (-t)) / (1 + Real.exp (-t)) ^ 2 *
                Real.exp (-(a ^ 2) / (1 + Real.exp (-t)))))) t := by
    simpa [neg_mul] using hprod.const_mul (-1 : ℝ)
  convert hneg using 1
  · ring_nf

lemma diagDerivDeriv_le_FppUb (a t : ℝ) (ht : 0 < t) :
    diagDerivDeriv a t ≤ FppUb t := by
  set E : ℝ := Real.exp (-(a ^ 2) / (1 + Real.exp (-t)))
  have hE_le_one : E ≤ 1 := by
    have harg : (-(a ^ 2) / (1 + Real.exp (-t))) ≤ 0 := by
      have hden : 0 < (1 + Real.exp (-t)) := by positivity
      have hnum : 0 ≤ a ^ 2 := by nlinarith
      have : 0 ≤ (a ^ 2) / (1 + Real.exp (-t)) := div_nonneg hnum hden.le
      have h' : -((a ^ 2) / (1 + Real.exp (-t))) ≤ 0 := neg_nonpos.2 this
      simpa [neg_div] using h'
    simpa [E] using (Real.exp_le_one_iff.2 harg)
  -- `a² exp(-a²/c) ≤ c e^{-1}` with `c = 1 + e^{-t}`
  have hmul_exp : a ^ 2 * E ≤ (1 + Real.exp (-t)) * Real.exp (-1) := by
    set y : ℝ := (a ^ 2) / (1 + Real.exp (-t))
    have hy : 0 ≤ y := by
      have hden : 0 < (1 + Real.exp (-t)) := by positivity
      exact div_nonneg (by nlinarith) hden.le
    have h_main : y * Real.exp (-y) ≤ Real.exp (-1) := Real.mul_exp_neg_le_exp_neg_one y
    have hrew : a ^ 2 * E = (1 + Real.exp (-t)) * (y * Real.exp (-y)) := by
      have hden_ne : (1 + Real.exp (-t)) ≠ 0 := by
        have : 0 < (1 + Real.exp (-t)) := by positivity
        exact ne_of_gt this
      have hE' : E = Real.exp (-y) := by
        simp [E, y, neg_div]
      have ha : a ^ 2 = (1 + Real.exp (-t)) * y := by
        simpa [y, hden_ne, mul_div_cancel_left₀] using
          (mul_div_cancel₀ (a ^ 2) hden_ne).symm
      calc
        a ^ 2 * E = ((1 + Real.exp (-t)) * y) * Real.exp (-y) := by simp [ha, hE', mul_assoc]
        _ = (1 + Real.exp (-t)) * (y * Real.exp (-y)) := by ring
    calc
      a ^ 2 * E = (1 + Real.exp (-t)) * (y * Real.exp (-y)) := hrew
      _ ≤ (1 + Real.exp (-t)) * Real.exp (-1) := by
        have hfac : 0 ≤ (1 + Real.exp (-t)) := by positivity
        exact mul_le_mul_of_nonneg_left h_main hfac
  -- `e^{-t}/(1 + e^{-t}) ≤ 1/2`, since `e^{-t} ≤ 1` for `t ≥ 0`
  have hfrac_le_half : Real.exp (-t) / (1 + Real.exp (-t)) ≤ (1 / 2 : ℝ) := by
    have hx1 : Real.exp (-t) ≤ 1 := by
      have : (-t) ≤ 0 := by linarith
      simpa using (Real.exp_le_one_iff.2 this)
    have hden : 0 < (1 + Real.exp (-t)) := by positivity
    have : Real.exp (-t) ≤ (1 / 2 : ℝ) * (1 + Real.exp (-t)) := by nlinarith
    have := (div_le_iff₀ hden).2 this
    simpa [mul_assoc, mul_left_comm, mul_comm, div_eq_mul_inv] using this
  have ht0 : ¬ t ≤ 0 := not_le.mpr ht
  have hk_simp : k_t t = 1 / Real.sqrt (Real.exp (2 * t) - 1) := by
    simp [k_t, k_t', ht0]
  have hterm1 :
      (Real.exp (2 * t)) / (2 * Real.pi * (Real.exp (2 * t) - 1) ^ (3 / 2 : ℝ)) * E ≤
        (Real.exp (2 * t)) / (2 * Real.pi * (Real.exp (2 * t) - 1) ^ (3 / 2 : ℝ)) := by
    have hnonneg :
        0 ≤ (Real.exp (2 * t)) / (2 * Real.pi * (Real.exp (2 * t) - 1) ^ (3 / 2 : ℝ)) := by
      have hnum : 0 ≤ Real.exp (2 * t) := (Real.exp_pos _).le
      have hden_pos : 0 < Real.exp (2 * t) - 1 := exp_two_t_sub_one_pos t ht
      have hpow_pos : 0 < (Real.exp (2 * t) - 1) ^ (3 / 2 : ℝ) :=
        Real.rpow_pos_of_pos hden_pos _
      have hden : 0 < (2 * Real.pi : ℝ) * (Real.exp (2 * t) - 1) ^ (3 / 2 : ℝ) := by
        have : 0 < (2 * Real.pi : ℝ) := by positivity
        exact mul_pos this hpow_pos
      exact div_nonneg hnum hden.le
    simpa [mul_assoc] using (mul_le_mul_of_nonneg_left hE_le_one hnonneg)
  have hterm2 :
      (k_t t / (2 * Real.pi)) * ((a ^ 2 * Real.exp (-t)) / (1 + Real.exp (-t)) ^ 2) * E ≤
        (Real.exp (-1)) / (4 * Real.pi * Real.sqrt (Real.exp (2 * t) - 1)) := by
    have hden_pos : 0 < (1 + Real.exp (-t)) := by positivity
    have hmid :
        ((a ^ 2 * Real.exp (-t)) / (1 + Real.exp (-t)) ^ 2) * E ≤ (Real.exp (-1)) / 2 := by
      calc
        ((a ^ 2 * Real.exp (-t)) / (1 + Real.exp (-t)) ^ 2) * E
            = (Real.exp (-t) / (1 + Real.exp (-t)) ^ 2) * (a ^ 2 * E) := by ring_nf
        _ ≤ (Real.exp (-t) / (1 + Real.exp (-t)) ^ 2) * ((1 + Real.exp (-t)) * Real.exp (-1)) := by
          have hnonneg : 0 ≤ Real.exp (-t) / (1 + Real.exp (-t)) ^ 2 := by
            have hnum : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
            have hden : 0 ≤ (1 + Real.exp (-t)) ^ 2 := by positivity
            exact div_nonneg hnum hden
          exact mul_le_mul_of_nonneg_left hmul_exp hnonneg
        _ = Real.exp (-1) * (Real.exp (-t) / (1 + Real.exp (-t))) := by
          field_simp [hden_pos.ne']
        _ ≤ Real.exp (-1) * (1 / 2 : ℝ) := by
          have hnonneg : 0 ≤ Real.exp (-1) := (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_left hfrac_le_half hnonneg
        _ = (Real.exp (-1)) / 2 := by ring_nf
    have hk_nonneg : 0 ≤ (k_t t / (2 * Real.pi)) := by
      have hk : 0 ≤ k_t t := (k_t_pos t ht).le
      have hden : 0 ≤ (2 * Real.pi : ℝ) := by positivity
      exact div_nonneg hk hden
    calc
      (k_t t / (2 * Real.pi)) * ((a ^ 2 * Real.exp (-t)) / (1 + Real.exp (-t)) ^ 2) * E
          ≤ (k_t t / (2 * Real.pi)) * ((Real.exp (-1)) / 2) := by
            simpa [mul_assoc] using (mul_le_mul_of_nonneg_left hmid hk_nonneg)
      _ = (Real.exp (-1)) / (4 * Real.pi) * (k_t t) := by ring_nf
      _ = (Real.exp (-1)) / (4 * Real.pi * Real.sqrt (Real.exp (2 * t) - 1)) := by
        simp [hk_simp, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
  unfold diagDerivDeriv FppUb
  have hE : Real.exp (-(a ^ 2) / (1 + Real.exp (-t))) = E := by simp [E]
  simp [hE, mul_assoc, mul_left_comm, mul_comm] at hterm1 hterm2 ⊢
  linarith [hterm1, hterm2]

/-! ## The time-shift bound as a rectangle-probability inequality -/

/--
The time-shift bound `E (P_t 1_B - P_{t+s} 1_B)^2 ≤ 2 s^2 F''(2t)`, written in terms of the
diagonal rectangle probability `F(τ) = rectProbExpNeg(a,a,τ)`: for every threshold `a`, `t > 0`
and `s ≥ 0`,
`F(2t) - 2 F(2t+s) + F(2t+2s) ≤ 2 s^2 FppUb(2t)`.

By `integral_sq_ornsteinUhlenbeck'_halfspace_timeShift_eq_rectProbExpNeg_diag_secondDiff`, the
left side equals `E (P_t 1_B - P_{t+s} 1_B)^2` for a halfspace `B`.
-/
theorem rectProbExpNeg_diag_secondDiff_le
    (a t s : ℝ) (ht : 0 < t) (hs : 0 ≤ s) :
    rectProbExpNeg (u := a) (v := a) (2 * t) -
        2 * rectProbExpNeg (u := a) (v := a) (2 * t + s) +
          rectProbExpNeg (u := a) (v := a) (2 * t + 2 * s) ≤
      2 * s ^ 2 * FppUb (2 * t) := by
  classical
  by_cases hs0 : s = 0
  · subst hs0
    have hL :
        rectProbExpNeg (u := a) (v := a) (2 * t) -
            2 * rectProbExpNeg (u := a) (v := a) (2 * t) +
              rectProbExpNeg (u := a) (v := a) (2 * t) = 0 := by
      ring
    simp [hL]
  have hs_pos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
  set x : ℝ := 2 * t
  set y : ℝ := 2 * t + s
  set z : ℝ := 2 * t + 2 * s
  have hx : 0 < x := by
    simp [x]
    linarith
  have hxy : x < y := by
    simp [x, y]
    linarith
  have hyz : y < z := by
    simp [y, z]
    linarith
  -- Mean value theorem on `F(τ) = rectProbExpNeg(a,a,τ)` on `[x,y]` and `[y,z]`.
  let F : ℝ → ℝ := fun τ => rectProbExpNeg (u := a) (v := a) τ
  have hcont_xy : ContinuousOn F (Set.Icc x y) := by
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le hx hu.1
    exact (NormNoiseSensPaper.hasDerivAt_rectProbExpNeg (u := a) (v := a) (t := u) hu_pos).continuousAt.continuousWithinAt
  have hdiff_xy : DifferentiableOn ℝ F (Set.Ioo x y) := by
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le hx (le_of_lt hu.1)
    exact (NormNoiseSensPaper.hasDerivAt_rectProbExpNeg (u := a) (v := a) (t := u) hu_pos).differentiableAt.differentiableWithinAt
  have hcont_yz : ContinuousOn F (Set.Icc y z) := by
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le (lt_trans hx hxy) hu.1
    exact (NormNoiseSensPaper.hasDerivAt_rectProbExpNeg (u := a) (v := a) (t := u) hu_pos).continuousAt.continuousWithinAt
  have hdiff_yz : DifferentiableOn ℝ F (Set.Ioo y z) := by
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le (lt_trans hx hxy) (le_of_lt hu.1)
    exact (NormNoiseSensPaper.hasDerivAt_rectProbExpNeg (u := a) (v := a) (t := u) hu_pos).differentiableAt.differentiableWithinAt
  rcases exists_deriv_eq_slope F hxy hcont_xy hdiff_xy with ⟨c₁, hc₁, hc₁deriv⟩
  rcases exists_deriv_eq_slope F hyz hcont_yz hdiff_yz with ⟨c₂, hc₂, hc₂deriv⟩
  have hc₁_pos : 0 < c₁ := lt_trans hx hc₁.1
  have hc₂_pos : 0 < c₂ := lt_trans (lt_trans hx hxy) hc₂.1
  have hFyFx :
      F y - F x = (y - x) * deriv F c₁ := by
    have hne : (y - x) ≠ 0 := by linarith [hxy.ne']
    have hmul : deriv F c₁ * (y - x) = F y - F x := (eq_div_iff hne).1 hc₁deriv
    calc
      F y - F x = deriv F c₁ * (y - x) := by simpa using hmul.symm
      _ = (y - x) * deriv F c₁ := by simp [mul_comm]
  have hFzFy :
      F z - F y = (z - y) * deriv F c₂ := by
    have hne : (z - y) ≠ 0 := by linarith [hyz.ne']
    have hmul : deriv F c₂ * (z - y) = F z - F y := (eq_div_iff hne).1 hc₂deriv
    calc
      F z - F y = deriv F c₂ * (z - y) := by simpa using hmul.symm
      _ = (z - y) * deriv F c₂ := by simp [mul_comm]
  have hstep : F x - 2 * F y + F z = (y - x) * (deriv F c₂ - deriv F c₁) := by
    -- `F x - 2 F y + F z = (F z - F y) - (F y - F x)`
    have : F x - 2 * F y + F z = (F z - F y) - (F y - F x) := by ring
    rw [this]
    have hyx : y - x = s := by simp [x, y]
    have hzy : z - y = s := by
      simp [y, z]
      ring
    rw [hFzFy, hFyFx, hzy, hyx]
    ring
  -- Convert `deriv F` into `diagDeriv`, and apply MVT to `diagDeriv` on `[c₁,c₂]`.
  have hc₁c₂ : c₁ < c₂ := lt_trans hc₁.2 hc₂.1
  have hdiagDeriv_c₁ : deriv F c₁ = diagDeriv a c₁ := by
    simpa [F] using deriv_rectProbExpNeg_diag_eq (a := a) (t := c₁) hc₁_pos
  have hdiagDeriv_c₂ : deriv F c₂ = diagDeriv a c₂ := by
    simpa [F] using deriv_rectProbExpNeg_diag_eq (a := a) (t := c₂) hc₂_pos
  let G : ℝ → ℝ := fun τ => diagDeriv a τ
  have hGcont : ContinuousOn G (Set.Icc c₁ c₂) := by
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le hc₁_pos hu.1
    exact (hasDerivAt_diagDeriv (a := a) (t := u) hu_pos).continuousAt.continuousWithinAt
  have hGderiv : ∀ u ∈ Set.Ioo c₁ c₂, HasDerivAt G (diagDerivDeriv a u) u := by
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le hc₁_pos (le_of_lt hu.1)
    simpa [G] using hasDerivAt_diagDeriv (a := a) (t := u) hu_pos
  rcases exists_hasDerivAt_eq_slope G (fun u => diagDerivDeriv a u) hc₁c₂ hGcont hGderiv with
    ⟨c₃, hc₃, hc₃eq⟩
  have hc₃_pos : 0 < c₃ := lt_trans hc₁_pos hc₃.1
  have hGdiff :
      G c₂ - G c₁ = (c₂ - c₁) * diagDerivDeriv a c₃ := by
    have hne : (c₂ - c₁) ≠ 0 := by linarith [hc₁c₂.ne']
    have hmul :
        diagDerivDeriv a c₃ * (c₂ - c₁) = (G c₂ - G c₁) := (eq_div_iff hne).1 hc₃eq
    calc
      G c₂ - G c₁ = diagDerivDeriv a c₃ * (c₂ - c₁) := by simpa using hmul.symm
      _ = (c₂ - c₁) * diagDerivDeriv a c₃ := by simp [mul_comm]
  -- `c₂ - c₁ ≤ 2 s`
  have hc₂c₁_le : c₂ - c₁ ≤ 2 * s := by
    have hc₁_ge_x : x < c₁ := hc₁.1
    have hc₂_le_z : c₂ < z := hc₂.2
    have : c₂ - c₁ < z - x := by linarith
    have hz_minus : z - x = 2 * s := by simp [x, z]
    linarith [this, hz_minus]
  -- bound the second derivative using the uniform upper bound at `x = 2t`
  have hFpp : diagDerivDeriv a c₃ ≤ FppUb x := by
    have h₁ : diagDerivDeriv a c₃ ≤ FppUb c₃ := diagDerivDeriv_le_FppUb (a := a) (t := c₃) hc₃_pos
    have hx_le_c₃ : x ≤ c₃ := by linarith [hc₁.1, hc₃.1]
    have hmono : FppUb c₃ ≤ FppUb x := by
      -- `FppUb` is antitone on `Ioi 0`
      have hx_mem : x ∈ Set.Ioi (0 : ℝ) := hx
      have hc₃_mem : c₃ ∈ Set.Ioi (0 : ℝ) := hc₃_pos
      exact FppUb_antitoneOn_Ioi hx_mem hc₃_mem hx_le_c₃
    exact le_trans h₁ hmono
  have hyx : y - x = s := by simp [x, y]
  have hstep' : F x - 2 * F y + F z = (y - x) * (G c₂ - G c₁) := by
    calc
      F x - 2 * F y + F z = (y - x) * (deriv F c₂ - deriv F c₁) := hstep
      _ = (y - x) * (diagDeriv a c₂ - diagDeriv a c₁) := by simp [hdiagDeriv_c₁, hdiagDeriv_c₂]
      _ = (y - x) * (G c₂ - G c₁) := rfl
  have hdiag_nonneg : 0 ≤ diagDerivDeriv a c₃ := by
    -- the diagonal second derivative is a sum of nonnegative terms
    unfold diagDerivDeriv
    have hden_pos : 0 < Real.exp (2 * c₃) - 1 := exp_two_t_sub_one_pos c₃ hc₃_pos
    have hpow_pos : 0 < (Real.exp (2 * c₃) - 1) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hden_pos _
    have hterm1 :
        0 ≤ (Real.exp (2 * c₃)) / (2 * Real.pi * (Real.exp (2 * c₃) - 1) ^ (3 / 2 : ℝ)) *
              Real.exp (-(a ^ 2) / (1 + Real.exp (-c₃))) := by
      have hnum : 0 ≤ Real.exp (2 * c₃) := (Real.exp_pos _).le
      have hden : 0 < 2 * Real.pi * (Real.exp (2 * c₃) - 1) ^ (3 / 2 : ℝ) := by
        have : 0 < (2 * Real.pi : ℝ) := by positivity
        exact mul_pos this hpow_pos
      have hcoeff : 0 ≤ (Real.exp (2 * c₃)) / (2 * Real.pi * (Real.exp (2 * c₃) - 1) ^ (3 / 2 : ℝ)) :=
        div_nonneg hnum hden.le
      have hE : 0 ≤ Real.exp (-(a ^ 2) / (1 + Real.exp (-c₃))) := (Real.exp_pos _).le
      exact mul_nonneg hcoeff hE
    have hterm2 :
        0 ≤ (k_t c₃ / (2 * Real.pi)) *
              ((a ^ 2 * Real.exp (-c₃)) / (1 + Real.exp (-c₃)) ^ 2) *
                Real.exp (-(a ^ 2) / (1 + Real.exp (-c₃))) := by
      have hk : 0 ≤ (k_t c₃ / (2 * Real.pi)) := by
        have hk' : 0 ≤ k_t c₃ := (k_t_pos c₃ hc₃_pos).le
        have hden : 0 ≤ (2 * Real.pi : ℝ) := by positivity
        exact div_nonneg hk' hden
      have hmid :
          0 ≤ ((a ^ 2 * Real.exp (-c₃)) / (1 + Real.exp (-c₃)) ^ 2) := by
        have hnum : 0 ≤ a ^ 2 * Real.exp (-c₃) := by
          have : 0 ≤ a ^ 2 := by nlinarith
          have : 0 ≤ Real.exp (-c₃) := (Real.exp_pos _).le
          exact mul_nonneg ‹0 ≤ a ^ 2› ‹0 ≤ Real.exp (-c₃)›
        have hden : 0 ≤ (1 + Real.exp (-c₃)) ^ 2 := by positivity
        exact div_nonneg hnum hden
      have hE : 0 ≤ Real.exp (-(a ^ 2) / (1 + Real.exp (-c₃))) := (Real.exp_pos _).le
      exact mul_nonneg (mul_nonneg hk hmid) hE
    linarith
  calc
    F x - 2 * F y + F z = (y - x) * ((c₂ - c₁) * diagDerivDeriv a c₃) := by
      calc
        F x - 2 * F y + F z = (y - x) * (G c₂ - G c₁) := hstep'
        _ = (y - x) * ((c₂ - c₁) * diagDerivDeriv a c₃) := by
              simp [hGdiff]
    _ ≤ (y - x) * ((2 * s) * FppUb x) := by
      have hyx_nonneg : 0 ≤ y - x := by linarith [hxy.le]
      have h2s_nonneg : 0 ≤ 2 * s := by nlinarith [hs]
      have hc_nonneg : 0 ≤ c₂ - c₁ := by linarith [hc₁c₂.le]
      have hmid1 : (c₂ - c₁) * diagDerivDeriv a c₃ ≤ (2 * s) * diagDerivDeriv a c₃ := by
        exact mul_le_mul_of_nonneg_right hc₂c₁_le hdiag_nonneg
      have hmid2 : (2 * s) * diagDerivDeriv a c₃ ≤ (2 * s) * FppUb x := by
        exact mul_le_mul_of_nonneg_left hFpp h2s_nonneg
      have hmid : (c₂ - c₁) * diagDerivDeriv a c₃ ≤ (2 * s) * FppUb x := le_trans hmid1 hmid2
      exact mul_le_mul_of_nonneg_left hmid hyx_nonneg
    _ = 2 * s ^ 2 * FppUb x := by
      simp [hyx, pow_two, mul_assoc, mul_comm]

/-! ## Diagonal finite-difference identity for halfspaces -/

lemma exp_neg_sq_le_one_of_nonneg (t : ℝ) (ht : 0 ≤ t) :
    (Real.exp (-t)) ^ 2 ≤ 1 := by
  have hle : Real.exp (-t) ≤ 1 := by
    have : (-t) ≤ 0 := by linarith
    simpa using (Real.exp_le_one_iff.2 this)
  have h0 : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
  nlinarith

lemma gaussianPi3_map_twoCoeffCoupling (n : ℕ)
    (α β : ℝ) (hα : α ^ 2 ≤ 1) (hβ : β ^ 2 ≤ 1) :
    let μ := ProbabilityTheory.gaussianReal 0 1
    let μ3 := μ.prod (μ.prod μ)
    (Measure.pi (fun _ : Fin n => μ3)).map
        (fun xyz : Fin n → ℝ × (ℝ × ℝ) => fun i => BivariateGaussian.twoCoeffCoupling α β (xyz i)) =
      Measure.pi (fun _ : Fin n => bivariateGaussian (α * β)) := by
  classical
  intro μ μ3
  rw [MeasureTheory.Measure.pi_map_pi]
  · -- the 1D pushforward of `μ3` under `twoCoeffCoupling α β`
    have hmap :
        Measure.map (BivariateGaussian.twoCoeffCoupling α β) μ3 = bivariateGaussian (α * β) := by
      simpa [μ3, μ] using
        (BivariateGaussian.bivariateGaussian_map_twoCoeffCoupling (α := α) (β := β) hα hβ)
    simp [hmap]
  · intro i
    exact (BivariateGaussian.measurable_twoCoeffCoupling (α := α) (β := β)).aemeasurable

/-- For the halfspace `B = {x | ⟪a, x⟫ ≥ b}` with `a ≠ 0` and `t, u ≥ 0`,
`E[P_t 1_B · P_u 1_B] = rectProbExpNeg (b/|a|) (b/|a|) (t + u)`: the restatement in this
namespace of the identity proved in `Gaussian.RobustBorell.TimeReversal`. -/
theorem gaussianMean_ornsteinUhlenbeck'_halfspace_mul_ornsteinUhlenbeck'_halfspace_eq_rectProbExpNeg
    {n : ℕ} (a : Fin n → ℝ) (b : ℝ) (t u : ℝ)
    (hσ_pos : 0 < ∑ i : Fin n, (a i) ^ 2) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    gaussianMean n (fun x : Rn(n) =>
        ornsteinUhlenbeck' n t (gaussianIndicator (n := n) {x | ∑ i : Fin n, a i * x i ≥ b}) x *
          ornsteinUhlenbeck' n u (gaussianIndicator (n := n) {x | ∑ i : Fin n, a i * x i ≥ b}) x) =
      rectProbExpNeg
        (u := b / Real.sqrt (∑ i : Fin n, (a i) ^ 2))
        (v := b / Real.sqrt (∑ i : Fin n, (a i) ^ 2)) (t + u) := by
  simpa using
    (Gaussian.RobustBorell.TimeReversal.gaussianMean_ornsteinUhlenbeck'_halfspace_mul_ornsteinUhlenbeck'_halfspace_eq_rectProbExpNeg
      (a := a) (b := b) (t := t) (u := u) hσ_pos ht hu)

/-- Step 1 of the time-shift bound: for the halfspace `B = {x | ⟪a, x⟫ ≥ b}` with `a ≠ 0` and
`t, s ≥ 0`, `E (P_t 1_B - P_{t+s} 1_B)^2 = F(2t) - 2 F(2t+s) + F(2t+2s)`, where
`F(τ) = rectProbExpNeg (b/|a|) (b/|a|) τ`. -/
theorem integral_sq_ornsteinUhlenbeck'_halfspace_timeShift_eq_rectProbExpNeg_diag_secondDiff
    {n : ℕ} (a : Fin n → ℝ) (b t s : ℝ)
    (hσ_pos : 0 < ∑ i : Fin n, (a i) ^ 2) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    (∫ x : Rn(n),
        (ornsteinUhlenbeck' n t (gaussianIndicator (n := n) {x | ∑ i : Fin n, a i * x i ≥ b}) x -
            ornsteinUhlenbeck' n (t + s)
              (gaussianIndicator (n := n) {x | ∑ i : Fin n, a i * x i ≥ b}) x) ^ 2 ∂gaussianPi n) =
      rectProbExpNeg
        (u := b / Real.sqrt (∑ i : Fin n, (a i) ^ 2))
        (v := b / Real.sqrt (∑ i : Fin n, (a i) ^ 2)) (2 * t) -
          2 * rectProbExpNeg
              (u := b / Real.sqrt (∑ i : Fin n, (a i) ^ 2))
              (v := b / Real.sqrt (∑ i : Fin n, (a i) ^ 2)) (2 * t + s) +
            rectProbExpNeg
              (u := b / Real.sqrt (∑ i : Fin n, (a i) ^ 2))
              (v := b / Real.sqrt (∑ i : Fin n, (a i) ^ 2)) (2 * t + 2 * s) := by
  classical
  -- Expand the square and evaluate each term using the inner-product identity above.
  have ht_ts : 0 ≤ t + s := by linarith
  have ht_2t : 0 ≤ 2 * t := by nlinarith
  have ht_2t_s : 0 ≤ 2 * t + s := by linarith
  have ht_2t_2s : 0 ≤ 2 * t + 2 * s := by linarith
  let B : Set (Rn(n)) := {x | ∑ i : Fin n, a i * x i ≥ b}
  let Pt : Rn(n) → ℝ := ornsteinUhlenbeck' n t (gaussianIndicator (n := n) B)
  let Pts : Rn(n) → ℝ := ornsteinUhlenbeck' n (t + s) (gaussianIndicator (n := n) B)
  have hsq :
      (∫ x, (Pt x - Pts x) ^ 2 ∂gaussianPi n) =
        gaussianMean n (fun x => Pt x * Pt x) -
          2 * gaussianMean n (fun x => Pt x * Pts x) +
            gaussianMean n (fun x => Pts x * Pts x) := by
    have hPt_bdd : ∀ x, |Pt x| ≤ (1 : ℝ) := by
      intro x
      have hx :=
        ornsteinUhlenbeck'_range_01 (n := n) (f := gaussianIndicator (n := n) B)
          (hf := fun y => by
            simpa [gaussianIndicator] using (setIndicator'_bounded (A := B) y))
          t x
      have habs : |Pt x| ≤ 1 := by
        refine abs_le.2 ?_
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      simpa [Pt] using habs
    have hPts_bdd : ∀ x, |Pts x| ≤ (1 : ℝ) := by
      intro x
      have hx :=
        ornsteinUhlenbeck'_range_01 (n := n) (f := gaussianIndicator (n := n) B)
          (hf := fun y => by
            simpa [gaussianIndicator] using (setIndicator'_bounded (A := B) y))
          (t + s) x
      have habs : |Pts x| ≤ 1 := by
        refine abs_le.2 ?_
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      simpa [Pts] using habs
    have hB_meas : MeasurableSet B := by
      apply measurableSet_le measurable_const
      exact Finset.measurable_sum _ (fun i _ => measurable_const.mul (measurable_pi_apply i))
    have hInd_meas : Measurable (gaussianIndicator (n := n) B) := by
      unfold gaussianIndicator setIndicator'
      exact Measurable.ite (by simpa using hB_meas) measurable_const measurable_const
    have hPt_meas : Measurable Pt := by
      unfold Pt ornsteinUhlenbeck'
      simpa using
        (stronglyMeasurable_gaussianNoiseOp n (Real.exp (-t)) (gaussianIndicator (n := n) B) hInd_meas).measurable
    have hPts_meas : Measurable Pts := by
      unfold Pts ornsteinUhlenbeck'
      simpa using
        (stronglyMeasurable_gaussianNoiseOp n (Real.exp (-(t + s))) (gaussianIndicator (n := n) B) hInd_meas).measurable
    have hPt_int : MeasureTheory.Integrable Pt (gaussianPi n) := by
      refine MeasureTheory.Integrable.of_bound hPt_meas.aestronglyMeasurable 1 ?_
      filter_upwards with x
      simpa [Real.norm_eq_abs] using hPt_bdd x
    have hPts_int : MeasureTheory.Integrable Pts (gaussianPi n) := by
      refine MeasureTheory.Integrable.of_bound hPts_meas.aestronglyMeasurable 1 ?_
      filter_upwards with x
      simpa [Real.norm_eq_abs] using hPts_bdd x
    have hPtPt_int : MeasureTheory.Integrable (fun x => Pt x * Pt x) (gaussianPi n) := by
      refine MeasureTheory.Integrable.of_bound (hPt_meas.mul hPt_meas).aestronglyMeasurable 1 ?_
      filter_upwards with x
      have hx : |Pt x * Pt x| ≤ (1 : ℝ) := by
        calc
          |Pt x * Pt x| = |Pt x| * |Pt x| := by simp [abs_mul]
          _ ≤ (1 : ℝ) * (1 : ℝ) := by
                exact mul_le_mul (hPt_bdd x) (hPt_bdd x) (abs_nonneg _) (by linarith)
          _ = (1 : ℝ) := by ring
      simpa [Real.norm_eq_abs] using hx
    have hPtsPts_int : MeasureTheory.Integrable (fun x => Pts x * Pts x) (gaussianPi n) := by
      refine MeasureTheory.Integrable.of_bound (hPts_meas.mul hPts_meas).aestronglyMeasurable 1 ?_
      filter_upwards with x
      have hx : |Pts x * Pts x| ≤ (1 : ℝ) := by
        calc
          |Pts x * Pts x| = |Pts x| * |Pts x| := by simp [abs_mul]
          _ ≤ (1 : ℝ) * (1 : ℝ) := by
                exact mul_le_mul (hPts_bdd x) (hPts_bdd x) (abs_nonneg _) (by linarith)
          _ = (1 : ℝ) := by ring
      simpa [Real.norm_eq_abs] using hx
    have hPtPts_int : MeasureTheory.Integrable (fun x => Pt x * Pts x) (gaussianPi n) := by
      refine MeasureTheory.Integrable.of_bound (hPt_meas.mul hPts_meas).aestronglyMeasurable 1 ?_
      filter_upwards with x
      have hx : |Pt x * Pts x| ≤ (1 : ℝ) := by
        calc
          |Pt x * Pts x| = |Pt x| * |Pts x| := by simp [abs_mul]
          _ ≤ (1 : ℝ) * (1 : ℝ) := by
                exact mul_le_mul (hPt_bdd x) (hPts_bdd x) (abs_nonneg _) (by linarith)
          _ = (1 : ℝ) := by ring
      simpa [Real.norm_eq_abs] using hx
    have hexpand :
        (∫ x, (Pt x - Pts x) ^ 2 ∂gaussianPi n) =
          ∫ x, (Pt x * Pt x) - 2 * (Pt x * Pts x) + (Pts x * Pts x) ∂gaussianPi n := by
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards with x
      ring
    have hlin :
        (∫ x, (Pt x * Pt x) - 2 * (Pt x * Pts x) + (Pts x * Pts x) ∂gaussianPi n) =
          (∫ x, Pt x * Pt x ∂gaussianPi n) -
            2 * (∫ x, Pt x * Pts x ∂gaussianPi n) +
              (∫ x, Pts x * Pts x ∂gaussianPi n) := by
      have h1_int : MeasureTheory.Integrable (fun x => (Pt x * Pt x) - 2 * (Pt x * Pts x)) (gaussianPi n) :=
        hPtPt_int.sub (hPtPts_int.const_mul 2)
      have h2_int : MeasureTheory.Integrable (fun x => (Pt x * Pt x) - 2 * (Pt x * Pts x) + (Pts x * Pts x))
          (gaussianPi n) := h1_int.add hPtsPts_int
      calc
        (∫ x, (Pt x * Pt x) - 2 * (Pt x * Pts x) + (Pts x * Pts x) ∂gaussianPi n)
            = (∫ x, ((Pt x * Pt x) - 2 * (Pt x * Pts x)) ∂gaussianPi n) +
                ∫ x, (Pts x * Pts x) ∂gaussianPi n := by
                  simpa [add_assoc] using (MeasureTheory.integral_add h1_int hPtsPts_int)
        _ = ((∫ x, (Pt x * Pt x) ∂gaussianPi n) - ∫ x, (2 * (Pt x * Pts x)) ∂gaussianPi n) +
              ∫ x, (Pts x * Pts x) ∂gaussianPi n := by
                simp [MeasureTheory.integral_sub hPtPt_int (hPtPts_int.const_mul 2)]
        _ = ((∫ x, (Pt x * Pt x) ∂gaussianPi n) - 2 * (∫ x, (Pt x * Pts x) ∂gaussianPi n)) +
              ∫ x, (Pts x * Pts x) ∂gaussianPi n := by
                have hconst :
                    (∫ x, (2 : ℝ) * (Pt x * Pts x) ∂gaussianPi n) =
                      (2 : ℝ) * (∫ x, Pt x * Pts x ∂gaussianPi n) := by
                  simpa [mul_assoc] using
                    (MeasureTheory.integral_const_mul (μ := gaussianPi n) (r := (2 : ℝ))
                      (f := fun x : Rn(n) => Pt x * Pts x))
                simp [hconst]
        _ = (∫ x, Pt x * Pt x ∂gaussianPi n) -
              2 * (∫ x, Pt x * Pts x ∂gaussianPi n) +
                (∫ x, Pts x * Pts x ∂gaussianPi n) := by ring
    calc
      (∫ x, (Pt x - Pts x) ^ 2 ∂gaussianPi n)
          = ∫ x, (Pt x * Pt x) - 2 * (Pt x * Pts x) + (Pts x * Pts x) ∂gaussianPi n := hexpand
      _ = (∫ x, Pt x * Pt x ∂gaussianPi n) -
            2 * (∫ x, Pt x * Pts x ∂gaussianPi n) +
              (∫ x, Pts x * Pts x ∂gaussianPi n) := hlin
      _ = gaussianMean n (fun x => Pt x * Pt x) -
            2 * gaussianMean n (fun x => Pt x * Pts x) +
              gaussianMean n (fun x => Pts x * Pts x) := by
            unfold gaussianMean
            rfl
  -- Evaluate each gaussianMean term as a `rectProbExpNeg`.
  have hPtPt :
      gaussianMean n (fun x => Pt x * Pt x) =
        rectProbExpNeg
          (u := b / Real.sqrt (∑ i : Fin n, (a i) ^ 2))
          (v := b / Real.sqrt (∑ i : Fin n, (a i) ^ 2)) (2 * t) := by
    simpa [Pt, B, two_mul] using
      (gaussianMean_ornsteinUhlenbeck'_halfspace_mul_ornsteinUhlenbeck'_halfspace_eq_rectProbExpNeg
        (n := n) (a := a) (b := b) (t := t) (u := t) hσ_pos ht ht)
  have hPtsPts :
      gaussianMean n (fun x => Pts x * Pts x) =
        rectProbExpNeg
          (u := b / Real.sqrt (∑ i : Fin n, (a i) ^ 2))
          (v := b / Real.sqrt (∑ i : Fin n, (a i) ^ 2)) (2 * t + 2 * s) := by
    have : (t + s) + (t + s) = 2 * t + 2 * s := by ring
    simpa [Pts, B, this] using
      (gaussianMean_ornsteinUhlenbeck'_halfspace_mul_ornsteinUhlenbeck'_halfspace_eq_rectProbExpNeg
        (n := n) (a := a) (b := b) (t := t + s) (u := t + s) hσ_pos ht_ts ht_ts)
  have hPtPts :
      gaussianMean n (fun x => Pt x * Pts x) =
        rectProbExpNeg
          (u := b / Real.sqrt (∑ i : Fin n, (a i) ^ 2))
          (v := b / Real.sqrt (∑ i : Fin n, (a i) ^ 2)) (2 * t + s) := by
    have : t + (t + s) = 2 * t + s := by ring
    simpa [Pt, Pts, B, this] using
      (gaussianMean_ornsteinUhlenbeck'_halfspace_mul_ornsteinUhlenbeck'_halfspace_eq_rectProbExpNeg
        (n := n) (a := a) (b := b) (t := t) (u := t + s) hσ_pos ht ht_ts)
  simp [hsq, hPtPt, hPtPts, hPtsPts, B, Pt, Pts, mul_comm]

end NormNoiseSensPaper

end

end Gaussian.RobustBorell
