import Gaussian.OU.GeneratorLemmas
import Gaussian.BakryLedoux.Generator
import Gaussian.Isoperimetry.Bobkov.Expressions
import Gaussian.Isoperimetry.PolynomialNorms
import Gaussian.OU.KernelDerivatives
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Topology.Order.OrderClosed
import Gaussian.Borell.Common
import Gaussian.Isoperimetry.ProfileLemmas
import ForMathlib.Analysis.SpecialFunctions.SqrtBounds
open Finset

/-!
# Time coefficients of the Ornstein–Uhlenbeck semigroup

Elementary facts about the coefficients `ρ(t) = e^{-t}` and `σ(t) = √(1 - e^{-2t})` in Mehler's
formula `P_t f(x) = E[f(ρ(t) x + σ(t) Z)]`: positivity, derivatives and bounds on them, a bound on
`ou_growth_constant`, and the elementary inequalities between polynomial-growth envelopes
`1 + ‖x‖ ^ m` used in the semigroup proof of Bobkov's inequality.
-/

namespace Gaussian
open ForMathlib

open BigOperators Real _root_.MeasureTheory Asymptotics
open BobkovHelpers

variable {n r : ℕ}

open Classical

/-! ### The coefficients `ρ` and `σ` -/

/-- σ(t) = √(1 - e^{-2t}) is positive for t > 0. -/
lemma σ_pos_of_pos (t : ℝ) (ht : 0 < t) :
    0 < Real.sqrt (1 - Real.exp (-2 * t)) := by
  apply Real.sqrt_pos_of_pos
  have h1 : -2 * t < 0 := by linarith
  have h2 : Real.exp (-2 * t) < 1 := Real.exp_lt_one_iff.mpr h1
  linarith

/-- ρ(t) = e^{-t} is differentiable. -/
lemma ρ_differentiableAt (t : ℝ) :
    DifferentiableAt ℝ (fun s => Real.exp (-s)) t :=
  Real.differentiableAt_exp.comp t differentiable_neg.differentiableAt

/-- Derivative of ρ(t) = e^{-t} is -e^{-t}. -/
lemma ρ_hasDerivAt (t : ℝ) :
    HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-t)) t := by
  have := Real.hasDerivAt_exp (-t) |>.comp t (hasDerivAt_neg t)
  simp at this
  exact this

/-- |ρ'(s)| ≤ 1 for s > 0. -/
lemma abs_deriv_ρ_le_one (s : ℝ) (hs : 0 < s) :
    |deriv (fun r => Real.exp (-r)) s| ≤ 1 := by
  have h_deriv : deriv (fun r => Real.exp (-r)) s = -Real.exp (-s) := (ρ_hasDerivAt s).deriv
  rw [h_deriv, abs_neg, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (by linarith : -s ≤ 0)

/-- Derivative of σ(t) = √(1 - e^{-2t}) is e^{-2t}/σ(t). -/
lemma σ_hasDerivAt (t : ℝ) (ht : 0 < t) :
    let σ := fun s => Real.sqrt (1 - Real.exp (-2 * s))
    HasDerivAt σ (Real.exp (-2 * t) / σ t) t := by
  intro σ
  have hσ_pos : 0 < σ t := σ_pos_of_pos t ht
  have h_inner_pos : 0 < 1 - Real.exp (-2 * t) := by
    have h1 : -2 * t < 0 := by linarith
    have h2 : Real.exp (-2 * t) < 1 := Real.exp_lt_one_iff.mpr h1
    linarith
  have h_inner_ne : 1 - Real.exp (-2 * t) ≠ 0 := ne_of_gt h_inner_pos
  have h_sqrt := Real.hasDerivAt_sqrt h_inner_ne
  have h_inner_deriv : HasDerivAt (fun r => 1 - Real.exp (-2 * r)) (Real.exp (-2 * t) * 2) t := by
    have h_exp : HasDerivAt (fun r => Real.exp (-2 * r)) (Real.exp (-2 * t) * (-2)) t := by
      convert Real.hasDerivAt_exp (-2 * t) |>.comp t
        ((hasDerivAt_const t (-2 : ℝ)).mul (hasDerivAt_id t)) using 1
      · rfl
      · ring
    have h_const : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 t := hasDerivAt_const t 1
    convert h_const.sub h_exp using 1
    · ring
  have h_chain := h_sqrt.comp t h_inner_deriv
  -- Chain rule gives derivative 1/(2*√(1-e^{-2t})) * (e^{-2t} * 2) = e^{-2t}/σ(t)
  simp only [σ]
  have h_ne : Real.sqrt (1 - Real.exp (-2 * t)) ≠ 0 := ne_of_gt hσ_pos
  convert h_chain using 1
  · rfl
  · field_simp [h_ne]

/-- `|√(1 - e^{-2t})| ≤ 1` for every real `t`. -/
lemma abs_sqrt_one_minus_exp_le_one (t : ℝ):
    |Real.sqrt (1 - Real.exp (-2 * t))| ≤ 1 := by
  simpa [abs_of_nonneg (Real.sqrt_nonneg _)] using
    abs_sqrt_one_sub_exp_neg_two_le_one_real t

/-- For `t > 0`, the growth constant `ou_growth_constant ρ σ x = |ρ| ‖x‖ + |σ| + 1` at
`ρ = e^{-t}`, `σ = √(1 - e^{-2t})` is at most `2 (1 + ‖x‖)`, since `|ρ| ≤ 1` and `|σ| ≤ 1`. -/
lemma ou_growth_constant_bound {n : ℕ} (t : ℝ) (ht : 0 < t) (x : Fin n → ℝ) :
    ou_growth_constant (Real.exp (-t)) (Real.sqrt (1 - Real.exp (-2 * t))) x ≤
      2 * (1 + ‖x‖) := by
  simp only [ou_growth_constant]
  have hρ : |Real.exp (-t)| ≤ 1 := abs_exp_neg_le_one t (le_of_lt ht)
  have hσ : |Real.sqrt (1 - Real.exp (-2 * t))| ≤ 1 := abs_sqrt_one_minus_exp_le_one t
  have hx : 0 ≤ ‖x‖ := norm_nonneg _
  calc |Real.exp (-t)| * ‖x‖ + |Real.sqrt (1 - Real.exp (-2 * t))| + 1
      ≤ 1 * ‖x‖ + 1 + 1 := by nlinarith
    _ = ‖x‖ + 2 := by ring
    _ ≤ 2 * (1 + ‖x‖) := by linarith

/-- For s > 0, |deriv ρ s| = e^{-s} ≤ 1. -/
lemma abs_deriv_rho_le_one (s : ℝ) (hs : 0 < s) : |deriv (fun r => Real.exp (-r)) s| ≤ 1 := by
  have h := hasDerivAt_rho s
  rw [h.deriv, abs_neg]
  exact abs_exp_neg_le_one s (le_of_lt hs)

/-- For `0 < ε ≤ s`, the derivative of `σ(r) = √(1 - e^{-2r})` at `s` satisfies
`|σ'(s)| ≤ 1 / √(1 - e^{-2ε})`. -/
lemma abs_deriv_sigma_le (s ε : ℝ) (hε : 0 < ε) (hs : ε ≤ s) :
    |deriv (fun r => Real.sqrt (1 - Real.exp (-2 * r))) s| ≤ 1 / Real.sqrt (1 - Real.exp (-2 * ε)) := by
  have hs_pos : 0 < s := lt_of_lt_of_le hε hs
  have h_deriv := hasDerivAt_sigma s hs_pos
  rw [h_deriv.deriv]
  rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  -- `σ'(s) = e^{-2s} / σ(s)`; bound the numerator by `1` and use `σ(ε) ≤ σ(s)`.
  have h1 : |Real.exp (-2 * s)| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos _)]
    have : -2 * s < 0 := by linarith
    exact le_of_lt (Real.exp_lt_one_iff.mpr this)
  have h2 : Real.sqrt (1 - Real.exp (-2 * ε)) ≤ Real.sqrt (1 - Real.exp (-2 * s)) := by
    apply Real.sqrt_le_sqrt
    have hexp : Real.exp (-2 * s) ≤ Real.exp (-2 * ε) := by
      apply Real.exp_le_exp_of_le; linarith
    linarith
  have h3 : 0 < Real.sqrt (1 - Real.exp (-2 * ε)) := by
    apply Real.sqrt_pos_of_pos
    have hexp : Real.exp (-2 * ε) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  calc |Real.exp (-2 * s)| / Real.sqrt (1 - Real.exp (-2 * s))
      ≤ 1 / Real.sqrt (1 - Real.exp (-2 * s)) := by
          apply div_le_div_of_nonneg_right h1 (Real.sqrt_nonneg _)
    _ ≤ 1 / Real.sqrt (1 - Real.exp (-2 * ε)) := by
          apply div_le_div_of_nonneg_left _ h3 h2
          norm_num

/-! ### Polynomial-growth envelopes -/

/-- `(1 + ‖z‖^m) (a + ‖z‖) ≤ 2 (1 + a) (1 + ‖z‖^{m+1})` for `a ≥ 0` and `m ≥ 0`. -/
lemma poly_growth_mul_linear_bound {E : Type*} [SeminormedAddCommGroup E]
    (a : ℝ) (ha : 0 ≤ a) (m : ℝ) (hm : 0 ≤ m) (z : E) :
    (1 + ‖z‖^m) * (a + ‖z‖) ≤ 2 * (1 + a) * (1 + ‖z‖^(m+1)) := by
  have hz : 0 ≤ ‖z‖ := norm_nonneg _
  by_cases h : ‖z‖ ≤ 1
  · -- Case ‖z‖ ≤ 1: ‖z‖^m ≤ 1 and ‖z‖^{m+1} ≤ 1
    have hz_m : ‖z‖^m ≤ 1 := Real.rpow_le_one hz h hm
    have hz_m1 : ‖z‖^(m+1) ≤ 1 := Real.rpow_le_one hz h (by linarith)
    calc (1 + ‖z‖^m) * (a + ‖z‖)
        ≤ (1 + 1) * (a + 1) := by nlinarith [hz_m, h]
      _ = 2 * (1 + a) := by ring
      _ ≤ 2 * (1 + a) * (1 + ‖z‖^(m+1)) := by
          apply le_mul_of_one_le_right (by linarith)
          linarith [Real.rpow_nonneg hz (m+1)]
  · -- Case ‖z‖ > 1: then `‖z‖ ≤ ‖z‖^{m+1}` and `‖z‖^m ≤ ‖z‖^{m+1}`; compare termwise.
    push Not at h
    have hz_m : ‖z‖^m ≤ ‖z‖^(m+1) :=
      Real.rpow_le_rpow_of_exponent_le (le_of_lt h) (by linarith : m ≤ m + 1)
    have hz_1 : ‖z‖ ≤ ‖z‖^(m+1) := by
      have h1 : (1:ℝ) ≤ m + 1 := by linarith
      calc ‖z‖ = ‖z‖^(1:ℝ) := by rw [Real.rpow_one]
        _ ≤ ‖z‖^(m+1) := Real.rpow_le_rpow_of_exponent_le (le_of_lt h) h1
    have hz_m1_pos : 0 ≤ ‖z‖^(m+1) := Real.rpow_nonneg hz (m+1)
    have h_pos : 0 < ‖z‖ := by linarith
    have hz_mult : ‖z‖^m * ‖z‖ = ‖z‖^(m+1) := by
      calc ‖z‖^m * ‖z‖ = ‖z‖^m * ‖z‖^(1:ℝ) := by rw [Real.rpow_one]
        _ = ‖z‖^(m + 1) := (Real.rpow_add h_pos m 1).symm
    calc (1 + ‖z‖^m) * (a + ‖z‖)
        = a + ‖z‖ + a * ‖z‖^m + ‖z‖^m * ‖z‖ := by ring
      _ = a + ‖z‖ + a * ‖z‖^m + ‖z‖^(m+1) := by rw [hz_mult]
      _ ≤ (2 + 2 * a) + ‖z‖^(m+1) + a * ‖z‖^(m+1) + ‖z‖^(m+1) := by
          have ha2 : a ≤ 2 + 2 * a := by linarith
          have h_az : a * ‖z‖^m ≤ a * ‖z‖^(m+1) := by nlinarith [hz_m]
          nlinarith [hz_1]
      _ = (2 + 2 * a) + 2 * ‖z‖^(m+1) + a * ‖z‖^(m+1) := by ring
      _ ≤ (2 + 2 * a) + 2 * ‖z‖^(m+1) + 2 * a * ‖z‖^(m+1) := by nlinarith
      _ = 2 * (1 + a) * (1 + ‖z‖^(m+1)) := by ring

/-- `(4 (1 + ‖x‖))^{m+1} = 2^{m+1} (2 + 2‖x‖)^{m+1}`. -/
lemma four_one_plus_norm_rpow {E : Type*} [SeminormedAddCommGroup E] (x : E) (m : ℝ) :
    (4 * (1 + ‖x‖))^(m+1) = (2:ℝ)^(m+1) * (2 + 2 * ‖x‖)^(m+1) := by
  have h1 : 4 * (1 + ‖x‖) = 2 * (2 + 2 * ‖x‖) := by ring
  rw [h1]
  have h2 : (0:ℝ) ≤ 2 := by norm_num
  have h3 : 0 ≤ 2 + 2 * ‖x‖ := by linarith [norm_nonneg x]
  rw [Real.mul_rpow h2 h3]

/-- `4 · 4^m · (1 + ‖x‖)^{m+1} = 2^{m+1} (2‖x‖ + 2)^{m+1}`. -/
lemma four_four_pow_norm_eq {E : Type*} [SeminormedAddCommGroup E] (x : E) (m : ℝ) :
    4 * (4:ℝ)^m * (1 + ‖x‖)^(m+1) = (2:ℝ)^(m+1) * (2 * ‖x‖ + 2)^(m+1) := by
  have h1 : 4 * (4:ℝ)^m = (4:ℝ)^(m+1) := four_mul_four_rpow m
  have h2 : (4:ℝ)^(m+1) * (1 + ‖x‖)^(m+1) = (4 * (1 + ‖x‖))^(m+1) := by
    have h4_pos : (0:ℝ) ≤ 4 := by norm_num
    have h1x_pos : 0 ≤ 1 + ‖x‖ := one_plus_norm_nonneg x
    rw [Real.mul_rpow h4_pos h1x_pos]
  have h3 : (4 * (1 + ‖x‖))^(m+1) = (2:ℝ)^(m+1) * (2 + 2 * ‖x‖)^(m+1) := four_one_plus_norm_rpow x m
  have h4 : (2 + 2 * ‖x‖)^(m+1) = (2 * ‖x‖ + 2)^(m+1) := by ring_nf
  calc 4 * (4:ℝ)^m * (1 + ‖x‖)^(m+1)
      = (4:ℝ)^(m+1) * (1 + ‖x‖)^(m+1) := by rw [h1]
    _ = (4 * (1 + ‖x‖))^(m+1) := h2
    _ = (2:ℝ)^(m+1) * (2 + 2 * ‖x‖)^(m+1) := h3
    _ = (2:ℝ)^(m+1) * (2 * ‖x‖ + 2)^(m+1) := by rw [h4]

/-- `2^{m+1} (2‖x‖ + 2)^{m+1} ≤ 2^{m+1} (1 + (2‖x‖ + 2)^{m+1})`. -/
lemma two_pow_le_with_one {E : Type*} [SeminormedAddCommGroup E] (x : E) (m : ℝ) (_hm : 0 ≤ m) :
    (2:ℝ)^(m+1) * (2 * ‖x‖ + 2)^(m+1) ≤ (2:ℝ)^(m+1) * (1 + (2 * ‖x‖ + 2)^(m+1)) := by
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by norm_num) _)
  have h := Real.rpow_nonneg (by linarith [norm_nonneg x] : 0 ≤ 2 * ‖x‖ + 2) (m+1)
  linarith

/-- `2 (4^m (1 + ‖x‖)^m) (2 (1 + ‖x‖) b) = 4 · 4^m · (1 + ‖x‖)^{m+1} · b`. -/
lemma ou_poly_growth_calc_step {E : Type*} [SeminormedAddCommGroup E] (x : E) (m b : ℝ) :
    2 * ((4:ℝ)^m * (1 + ‖x‖)^m) * (2 * (1 + ‖x‖) * b) = 4 * (4:ℝ)^m * (1 + ‖x‖)^(m+1) * b := by
  have key : (1 + ‖x‖)^m * (1 + ‖x‖) = (1 + ‖x‖)^(m+1) := one_plus_norm_rpow_mul x m
  set A := (4 : ℝ)^m
  set X := (1 + ‖x‖)^m
  set Y := (1 + ‖x‖)
  calc 2 * (A * X) * (2 * Y * b)
      = 4 * A * (X * Y) * b := by ring
    _ = 4 * A * (1 + ‖x‖)^(m+1) * b := by rw [key]


end Gaussian
