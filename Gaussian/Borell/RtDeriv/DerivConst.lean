import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Real
open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

open Classical

/-!
# Constants for the time derivative of `P_t f`

The explicit constant `ornsteinUhlenbeck'_deriv_const` in the bound
`|∂/∂t (P_t f)(x)| ≤ C' (1 + ‖x‖^(m+1))` of `ornsteinUhlenbeck'_deriv_bound`, where `P_t` is the
Ornstein–Uhlenbeck semigroup, its positivity, and the elementary nonnegativity facts used to
prove it.
-/

/-- `0 ≤ 8` as a real number. -/
lemma eight_nonneg : (0 : ℝ) ≤ 8 := by linarith

/-- `0 < C` implies `0 ≤ C`. -/
lemma nonneg_of_pos {C : ℝ} (hC : 0 < C) : 0 ≤ C := by linarith

/-- Nonnegativity of `1 + 2^m + 2^m * |ρ|^m`. -/
lemma one_add_two_rpow_abs_nonneg (m ρ : ℝ) :
    0 ≤ 1 + (2 : ℝ) ^ m + (2 : ℝ) ^ m * |ρ| ^ m := by
  have h1 : 0 ≤ (2 : ℝ) ^ m := Real.rpow_nonneg (by norm_num) m
  have h2 : 0 ≤ |ρ| ^ m := Real.rpow_nonneg (abs_nonneg _) m
  have h3 : 0 ≤ (2 : ℝ) ^ m * |ρ| ^ m := mul_nonneg h1 h2
  linarith

/-- Sum of absolute values is nonnegative. -/
lemma abs_add_abs_nonneg (a b : ℝ) : 0 ≤ |a| + |b| := by
  linarith [abs_nonneg a, abs_nonneg b]

/-- `1 + x` is positive when `x ≥ 0`. -/
lemma one_add_nonneg_pos {x : ℝ} (hx : 0 ≤ x) : 0 < 1 + x := by linarith

/-- Integral of `1 + ‖z‖^(m+1)` over Gaussian measure is nonnegative. -/
lemma integral_one_add_norm_rpow_nonneg (n : ℕ) (m : ℝ) :
    0 ≤ ∫ z, (1 + ‖z‖ ^ (m + 1)) ∂MeasureTheory.Measure.pi
      (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1) :=
  MeasureTheory.integral_nonneg (fun z => by
    have h_rpow : 0 ≤ ‖z‖ ^ (m + 1) := Real.rpow_nonneg (norm_nonneg z) (m + 1)
    have h_sum : 0 < 1 + ‖z‖ ^ (m + 1) := by
      have h_one : (1 : ℝ) > 0 := one_pos
      linarith
    exact le_of_lt h_sum)

/-- `integral + 1 ≥ 0` when integral is nonnegative. -/
lemma integral_add_one_nonneg {I : ℝ} (hI : 0 ≤ I) : 0 ≤ I + 1 := by linarith

/-- The explicit constant `C'` of `ornsteinUhlenbeck'_deriv_bound`, which shows
`|∂/∂t (P_t f)(x)|_{t=s}| ≤ C' (1 + ‖x‖^(m_grad+1))` when `‖∇f(y)ᵢ‖ ≤ C_grad (1 + ‖y‖^m_grad)`.
With `ρ = e^{-s}`, `σ = √(1 - e^{-2s})` and `Z` a standard Gaussian vector in `ℝⁿ`, it is
`8 n C_grad (1 + 2^m + 2^m |ρ|^m) (|ρ| + |e^{-2s}/σ|) (E[1 + ‖Z‖^(m+1)] + 1) + 1`. -/
noncomputable def ornsteinUhlenbeck'_deriv_const (n : ℕ) (s C_grad m_grad : ℝ) : ℝ :=
  let ρ := Real.exp (-s)
  let σ := Real.sqrt (1 - Real.exp (-2 * s))
  let kmax := |Real.exp (-2 * s) / σ|
  let C0' := 1 + (2 : ℝ) ^ m_grad + (2 : ℝ) ^ m_grad * |ρ| ^ m_grad
  let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  let Cz := ∫ z, (1 + ‖z‖ ^ (m_grad + 1)) ∂γn
  let CxConst := 8 * (n : ℝ) * C_grad * C0' * (|ρ| + kmax)
  CxConst * (Cz + 1) + 1

/-- The constant `ornsteinUhlenbeck'_deriv_const` is positive when `C_grad > 0`. -/
lemma ornsteinUhlenbeck'_deriv_const_pos (n : ℕ) (s C_grad m_grad : ℝ)
    (hC_pos : 0 < C_grad) :
    0 < ornsteinUhlenbeck'_deriv_const n s C_grad m_grad := by
  unfold ornsteinUhlenbeck'_deriv_const
  simp only
  have h_nonneg : 0 ≤ 8 * (n : ℝ) * C_grad *
      (1 + (2 : ℝ) ^ m_grad + (2 : ℝ) ^ m_grad * |Real.exp (-s)| ^ m_grad) *
      (|Real.exp (-s)| + |Real.exp (-2 * s) / Real.sqrt (1 - Real.exp (-2 * s))|) *
      ((∫ z, (1 + ‖z‖ ^ (m_grad + 1)) ∂MeasureTheory.Measure.pi
        (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) + 1) := by
    apply mul_nonneg
    apply mul_nonneg
    apply mul_nonneg
    apply mul_nonneg
    apply mul_nonneg
    · exact eight_nonneg
    · exact Nat.cast_nonneg n
    · exact nonneg_of_pos hC_pos
    · exact one_add_two_rpow_abs_nonneg m_grad (Real.exp (-s))
    · exact abs_add_abs_nonneg (Real.exp (-s)) (Real.exp (-2*s) / Real.sqrt (1 - Real.exp (-2*s)))
    · exact integral_add_one_nonneg (integral_one_add_norm_rpow_nonneg n m_grad)
  linarith

end Gaussian
