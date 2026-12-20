import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Gaussian.Calculus.CompleteSquare
import Gaussian.CDF.Basic
import Gaussian.Calculus.Arithmetic
open Finset

/-!
# Elementary inequalities for the Borell argument

Positivity, square-root, exponential and `stdNormalCDF` facts, and elementary algebraic
inequalities (`x(1 - x) ≤ 1/4`, `vw ≤ (v² + w²)/2`, monotonicity of `x ↦ x^(-s)`), used in the
Gaussian estimates of `Gaussian.Borell`.
-/

namespace Gaussian.BorellHelpers

open BigOperators Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

/-! ## Positivity -/

/-- Positivity of `1 / (n * π)` for positive n. -/
lemma one_div_mul_pi_pos {n : ℝ} (hn : 0 < n) : 0 < 1 / (n * Real.pi) := by
  apply div_pos one_pos
  apply mul_pos hn Real.pi_pos

/-- Positivity of `1 / (n * √x)` for positive n and x. -/
lemma one_div_mul_sqrt_pos {n x : ℝ} (hn : 0 < n) (hx : 0 < x) : 0 < 1 / (n * Real.sqrt x) := by
  apply div_pos one_pos
  apply mul_pos hn (Real.sqrt_pos.mpr hx)

/-- `ρ / (2π√B)` is positive when `ρ > 0` and `B > 0`. -/
lemma rho_div_two_pi_sqrt_pos {ρ B : ℝ} (hρ : 0 < ρ) (hB : 0 < B) :
    0 < ρ / (2 * Real.pi * Real.sqrt B) := by
  apply div_pos hρ
  apply mul_pos
  · linarith [Real.pi_pos]
  · exact Real.sqrt_pos.mpr hB

/-- `ρ / (2π√B)` is nonnegative when `ρ > 0` and `B > 0`. -/
lemma rho_div_two_pi_sqrt_nonneg {ρ B : ℝ} (hρ : 0 < ρ) (hB : 0 < B) :
    0 ≤ ρ / (2 * Real.pi * Real.sqrt B) :=
  le_of_lt (rho_div_two_pi_sqrt_pos hρ hB)

/-! ## Exponential identities -/

/-- Standard identity: exp(a) * exp(b) = exp(a + b). -/
lemma exp_mul_eq_exp_add (a b : ℝ) : Real.exp a * Real.exp b = Real.exp (a + b) :=
  (Real.exp_add a b).symm

/-- Power identity: (exp x)^n = exp(n*x) for natural numbers. -/
lemma exp_pow_eq_exp_mul (x : ℝ) (n : ℕ) : (Real.exp x)^n = Real.exp (n * x) :=
  (Real.exp_natCast_mul n x).symm

/-- Power identity: (exp x)^r = exp(r*x) for real numbers. -/
lemma exp_rpow_eq_exp_mul (x r : ℝ) : (Real.exp x) ^ r = Real.exp (r * x) := by
  rw [mul_comm, ← Real.exp_mul]

/-- Exponential is always positive. -/
lemma exp_pos' (x : ℝ) : 0 < Real.exp x := Real.exp_pos x

/-- Exponential is always nonnegative. -/
lemma exp_nonneg' (x : ℝ) : 0 ≤ Real.exp x := le_of_lt (Real.exp_pos x)

/-- Exponential is never zero. -/
lemma exp_ne_zero' (x : ℝ) : Real.exp x ≠ 0 := (Real.exp_pos x).ne'

/-! ## Bounds on `stdNormalCDF` -/

/-- stdNormalCDF is bounded in [0, 1]. -/
lemma stdNormalCDF_mem_Icc (x : ℝ) : stdNormalCDF x ∈ Set.Icc 0 1 :=
  ⟨stdNormalCDF_nonneg x, stdNormalCDF_le_one x⟩

/-- Combined bound: 0 ≤ stdNormalCDF x ≤ 1. -/
lemma stdNormalCDF_bounds (x : ℝ) : 0 ≤ stdNormalCDF x ∧ stdNormalCDF x ≤ 1 :=
  ⟨stdNormalCDF_nonneg x, stdNormalCDF_le_one x⟩

/-- Norm of stdNormalCDF equals its value (since it's nonneg). -/
lemma norm_stdNormalCDF_eq (x : ℝ) : ‖stdNormalCDF x‖ = stdNormalCDF x :=
  Real.norm_of_nonneg (stdNormalCDF_nonneg x)

/-- Norm of stdNormalCDF is bounded by 1. -/
lemma norm_stdNormalCDF_le_one (x : ℝ) : ‖stdNormalCDF x‖ ≤ 1 := by
  rw [norm_stdNormalCDF_eq]
  exact stdNormalCDF_le_one x

/-- abs of stdNormalCDF equals its value. -/
lemma abs_stdNormalCDF_eq (x : ℝ) : |stdNormalCDF x| = stdNormalCDF x :=
  abs_of_nonneg (stdNormalCDF_nonneg x)

/-- abs of stdNormalCDF is bounded by 1. -/
lemma abs_stdNormalCDF_le_one (x : ℝ) : |stdNormalCDF x| ≤ 1 := by
  rw [abs_stdNormalCDF_eq]
  exact stdNormalCDF_le_one x

/-- 1 - stdNormalCDF x is nonnegative. -/
lemma one_sub_stdNormalCDF_nonneg (x : ℝ) : 0 ≤ 1 - stdNormalCDF x :=
  sub_nonneg.mpr (stdNormalCDF_le_one x)

/-- `stdNormalCDF` is nonnegative almost everywhere, for any measure. -/
lemma ae_stdNormalCDF_nonneg {μ : Measure ℝ} :
    0 ≤ᵐ[μ] fun x => stdNormalCDF x :=
  Filter.Eventually.of_forall (fun x => stdNormalCDF_nonneg x)

/-- `stdNormalCDF ≤ 1` almost everywhere, for any measure. -/
lemma ae_stdNormalCDF_le_one {μ : Measure ℝ} :
    (fun x => stdNormalCDF x) ≤ᵐ[μ] (fun _ => (1 : ℝ)) :=
  Filter.Eventually.of_forall (fun x => stdNormalCDF_le_one x)

/-! ## Algebraic Inequalities -/

/-- `v w ≤ (v² + w²)/2`. -/
lemma mul_le_add_sq_div_two (v w : ℝ) : v * w ≤ (v ^ 2 + w ^ 2) / 2 := by
  have h := two_mul_le_add_sq v w
  linarith

/-- `2 v w ≤ v² + w²`. -/
lemma two_mul_le_add_sq' (v w : ℝ) : 2 * v * w ≤ v ^ 2 + w ^ 2 :=
  two_mul_le_add_sq v w

/-- For 0 ≤ x ≤ 1, we have x*(1-x) ≤ x. -/
lemma mul_one_sub_le_self {x : ℝ} (hx_nonneg : 0 ≤ x) (_hx_le : x ≤ 1) : x * (1 - x) ≤ x := by
  have h1 : 1 - x ≤ 1 := by linarith
  calc x * (1 - x) ≤ x * 1 := mul_le_mul_of_nonneg_left h1 hx_nonneg
    _ = x := mul_one x

/-- For 0 ≤ x ≤ 1, we have x*(1-x) ≤ 1-x. -/
lemma mul_one_sub_le_one_sub {x : ℝ} (_hx_nonneg : 0 ≤ x) (hx_le : x ≤ 1) : x * (1 - x) ≤ 1 - x := by
  have h_nonneg : 0 ≤ 1 - x := by linarith
  calc x * (1 - x) ≤ 1 * (1 - x) := mul_le_mul_of_nonneg_right hx_le h_nonneg
    _ = 1 - x := one_mul _

/-- For 0 ≤ x ≤ 1, we have x*(1-x) ≤ 1/4. -/
lemma mul_one_sub_le_quarter {x : ℝ} (_hx_nonneg : 0 ≤ x) (_hx_le : x ≤ 1) : x * (1 - x) ≤ 1 / 4 := by
  have h : x * (1 - x) = 1/4 - (x - 1/2)^2 := by ring
  have hsq : 0 ≤ (x - 1/2)^2 := sq_nonneg _
  linarith

/-! ## Nonnegativity of products -/

/-- Three-way product nonnegativity. -/
lemma mul_nonneg_three {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ a * b * c := by
  exact mul_nonneg_three_core ha hb hc

/-- Four-way product nonnegativity. -/
lemma mul_nonneg_four {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    0 ≤ a * b * c * d := by
  exact mul_nonneg_four_core ha hb hc hd

/-- Five-way product nonnegativity. -/
lemma mul_nonneg_five {a b c d e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) :
    0 ≤ a * b * c * d * e := by
  exact mul_nonneg_five_core ha hb hc hd he

/-- Six-way product nonnegativity. -/
lemma mul_nonneg_six {a b c d e f : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f) :
    0 ≤ a * b * c * d * e * f := by
  exact mul_nonneg_six_core ha hb hc hd he hf

/-! ## Real powers

Monotonicity and bounds for real powers.
-/

/-- For 0 < x ≤ y and s ≥ 0, we have y^(-s) ≤ x^(-s). -/
lemma rpow_neg_mono_of_le {x y s : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hs : 0 ≤ s) :
    y ^ (-s) ≤ x ^ (-s) :=
  Real.rpow_le_rpow_of_nonpos hx hxy (by linarith : -s ≤ 0)

/-- `x^(-s) ≥ y^(-s)` variant. -/
lemma rpow_neg_ge_of_le {x y s : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hs : 0 ≤ s) :
    x ^ (-s) ≥ y ^ (-s) := by
  simpa [ge_iff_le] using rpow_neg_mono_of_le hx hxy hs

/-- For 0 ≤ a, we have 1 ≤ (1 + a)^n for n ≥ 1. -/
lemma one_le_one_add_pow {a : ℝ} (ha : 0 ≤ a) {n : ℕ} (_hn : 1 ≤ n) : (1 : ℝ) ≤ (1 + a)^n := by
  have h : 1 ≤ 1 + a := by linarith
  calc (1 : ℝ) = 1^n := (one_pow n).symm
    _ ≤ (1 + a)^n := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) h n

/-- For 0 ≤ a, b, we have 1 ≤ (1 + a + b)^n for n ≥ 1. -/
lemma one_le_one_add_add_pow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {n : ℕ} (_hn : 1 ≤ n) :
    (1 : ℝ) ≤ (1 + a + b)^n := by
  have h : 1 ≤ 1 + a + b := by linarith
  calc (1 : ℝ) = 1^n := (one_pow n).symm
    _ ≤ (1 + a + b)^n := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) h n

/-! ## Square roots -/

/-- √x ≠ 0 when x > 0. -/
lemma sqrt_ne_zero_of_pos {x : ℝ} (hx : 0 < x) : Real.sqrt x ≠ 0 :=
  Real.sqrt_ne_zero'.mpr hx

/-- √π > 0. -/
lemma sqrt_pi_pos : 0 < Real.sqrt Real.pi :=
  Real.sqrt_pos.mpr Real.pi_pos

/-- √π ≠ 0. -/
lemma sqrt_pi_ne_zero : Real.sqrt Real.pi ≠ 0 :=
  sqrt_pi_pos.ne'

/-- √2 > 0. -/
lemma sqrt_two_pos : 0 < Real.sqrt 2 :=
  Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)

/-- √2 ≠ 0. -/
lemma sqrt_two_ne_zero : Real.sqrt 2 ≠ 0 :=
  sqrt_two_pos.ne'

/-! ## Norm and almost-everywhere bounds -/

/-- A bounded nonnegative function has norm bounded by its upper bound. -/
lemma norm_of_nonneg_le {x C : ℝ} (hx_nonneg : 0 ≤ x) (hx_le : x ≤ C) : ‖x‖ ≤ C := by
  rw [Real.norm_of_nonneg hx_nonneg]
  exact hx_le

/-- `stdNormalCDF ∘ f` is nonnegative almost everywhere, for any `f` and any measure. -/
lemma ae_stdNormalCDF_comp_nonneg {α : Type*} [MeasurableSpace α] {μ : Measure α} (f : α → ℝ) :
    0 ≤ᵐ[μ] fun x => stdNormalCDF (f x) :=
  Filter.Eventually.of_forall (fun a => stdNormalCDF_nonneg (f a))

/-- `stdNormalCDF ∘ f ≤ 1` almost everywhere, for any `f` and any measure. -/
lemma ae_stdNormalCDF_comp_le_one {α : Type*} [MeasurableSpace α] {μ : Measure α} (f : α → ℝ) :
    (fun x => stdNormalCDF (f x)) ≤ᵐ[μ] fun _ => (1 : ℝ) :=
  Filter.Eventually.of_forall (fun a => stdNormalCDF_le_one (f a))

/-! ## Moving a factor `2π` -/

/-- `(ρ / (2π√B)) X = (ρ / √B) (X / (2π))`. -/
lemma two_pi_factor_absorption (ρ B X : ℝ) :
    (ρ / (2 * Real.pi * Real.sqrt B)) * X = (ρ / Real.sqrt B) * (X / (2 * Real.pi)) := by
  ring

/-! ## Squaring a linear bound -/

/-- If 0 ≤ f ≤ C * R then f² ≤ C² * R². -/
lemma sq_le_sq_mul_of_nonneg {f C R : ℝ} (hf : 0 ≤ f) (h : f ≤ C * R) (_hCR : 0 ≤ C * R) :
    f^2 ≤ C^2 * R^2 := by
  have hsq := sq_le_sq' (by linarith) h
  calc f^2 ≤ (C * R)^2 := hsq
    _ = C^2 * R^2 := by ring

end

end Gaussian.BorellHelpers
