import Mathlib.Analysis.RCLike.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Chebyshev
import ForMathlib.Analysis.SpecialFunctions.SqrtBounds
import ForMathlib.Analysis.SpecialFunctions.RpowSumBound

/-!
# Arithmetic for Gaussian growth and normalization estimates

Elementary real inequalities used by the Gaussian toolkit: polynomial-growth bounds on
`Fin n → ℝ` (sup norm against sums of coordinate powers, `(1 + r)^m ≤ 2^m (1 + r^m)`, and
bounds of `1 + ‖y‖^m` by a multiple of `1 + ‖z‖^m` when `‖y‖` is controlled by `‖z‖`),
positivity of products, of `1 - ρ²` and `√(1 - ρ²)` for `|ρ| < 1`, and of nonzero sums of
squares, bounds on the normalization constant `(√(2π))⁻¹`, and `exp 1 < 3`, `exp (1/2) < 2`.
Generic real-power sum bounds are in `ForMathlib.Analysis.SpecialFunctions.RpowSumBound`.
-/

namespace Gaussian
open ForMathlib
/-- `a * b² ≤ a³ + b³` for nonnegative `a`, `b`. -/
lemma mul_sq_le_cube_add_cube (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : a * b^2 ≤ a^3 + b^3 := by
  nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (a - b)]

/-- For every real x, 0 ≤ 1 + x². -/
lemma _root_.one_add_sq_nonneg' (x : ℝ) : 0 ≤ 1 + x^2 := by linarith [sq_nonneg x]

/-- `1 + a + b ≤ (2 + a) * (1 + b)` for nonnegative `a`, `b`. -/
lemma one_add_add_le_prod (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    1 + a + b ≤ (2 + a) * (1 + b) := by
  have h : (2 + a) * (1 + b) = 2 + 2 * b + a + a * b := by ring
  nlinarith [sq_nonneg a, sq_nonneg b]

/-- `0 ≤ |t| + |t|³ + x * |t|³` for nonnegative `x`. -/
lemma abs_poly_nonneg (t : ℝ) (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ |t| + |t|^3 + x * |t|^3 := by
  have h1 : 0 ≤ |t| := abs_nonneg t
  have h2 : 0 ≤ |t|^3 := pow_nonneg h1 3
  nlinarith

/-- Left summand bound: |f| ≤ |f| + |g|. -/
lemma abs_le_abs_add_abs_left (f g : ℝ) : |f| ≤ |f| + |g| := by linarith [abs_nonneg g]

/-- Right summand bound: |g| ≤ |f| + |g|. -/
lemma abs_le_abs_add_abs_right (f g : ℝ) : |g| ≤ |f| + |g| := by linarith [abs_nonneg f]

/-- The sup norm on Fin n → ℝ is bounded by the sum of absolute values. -/
lemma pi_norm_le_sum_abs {n : ℕ} (z : Fin n → ℝ) : ‖z‖ ≤ ∑ j : Fin n, |z j| := by
  rw [pi_norm_le_iff_of_nonneg]
  · intro j
    have : |z j| ≤ ∑ k : Fin n, |z k| :=
      Finset.single_le_sum (f := fun k => |z k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    simp only [Real.norm_eq_abs]; exact this
  · exact Finset.sum_nonneg (fun _ _ => abs_nonneg _)

/-- The cube of the sup norm is bounded by the sum of cubed absolute values.
This uses that ‖z‖ = max_j |z j| and max^3 ≤ ∑ j |z j|^3. -/
lemma pi_norm_cube_le_sum_abs_cube {n : ℕ} (z : Fin n → ℝ) (hn : n ≠ 0) :
    ‖z‖^3 ≤ ∑ j : Fin n, |z j|^3 := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ) Finset.univ_nonempty
    (fun j : Fin n => ‖z j‖₊)
  have h_norm_eq : ‖z‖ = ‖z k‖ := by
    have h1 : ‖z‖ = ↑(Finset.univ.sup fun j => ‖z j‖₊) := Pi.norm_def z
    have h2 : Finset.univ.sup (fun j : Fin n => ‖z j‖₊) =
              Finset.univ.sup' Finset.univ_nonempty (fun j => ‖z j‖₊) :=
      (Finset.sup'_eq_sup Finset.univ_nonempty _).symm
    have hk' : (↑(Finset.univ.sup' Finset.univ_nonempty (fun j : Fin n => ‖z j‖₊)) : ℝ) = ‖z k‖ := by
      simpa [Real.norm_eq_abs] using congrArg (fun t : NNReal => (t : ℝ)) hk
    calc
      ‖z‖ = ↑(Finset.univ.sup fun j : Fin n => ‖z j‖₊) := h1
      _ = ↑(Finset.univ.sup' Finset.univ_nonempty (fun j : Fin n => ‖z j‖₊)) := by rw [h2]
      _ = ‖z k‖ := hk'
  rw [h_norm_eq, Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun j => |z j|^3) (fun _ _ => pow_nonneg (abs_nonneg _) 3)
    (Finset.mem_univ k)

/-- Cauchy-Schwarz for sums of powers: `(∑ j, |z j|^k)² ≤ n * ∑ j, |z j|^(2*k)`.
This is `sq_sum_le_card_mul_sum_sq` combined with the identity `(|z j|^k)² = |z j|^(2*k)`. -/
lemma sq_sum_abs_pow_le_card_mul_sum_abs_pow_two_mul {n : ℕ} (z : Fin n → ℝ) (k : ℕ) :
    (∑ j : Fin n, |z j|^k)^2 ≤ (n : ℝ) * (∑ j : Fin n, |z j|^(2*k)) := by
  have h : (∑ j : Fin n, |z j|^k)^2 ≤ (Finset.univ.card : ℝ) * ∑ j : Fin n, (|z j|^k)^2 :=
    sq_sum_le_card_mul_sum_sq
  simp only [Finset.card_fin] at h
  calc (∑ j : Fin n, |z j|^k)^2
      ≤ n * (∑ j : Fin n, (|z j|^k)^2) := h
    _ = n * (∑ j : Fin n, |z j|^(2*k)) := by
        congr 1; apply Finset.sum_congr rfl; intro j _; rw [sq, ← pow_add]; ring_nf

/-- Bound for squared sums with polynomial growth:
`(1 + ∑ j, |z j|^k)² ≤ 2n * (1 + ∑ j, |z j|^(2*k))` for `n ≥ 1`.
Combines Cauchy-Schwarz with `(1 + S)² ≤ 2(1 + S²)`. -/
lemma sq_one_add_sum_abs_pow_le {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℝ) (k : ℕ) :
    (1 + ∑ j : Fin n, |z j|^k)^2 ≤ (2 * n : ℝ) * (1 + ∑ j : Fin n, |z j|^(2*k)) := by
  have hCS : (∑ j : Fin n, |z j|^k)^2 ≤ (n : ℝ) * (∑ j : Fin n, |z j|^(2*k)) :=
    sq_sum_abs_pow_le_card_mul_sum_abs_pow_two_mul z k
  have hsum_nn : 0 ≤ ∑ j : Fin n, |z j|^k :=
    Finset.sum_nonneg (fun j _ => pow_nonneg (abs_nonneg _) k)
  have hsum2_nn : 0 ≤ ∑ j : Fin n, |z j|^(2*k) :=
    Finset.sum_nonneg (fun j _ => pow_nonneg (abs_nonneg _) _)
  have hn_pos' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  -- (1 + S)^2 ≤ 2(1 + S^2) by (a+b)² ≤ 2(a² + b²)
  have h1 : (1 + ∑ j : Fin n, |z j|^k)^2 ≤ 2 * (1 + (∑ j : Fin n, |z j|^k)^2) := by
    have hsq : (1 + ∑ j : Fin n, |z j|^k)^2 =
        1 + 2*(∑ j : Fin n, |z j|^k) + (∑ j : Fin n, |z j|^k)^2 := by ring
    have hexp : 2 * (1 + (∑ j : Fin n, |z j|^k)^2) = 2 + 2*(∑ j : Fin n, |z j|^k)^2 := by ring
    rw [hsq, hexp]
    nlinarith [sq_nonneg (1 - ∑ j : Fin n, |z j|^k), sq_nonneg (∑ j : Fin n, |z j|^k)]
  -- 2(1 + S^2) ≤ 2(1 + n*T) ≤ 2n(1 + T) for n ≥ 1
  calc (1 + ∑ j : Fin n, |z j|^k)^2
      ≤ 2 * (1 + (∑ j : Fin n, |z j|^k)^2) := h1
    _ ≤ 2 * (1 + n * ∑ j : Fin n, |z j|^(2*k)) := by nlinarith [hCS]
    _ ≤ 2 * n * (1 + ∑ j : Fin n, |z j|^(2*k)) := by nlinarith [hn_pos', hsum2_nn]

/-- Power monotonicity: `x^m ≤ 1 + x^k` for `0 ≤ m ≤ k` and `0 ≤ x`.
When `x ≤ 1`, we have `x^m ≤ 1`. When `x > 1`, we have `x^m ≤ x^k`. -/
lemma rpow_le_one_add_pow {m : ℝ} {k : ℕ} (hm_nn : 0 ≤ m) (hk_ge_m : m ≤ k)
    (x : ℝ) (hx : 0 ≤ x) : x^m ≤ 1 + x^k := by
  by_cases hx1 : x ≤ 1
  · have h1 : x^m ≤ 1 := Real.rpow_le_one hx hx1 hm_nn
    have h2 : 0 ≤ x^k := pow_nonneg hx k
    linarith
  · push Not at hx1
    have h1 : x^m ≤ x^k := by
      have := Real.rpow_le_rpow_of_exponent_le hx1.le hk_ge_m
      rwa [Real.rpow_natCast] at this
    linarith

/-- Norm power bound: `‖z‖^m ≤ 1 + ∑ j, |z j|^k` for `0 ≤ m ≤ k` and `n ≥ 1`.
Combines `rpow_le_one_add_pow` with the sup norm bound `‖z‖^k ≤ ∑ j |z j|^k`. -/
lemma pi_norm_rpow_le_one_add_sum_abs_pow {n : ℕ} (hn : 1 ≤ n) {m : ℝ} {k : ℕ}
    (hm_nn : 0 ≤ m) (hk_ge_m : m ≤ k) (z : Fin n → ℝ) :
    ‖z‖^m ≤ 1 + ∑ j : Fin n, |z j|^k := by
  have h1 : ‖z‖^m ≤ 1 + ‖z‖^k := rpow_le_one_add_pow hm_nn hk_ge_m ‖z‖ (norm_nonneg _)
  have h2 : ‖z‖^k ≤ ∑ j : Fin n, |z j|^k := by
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn))
    obtain ⟨j₀, _, hj₀_max⟩ := Finset.exists_mem_eq_sup (Finset.univ (α := Fin n))
      Finset.univ_nonempty (fun j => ‖z j‖₊)
    have h_norm_eq : ‖z‖ = ‖z j₀‖ := by
      rw [Pi.norm_def]
      simpa [Real.norm_eq_abs] using congrArg (fun t : NNReal => (t : ℝ)) hj₀_max
    calc ‖z‖^k = ‖z j₀‖^k := by rw [h_norm_eq]
      _ = |z j₀|^k := by rw [Real.norm_eq_abs]
      _ ≤ ∑ j : Fin n, |z j|^k := Finset.single_le_sum
          (f := fun j => |z j|^k) (fun j _ => pow_nonneg (abs_nonneg _) k) (Finset.mem_univ j₀)
  linarith

/-- Absolute value bound: `|x| ≤ 1 + |x|^k` for `k ≥ 1`.
When `|x| ≤ 1`, we have `|x| ≤ 1`. When `|x| > 1`, we have `|x| ≤ |x|^k`. -/
lemma abs_le_one_add_abs_pow {k : ℕ} (hk : 1 ≤ k) (x : ℝ) : |x| ≤ 1 + |x|^k := by
  by_cases hx : |x| ≤ 1
  · linarith [pow_nonneg (abs_nonneg x) k]
  · push Not at hx
    have : |x| ≤ |x|^k := by
      calc |x| = |x|^1 := (pow_one _).symm
        _ ≤ |x|^k := pow_le_pow_right₀ hx.le hk
    linarith

/-! ## Positivity of products and Gaussian factors -/

/-- Three-way product nonnegativity. -/
lemma mul_nonneg_three_core {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ a * b * c := by
  exact mul_nonneg (mul_nonneg ha hb) hc

/-- Four-way product nonnegativity. -/
lemma mul_nonneg_four_core {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) :
    0 ≤ a * b * c * d := by
  exact mul_nonneg (mul_nonneg_three_core ha hb hc) hd

/-- Five-way product nonnegativity. -/
lemma mul_nonneg_five_core {a b c d e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) :
    0 ≤ a * b * c * d * e := by
  exact mul_nonneg (mul_nonneg_four_core ha hb hc hd) he

/-- Six-way product nonnegativity. -/
lemma mul_nonneg_six_core {a b c d e f : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f) :
    0 ≤ a * b * c * d * e * f := by
  exact mul_nonneg (mul_nonneg_five_core ha hb hc hd he) hf

/-- `(1 + z²) * exp(-b*z²) ≥ 0` for any `b`. -/
lemma one_add_sq_mul_exp_nonneg (z b : ℝ) :
    0 ≤ (1 + z^2) * Real.exp (-b * z^2) := by
  apply mul_nonneg
  · linarith [sq_nonneg z]
  · exact le_of_lt (Real.exp_pos _)

/-- `|z| * (1 + z²) * exp(-b*z²) ≥ 0` for any `b`. -/
lemma abs_mul_one_add_sq_mul_exp_nonneg (z b : ℝ) :
    0 ≤ |z| * (1 + z^2) * Real.exp (-b * z^2) := by
  apply mul_nonneg
  apply mul_nonneg
  · exact abs_nonneg _
  · linarith [sq_nonneg z]
  · exact le_of_lt (Real.exp_pos _)

/-- Positivity of `(2π√σ²)⁻¹` when `σ² > 0`, a Gaussian PDF normalization factor. -/
lemma inv_two_pi_sqrt_pos (σsq : ℝ) (h : 0 < σsq) :
    0 < (2 * Real.pi * Real.sqrt σsq)⁻¹ := by
  apply inv_pos.mpr
  exact mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos)
                 (Real.sqrt_pos.mpr h)

/-- Positivity of the variance `1 - ρ²` when `|ρ| < 1`. -/
lemma _root_.one_sub_sq_pos_of_abs_lt_one (ρ : ℝ) (hρ : |ρ| < 1) : 0 < 1 - ρ^2 := by
  have : ρ^2 < 1 := by
    calc ρ^2 = |ρ|^2 := (sq_abs ρ).symm
      _ < 1^2 := sq_lt_sq' (by linarith [abs_nonneg ρ]) hρ
      _ = 1 := one_pow 2
  linarith

/-!
## The factor `√(1 - ρ²)` for a correlation `ρ`

Positivity and size bounds for σ = √(1 - ρ²), used throughout the bivariate Gaussian
analysis.
-/

/-- For |ρ| < 1, we have σ = √(1 - ρ²) > 0. -/
lemma _root_.sigma_pos_of_abs_lt_one (ρ : ℝ) (hρ : |ρ| < 1) : 0 < Real.sqrt (1 - ρ^2) :=
  Real.sqrt_pos.mpr (one_sub_sq_pos_of_abs_lt_one ρ hρ)

/-- For |ρ| < 1, we have σ = √(1 - ρ²) ≠ 0. -/
lemma _root_.sigma_ne_zero_of_abs_lt_one (ρ : ℝ) (hρ : |ρ| < 1) : Real.sqrt (1 - ρ^2) ≠ 0 :=
  ne_of_gt (sigma_pos_of_abs_lt_one ρ hρ)

/-- For |ρ| ≤ 1, we have ρ² ≤ 1. -/
lemma sq_le_one_of_abs_le_one (ρ : ℝ) (hρ : |ρ| ≤ 1) : ρ^2 ≤ 1 := by
  exact ForMathlib.sq_le_one_of_abs_le_one_real hρ

/-- For |ρ| ≤ 1, we have 0 ≤ 1 - ρ². -/
lemma sigma_sq_nonneg_of_abs_le_one (ρ : ℝ) (hρ : |ρ| ≤ 1) : 0 ≤ 1 - ρ^2 := by
  linarith [sq_le_one_of_abs_le_one ρ hρ]

/-- The real square root `√(1 - ρ²)` is at most `1` for every real `ρ`.
When the radicand is negative, `Real.sqrt` is zero. -/
lemma sigma_le_one (ρ : ℝ) : Real.sqrt (1 - ρ^2) ≤ 1 := by
  have h_le : 1 - ρ^2 ≤ 1 := by linarith [sq_nonneg ρ]
  exact Real.sqrt_le_one.mpr h_le

/-- For ρ ∈ (0, 1), we have 0 < 1 - ρ² (variant with explicit interval). -/
lemma sigma_sq_pos_of_mem_Ioo (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1) : 0 < 1 - ρ^2 := by
  have h : |ρ| < 1 := abs_lt.mpr ⟨by linarith, hρ.2⟩
  exact one_sub_sq_pos_of_abs_lt_one ρ h

/-- For ρ ∈ (0, 1), we have σ = √(1 - ρ²) > 0 (variant with explicit interval). -/
lemma sigma_pos_of_mem_Ioo (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1) : 0 < Real.sqrt (1 - ρ^2) :=
  Real.sqrt_pos.mpr (sigma_sq_pos_of_mem_Ioo ρ hρ)

/-!
## Sums of squares

∑ᵢ (aᵢ)² > 0 (and ≠ 0) when the vector a is nonzero.
-/

/-- If a ≠ 0, then ∑ᵢ (aᵢ)² > 0.
This is used in halfspace crossing proofs to ensure the halfspace normal is nontrivial. -/
lemma sum_sq_pos_of_ne_zero {n : ℕ} (a : Fin n → ℝ) (ha : a ≠ 0) :
    0 < ∑ i, (a i)^2 := by
  by_contra h
  push Not at h
  have h_sq_nonneg : ∀ i, 0 ≤ (a i)^2 := fun i => sq_nonneg _
  have h_sum_nonneg : 0 ≤ ∑ i, (a i)^2 := Finset.sum_nonneg (fun i _ => h_sq_nonneg i)
  have h_sum_zero : ∑ i, (a i)^2 = 0 := le_antisymm h h_sum_nonneg
  have h_each_zero : ∀ i, (a i)^2 = 0 :=
    fun i => (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => h_sq_nonneg j)).mp h_sum_zero i (Finset.mem_univ i)
  have h_a_zero : a = 0 := by
    ext i
    exact sq_eq_zero_iff.mp (h_each_zero i)
  exact ha h_a_zero

/-- If a ≠ 0, then ∑ᵢ (aᵢ)² ≠ 0. -/
lemma sum_sq_ne_zero_of_ne_zero {n : ℕ} (a : Fin n → ℝ) (ha : a ≠ 0) :
    ∑ i, (a i)^2 ≠ 0 :=
  ne_of_gt (sum_sq_pos_of_ne_zero a ha)

/-!
## Gaussian normalization constants

Bounds on constants such as (√(2π))⁻¹.
-/

/-- The Gaussian normalization constant (√(2π))⁻¹ is positive. -/
lemma inv_sqrt_two_pi_pos : 0 < (Real.sqrt (2 * Real.pi))⁻¹ := by
  apply inv_pos.mpr
  exact Real.sqrt_pos.mpr (by linarith [Real.pi_pos])

/-- The Gaussian normalization constant satisfies `(√(2π))⁻¹ ≤ 1`. -/
lemma inv_sqrt_two_pi_le_one : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := by
  have h_sqrt_pos : 0 < Real.sqrt (2 * Real.pi) :=
    Real.sqrt_pos.mpr (by linarith [Real.pi_pos])
  rw [inv_le_one₀ h_sqrt_pos]
  have h1 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  exact Real.one_le_sqrt.mpr h1

/-- The Gaussian normalization constant (√(2π))⁻¹ is nonnegative. -/
lemma inv_sqrt_two_pi_nonneg : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ :=
  le_of_lt inv_sqrt_two_pi_pos

/-- Two times π is positive. -/
lemma two_pi_pos : 0 < 2 * Real.pi := by linarith [Real.pi_pos]

/-- √(2π) > 0. -/
lemma sqrt_two_pi_pos : 0 < Real.sqrt (2 * Real.pi) :=
  Real.sqrt_pos.mpr two_pi_pos

/-- √(2π) ≥ 1. -/
lemma one_le_sqrt_two_pi : 1 ≤ Real.sqrt (2 * Real.pi) := by
  have h1 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  exact Real.one_le_sqrt.mpr h1

/-- Sum-to-product inequality: `1 + a + b ≤ (1 + a) * (1 + b)` for nonnegative `a`, `b`. -/
lemma _root_.one_add_add_le_one_add_mul_one_add (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    1 + a + b ≤ (1 + a) * (1 + b) := by
  have : (1 + a) * (1 + b) = 1 + a + b + a * b := by ring
  rw [this]
  linarith [mul_nonneg ha hb]

/-- exp(1) < 3. Standard bound: e ≈ 2.718 < 3. -/
lemma exp_one_lt_three : Real.exp 1 < 3 := by
  -- exp(1) < 2.7182818286 < 3
  have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  linarith

/-- exp(1/2) < 2. Used for Gaussian moment bounds. -/
lemma _root_.exp_half_lt_two : Real.exp (1/2) < 2 := by
  -- exp(1/2)² = exp(1) < 4, and exp(1/2) > 0, so exp(1/2) < 2
  have hexp_pos : 0 < Real.exp (1/2) := Real.exp_pos _
  have hsq : Real.exp (1/2) ^ 2 = Real.exp 1 := by
    calc
      Real.exp (1 / 2) ^ 2 = Real.exp ((1 / 2) * 2) := by
        simpa using (Real.exp_nat_mul (1 / 2) 2).symm
      _ = Real.exp 1 := by
        congr 1
        ring
  have hexp1_lt_4 : Real.exp 1 < 4 := exp_one_lt_three.trans (by norm_num)
  have hsq_lt_4 : Real.exp (1/2) ^ 2 < 4 := hsq ▸ hexp1_lt_4
  have h4eq : (4 : ℝ) = 2^2 := by norm_num
  rw [h4eq] at hsq_lt_4
  have h2pos : (0 : ℝ) < 2 := by norm_num
  nlinarith [sq_nonneg (Real.exp (1/2) - 2), sq_nonneg (Real.exp (1/2) + 2)]


/-- Polynomial bound when `‖y‖ ≤ A + ‖z‖`.
If `‖y‖ ≤ A + ‖z‖`, then `1 + ‖y‖^m ≤ C * (1 + ‖z‖^m)`
where `C = 1 + 2^m * A^m + 2^m`. -/
lemma one_add_rpow_norm_le_of_norm_le_const_add {n : ℕ} (y z : Fin n → ℝ) (A m : ℝ)
    (hA : 0 ≤ A) (hm : 0 ≤ m) (h_norm : ‖y‖ ≤ A + ‖z‖) :
    1 + ‖y‖ ^ m ≤ (1 + (2 : ℝ) ^ m * A ^ m + (2 : ℝ) ^ m) * (1 + ‖z‖ ^ m) := by
  set C := 1 + (2 : ℝ) ^ m * A ^ m + (2 : ℝ) ^ m
  have h1 : ‖y‖ ^ m ≤ (A + ‖z‖) ^ m :=
    Real.rpow_le_rpow (by positivity) h_norm hm
  have h2 : (A + ‖z‖) ^ m ≤ (2 : ℝ) ^ m * (A ^ m + ‖z‖ ^ m) :=
    add_rpow_le_two_rpow_mul_add_rpow hm hA (by positivity)
  have h3 : ‖y‖ ^ m ≤ (2 : ℝ) ^ m * A ^ m + (2 : ℝ) ^ m * ‖z‖ ^ m := by
    have := h1.trans h2
    simpa [mul_add] using this
  have h4 : 1 + (2 : ℝ) ^ m * A ^ m + (2 : ℝ) ^ m * ‖z‖ ^ m ≤ C * (1 + ‖z‖ ^ m) := by
    have aux : C * (1 + ‖z‖ ^ m) - (1 + (2 : ℝ) ^ m * A ^ m + (2 : ℝ) ^ m * ‖z‖ ^ m) =
        (2 : ℝ) ^ m + ‖z‖ ^ m + (2 : ℝ) ^ m * A ^ m * ‖z‖ ^ m := by
      simp [C]; ring
    have nonneg : 0 ≤ (2 : ℝ) ^ m + ‖z‖ ^ m + (2 : ℝ) ^ m * A ^ m * ‖z‖ ^ m := by
      have h2m : 0 ≤ (2 : ℝ) ^ m := Real.rpow_nonneg (by norm_num) _
      have hz_m : 0 ≤ ‖z‖ ^ m := Real.rpow_nonneg (by positivity) _
      have hA_m : 0 ≤ A ^ m := Real.rpow_nonneg hA _
      positivity
    linarith [aux, nonneg]
  linarith [h3, h4]

/-! ### Polynomial-growth bounds -/

/-- Bound on absolute value of sum of products with a bounded sequence.
Given vectors `v`, `w` and a bound `B` such that `|wᵢ| ≤ B` for all `i`,
we have `|∑ᵢ vᵢ·wᵢ| ≤ n·‖v‖·B`. -/
lemma abs_sum_coord_mul_le {n : ℕ} (v w : Fin n → ℝ) (B : ℝ)
    (h_bound : ∀ i, |w i| ≤ B) :
    |∑ i : Fin n, v i * w i| ≤ (n : ℝ) * ‖v‖ * B := by
  calc |∑ i, v i * w i|
      ≤ ∑ i, |v i * w i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, |v i| * |w i| := by simp_rw [abs_mul]
    _ ≤ ∑ i, ‖v‖ * B := by
        apply Finset.sum_le_sum; intro i _
        have hv : |v i| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v i
        exact mul_le_mul hv (h_bound i) (abs_nonneg _) (by positivity)
    _ = (n : ℝ) * ‖v‖ * B := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- `(1 + r)^m ≤ 2^m * (1 + r^m)` for `m ≥ 0`, `r ≥ 0`.
This converts between `(1 + ‖z‖)^m` and `(1 + ‖z‖^m)` bounds. -/
lemma one_add_rpow_le_two_rpow_mul_one_add_rpow {m r : ℝ} (hm : 0 ≤ m) (hr : 0 ≤ r) :
    (1 + r) ^ m ≤ (2 : ℝ) ^ m * (1 + r ^ m) := by
  by_cases hr1 : r ≤ 1
  · -- Case r ≤ 1: 1 + r ≤ 2, and r^m ≤ 1
    calc (1 + r) ^ m ≤ 2 ^ m :=
          Real.rpow_le_rpow (by linarith) (by linarith) hm
      _ = 2 ^ m * 1 := (mul_one _).symm
      _ ≤ 2 ^ m * (1 + r ^ m) := by
          apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by norm_num) _)
          linarith [Real.rpow_nonneg hr m]
  · -- Case r > 1: 1 + r ≤ 2 * r
    push Not at hr1
    calc (1 + r) ^ m ≤ (2 * r) ^ m := by
          apply Real.rpow_le_rpow (by linarith) _ hm; linarith
      _ = 2 ^ m * r ^ m := Real.mul_rpow (by norm_num) hr
      _ ≤ 2 ^ m * (1 + r ^ m) := by
          apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by norm_num) _)
          linarith [Real.rpow_nonneg hr m]

/-- Polynomial bound when `‖y‖ ≤ K * (1 + ‖z‖)` for `K ≥ 1`.
If `‖y‖ ≤ K * (1 + ‖z‖)` where `K ≥ 1`, then
`1 + ‖y‖^m ≤ 2 * (2*K)^m * (1 + ‖z‖^m)`. -/
lemma one_add_rpow_norm_le_of_norm_le_mul_one_add {n : ℕ} (y z : Fin n → ℝ) (K m : ℝ)
    (hK : 1 ≤ K) (hm : 0 ≤ m) (h_norm : ‖y‖ ≤ K * (1 + ‖z‖)) :
    1 + ‖y‖ ^ m ≤ 2 * (2 * K) ^ m * (1 + ‖z‖ ^ m) := by
  have hK_pos : 0 < K := zero_lt_one.trans_le hK
  have h1 : ‖y‖ ^ m ≤ (K * (1 + ‖z‖)) ^ m :=
    Real.rpow_le_rpow (by positivity) h_norm hm
  have h2 : (K * (1 + ‖z‖)) ^ m = K ^ m * (1 + ‖z‖) ^ m :=
    Real.mul_rpow (le_of_lt hK_pos) (by positivity)
  have h3 : (1 + ‖z‖) ^ m ≤ (2 : ℝ) ^ m * (1 + ‖z‖ ^ m) :=
    one_add_rpow_le_two_rpow_mul_one_add_rpow hm (by positivity)
  have h4 : ‖y‖ ^ m ≤ (2 * K) ^ m * (1 + ‖z‖ ^ m) := by
    calc ‖y‖ ^ m ≤ K ^ m * (1 + ‖z‖) ^ m := by rw [← h2]; exact h1
      _ ≤ K ^ m * ((2 : ℝ) ^ m * (1 + ‖z‖ ^ m)) :=
          mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg (le_of_lt hK_pos) _)
      _ = (K ^ m * 2 ^ m) * (1 + ‖z‖ ^ m) := by ring
      _ = (K * 2) ^ m * (1 + ‖z‖ ^ m) := by
          rw [Real.mul_rpow (le_of_lt hK_pos) (by norm_num)]
      _ = (2 * K) ^ m * (1 + ‖z‖ ^ m) := by rw [mul_comm K 2]
  have h5 : 1 ≤ (2 * K) ^ m :=
    Real.one_le_rpow (by linarith) hm
  have h6 : 1 ≤ (2 * K) ^ m * (1 + ‖z‖ ^ m) := by
    apply one_le_mul_of_one_le_of_one_le h5
    linarith [Real.rpow_nonneg (by positivity : 0 ≤ ‖z‖) m]
  linarith [h4, h6]

/-- `1 + |y|^k ≤ 2 * (1 + |y|)^k`. -/
lemma one_add_abs_pow_le (y : ℝ) (k : ℕ) : 1 + |y|^k ≤ 2 * (1 + |y|)^k := by
  have h1 : 1 ≤ 1 + |y| := by linarith [abs_nonneg y]
  have h2 : |y| ≤ 1 + |y| := by linarith
  have h3 : 1 ≤ (1 + |y|)^k := one_le_pow₀ h1
  have h4 : |y|^k ≤ (1 + |y|)^k := pow_le_pow_left₀ (abs_nonneg y) h2 k
  linarith

/-- `1 + r^m ≤ 2 * (1 + r^(m+1))` for `m ≥ 0`, `r ≥ 0`. -/
lemma one_add_rpow_le_two_mul_one_add_rpow_succ {m r : ℝ} (hm : 0 ≤ m) (hr : 0 ≤ r) :
    1 + r ^ m ≤ 2 * (1 + r ^ (m + 1)) := by
  by_cases hr1 : r ≤ 1
  · have hrpow : r ^ m ≤ 1 := Real.rpow_le_one hr hr1 hm
    have hrpow_succ : 0 ≤ r ^ (m + 1) := Real.rpow_nonneg hr _
    have hle2 : 1 + r ^ m ≤ 2 := by linarith
    have h2 : (2 : ℝ) ≤ 2 * (1 + r ^ (m + 1)) := by
      have : (1 : ℝ) ≤ 1 + r ^ (m + 1) := le_add_of_nonneg_right hrpow_succ
      nlinarith
    exact hle2.trans h2
  · have hr_ge : 1 ≤ r := le_of_not_ge hr1
    have hrpow_le : r ^ m ≤ r ^ (m + 1) :=
      Real.rpow_le_rpow_of_exponent_le hr_ge (by linarith)
    have h1 : 1 + r ^ m ≤ 1 + r ^ (m + 1) := by
      simpa using (add_le_add_left hrpow_le 1)
    have h2 : 1 + r ^ (m + 1) ≤ 2 * (1 + r ^ (m + 1)) := by
      have : 0 ≤ 1 + r ^ (m + 1) := by
        have : 0 ≤ r ^ (m + 1) := Real.rpow_nonneg hr _
        linarith
      nlinarith
    exact h1.trans h2

/-- `r * (1 + r^m) ≤ 2 * (1 + r^(m+1))` for `m ≥ 0`, `r ≥ 0`. -/
lemma r_mul_one_add_rpow_le_two_mul_one_add_rpow_succ {m r : ℝ} (hm : 0 ≤ m) (hr : 0 ≤ r) :
    r * (1 + r ^ m) ≤ 2 * (1 + r ^ (m + 1)) := by
  by_cases hr1 : r ≤ 1
  · have hrpow : r ^ m ≤ 1 := Real.rpow_le_one hr hr1 hm
    have hrpow_nonneg : 0 ≤ r ^ m := Real.rpow_nonneg hr _
    have h1 : 1 + r ^ m ≤ 2 := by linarith
    have hmul' : r * (1 + r ^ m) ≤ 1 * (1 + r ^ m) :=
      mul_le_mul_of_nonneg_right hr1 (by linarith)
    have hmul'' : 1 * (1 + r ^ m) ≤ 2 := by simpa using h1
    have hmul2 : r * (1 + r ^ m) ≤ 2 := hmul'.trans hmul''
    have h2 : (2 : ℝ) ≤ 2 * (1 + r ^ (m + 1)) := by
      have : 0 ≤ r ^ (m + 1) := Real.rpow_nonneg hr _
      have : (1 : ℝ) ≤ 1 + r ^ (m + 1) := le_add_of_nonneg_right this
      nlinarith
    exact hmul2.trans h2
  · have hr_ge : 1 ≤ r := le_of_not_ge hr1
    have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) hr_ge
    have hrpow_mul : r * r ^ m = r ^ (m + 1) := by
      have : r ^ (m + 1) = r ^ m * r ^ (1 : ℝ) := by
        simpa [add_assoc] using (Real.rpow_add hr_pos m 1)
      simpa [Real.rpow_one, mul_comm, mul_left_comm, mul_assoc] using this.symm
    have hr_le_rpow : r ≤ r ^ (m + 1) := by
      have : r ^ (1 : ℝ) ≤ r ^ (m + 1) :=
        Real.rpow_le_rpow_of_exponent_le hr_ge (by linarith)
      simpa [Real.rpow_one] using this
    calc
      r * (1 + r ^ m) = r + r * r ^ m := by ring
      _ = r + r ^ (m + 1) := by simp [hrpow_mul]
      _ ≤ r ^ (m + 1) + r ^ (m + 1) := by gcongr
      _ = 2 * r ^ (m + 1) := by ring
      _ ≤ 2 * (1 + r ^ (m + 1)) := by
            gcongr
            linarith
end Gaussian
