import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Harsha–Sudan, Appendix D — bounding the acceptance probability

This file formalizes Appendix D of

> Prahladh Harsha and Madhu Sudan, *Small PCPs with low query complexity*,
> ECCC TR00-061.

The appendix bounds the expression `(4)` — an upper bound for the
acceptance probability of the inner verifier — by `1/2 + δ/2`.  After the Fourier bookkeeping the
whole thing reduces to a *real-analysis* statement about three explicit one-variable functions of
`η₁ ∈ [0,1]`, and that statement is what is proved here (`appendixD_endpoint`).

## The reduction, as the paper runs it

Writing `η₁, η₃, η₅` for the level-`1`, level-`3`, level-`≥5` Fourier weight of `B`
(so `η₁ + η₃ + η₅ = 1`), the bound `(4)` is at most
`λ₁(η₁) + η₃ λ₂(η₁) + C η₅` with `C = 25/32 + 5⁴/4⁶` (`bigC`) and `λ₂` the
function `lam2` below.  This is *affine* in `(η₃, η₅)` on the simplex `η₃ + η₅ = 1 - η₁`, so it is
maximized at a vertex (`simplex_vertex_bound`), giving the two cases `case1_le_one` and
`case2_le_mu` + `mu_le_one`.

The second case is handled by the bound `√(1-η₁) ≤ 1 - η₁/2`, which replaces
`λ₂` by an algebraic expression; the resulting function is the paper's `μ` (`mu`).
Substituting `η₁ = (1-x)²` turns `μ` into a degree-`10` polynomial in `x` over `ℚ[√3]`, which the
paper splits as `μ₁ + μ₂`.

## Two defects in the published appendix

Both are re-derived here by exact arithmetic over `ℚ[√3]`.

**Defect 1.**  The `η₁³` coefficient of `μ₁` is printed
`(-567/128 + (305/512)√3)`.  Expanding `μ((1-x)²)` exactly gives
`(-567/128 - (305/512)√3)`; all nine other coefficients of `μ₁`/`μ₂` match the paper verbatim, so
this is a sign typo.  It is not cosmetic: with the printed `+` sign one gets `χ(1) = +1.6425 > 0`,
so `χ` *does* have real roots and `μ₁(1) = 2.64 > 1`, and the appendix's own argument collapses.
With the corrected `-` sign, `max_ℝ χ ≈ -0.0779 < 0` and the argument goes through.  This file
uses the corrected coefficient (see `mu1`), and `mu_sq_eq_mu1_add_mu2` proves that the
corrected `μ₁ + μ₂` is `μ((1-x)²)`.

**Defect 2.**  "We can easily check that `μ₂(η₁) ≤ 0` for all `η₁ ≥ 0`" is
false: `mu2_pos_at_two` shows `μ₂(2) = -223/32 + (35/8)√3 > 0` (exactly: `140√3 > 223` because
`58800 > 49729`).  The claim *is* true on `[0,1]` (`mu2_nonpos`), and `[0,1]` is the only range the
substitution `η₁ = 1 - √η`, `η ∈ [0,1]` produces, so the appendix's conclusion survives.

## Main definitions

* `lam2`, `bigC`, `mu` — the paper's `λ₂`, `C`, `μ`.
* `mu1`, `mu2` — the degree-`5` / degree-`10` halves of `μ((1-x)²)`, with Defect 1 corrected.
* `chiPoly` — the paper's `χ(x) = (μ₁(x) - 1)/x`, a quartic with negative leading coefficient.

## Main results

* `mu_sq_eq_mu1_add_mu2` — `μ((1-x)²) = μ₁(x) + μ₂(x)` on `[0,1]`.
* `chiPoly_neg` — `χ(x) < 0` for *every* real `x`.
* `mu_le_one`, `case1_le_one`, `case2_le_mu` — the three ingredients of the vertex argument.
* `appendixD_endpoint` — the appendix's conclusion, `(4) ≤ 1/2 + δ/2`.
-/

namespace PCP.HarshaSudan
section
namespace AppendixD

open Real

noncomputable section

/-! ### Two-sided rational bounds on `√3` -/

/-- `(√3)² = 3`. -/
theorem sqrt_three_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

/-- A rational lower bound for `√3`. -/
theorem sqrt_three_lb : (1.7320508 : ℝ) < Real.sqrt 3 := by
  rw [show (3 : ℝ) = ((3 : ℝ)) from rfl]
  nlinarith [sqrt_three_sq, Real.sqrt_nonneg (3 : ℝ)]

/-- A rational upper bound for `√3`. -/
theorem sqrt_three_ub : Real.sqrt 3 < 1.7320509 := by
  nlinarith [sqrt_three_sq, Real.sqrt_nonneg (3 : ℝ)]

theorem sqrt_three_nonneg : (0 : ℝ) ≤ Real.sqrt 3 := Real.sqrt_nonneg 3

/-! ### The paper's functions -/

/-- `λ₂(η)`, the coefficient of `η₃` in the paper's bound. -/
def lam2 (η : ℝ) : ℝ :=
  (1 + Real.sqrt (1 - η) + Real.sqrt (3 * η)) ^ 2 / 8
    + (1 + Real.sqrt (1 - η) + Real.sqrt (3 * η)) ^ 4 / 256

/-- `C = 25/32 + 5⁴/4⁶`, the coefficient of `η₅`. -/
def bigC : ℝ := 25 / 32 + 625 / 4096

/-- `μ(η)`: the case-2 objective after `√(1-η) ≤ 1 - η/2`. -/
def mu (η : ℝ) : ℝ :=
  η * (1 + Real.sqrt η) ^ 4 / 16
    + (1 - η) * ((2 - η / 2 + Real.sqrt (3 * η)) ^ 2 / 8
        + (2 - η / 2 + Real.sqrt (3 * η)) ^ 4 / 256)

/-- `μ₁`, the degree-`≤ 5` part of `μ((1-x)²)`.

**The `x³` coefficient is `-567/128 - (305/512)√3`**, correcting the sign printed in the paper;
see the module docstring (Defect 1). -/
def mu1 (x : ℝ) : ℝ :=
  1 + (-4631 / 2048 + 255 / 256 * Real.sqrt 3) * x
    + (18407 / 4096 - 497 / 512 * Real.sqrt 3) * x ^ 2
    + (-567 / 128 - 305 / 512 * Real.sqrt 3) * x ^ 3
    + (2195 / 1024 + 411 / 512 * Real.sqrt 3) * x ^ 4
    + (-203 / 1024 - 169 / 512 * Real.sqrt 3) * x ^ 5

/-- `μ₂`, the degree-`≥ 6` part of `μ((1-x)²)`. -/
def mu2 (x : ℝ) : ℝ :=
  (-615 / 2048 + 77 / 512 * Real.sqrt 3) * x ^ 6
    + (35 / 256 - 35 / 512 * Real.sqrt 3) * x ^ 7
    + (-25 / 1024 + 9 / 512 * Real.sqrt 3) * x ^ 8
    + (5 / 2048 - 1 / 512 * Real.sqrt 3) * x ^ 9
    + (-1 / 4096) * x ^ 10

/-- `χ(x) = (μ₁(x) - 1)/x`, a quartic with negative leading coefficient. -/
def chiPoly (x : ℝ) : ℝ :=
  (-4631 / 2048 + 255 / 256 * Real.sqrt 3)
    + (18407 / 4096 - 497 / 512 * Real.sqrt 3) * x
    + (-567 / 128 - 305 / 512 * Real.sqrt 3) * x ^ 2
    + (2195 / 1024 + 411 / 512 * Real.sqrt 3) * x ^ 3
    + (-203 / 1024 - 169 / 512 * Real.sqrt 3) * x ^ 4

/-- The cofactor of `μ₂`: `μ₂(x) = x⁶ * mu2Tail x`. -/
def mu2Tail (x : ℝ) : ℝ :=
  (-615 / 2048 + 77 / 512 * Real.sqrt 3)
    + (35 / 256 - 35 / 512 * Real.sqrt 3) * x
    + (-25 / 1024 + 9 / 512 * Real.sqrt 3) * x ^ 2
    + (5 / 2048 - 1 / 512 * Real.sqrt 3) * x ^ 3
    + (-1 / 4096) * x ^ 4

theorem mu1_eq_one_add_mul_chiPoly (x : ℝ) : mu1 x = 1 + x * chiPoly x := by
  unfold mu1 chiPoly; ring

theorem mu2_eq_pow_mul_tail (x : ℝ) : mu2 x = x ^ 6 * mu2Tail x := by
  unfold mu2 mu2Tail; ring

/-! ### `μ((1-x)²) = μ₁(x) + μ₂(x)` -/

/-- `√(3 (1-x)²) = √3 (1-x)` for `x ≤ 1`. -/
theorem sqrt_three_mul_sq (x : ℝ) (hx1 : x ≤ 1) :
    Real.sqrt (3 * (1 - x) ^ 2) = Real.sqrt 3 * (1 - x) := by
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3), Real.sqrt_sq (by linarith)]

/-- The paper's `μ'(x) = μ((1-x)²) = μ₁(x) + μ₂(x)`, for `x ≤ 1`.

The proof is a `linear_combination` of `(√3)² = 3` with an explicit polynomial cofactor. -/
theorem mu_sq_eq_mu1_add_mu2 (x : ℝ) (hx1 : x ≤ 1) :
    mu ((1 - x) ^ 2) = mu1 x + mu2 x := by
  have hs2 := sqrt_three_sq
  unfold mu mu1 mu2
  rw [Real.sqrt_sq (by linarith : (0:ℝ) ≤ 1 - x), sqrt_three_mul_sq x hx1]
  linear_combination
    ((97 / 256) * x + (3 / 64) * x * Real.sqrt 3 + (1 / 128) * x * Real.sqrt 3 ^ 2
      + (-437 / 512) * x ^ 2 + (-17 / 128) * x ^ 2 * Real.sqrt 3
      + (-9 / 256) * x ^ 2 * Real.sqrt 3 ^ 2
      + (67 / 128) * x ^ 3 + (11 / 128) * x ^ 3 * Real.sqrt 3
      + (1 / 16) * x ^ 3 * Real.sqrt 3 ^ 2
      + (-25 / 512) * x ^ 4 + (5 / 64) * x ^ 4 * Real.sqrt 3
      + (-7 / 128) * x ^ 4 * Real.sqrt 3 ^ 2
      + (21 / 256) * x ^ 5 + (-1 / 8) * x ^ 5 * Real.sqrt 3
      + (3 / 128) * x ^ 5 * Real.sqrt 3 ^ 2
      + (-63 / 512) * x ^ 6 + (7 / 128) * x ^ 6 * Real.sqrt 3
      + (-1 / 256) * x ^ 6 * Real.sqrt 3 ^ 2
      + (3 / 64) * x ^ 7 + (-1 / 128) * x ^ 7 * Real.sqrt 3
      + (-3 / 512) * x ^ 8) * hs2

/-! ### `μ₂ ≤ 0` on `[0,1]`, and its failure at `x = 2` -/

theorem mu2Tail_c6_neg : (-615 / 2048 + 77 / 512 * Real.sqrt 3 : ℝ) < 0 := by
  nlinarith [sqrt_three_ub]

theorem mu2Tail_c7_pos : (0 : ℝ) < 35 / 256 - 35 / 512 * Real.sqrt 3 := by
  nlinarith [sqrt_three_ub]

theorem mu2Tail_c8_pos : (0 : ℝ) < -25 / 1024 + 9 / 512 * Real.sqrt 3 := by
  nlinarith [sqrt_three_lb]

theorem mu2Tail_c9_neg : (5 / 2048 - 1 / 512 * Real.sqrt 3 : ℝ) < 0 := by
  nlinarith [sqrt_three_lb]

/-- `c₆ + c₇ + c₈ = -385/2048 + (51/512)√3 < 0`, strict because `3·204² = 124848 < 385²`. -/
theorem mu2Tail_head_sum_neg :
    (-615 / 2048 + 77 / 512 * Real.sqrt 3) + (35 / 256 - 35 / 512 * Real.sqrt 3)
      + (-25 / 1024 + 9 / 512 * Real.sqrt 3) < (0 : ℝ) := by
  nlinarith [sqrt_three_ub]

theorem mu2Tail_nonpos (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : mu2Tail x ≤ 0 := by
  have h7 := mu2Tail_c7_pos
  have h8 := mu2Tail_c8_pos
  have h9 := mu2Tail_c9_neg
  have hsum := mu2Tail_head_sum_neg
  have hx2 : x ^ 2 ≤ 1 := by nlinarith
  have hx3 : (0 : ℝ) ≤ x ^ 3 := by positivity
  have hx4 : (0 : ℝ) ≤ x ^ 4 := by positivity
  have e7 : (35 / 256 - 35 / 512 * Real.sqrt 3) * x ≤ (35 / 256 - 35 / 512 * Real.sqrt 3) :=
    by nlinarith
  have e8 : (-25 / 1024 + 9 / 512 * Real.sqrt 3) * x ^ 2 ≤ (-25 / 1024 + 9 / 512 * Real.sqrt 3) :=
    by nlinarith
  have e9 : (5 / 2048 - 1 / 512 * Real.sqrt 3) * x ^ 3 ≤ 0 := by nlinarith
  have e10 : (-1 / 4096 : ℝ) * x ^ 4 ≤ 0 := by nlinarith
  unfold mu2Tail
  linarith

theorem mu2_nonpos (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : mu2 x ≤ 0 := by
  rw [mu2_eq_pow_mul_tail]
  have h6 : (0 : ℝ) ≤ x ^ 6 := by positivity
  have := mu2Tail_nonpos x hx0 hx1
  nlinarith

/-- **Defect 2.**  `μ₂(2) = -223/32 + (35/8)√3 > 0`, refuting the paper's
claim that `μ₂(η₁) ≤ 0` for all `η₁ ≥ 0`.  Exactly: `140√3 > 223` since `58800 > 49729`. -/
theorem mu2_pos_at_two : 0 < mu2 2 := by
  have h : mu2 2 = -223 / 32 + 35 / 8 * Real.sqrt 3 := by unfold mu2; ring
  rw [h]
  nlinarith [sqrt_three_lb]

/-! ### `χ < 0` everywhere -/

theorem chi_c1_neg : (-4631 / 2048 + 255 / 256 * Real.sqrt 3 : ℝ) < 0 := by
  nlinarith [sqrt_three_ub]

theorem chi_c2_pos : (0 : ℝ) < 18407 / 4096 - 497 / 512 * Real.sqrt 3 := by
  nlinarith [sqrt_three_ub]

theorem chi_c3_neg : (-567 / 128 - 305 / 512 * Real.sqrt 3 : ℝ) < 0 := by
  nlinarith [sqrt_three_nonneg]

theorem chi_c4_pos : (0 : ℝ) < 2195 / 1024 + 411 / 512 * Real.sqrt 3 := by
  nlinarith [sqrt_three_nonneg]

theorem chi_c5_neg : (-203 / 1024 - 169 / 512 * Real.sqrt 3 : ℝ) < 0 := by
  nlinarith [sqrt_three_nonneg]

/-- For `x ≤ 0` every non-constant term of `χ` is `≤ 0`, and the constant term is `< 0`. -/
theorem chiPoly_neg_of_nonpos (x : ℝ) (hx : x ≤ 0) : chiPoly x < 0 := by
  have h1 := chi_c1_neg
  have h2 := chi_c2_pos
  have h3 := chi_c3_neg
  have h4 := chi_c4_pos
  have h5 := chi_c5_neg
  have hx2 : (0 : ℝ) ≤ x ^ 2 := sq_nonneg x
  have hx3 : x ^ 3 ≤ 0 := by nlinarith
  have hx4 : (0 : ℝ) ≤ x ^ 4 := by positivity
  have e2 : (18407 / 4096 - 497 / 512 * Real.sqrt 3) * x ≤ 0 := by nlinarith
  have e3 : (-567 / 128 - 305 / 512 * Real.sqrt 3) * x ^ 2 ≤ 0 := by nlinarith
  have e4 : (2195 / 1024 + 411 / 512 * Real.sqrt 3) * x ^ 3 ≤ 0 := by nlinarith
  have e5 : (-203 / 1024 - 169 / 512 * Real.sqrt 3) * x ^ 4 ≤ 0 := by nlinarith
  unfold chiPoly
  linarith

/-- A rational quartic majorant of `χ` on `x ≥ 0`, obtained by replacing `√3` by the endpoint of
`(1.7320508, 1.7320509)` that maximizes each coefficient. -/
theorem chiPoly_le_majorant (x : ℝ) (hx : 0 ≤ x) :
    chiPoly x ≤ (-4631 / 2048 + 255 / 256 * 1.7320509)
      + (18407 / 4096 - 497 / 512 * 1.7320508) * x
      + (-567 / 128 - 305 / 512 * 1.7320508) * x ^ 2
      + (2195 / 1024 + 411 / 512 * 1.7320509) * x ^ 3
      + (-203 / 1024 - 169 / 512 * 1.7320508) * x ^ 4 := by
  have hlo := sqrt_three_lb
  have hhi := sqrt_three_ub
  have hx2 : (0 : ℝ) ≤ x ^ 2 := by positivity
  have hx3 : (0 : ℝ) ≤ x ^ 3 := by positivity
  have hx4 : (0 : ℝ) ≤ x ^ 4 := by positivity
  unfold chiPoly
  nlinarith [mul_nonneg hx (le_of_lt (sub_pos.mpr hhi)), hx, hx2, hx3, hx4]

/-- The rational majorant is negative for `x ≥ 0`; its maximum is `≈ -0.0779`.  SOS certificate:
`-P(x) = A(x² + px + q)² + (rx + t)² + u` with `A ≈ 0.77, p ≈ -2.29, q ≈ 0.74, u ≈ 0.078`. -/
theorem majorant_neg (x : ℝ) (hx : 0 ≤ x) :
    (-4631 / 2048 + 255 / 256 * 1.7320509)
      + (18407 / 4096 - 497 / 512 * 1.7320508) * x
      + (-567 / 128 - 305 / 512 * 1.7320508) * x ^ 2
      + (2195 / 1024 + 411 / 512 * 1.7320509) * x ^ 3
      + (-203 / 1024 - 169 / 512 * 1.7320508) * x ^ 4 < 0 := by
  have hnonneg : 0 ≤ x := hx
  nlinarith [sq_nonneg (x ^ 2 - (23 / 10) * x + 3 / 4), sq_nonneg ((13 / 25) * x - 1 / 5),
    sq_nonneg (x - 1), sq_nonneg x, hnonneg, mul_nonneg hnonneg hnonneg]

theorem chiPoly_neg_of_nonneg (x : ℝ) (hx : 0 ≤ x) : chiPoly x < 0 :=
  lt_of_le_of_lt (chiPoly_le_majorant x hx) (majorant_neg x hx)

/-- **`χ(x) < 0` for every real `x`** (the paper says `χ` has no real roots).
This uses the corrected `x²`-coefficient of `χ`, i.e. Defect 1; with the printed sign
`χ(1) = +1.6425 > 0` and the statement is false. -/
theorem chiPoly_neg (x : ℝ) : chiPoly x < 0 := by
  rcases le_total x 0 with h | h
  · exact chiPoly_neg_of_nonpos x h
  · exact chiPoly_neg_of_nonneg x h

/-! ### `μ₁ ≤ 1` and `μ ≤ 1` -/

theorem mu1_le_one (x : ℝ) (hx : 0 ≤ x) : mu1 x ≤ 1 := by
  rw [mu1_eq_one_add_mul_chiPoly]
  have := chiPoly_neg x
  nlinarith

/-- `μ(η) ≤ 1` for `0 ≤ η ≤ 1`. -/
theorem mu_le_one (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) : mu η ≤ 1 := by
  set t := Real.sqrt η with ht
  have ht0 : 0 ≤ t := Real.sqrt_nonneg η
  have ht1 : t ≤ 1 := by
    rw [ht, show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt h1
  have htsq : t ^ 2 = η := Real.sq_sqrt h0
  have hx0 : 0 ≤ 1 - t := by linarith
  have hx1 : 1 - t ≤ 1 := by linarith
  have key := mu_sq_eq_mu1_add_mu2 (1 - t) hx1
  rw [show (1 : ℝ) - (1 - t) = t from by ring, htsq] at key
  rw [key]
  have := mu1_le_one (1 - t) hx0
  have := mu2_nonpos (1 - t) hx0 hx1
  linarith

/-! ### The two vertex cases -/

/-- `√(1-η) ≤ 1 - η/2` for `0 ≤ η ≤ 1`. -/
theorem sqrt_one_sub_le (η : ℝ) (h1 : η ≤ 1) :
    Real.sqrt (1 - η) ≤ 1 - η / 2 := by
  have hnn : (0 : ℝ) ≤ 1 - η / 2 := by linarith
  have hle : 1 - η ≤ (1 - η / 2) ^ 2 := by nlinarith [sq_nonneg η]
  calc Real.sqrt (1 - η) ≤ Real.sqrt ((1 - η / 2) ^ 2) := Real.sqrt_le_sqrt hle
    _ = 1 - η / 2 := Real.sqrt_sq hnn

/-- `S ↦ S²/8 + S⁴/256` is monotone on `S ≥ 0`. -/
theorem quartic_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a ^ 2 / 8 + a ^ 4 / 256 ≤ b ^ 2 / 8 + b ^ 4 / 256 := by
  have h2 : a ^ 2 ≤ b ^ 2 := by nlinarith
  have h4 : a ^ 4 ≤ b ^ 4 := by nlinarith
  linarith

/-- Case 2 of the vertex argument: for `η ≤ 1`,
`η(1+√η)⁴/16 + (1-η)·λ₂(η) ≤ μ(η)`, by `√(1-η) ≤ 1 - η/2` and monotonicity of
`S ↦ S²/8 + S⁴/256`. -/
theorem case2_le_mu (η : ℝ) (h1 : η ≤ 1) :
    η * (1 + Real.sqrt η) ^ 4 / 16 + (1 - η) * lam2 η ≤ mu η := by
  have hT0 : (0 : ℝ) ≤ 1 + Real.sqrt (1 - η) + Real.sqrt (3 * η) := by
    have := Real.sqrt_nonneg (1 - η)
    have := Real.sqrt_nonneg (3 * η)
    linarith
  have hTS : 1 + Real.sqrt (1 - η) + Real.sqrt (3 * η) ≤ 2 - η / 2 + Real.sqrt (3 * η) := by
    have := sqrt_one_sub_le η h1
    linarith
  have hmono := quartic_mono hT0 hTS
  have h1η : (0 : ℝ) ≤ 1 - η := by linarith
  unfold mu lam2
  have := mul_le_mul_of_nonneg_left hmono h1η
  linarith

/-! ### Case 1 -/

/-- With `t = √η`, case 1 reads `t²(1+t)⁴/16 + C(1-t²) ≤ 1` on `[0,1]`, tight at `t = 1`. -/
theorem case1_aux (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t ^ 2 * (1 + t) ^ 4 / 16 + (25 / 32 + 625 / 4096 : ℝ) * (1 - t ^ 2) ≤ 1 := by
  nlinarith [sq_nonneg (1 - t), sq_nonneg (1 + t), sq_nonneg (t * (1 - t)),
    sq_nonneg (t ^ 2 - 1), mul_nonneg ht0 ht0, sq_nonneg (t - 1), ht0, ht1,
    mul_nonneg (mul_nonneg ht0 ht0) ht0]

/-- Case 1 of the vertex argument: `η(1+√η)⁴/16 + C(1-η) ≤ 1` for `0 ≤ η ≤ 1`. -/
theorem case1_le_one (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    η * (1 + Real.sqrt η) ^ 4 / 16 + bigC * (1 - η) ≤ 1 := by
  set t := Real.sqrt η with ht
  have ht0 : 0 ≤ t := Real.sqrt_nonneg η
  have ht1 : t ≤ 1 := by
    rw [ht, show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt h1
  have htsq : t ^ 2 = η := Real.sq_sqrt h0
  rw [← htsq]
  unfold bigC
  exact case1_aux t ht0 ht1

/-! ### The appendix's conclusion -/

/-- The vertex argument: if `η₁, η₃, η₅ ≥ 0` and `η₁ + η₃ + η₅ = 1`, then
`η₁(1+√η₁)⁴/16 + η₃·λ₂(η₁) + C·η₅ ≤ 1`. The left side is affine in `(η₃, η₅)` on the segment
`η₃ + η₅ = 1 - η₁`, so it is bounded by its value at the endpoint with the larger of `λ₂(η₁)`
and `C`, which `case1_le_one` (`η₃ = 0`) and `case2_le_mu`, `mu_le_one` (`η₅ = 0`) bound. -/
theorem simplex_vertex_bound (η₁ η₃ η₅ : ℝ) (h₁ : 0 ≤ η₁) (h₃ : 0 ≤ η₃) (h₅ : 0 ≤ η₅)
    (hsum : η₁ + η₃ + η₅ = 1) :
    η₁ * (1 + Real.sqrt η₁) ^ 4 / 16 + η₃ * lam2 η₁ + bigC * η₅ ≤ 1 := by
  have hη1 : η₁ ≤ 1 := by linarith
  by_cases h : lam2 η₁ < bigC
  · have hstep : η₃ * lam2 η₁ + bigC * η₅ ≤ bigC * (1 - η₁) := by
      have hmul : η₃ * lam2 η₁ ≤ η₃ * bigC := mul_le_mul_of_nonneg_left h.le h₃
      have hη : η₃ + η₅ = 1 - η₁ := by linarith
      have hb : η₃ * bigC + bigC * η₅ = bigC * (1 - η₁) := by rw [← hη]; ring
      linarith
    have h1 := case1_le_one η₁ h₁ hη1
    linarith
  · rw [not_lt] at h
    have hstep : η₃ * lam2 η₁ + bigC * η₅ ≤ (1 - η₁) * lam2 η₁ := by
      have hmul : bigC * η₅ ≤ η₅ * lam2 η₁ := by
        have := mul_le_mul_of_nonneg_left h h₅
        linarith [this]
      have hη : η₃ + η₅ = 1 - η₁ := by linarith
      have hb : η₃ * lam2 η₁ + η₅ * lam2 η₁ = (1 - η₁) * lam2 η₁ := by rw [← hη]; ring
      linarith
    have h2 := case2_le_mu η₁ hη1
    have h3 := mu_le_one η₁ h₁ hη1
    linarith

/-- **Appendix D's conclusion**: for Fourier weights `η₁, η₃, η₅ ≥ 0` with
`η₁ + η₃ + η₅ = 1` and `δ ≥ 0`, the upper bound `(4)` on the acceptance probability of
`V_inner`, `1/4 + (1/4)(2η₁δ + η₁(1+√η₁)⁴/16 + η₃·λ₂(η₁) + C·η₅)`, is at most `1/2 + δ/2`. -/
theorem appendixD_endpoint (η₁ η₃ η₅ δ : ℝ)
    (h₁ : 0 ≤ η₁) (h₃ : 0 ≤ η₃) (h₅ : 0 ≤ η₅) (hsum : η₁ + η₃ + η₅ = 1) (hδ : 0 ≤ δ) :
    1 / 4 + (1 / 4) * (2 * η₁ * δ + η₁ * (1 + Real.sqrt η₁) ^ 4 / 16 + η₃ * lam2 η₁ + bigC * η₅)
      ≤ 1 / 2 + δ / 2 := by
  have hη1 : η₁ ≤ 1 := by linarith
  have hmain := simplex_vertex_bound η₁ η₃ η₅ h₁ h₃ h₅ hsum
  have hδ' : 2 * η₁ * δ ≤ 2 * δ := by nlinarith
  linarith

end

end AppendixD
end
end PCP.HarshaSudan
