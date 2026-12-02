import Gaussian.BakryLedoux.DifferentialIneq
import Gaussian.BakryLedoux.Arithmetic
import Gaussian.Borell.RtDeriv.OUGradientBounds
import Gaussian.OU.ContDiff
import Gaussian.IBP.PolyGrowth.OUPaths
import ForMathlib.Analysis.SpecialFunctions.SqrtBounds

/-!
# Polynomial growth of `L(Γf)`

If the first three derivatives of `f` have polynomial growth, then the Ornstein–Uhlenbeck
generator `L` applied to the carré du champ `Γf = |∇f|²` has polynomial growth
(`ouGenerator_carreduChampSelf_poly_bound`). The pointwise estimate is
`ouGenerator_carreduChampSelf_local_bound`; the rest of the file is the coefficient arithmetic
that turns it into a bound `K (1 + ‖z‖^M)`.
-/

open Finset

namespace Gaussian
open ForMathlib

open BigOperators Real _root_.MeasureTheory

variable {n r : ℕ}

open Classical

/-! ### Coefficient arithmetic for `ouGenerator_carreduChampSelf_poly_bound` -/

/-- `4n⁴C₂²(√n+1)^{2m₂} ≤ 4(n+1)⁴(C₂+1)²(n+1)^{2m₂}`, given
`(√n+1)^{2m₂} ≤ (n+1)^{2m₂}`. -/
lemma coeff_bound_1 {n : ℕ} {C2 m2 : ℝ} (_hC2 : 0 < C2) (_hm2 : 0 ≤ m2)
    (h_pow_bound : (Real.sqrt n + 1)^(2*m2) ≤ ((n : ℝ) + 1)^(2*m2)) :
    4 * (n : ℝ)^4 * C2^2 * (Real.sqrt n + 1)^(2*m2) ≤
    4 * ((n : ℝ) + 1)^4 * (C2 + 1)^2 * ((n : ℝ) + 1)^(2*m2) := by
  have hp2 : (n : ℝ)^4 ≤ ((n : ℝ) + 1)^4 := Arithmetic.nat_pow_four_le_succ_pow_four n
  have hp3 : C2^2 ≤ (C2 + 1)^2 := Arithmetic.sq_le_sq_add_one (le_of_lt _hC2)
  have hp7 : (0 : ℝ) ≤ (Real.sqrt n + 1)^(2*m2) := Real.rpow_nonneg (by positivity) _
  have h2 : 4 * (n : ℝ)^4 * C2^2 ≤ 4 * ((n : ℝ) + 1)^4 * (C2 + 1)^2 := by
    have hn4 : 0 ≤ (n : ℝ)^4 := by positivity
    have hn14 : 0 ≤ ((n : ℝ) + 1)^4 := by positivity
    have hC2sq : 0 ≤ C2^2 := sq_nonneg _
    have hC21sq : 0 ≤ (C2 + 1)^2 := sq_nonneg _
    nlinarith [sq_nonneg (n : ℝ), sq_nonneg ((n : ℝ) + 1), sq_nonneg C2, sq_nonneg (C2 + 1)]
  have h8 : 0 ≤ ((n : ℝ) + 1)^(2*m2) := Real.rpow_nonneg (by linarith) _
  calc 4 * (n : ℝ)^4 * C2^2 * (Real.sqrt n + 1)^(2*m2)
      ≤ 4 * ((n : ℝ) + 1)^4 * (C2 + 1)^2 * (Real.sqrt n + 1)^(2*m2) := by nlinarith [h2, hp7]
    _ ≤ 4 * ((n : ℝ) + 1)^4 * (C2 + 1)^2 * ((n : ℝ) + 1)^(2*m2) := by
        apply mul_le_mul_of_nonneg_left h_pow_bound (by positivity)

/-- `4n⁴C₁C₃(√n+1)^{m₁}(√n+1)^{m₃} ≤ 4(n+1)⁴(C₁+1)²(C₃+1)²(n+1)^{m₁}(n+1)^{m₃}`, given
`(√n+1)^{mᵢ} ≤ (n+1)^{mᵢ}` for `i = 1, 3`. -/
lemma coeff_bound_2 {n : ℕ} {C1 C3 m1 m3 : ℝ} (_hC1 : 0 < C1) (_hC3 : 0 < C3)
    (_hm1 : 0 ≤ m1) (_hm3 : 0 ≤ m3)
    (hp1 : (Real.sqrt n + 1)^m1 ≤ ((n : ℝ) + 1)^m1)
    (hp1' : (Real.sqrt n + 1)^m3 ≤ ((n : ℝ) + 1)^m3) :
    4 * (n : ℝ)^4 * C1 * C3 * (Real.sqrt n + 1)^m1 * (Real.sqrt n + 1)^m3 ≤
    4 * ((n : ℝ) + 1)^4 * (C1 + 1)^2 * (C3 + 1)^2 * ((n : ℝ) + 1)^m1 * ((n : ℝ) + 1)^m3 := by
  have hp2 : (n : ℝ)^4 ≤ ((n : ℝ) + 1)^4 := Arithmetic.nat_pow_four_le_succ_pow_four n
  have hp5 : (0 : ℝ) ≤ ((n : ℝ) + 1)^m1 := Real.rpow_nonneg (by linarith) _
  have hp5' : (0 : ℝ) ≤ ((n : ℝ) + 1)^m3 := Real.rpow_nonneg (by linarith) _
  have hp6 : (0 : ℝ) ≤ (Real.sqrt n + 1)^m1 := Real.rpow_nonneg (by positivity) _
  have hp6' : (0 : ℝ) ≤ (Real.sqrt n + 1)^m3 := Real.rpow_nonneg (by positivity) _
  have hprod : (Real.sqrt n + 1)^m1 * (Real.sqrt n + 1)^m3 ≤ ((n : ℝ) + 1)^m1 * ((n : ℝ) + 1)^m3 :=
    mul_le_mul hp1 hp1' hp6' hp5
  have h_C1_bound : C1 ≤ (C1 + 1)^2 := Arithmetic.self_le_sq_add_one (le_of_lt _hC1)
  have h_C3_bound : C3 ≤ (C3 + 1)^2 := Arithmetic.self_le_sq_add_one (le_of_lt _hC3)
  have hn4_nn : 0 ≤ (n : ℝ)^4 := by positivity
  have hn14_nn : 0 ≤ ((n : ℝ) + 1)^4 := by positivity
  have hC1_nn : 0 ≤ C1 := by linarith
  have hC3_nn : 0 ≤ C3 := by linarith
  have hC1sq_nn : 0 ≤ (C1 + 1)^2 := sq_nonneg _
  have hC3sq_nn : 0 ≤ (C3 + 1)^2 := sq_nonneg _
  have h_step1 : (n : ℝ)^4 * C1 ≤ ((n : ℝ) + 1)^4 * (C1 + 1)^2 :=
    mul_le_mul hp2 h_C1_bound hC1_nn hn14_nn
  have h_step1_nn : 0 ≤ (n : ℝ)^4 * C1 := by positivity
  have h_step2_rhs_nn : 0 ≤ ((n : ℝ) + 1)^4 * (C1 + 1)^2 := by positivity
  have h_step2 : (n : ℝ)^4 * C1 * C3 ≤ ((n : ℝ) + 1)^4 * (C1 + 1)^2 * (C3 + 1)^2 :=
    mul_le_mul h_step1 h_C3_bound hC3_nn h_step2_rhs_nn
  have h_coeff : 4 * (n : ℝ)^4 * C1 * C3 ≤ 4 * ((n : ℝ) + 1)^4 * (C1 + 1)^2 * (C3 + 1)^2 := by
    have h_step2' : (n : ℝ)^4 * C1 * C3 ≤ ((n : ℝ) + 1)^4 * (C1 + 1)^2 * (C3 + 1)^2 := h_step2
    calc 4 * (n : ℝ)^4 * C1 * C3 = 4 * ((n : ℝ)^4 * C1 * C3) := by ring
      _ ≤ 4 * (((n : ℝ) + 1)^4 * (C1 + 1)^2 * (C3 + 1)^2) := by nlinarith
      _ = 4 * ((n : ℝ) + 1)^4 * (C1 + 1)^2 * (C3 + 1)^2 := by ring
  have hprod_nn : 0 ≤ (Real.sqrt n + 1)^m1 * (Real.sqrt n + 1)^m3 := by positivity
  have hprod'_nn : 0 ≤ ((n : ℝ) + 1)^m1 * ((n : ℝ) + 1)^m3 := by positivity
  have h_coeff_nn : 0 ≤ 4 * ((n : ℝ) + 1)^4 * (C1 + 1)^2 * (C3 + 1)^2 := by positivity
  calc 4 * (n : ℝ)^4 * C1 * C3 * (Real.sqrt n + 1)^m1 * (Real.sqrt n + 1)^m3
      = (4 * (n : ℝ)^4 * C1 * C3) * ((Real.sqrt n + 1)^m1 * (Real.sqrt n + 1)^m3) := by ring
    _ ≤ (4 * ((n : ℝ) + 1)^4 * (C1 + 1)^2 * (C3 + 1)^2) *
        ((Real.sqrt n + 1)^m1 * (Real.sqrt n + 1)^m3) :=
        mul_le_mul_of_nonneg_right h_coeff hprod_nn
    _ ≤ (4 * ((n : ℝ) + 1)^4 * (C1 + 1)^2 * (C3 + 1)^2) *
        (((n : ℝ) + 1)^m1 * ((n : ℝ) + 1)^m3) :=
        mul_le_mul_of_nonneg_left hprod h_coeff_nn
    _ = 4 * ((n : ℝ) + 1)^4 * (C1 + 1)^2 * (C3 + 1)^2 * ((n : ℝ) + 1)^m1 * ((n : ℝ) + 1)^m3 := by ring

/-- `2n³C₁C₂(√n+1)^{m₁+m₂+1} ≤ (n+1)⁴(C₁+1)²(C₂+1)²(n+1)^{m₁+m₂+1}`, given
`(√n+1)^{m₁+m₂+1} ≤ (n+1)^{m₁+m₂+1}`; it uses `2n³ ≤ (n+1)⁴`. -/
lemma coeff_bound_3 {n : ℕ} {C1 C2 m1 m2 : ℝ} (_hC1 : 0 < C1) (_hC2 : 0 < C2)
    (_hm1 : 0 ≤ m1) (_hm2 : 0 ≤ m2)
    (hp1 : (Real.sqrt n + 1)^(m1 + m2 + 1) ≤ ((n : ℝ) + 1)^(m1 + m2 + 1)) :
    2 * (n : ℝ)^3 * C1 * C2 * (Real.sqrt n + 1)^(m1 + m2 + 1) ≤
    ((n : ℝ) + 1)^4 * (C1 + 1)^2 * (C2 + 1)^2 * ((n : ℝ) + 1)^(m1 + m2 + 1) := by
  have hp2 : 2 * (n : ℝ)^3 ≤ ((n : ℝ) + 1)^4 := Arithmetic.two_mul_nat_pow_three_le_succ_pow_four n
  have hp3 : C1 ≤ (C1 + 1)^2 := Arithmetic.self_le_sq_add_one (le_of_lt _hC1)
  have hp3' : C2 ≤ (C2 + 1)^2 := Arithmetic.self_le_sq_add_one (le_of_lt _hC2)
  have hp6 : (0 : ℝ) ≤ (Real.sqrt n + 1)^(m1 + m2 + 1) := Real.rpow_nonneg (by positivity) _
  have hn14_nn : 0 ≤ ((n : ℝ) + 1)^4 := by positivity
  have hC1_nn : 0 ≤ C1 := by linarith
  have hC2_nn : 0 ≤ C2 := by linarith
  have hC1sq_nn : 0 ≤ (C1 + 1)^2 := sq_nonneg _
  have hC2sq_nn : 0 ≤ (C2 + 1)^2 := sq_nonneg _
  have h_step1 : 2 * (n : ℝ)^3 * C1 ≤ ((n : ℝ) + 1)^4 * (C1 + 1)^2 :=
    mul_le_mul hp2 hp3 hC1_nn hn14_nn
  have h_step1_nn : 0 ≤ 2 * (n : ℝ)^3 * C1 := by positivity
  have h_step2_rhs_nn : 0 ≤ ((n : ℝ) + 1)^4 * (C1 + 1)^2 := by positivity
  have h_coeff : 2 * (n : ℝ)^3 * C1 * C2 ≤ ((n : ℝ) + 1)^4 * (C1 + 1)^2 * (C2 + 1)^2 :=
    mul_le_mul h_step1 hp3' hC2_nn h_step2_rhs_nn
  have h_coeff_nn : 0 ≤ ((n : ℝ) + 1)^4 * (C1 + 1)^2 * (C2 + 1)^2 := by positivity
  calc 2 * (n : ℝ)^3 * C1 * C2 * (Real.sqrt n + 1)^(m1 + m2 + 1)
      = (2 * (n : ℝ)^3 * C1 * C2) * (Real.sqrt n + 1)^(m1 + m2 + 1) := by ring
    _ ≤ (((n : ℝ) + 1)^4 * (C1 + 1)^2 * (C2 + 1)^2) *
        (Real.sqrt n + 1)^(m1 + m2 + 1) :=
        mul_le_mul_of_nonneg_right h_coeff hp6
    _ ≤ (((n : ℝ) + 1)^4 * (C1 + 1)^2 * (C2 + 1)^2) *
        ((n : ℝ) + 1)^(m1 + m2 + 1) :=
        mul_le_mul_of_nonneg_left hp1 h_coeff_nn
    _ = ((n : ℝ) + 1)^4 * (C1 + 1)^2 * (C2 + 1)^2 * ((n : ℝ) + 1)^(m1 + m2 + 1) := by ring

/-- For `0 < x` and `a ≤ b`, either `x^a + 1 ≤ x^b + 1` (the case `x ≥ 1`) or `x^b ≤ x^a`
(the case `x ≤ 1`). -/
lemma one_add_rpow_mono {x a b : ℝ} (hx : 0 < x) (_ha : 0 ≤ a) (hab : a ≤ b) :
    x^a + 1 ≤ x^b + 1 ∨ x^b ≤ x^a := by
  by_cases hx1 : x ≤ 1
  · right
    exact Real.rpow_le_rpow_of_exponent_ge hx hx1 hab
  · left
    push Not at hx1
    have h := Real.rpow_le_rpow_of_exponent_le (le_of_lt hx1) hab
    linarith

/-- `1 + z^a ≤ 2 (1 + z^b)` for `z ≥ 0` and `0 ≤ a ≤ b`; it follows from
`rpow_le_rpow_add_one`, which gives `z^a ≤ z^b + 1`. -/
lemma one_add_rpow_le_two_mul_one_add_rpow {z a b : ℝ} (hz : 0 ≤ z) (ha : 0 ≤ a) (hab : a ≤ b) :
    1 + z^a ≤ 2 * (1 + z^b) := by
  have h_bound : z^a ≤ z^b + 1 := rpow_le_rpow_add_one z a b hz ha hab
  have h_b_nn : 0 ≤ z^b := Real.rpow_nonneg hz b
  linarith

/-- `a² ≤ b²` for `0 ≤ a ≤ b`. -/
lemma sq_le_sq_of_nonneg_of_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≤ b) :
    a^2 ≤ b^2 := by
  exact sq_le_sq_of_nonneg_of_le_real ha hb hab

/-- `x ≤ x (C + 1)²` when `x ≥ 0` and `1 ≤ (C + 1)²`. -/
lemma extend_with_sq_factor {x : ℝ} {C : ℝ} (hx : 0 ≤ x) (hC : 1 ≤ (C + 1)^2) :
    x ≤ x * (C + 1)^2 := by
  calc x = x * 1 := (mul_one x).symm
    _ ≤ x * (C + 1)^2 := mul_le_mul_of_nonneg_left hC hx

/-- `4(n+1)^{4+4M}(C₂+1)² ≤ 4(n+1)^{4+4M}(C₁+1)²(C₂+1)²(C₃+1)²` when `(C₁+1)², (C₃+1)² ≥ 1`. -/
lemma extend_coeff_C2_to_full {n : ℕ} {M C1 C2 C3 : ℝ}
    (h_1_le_C1sq : 1 ≤ (C1 + 1)^2) (h_1_le_C3sq : 1 ≤ (C3 + 1)^2) :
    4 * ((n : ℝ) + 1)^(4 + 4 * M) * (C2 + 1)^2 ≤
    4 * ((n : ℝ) + 1)^(4 + 4 * M) * (C1 + 1)^2 * (C2 + 1)^2 * (C3 + 1)^2 := by
  have h_base_nn : 0 ≤ 4 * ((n : ℝ) + 1)^(4 + 4 * M) * (C2 + 1)^2 := by positivity
  calc 4 * ((n : ℝ) + 1)^(4 + 4 * M) * (C2 + 1)^2
      ≤ 4 * ((n : ℝ) + 1)^(4 + 4 * M) * (C2 + 1)^2 * (C1 + 1)^2 :=
        extend_with_sq_factor h_base_nn h_1_le_C1sq
    _ ≤ 4 * ((n : ℝ) + 1)^(4 + 4 * M) * (C2 + 1)^2 * (C1 + 1)^2 * (C3 + 1)^2 :=
        extend_with_sq_factor (by positivity) h_1_le_C3sq
    _ = 4 * ((n : ℝ) + 1)^(4 + 4 * M) * (C1 + 1)^2 * (C2 + 1)^2 * (C3 + 1)^2 := by ring

/-- Coefficient arithmetic for `ouGenerator_carreduChampSelf_poly_bound`. With
`M = m₁ + m₂ + m₃ + 1`, if the three products `(C₂ x_{m₂})²`, `(C₁ x_{m₁})(C₃ x_{m₃})` and
`x_norm · 2n²(C₁ x_{m₁})(C₂ x_{m₂})` satisfy the stated bounds in terms of `z_norm ≥ 0`, then
`n · 4n³((C₂ x_{m₂})² + (C₁ x_{m₁})(C₃ x_{m₃})) + n · x_norm · 2n²(C₁ x_{m₁})(C₂ x_{m₂})` is at
most `128 (n+1)^{4+4M} (C₁+1)²(C₂+1)²(C₃+1)² (1 + z_norm^{4M})`. -/
lemma ouGenerator_carreduChampSelf_final_bound
    {n : ℕ} {C1 C2 C3 m1 m2 m3 : ℝ}
    (hC1 : 0 < C1) (hC2 : 0 < C2) (hC3 : 0 < C3)
    (hm1 : 0 ≤ m1) (hm2 : 0 ≤ m2) (hm3 : 0 ≤ m3)
    {z_norm : ℝ} (h_z_nonneg : 0 ≤ z_norm)
    -- In the application `x_mᵢ = 1 + ‖x‖^mᵢ` and `x_norm = ‖x‖`
    {x_m1 x_m2 x_m3 x_norm : ℝ}
    -- Bounds on the three terms in terms of `z_norm`
    (h_term1 : (C2 * x_m2)^2 ≤
        C2^2 * (Real.sqrt n + 1)^(2*m2) * (1 + z_norm^m2)^2)
    (h_term2 : (C1 * x_m1) * (C3 * x_m3) ≤
        C1 * C3 * (Real.sqrt n + 1)^m1 * (Real.sqrt n + 1)^m3 *
        (1 + z_norm^m1) * (1 + z_norm^m3))
    (h_term3 : x_norm * (2 * n^2 * (C1 * x_m1) * (C2 * x_m2)) ≤
        2 * n^2 * C1 * C2 * (Real.sqrt n + 1)^(m1 + m2 + 1) *
        (1 + z_norm^m1) * (1 + z_norm^m2) * (1 + z_norm)) :
    n * (4 * n^3 * ((C2 * x_m2)^2 + (C1 * x_m1) * (C3 * x_m3))) +
    n * x_norm * (2 * n^2 * (C1 * x_m1) * (C2 * x_m2)) ≤
    128 * ((n : ℝ) + 1)^(4 + 4 * (m1 + m2 + m3 + 1)) *
    (C1 + 1)^2 * (C2 + 1)^2 * (C3 + 1)^2 *
    (1 + z_norm^(4 * (m1 + m2 + m3 + 1))) := by
  let M := m1 + m2 + m3 + 1
  have h_M_nn : 0 ≤ M := by linarith
  have h_n_ge_zero : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h_n1_pos : 0 < (n : ℝ) + 1 := by linarith
  have h_n1_ge_1 : 1 ≤ (n : ℝ) + 1 := by linarith
  have h_sqrt_bound : Real.sqrt n + 1 ≤ n + 1 := sqrt_add_one_le_add_one n
  have h_pow_bound : ∀ m : ℝ, 0 ≤ m → (Real.sqrt n + 1)^m ≤ (n + 1)^m := by
    intro m hm
    apply Real.rpow_le_rpow (by positivity) h_sqrt_bound hm
  have h_exp_bound1 : 2 * m2 ≤ 4 * M := by linarith
  have h_exp_bound2 : m1 + m3 ≤ 4 * M := by linarith
  have h_exp_bound3 : m1 + m2 + 1 ≤ 4 * M := by linarith
  have h_poly1 : (1 + z_norm^m2)^2 ≤ 8 * (1 + z_norm^(4 * M)) := by
    have h_sq : (1 + z_norm^m2)^2 ≤ 2 * (1 + z_norm^(2 * m2)) := one_add_rpow_sq_le h_z_nonneg hm2
    have h_2m2_nn : 0 ≤ 2 * m2 := by linarith
    have h_mono : 1 + z_norm^(2 * m2) ≤ 2 * (1 + z_norm^(4 * M)) :=
      one_add_rpow_le_two_mul_one_add_rpow h_z_nonneg h_2m2_nn h_exp_bound1
    have h_4M_pos : 0 ≤ 1 + z_norm^(4 * M) := by positivity
    calc (1 + z_norm^m2)^2
        ≤ 2 * (1 + z_norm^(2 * m2)) := h_sq
      _ ≤ 2 * (2 * (1 + z_norm^(4 * M))) :=
          mul_le_mul_of_nonneg_left h_mono (by norm_num)
      _ = 4 * (1 + z_norm^(4 * M)) := by ring
      _ ≤ 8 * (1 + z_norm^(4 * M)) := by linarith
  have h_poly2 : (1 + z_norm^m1) * (1 + z_norm^m3) ≤ 8 * (1 + z_norm^(4 * M)) :=
    one_add_rpow_prod_le_eight_mul h_z_nonneg hm1 hm3 (by linarith) h_exp_bound2
  have h_poly3 : (1 + z_norm^m1) * (1 + z_norm^m2) * (1 + z_norm) ≤ 16 * (1 + z_norm^(4 * M)) :=
    one_add_rpow_triple_le_sixteen_mul h_z_nonneg hm1 hm2 (by linarith) h_exp_bound3
  have h_rpow_4M_ge_1 : 1 ≤ ((n : ℝ) + 1)^(4 * M) :=
    Real.one_le_rpow h_n1_ge_1 (by linarith : 0 ≤ 4 * M)
  have h_1_le_C1sq : 1 ≤ (C1 + 1)^2 := one_le_sq_add_one C1 hC1
  have h_1_le_C2sq : 1 ≤ (C2 + 1)^2 := one_le_sq_add_one C2 hC2
  have h_1_le_C3sq : 1 ≤ (C3 + 1)^2 := one_le_sq_add_one C3 hC3
  have h_coeff1 : 4 * (n : ℝ)^4 * C2^2 * (Real.sqrt n + 1)^(2*m2) ≤
      4 * ((n : ℝ) + 1)^(4 + 4 * M) * (C1 + 1)^2 * (C2 + 1)^2 * (C3 + 1)^2 := by
    have h_helper := coeff_bound_1 hC2 hm2 (h_pow_bound (2*m2) (by linarith))
    have h_exp_mono : ((n : ℝ) + 1)^(2*m2) ≤ ((n : ℝ) + 1)^(4 * M) :=
      Real.rpow_le_rpow_of_exponent_le h_n1_ge_1 h_exp_bound1
    calc 4 * (n : ℝ)^4 * C2^2 * (Real.sqrt n + 1)^(2*m2)
        ≤ 4 * ((n : ℝ) + 1)^4 * (C2 + 1)^2 * ((n : ℝ) + 1)^(2*m2) := h_helper
      _ ≤ 4 * ((n : ℝ) + 1)^4 * (C2 + 1)^2 * ((n : ℝ) + 1)^(4 * M) := by
          apply mul_le_mul_of_nonneg_left h_exp_mono (by positivity)
      _ = 4 * ((n : ℝ) + 1)^(4 + 4 * M) * (C2 + 1)^2 := by
          have h_nat_to_rpow : ((n : ℝ) + 1)^4 = ((n : ℝ) + 1)^(4:ℝ) := (Real.rpow_natCast _ 4).symm
          have h_rpow_add : ((n : ℝ) + 1)^(4:ℝ) * ((n : ℝ) + 1)^(4 * M) = ((n : ℝ) + 1)^(4 + 4 * M) := by
            rw [← Real.rpow_add h_n1_pos]
          calc 4 * ((n : ℝ) + 1)^4 * (C2 + 1)^2 * ((n : ℝ) + 1)^(4 * M)
              = 4 * (((n : ℝ) + 1)^4 * ((n : ℝ) + 1)^(4 * M)) * (C2 + 1)^2 := by ring
            _ = 4 * (((n : ℝ) + 1)^(4:ℝ) * ((n : ℝ) + 1)^(4 * M)) * (C2 + 1)^2 := by rw [h_nat_to_rpow]
            _ = 4 * ((n : ℝ) + 1)^(4 + 4 * M) * (C2 + 1)^2 := by rw [h_rpow_add]
      _ ≤ 4 * ((n : ℝ) + 1)^(4 + 4 * M) * (C1 + 1)^2 * (C2 + 1)^2 * (C3 + 1)^2 :=
          extend_coeff_C2_to_full h_1_le_C1sq h_1_le_C3sq
  have h_coeff2 : 4 * (n : ℝ)^4 * C1 * C3 * (Real.sqrt n + 1)^m1 * (Real.sqrt n + 1)^m3 ≤
      4 * ((n : ℝ) + 1)^(4 + 4 * M) * (C1 + 1)^2 * (C2 + 1)^2 * (C3 + 1)^2 := by
    have h_helper := coeff_bound_2 hC1 hC3 hm1 hm3 (h_pow_bound m1 hm1) (h_pow_bound m3 hm3)
    have h_exp_mono : ((n : ℝ) + 1)^m1 * ((n : ℝ) + 1)^m3 ≤ ((n : ℝ) + 1)^(4 * M) := by
      rw [← Real.rpow_add h_n1_pos m1 m3]
      exact Real.rpow_le_rpow_of_exponent_le h_n1_ge_1 h_exp_bound2
    calc 4 * (n : ℝ)^4 * C1 * C3 * (Real.sqrt n + 1)^m1 * (Real.sqrt n + 1)^m3
        ≤ 4 * ((n : ℝ) + 1)^4 * (C1 + 1)^2 * (C3 + 1)^2 * ((n : ℝ) + 1)^m1 * ((n : ℝ) + 1)^m3 := h_helper
      _ ≤ 4 * ((n : ℝ) + 1)^4 * (C1 + 1)^2 * (C3 + 1)^2 * ((n : ℝ) + 1)^(4 * M) := by
          have h := mul_le_mul_of_nonneg_left h_exp_mono (by positivity : 0 ≤ 4 * ((n : ℝ) + 1)^4 * (C1 + 1)^2 * (C3 + 1)^2)
          simpa [mul_assoc] using h
      _ = 4 * ((n : ℝ) + 1)^(4 + 4 * M) * (C1 + 1)^2 * (C3 + 1)^2 := by
          have h_nat_to_rpow : ((n : ℝ) + 1)^4 = ((n : ℝ) + 1)^(4:ℝ) := (Real.rpow_natCast _ 4).symm
          have h_rpow_add : ((n : ℝ) + 1)^(4:ℝ) * ((n : ℝ) + 1)^(4 * M) = ((n : ℝ) + 1)^(4 + 4 * M) := by
            rw [← Real.rpow_add h_n1_pos]
          calc 4 * ((n : ℝ) + 1)^4 * (C1 + 1)^2 * (C3 + 1)^2 * ((n : ℝ) + 1)^(4 * M)
              = 4 * (((n : ℝ) + 1)^4 * ((n : ℝ) + 1)^(4 * M)) * (C1 + 1)^2 * (C3 + 1)^2 := by ring
            _ = 4 * (((n : ℝ) + 1)^(4:ℝ) * ((n : ℝ) + 1)^(4 * M)) * (C1 + 1)^2 * (C3 + 1)^2 := by rw [h_nat_to_rpow]
            _ = 4 * ((n : ℝ) + 1)^(4 + 4 * M) * (C1 + 1)^2 * (C3 + 1)^2 := by rw [h_rpow_add]
      _ ≤ 4 * ((n : ℝ) + 1)^(4 + 4 * M) * (C1 + 1)^2 * (C2 + 1)^2 * (C3 + 1)^2 := by
          have h_C2sq_ge_1 : 1 ≤ (C2 + 1)^2 := h_1_le_C2sq
          have h_base_pos : 0 ≤ 4 * ((n : ℝ) + 1)^(4 + 4 * M) * (C1 + 1)^2 * (C3 + 1)^2 := by positivity
          calc 4 * ((n : ℝ) + 1)^(4 + 4 * M) * (C1 + 1)^2 * (C3 + 1)^2
              = 4 * ((n : ℝ) + 1)^(4 + 4 * M) * (C1 + 1)^2 * (C3 + 1)^2 * 1 := by ring
            _ ≤ 4 * ((n : ℝ) + 1)^(4 + 4 * M) * (C1 + 1)^2 * (C3 + 1)^2 * (C2 + 1)^2 := by
                apply mul_le_mul_of_nonneg_left h_C2sq_ge_1 h_base_pos
            _ = 4 * ((n : ℝ) + 1)^(4 + 4 * M) * (C1 + 1)^2 * (C2 + 1)^2 * (C3 + 1)^2 := by ring
  have h_coeff3 : 2 * (n : ℝ)^3 * C1 * C2 * (Real.sqrt n + 1)^(m1 + m2 + 1) ≤
      ((n : ℝ) + 1)^(4 + 4 * M) * (C1 + 1)^2 * (C2 + 1)^2 * (C3 + 1)^2 := by
    have h_helper := coeff_bound_3 hC1 hC2 hm1 hm2 (h_pow_bound (m1 + m2 + 1) (by linarith))
    have h_exp_mono : ((n : ℝ) + 1)^(m1 + m2 + 1) ≤ ((n : ℝ) + 1)^(4 * M) :=
      Real.rpow_le_rpow_of_exponent_le h_n1_ge_1 h_exp_bound3
    calc 2 * (n : ℝ)^3 * C1 * C2 * (Real.sqrt n + 1)^(m1 + m2 + 1)
        ≤ ((n : ℝ) + 1)^4 * (C1 + 1)^2 * (C2 + 1)^2 * ((n : ℝ) + 1)^(m1 + m2 + 1) := h_helper
      _ ≤ ((n : ℝ) + 1)^4 * (C1 + 1)^2 * (C2 + 1)^2 * ((n : ℝ) + 1)^(4 * M) := by
          apply mul_le_mul_of_nonneg_left h_exp_mono (by positivity)
      _ = ((n : ℝ) + 1)^(4 + 4 * M) * (C1 + 1)^2 * (C2 + 1)^2 := by
          have h_nat_to_rpow : ((n : ℝ) + 1)^4 = ((n : ℝ) + 1)^(4:ℝ) := (Real.rpow_natCast _ 4).symm
          have h_rpow_add : ((n : ℝ) + 1)^(4:ℝ) * ((n : ℝ) + 1)^(4 * M) = ((n : ℝ) + 1)^(4 + 4 * M) := by
            rw [← Real.rpow_add h_n1_pos]
          calc ((n : ℝ) + 1)^4 * (C1 + 1)^2 * (C2 + 1)^2 * ((n : ℝ) + 1)^(4 * M)
              = (((n : ℝ) + 1)^4 * ((n : ℝ) + 1)^(4 * M)) * (C1 + 1)^2 * (C2 + 1)^2 := by ring
            _ = (((n : ℝ) + 1)^(4:ℝ) * ((n : ℝ) + 1)^(4 * M)) * (C1 + 1)^2 * (C2 + 1)^2 := by rw [h_nat_to_rpow]
            _ = ((n : ℝ) + 1)^(4 + 4 * M) * (C1 + 1)^2 * (C2 + 1)^2 := by rw [h_rpow_add]
      _ ≤ ((n : ℝ) + 1)^(4 + 4 * M) * (C1 + 1)^2 * (C2 + 1)^2 * (C3 + 1)^2 := by
          have h_C3sq_ge_1 : 1 ≤ (C3 + 1)^2 := h_1_le_C3sq
          have h_base_pos : 0 ≤ ((n : ℝ) + 1)^(4 + 4 * M) * (C1 + 1)^2 * (C2 + 1)^2 := by positivity
          calc ((n : ℝ) + 1)^(4 + 4 * M) * (C1 + 1)^2 * (C2 + 1)^2
              = ((n : ℝ) + 1)^(4 + 4 * M) * (C1 + 1)^2 * (C2 + 1)^2 * 1 := by ring
            _ ≤ ((n : ℝ) + 1)^(4 + 4 * M) * (C1 + 1)^2 * (C2 + 1)^2 * (C3 + 1)^2 := by
                apply mul_le_mul_of_nonneg_left h_C3sq_ge_1 h_base_pos
  have hz4M : 0 ≤ 1 + z_norm^(4 * M) :=
    le_of_lt (lt_of_lt_of_le zero_lt_one (one_le_one_add_rpow' h_z_nonneg (by linarith : 0 ≤ 4 * M)))
  have ha : 4 * (n : ℝ)^4 * (C2 * x_m2)^2 ≤
      4 * (n : ℝ)^4 * (C2^2 * (Real.sqrt n + 1)^(2*m2) * (1 + z_norm^m2)^2) := by
    apply mul_le_mul_of_nonneg_left h_term1 (by positivity)
  have hb : 4 * (n : ℝ)^4 * (C1 * x_m1) * (C3 * x_m3) ≤
      4 * (n : ℝ)^4 * (C1 * C3 * (Real.sqrt n + 1)^m1 * (Real.sqrt n + 1)^m3 *
        (1 + z_norm^m1) * (1 + z_norm^m3)) := by
    calc 4 * (n : ℝ)^4 * (C1 * x_m1) * (C3 * x_m3)
        = 4 * (n : ℝ)^4 * ((C1 * x_m1) * (C3 * x_m3)) := by ring
      _ ≤ 4 * (n : ℝ)^4 * (C1 * C3 * (Real.sqrt n + 1)^m1 * (Real.sqrt n + 1)^m3 *
          (1 + z_norm^m1) * (1 + z_norm^m3)) := by
        apply mul_le_mul_of_nonneg_left h_term2 (by positivity)
  have hc : (n : ℝ) * x_norm * (2 * (n : ℝ)^2 * (C1 * x_m1) * (C2 * x_m2)) ≤
      (n : ℝ) * (2 * (n : ℝ)^2 * C1 * C2 * (Real.sqrt n + 1)^(m1 + m2 + 1) *
        (1 + z_norm^m1) * (1 + z_norm^m2) * (1 + z_norm)) := by
    calc (n : ℝ) * x_norm * (2 * (n : ℝ)^2 * (C1 * x_m1) * (C2 * x_m2))
        = (n : ℝ) * (x_norm * (2 * n^2 * (C1 * x_m1) * (C2 * x_m2))) := by ring
      _ ≤ (n : ℝ) * (2 * n^2 * C1 * C2 * (Real.sqrt n + 1)^(m1 + m2 + 1) *
          (1 + z_norm^m1) * (1 + z_norm^m2) * (1 + z_norm)) := by
        apply mul_le_mul_of_nonneg_left h_term3 h_n_ge_zero
  calc n * (4 * n^3 * ((C2 * x_m2)^2 + (C1 * x_m1) * (C3 * x_m3))) +
      n * x_norm * (2 * n^2 * (C1 * x_m1) * (C2 * x_m2))
    = 4 * n^4 * (C2 * x_m2)^2 + 4 * n^4 * (C1 * x_m1) * (C3 * x_m3) +
      n * x_norm * (2 * n^2 * (C1 * x_m1) * (C2 * x_m2)) := by ring
    _ ≤ 4 * n^4 * (C2^2 * (Real.sqrt n + 1)^(2*m2) * (1 + z_norm^m2)^2) +
        4 * n^4 * (C1 * C3 * (Real.sqrt n + 1)^m1 * (Real.sqrt n + 1)^m3 *
          (1 + z_norm^m1) * (1 + z_norm^m3)) +
        n * (2 * n^2 * C1 * C2 * (Real.sqrt n + 1)^(m1 + m2 + 1) *
          (1 + z_norm^m1) * (1 + z_norm^m2) * (1 + z_norm)) :=
      add_le_add (add_le_add ha hb) hc
    _ = 4 * n^4 * (C2^2 * (Real.sqrt n + 1)^(2*m2) * (1 + z_norm^m2)^2) +
        4 * n^4 * (C1 * C3 * (Real.sqrt n + 1)^m1 * (Real.sqrt n + 1)^m3 *
          (1 + z_norm^m1) * (1 + z_norm^m3)) +
        2 * n^3 * C1 * C2 * (Real.sqrt n + 1)^(m1 + m2 + 1) *
          (1 + z_norm^m1) * (1 + z_norm^m2) * (1 + z_norm) := by ring
    _ ≤ (4 * n^4 * C2^2 * (Real.sqrt n + 1)^(2*m2)) * (8 * (1 + z_norm^(4 * M))) +
        (4 * n^4 * C1 * C3 * (Real.sqrt n + 1)^m1 * (Real.sqrt n + 1)^m3) *
          (8 * (1 + z_norm^(4 * M))) +
        (2 * n^3 * C1 * C2 * (Real.sqrt n + 1)^(m1 + m2 + 1)) *
          (16 * (1 + z_norm^(4 * M))) := by
      apply add_le_add; apply add_le_add
      · calc 4 * n^4 * (C2^2 * (Real.sqrt n + 1)^(2*m2) * (1 + z_norm^m2)^2)
            = (4 * n^4 * C2^2 * (Real.sqrt n + 1)^(2*m2)) * (1 + z_norm^m2)^2 := by ring
          _ ≤ (4 * n^4 * C2^2 * (Real.sqrt n + 1)^(2*m2)) * (8 * (1 + z_norm^(4 * M))) := by
              apply mul_le_mul_of_nonneg_left h_poly1 (by positivity)
      · calc 4 * n^4 * (C1 * C3 * (Real.sqrt n + 1)^m1 * (Real.sqrt n + 1)^m3 *
              (1 + z_norm^m1) * (1 + z_norm^m3))
            = (4 * n^4 * C1 * C3 * (Real.sqrt n + 1)^m1 * (Real.sqrt n + 1)^m3) *
              ((1 + z_norm^m1) * (1 + z_norm^m3)) := by ring
          _ ≤ (4 * n^4 * C1 * C3 * (Real.sqrt n + 1)^m1 * (Real.sqrt n + 1)^m3) *
              (8 * (1 + z_norm^(4 * M))) := by
              apply mul_le_mul_of_nonneg_left h_poly2 (by positivity)
      · calc 2 * n^3 * C1 * C2 * (Real.sqrt n + 1)^(m1 + m2 + 1) *
              (1 + z_norm^m1) * (1 + z_norm^m2) * (1 + z_norm)
            = (2 * n^3 * C1 * C2 * (Real.sqrt n + 1)^(m1 + m2 + 1)) *
              ((1 + z_norm^m1) * (1 + z_norm^m2) * (1 + z_norm)) := by ring
          _ ≤ (2 * n^3 * C1 * C2 * (Real.sqrt n + 1)^(m1 + m2 + 1)) *
              (16 * (1 + z_norm^(4 * M))) := by
              apply mul_le_mul_of_nonneg_left h_poly3 (by positivity)
    _ = (8 * (4 * n^4 * C2^2 * (Real.sqrt n + 1)^(2*m2)) +
        8 * (4 * n^4 * C1 * C3 * (Real.sqrt n + 1)^m1 * (Real.sqrt n + 1)^m3) +
        16 * (2 * n^3 * C1 * C2 * (Real.sqrt n + 1)^(m1 + m2 + 1))) *
        (1 + z_norm^(4 * M)) := by ring
    _ ≤ (8 * (4 * ((n : ℝ) + 1)^(4 + 4 * M) * (C1 + 1)^2 * (C2 + 1)^2 * (C3 + 1)^2) +
        8 * (4 * ((n : ℝ) + 1)^(4 + 4 * M) * (C1 + 1)^2 * (C2 + 1)^2 * (C3 + 1)^2) +
        16 * (((n : ℝ) + 1)^(4 + 4 * M) * (C1 + 1)^2 * (C2 + 1)^2 * (C3 + 1)^2)) *
        (1 + z_norm^(4 * M)) := by
      apply mul_le_mul_of_nonneg_right _ hz4M
      apply add_le_add; apply add_le_add
      · apply mul_le_mul_of_nonneg_left h_coeff1 (by norm_num : (0:ℝ) ≤ 8)
      · apply mul_le_mul_of_nonneg_left h_coeff2 (by norm_num : (0:ℝ) ≤ 8)
      · apply mul_le_mul_of_nonneg_left h_coeff3 (by norm_num : (0:ℝ) ≤ 16)
    _ = 80 * (((n : ℝ) + 1)^(4 + 4 * M) * (C1 + 1)^2 * (C2 + 1)^2 * (C3 + 1)^2) *
        (1 + z_norm^(4 * M)) := by ring
    _ ≤ 128 * ((n : ℝ) + 1)^(4 + 4 * M) * (C1 + 1)^2 * (C2 + 1)^2 * (C3 + 1)^2 *
        (1 + z_norm^(4 * M)) := by
      have hK_pos : 0 ≤ ((n : ℝ) + 1)^(4 + 4 * M) * (C1 + 1)^2 * (C2 + 1)^2 * (C3 + 1)^2 := by positivity
      have h80_le_128 : (80 : ℝ) ≤ 128 := by norm_num
      have h_step : 80 * (((n : ℝ) + 1)^(4 + 4 * M) * (C1 + 1)^2 * (C2 + 1)^2 * (C3 + 1)^2) *
          (1 + z_norm^(4 * M)) ≤
          128 * (((n : ℝ) + 1)^(4 + 4 * M) * (C1 + 1)^2 * (C2 + 1)^2 * (C3 + 1)^2) *
          (1 + z_norm^(4 * M)) := by
        apply mul_le_mul_of_nonneg_right _ hz4M
        apply mul_le_mul_of_nonneg_right h80_le_128 hK_pos
      have h_eq : 128 * (((n : ℝ) + 1)^(4 + 4 * M) * (C1 + 1)^2 * (C2 + 1)^2 * (C3 + 1)^2) *
          (1 + z_norm^(4 * M)) =
          128 * ((n : ℝ) + 1)^(4 + 4 * M) * (C1 + 1)^2 * (C2 + 1)^2 * (C3 + 1)^2 *
          (1 + z_norm^(4 * M)) := by ring
      exact h_step.trans_eq h_eq

/-- Pointwise estimate for `L(Γf)` at `x`: if `‖Df(x)‖ ≤ C₁(1 + ‖x‖^{m₁})`,
`‖D²f(x)‖ ≤ C₂(1 + ‖x‖^{m₂})` and `‖D³f(x)‖ ≤ C₃(1 + ‖x‖^{m₃})`, then
`‖L(Γf)(x)‖ ≤ n · 4n³((C₂(1 + ‖x‖^{m₂}))² + C₁(1 + ‖x‖^{m₁}) · C₃(1 + ‖x‖^{m₃}))
  + n‖x‖ · 2n² C₁(1 + ‖x‖^{m₁}) · C₂(1 + ‖x‖^{m₂})`.
The first term bounds the Laplacian part of `L`, the second the drift part. -/
lemma ouGenerator_carreduChampSelf_local_bound {n : ℕ} (f : GaussianSpaceEuc n → ℝ)
    (hf : ContDiff ℝ 4 f) (x : GaussianSpaceEuc n)
    (C1 C2 C3 m1 m2 m3 : ℝ)
    (hC1 : 0 < C1) (hC2 : 0 < C2)
    (h1_at : ‖fderiv ℝ f x‖ ≤ C1 * (1 + ‖x‖^m1))
    (h2_at : ‖iteratedFDeriv ℝ 2 f x‖ ≤ C2 * (1 + ‖x‖^m2))
    (h3_at : ‖iteratedFDeriv ℝ 3 f x‖ ≤ C3 * (1 + ‖x‖^m3)) :
    ‖ouGeneratorEuc (carreduChampSelfEuc f) x‖ ≤
      n * (4 * n^3 * ((C2 * (1 + ‖x‖^m2))^2 +
        (C1 * (1 + ‖x‖^m1)) * (C3 * (1 + ‖x‖^m3)))) +
      n * ‖x‖ * (2 * n^2 * (C1 * (1 + ‖x‖^m1)) * (C2 * (1 + ‖x‖^m2))) := by
  have hf3 : ContDiff ℝ 3 f := hf.of_le (by norm_num)
  have hf2 : ContDiff ℝ 2 f := hf3.of_le (by norm_num)
  have h_fderiv_Γ := fderiv_carreduChampSelfEuc_bound f hf2 x
  have h_hess_Γ := fderiv_fderiv_carreduChampSelfEuc_bound f hf3 x
  have h_grad_Γ : ‖fderiv ℝ (carreduChampSelfEuc f) x‖ ≤
      2 * n^2 * (C1 * (1 + ‖x‖^m1)) * (C2 * (1 + ‖x‖^m2)) := by
    calc ‖fderiv ℝ (carreduChampSelfEuc f) x‖
        ≤ 2 * n^2 * ‖fderiv ℝ f x‖ * ‖iteratedFDeriv ℝ 2 f x‖ := h_fderiv_Γ
      _ ≤ 2 * n^2 * (C1 * (1 + ‖x‖^m1)) * (C2 * (1 + ‖x‖^m2)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left h1_at (by positivity))
            h2_at (norm_nonneg _) (by positivity)
  have h_hess_Γ' : ‖fderiv ℝ (fderiv ℝ (carreduChampSelfEuc f)) x‖ ≤
      4 * n^3 * ((C2 * (1 + ‖x‖^m2))^2 +
          (C1 * (1 + ‖x‖^m1)) * (C3 * (1 + ‖x‖^m3))) := by
    have h_sq : ‖iteratedFDeriv ℝ 2 f x‖^2 ≤
        (C2 * (1 + ‖x‖^m2))^2 := by
      apply sq_le_sq' <;> [skip; exact h2_at]
      have : 0 ≤ ‖iteratedFDeriv ℝ 2 f x‖ := norm_nonneg _
      have : 0 ≤ C2 * (1 + ‖x‖^m2) := by positivity
      linarith
    have h_prod : ‖fderiv ℝ f x‖ * ‖iteratedFDeriv ℝ 3 f x‖ ≤
        (C1 * (1 + ‖x‖^m1)) * (C3 * (1 + ‖x‖^m3)) :=
      mul_le_mul h1_at h3_at (norm_nonneg _) (by positivity)
    calc ‖fderiv ℝ (fderiv ℝ (carreduChampSelfEuc f)) x‖
        ≤ 4 * n^3 * (‖iteratedFDeriv ℝ 2 f x‖^2 +
            ‖fderiv ℝ f x‖ * ‖iteratedFDeriv ℝ 3 f x‖) := h_hess_Γ
      _ ≤ 4 * n^3 * ((C2 * (1 + ‖x‖^m2))^2 +
          (C1 * (1 + ‖x‖^m1)) * (C3 * (1 + ‖x‖^m3))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact add_le_add h_sq h_prod
  have hΓ_diff : DifferentiableAt ℝ (carreduChampSelfEuc f) x :=
    differentiableAt_carreduChampSelfEuc hf2 x
  have h_ou_bound : ‖ouGeneratorEuc (carreduChampSelfEuc f) x‖ ≤
      n * ‖fderiv ℝ (fderiv ℝ (carreduChampSelfEuc f)) x‖ +
        n * ‖x‖ * ‖fderiv ℝ (carreduChampSelfEuc f) x‖ :=
    ouGeneratorEuc_norm_le (carreduChampSelfEuc f) x hΓ_diff
  calc
    ‖ouGeneratorEuc (carreduChampSelfEuc f) x‖
        ≤ n * ‖fderiv ℝ (fderiv ℝ (carreduChampSelfEuc f)) x‖ +
            n * ‖x‖ * ‖fderiv ℝ (carreduChampSelfEuc f) x‖ := h_ou_bound
    _ ≤ n * (4 * n^3 * ((C2 * (1 + ‖x‖^m2))^2 +
          (C1 * (1 + ‖x‖^m1)) * (C3 * (1 + ‖x‖^m3)))) +
        n * ‖x‖ * (2 * n^2 * (C1 * (1 + ‖x‖^m1)) * (C2 * (1 + ‖x‖^m2))) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left h_hess_Γ' (Nat.cast_nonneg n)
      · apply mul_le_mul_of_nonneg_left h_grad_Γ
        exact mul_nonneg (Nat.cast_nonneg n) (norm_nonneg x)

/-- If the first three derivatives of a `C⁴` function `f` satisfy
`‖D^k f(x)‖ ≤ C_k (1 + ‖x‖^{m_k})` (`k = 1, 2, 3`, with `C_k > 0`, `m_k ≥ 0`), then there are
`K` and `M ≥ 0` with `|L(Γf)(toLp z)| ≤ K (1 + ‖z‖^M)` for all `z : Fin n → ℝ`, where `‖z‖` is
the sup norm. Used for the Gaussian integrability of `L(Γf)` in
`integral_carreduChampEuc_ouGenerator`. -/
lemma ouGenerator_carreduChampSelf_poly_bound {n : ℕ} (f : GaussianSpaceEuc n → ℝ)
    (hf : ContDiff ℝ 4 f)
    (C1 C2 C3 m1 m2 m3 : ℝ) (hC1 : 0 < C1) (hC2 : 0 < C2) (hC3 : 0 < C3)
    (hm1 : 0 ≤ m1) (hm2 : 0 ≤ m2) (hm3 : 0 ≤ m3)
    (h1_bound : ∀ x, ‖iteratedFDeriv ℝ 1 f x‖ ≤ C1 * (1 + ‖x‖^m1))
    (h2_bound : ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ C2 * (1 + ‖x‖^m2))
    (h3_bound : ∀ x, ‖iteratedFDeriv ℝ 3 f x‖ ≤ C3 * (1 + ‖x‖^m3)) :
    ∃ K M : ℝ, 0 ≤ M ∧ ∀ z : Fin n → ℝ,
      ‖(ouGeneratorEuc (carreduChampSelfEuc f) ∘ MeasurableEquiv.toLp 2 (Fin n → ℝ)) z‖ ≤ K * (1 + ‖z‖^M) := by
  -- The OU generator L(Γ) has polynomial growth from:
  -- 1. Laplacian: ‖Δ(Γ)‖ ≤ n * ‖∂²(Γ)‖ ≤ C * poly(‖x‖)
  -- 2. Drift term: |x · ∇(Γ)| ≤ ‖x‖ * ‖∇(Γ)‖ ≤ C * ‖x‖ * poly(‖x‖)
  -- Combined: |L(Γ)(x)| ≤ C * (1 + ‖x‖^M) for some M
  -- K includes a factor (n+1)^(4+4M) that absorbs the rpow terms of the coefficient bounds
  let M := m1 + m2 + m3 + 1
  use 128 * ((n : ℝ) + 1)^(4 + 4 * M) * (C1 + 1)^2 * (C2 + 1)^2 * (C3 + 1)^2
  use 4 * M
  refine ⟨by linarith, fun z => ?_⟩
  -- Transfer the derivative estimates to coordinates, bound the generator terms,
  -- and combine the resulting polynomial factors.
  let e := MeasurableEquiv.toLp 2 (Fin n → ℝ)
  have h_norm_equiv : ‖e z‖ ≤ Real.sqrt n * ‖z‖ := euclidean_norm_le_sqrt_n_mul_pi_norm z
  have h1_iter : ‖iteratedFDeriv ℝ 1 f (e z)‖ ≤ C1 * (1 + ‖e z‖^m1) := h1_bound (e z)
  have h2_at : ‖iteratedFDeriv ℝ 2 f (e z)‖ ≤ C2 * (1 + ‖e z‖^m2) := h2_bound (e z)
  have h3_at : ‖iteratedFDeriv ℝ 3 f (e z)‖ ≤ C3 * (1 + ‖e z‖^m3) := h3_bound (e z)
  have h1_at : ‖fderiv ℝ f (e z)‖ ≤ C1 * (1 + ‖e z‖^m1) := by
    have h_eq : ‖fderiv ℝ f (e z)‖ = ‖iteratedFDeriv ℝ 1 f (e z)‖ := by
      apply le_antisymm
      · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
        intro v
        have h := iteratedFDeriv_one_apply (𝕜 := ℝ) (f := f) (x := e z) (fun _ => v)
        rw [← h]
        have hb := ContinuousMultilinearMap.le_opNorm (iteratedFDeriv ℝ 1 f (e z)) (fun _ => v)
        simp only [Fin.prod_univ_one] at hb
        exact hb
      · apply ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _)
        intro m
        have h := iteratedFDeriv_one_apply (𝕜 := ℝ) (f := f) (x := e z) m
        rw [h]
        calc ‖fderiv ℝ f (e z) (m 0)‖
            ≤ ‖fderiv ℝ f (e z)‖ * ‖m 0‖ := ContinuousLinearMap.le_opNorm _ _
          _ = ‖fderiv ℝ f (e z)‖ * ∏ i, ‖m i‖ := by simp only [Fin.prod_univ_one]
    rw [h_eq]
    exact h1_iter
  simp only [Function.comp_apply]
  have h_z_nonneg : 0 ≤ ‖z‖ := norm_nonneg _
  calc ‖ouGeneratorEuc (carreduChampSelfEuc f) (e z)‖
      ≤ 128 * ((n : ℝ) + 1)^(4 + 4 * M) * (C1 + 1)^2 * (C2 + 1)^2 * (C3 + 1)^2 * (1 + ‖z‖^(4 * M)) := by
        have h_one_le : 1 ≤ 1 + ‖z‖^(4 * M) :=
          one_le_one_add_rpow' h_z_nonneg (by linarith : 0 ≤ 4 * M)
        have h_coeff_pos : 0 < 128 * ((n : ℝ) + 1)^(4 + 4 * M) * (C1 + 1)^2 * (C2 + 1)^2 * (C3 + 1)^2 := by
          apply mul_pos (mul_pos (mul_pos (mul_pos _ _) _) _) _
          · norm_num
          · apply Real.rpow_pos_of_pos; linarith
          · apply sq_pos_of_pos; linarith
          · apply sq_pos_of_pos; linarith
          · apply sq_pos_of_pos; linarith
        let Γ := carreduChampSelfEuc f
        let x := e z
        have h_x_bound : ‖x‖ ≤ Real.sqrt n * ‖z‖ := h_norm_equiv
        have h_one_pos : (0 : ℝ) < 1 := one_pos
        have h_sqrt_n_pos : 0 ≤ Real.sqrt n := Real.sqrt_nonneg n
        have h_n_ge_zero : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        have h_n1_pos : (0 : ℝ) < n + 1 := by linarith
        have h_C1_pos : 0 < C1 + 1 := by linarith
        have h_C2_pos : 0 < C2 + 1 := by linarith
        have h_C3_pos : 0 < C3 + 1 := by linarith
        -- Bound ‖x‖^m ≤ (√n)^m · ‖z‖^m for each exponent
        have h_x_pow_m1 : 1 + ‖x‖^m1 ≤ (Real.sqrt n + 1)^m1 * (1 + ‖z‖^m1) :=
          polynomial_growth_transfer (Real.sqrt_nonneg n) m1 hm1 ‖x‖ ‖z‖ (norm_nonneg x) h_z_nonneg h_x_bound
        have h_x_pow_m2 : 1 + ‖x‖^m2 ≤ (Real.sqrt n + 1)^m2 * (1 + ‖z‖^m2) :=
          polynomial_growth_transfer (Real.sqrt_nonneg n) m2 hm2 ‖x‖ ‖z‖ (norm_nonneg x) h_z_nonneg h_x_bound
        have h_x_pow_m3 : 1 + ‖x‖^m3 ≤ (Real.sqrt n + 1)^m3 * (1 + ‖z‖^m3) :=
          polynomial_growth_transfer (Real.sqrt_nonneg n) m3 hm3 ‖x‖ ‖z‖ (norm_nonneg x) h_z_nonneg h_x_bound
        have h_x_le : ‖x‖ ≤ (Real.sqrt n + 1) * (1 + ‖z‖) := by
          calc ‖x‖ ≤ Real.sqrt n * ‖z‖ := h_x_bound
            _ ≤ Real.sqrt n * (1 + ‖z‖) :=
                mul_le_mul_of_nonneg_left (le_one_add_self ‖z‖) h_sqrt_n_pos
            _ ≤ (Real.sqrt n + 1) * (1 + ‖z‖) := by
                apply mul_le_mul_of_nonneg_right _ (by linarith : 0 ≤ 1 + ‖z‖)
                linarith
        have h_local_bound :
            ‖ouGeneratorEuc Γ x‖ ≤
              n * (4 * n^3 * ((C2 * (1 + ‖x‖^m2))^2 +
                (C1 * (1 + ‖x‖^m1)) * (C3 * (1 + ‖x‖^m3)))) +
              n * ‖x‖ * (2 * n^2 * (C1 * (1 + ‖x‖^m1)) *
                (C2 * (1 + ‖x‖^m2))) := by
          simpa [Γ, x] using
            (ouGenerator_carreduChampSelf_local_bound f hf (e z)
              C1 C2 C3 m1 m2 m3 hC1 hC2 h1_at h2_at h3_at)
        calc ‖ouGeneratorEuc Γ x‖
            ≤ n * (4 * n^3 * ((C2 * (1 + ‖x‖^m2))^2 +
                  (C1 * (1 + ‖x‖^m1)) * (C3 * (1 + ‖x‖^m3)))) +
                n * ‖x‖ * (2 * n^2 * (C1 * (1 + ‖x‖^m1)) *
                  (C2 * (1 + ‖x‖^m2))) := h_local_bound
          _ ≤ 128 * ((n : ℝ) + 1)^(4 + 4 * M) * (C1 + 1)^2 * (C2 + 1)^2 * (C3 + 1)^2 * (1 + ‖z‖^(4 * M)) := by
              have h_M_nn : 0 ≤ M := by linarith
              have h_dominant : (1 + ‖z‖^m1) * (1 + ‖z‖^m2) * (1 + ‖z‖^m3) * (1 + ‖z‖) ≤
                  16 * (1 + ‖z‖^M)^4 :=
                prod_one_add_le_sixteen_rpow h_z_nonneg hm1 hm2 hm3 h_M_nn
                  (by linarith) (by linarith) (by linarith) (by linarith)
              have h_bound_4M : (1 + ‖z‖^M)^4 ≤ 8 * (1 + ‖z‖^(4 * M)) :=
                one_add_rpow_fourth_le h_z_nonneg h_M_nn
              have h_poly_bound : 16 * (1 + ‖z‖^M)^4 ≤ 128 * (1 + ‖z‖^(4 * M)) := by
                calc 16 * (1 + ‖z‖^M)^4
                    ≤ 16 * (8 * (1 + ‖z‖^(4 * M))) :=
                        mul_le_mul_of_nonneg_left h_bound_4M (by norm_num : (0:ℝ) ≤ 16)
                  _ = 128 * (1 + ‖z‖^(4 * M)) := by ring
              have h_sqrt_bound : Real.sqrt n + 1 ≤ n + 1 := sqrt_add_one_le_add_one n
              have h_pow_bound : ∀ m : ℝ, 0 ≤ m → (Real.sqrt n + 1)^m ≤ (n + 1)^m := by
                intro m hm
                apply Real.rpow_le_rpow (by positivity) h_sqrt_bound hm
              have h_term1 : (C2 * (1 + ‖x‖^m2))^2 ≤
                  C2^2 * (Real.sqrt n + 1)^(2*m2) * (1 + ‖z‖^m2)^2 := by
                have hp1 : 0 ≤ 1 + ‖x‖^m2 := by positivity
                have hp2 : 0 ≤ (Real.sqrt n + 1)^m2 * (1 + ‖z‖^m2) := by positivity
                have h_sq : (1 + ‖x‖^m2)^2 ≤ ((Real.sqrt n + 1)^m2 * (1 + ‖z‖^m2))^2 :=
                  sq_le_sq_of_nonneg_of_le hp1 hp2 h_x_pow_m2
                have h_expand : ((Real.sqrt n + 1)^m2 * (1 + ‖z‖^m2))^2 =
                    (Real.sqrt n + 1)^(2*m2) * (1 + ‖z‖^m2)^2 := by
                  rw [mul_pow, sq, ← Real.rpow_add (by positivity : 0 < Real.sqrt n + 1), two_mul]
                calc (C2 * (1 + ‖x‖^m2))^2 = C2^2 * (1 + ‖x‖^m2)^2 := by ring
                  _ ≤ C2^2 * ((Real.sqrt n + 1)^m2 * (1 + ‖z‖^m2))^2 :=
                      mul_le_mul_of_nonneg_left h_sq (sq_nonneg _)
                  _ = C2^2 * (Real.sqrt n + 1)^(2*m2) * (1 + ‖z‖^m2)^2 := by rw [h_expand]; ring
              have h_term2 : (C1 * (1 + ‖x‖^m1)) * (C3 * (1 + ‖x‖^m3)) ≤
                  C1 * C3 * (Real.sqrt n + 1)^m1 * (Real.sqrt n + 1)^m3 *
                  (1 + ‖z‖^m1) * (1 + ‖z‖^m3) := by
                calc (C1 * (1 + ‖x‖^m1)) * (C3 * (1 + ‖x‖^m3))
                    = C1 * C3 * (1 + ‖x‖^m1) * (1 + ‖x‖^m3) := by ring
                  _ ≤ C1 * C3 * ((Real.sqrt n + 1)^m1 * (1 + ‖z‖^m1)) *
                      ((Real.sqrt n + 1)^m3 * (1 + ‖z‖^m3)) := by
                      apply mul_le_mul
                      · apply mul_le_mul (le_refl _) h_x_pow_m1 (by positivity) (by positivity)
                      · exact h_x_pow_m3
                      · positivity
                      · positivity
                  _ = C1 * C3 * (Real.sqrt n + 1)^m1 * (Real.sqrt n + 1)^m3 *
                      (1 + ‖z‖^m1) * (1 + ‖z‖^m3) := by ring
              have h_term3 : ‖x‖ * (2 * n^2 * (C1 * (1 + ‖x‖^m1)) * (C2 * (1 + ‖x‖^m2))) ≤
                  2 * n^2 * C1 * C2 * (Real.sqrt n + 1)^(m1 + m2 + 1) *
                  (1 + ‖z‖^m1) * (1 + ‖z‖^m2) * (1 + ‖z‖) := by
                have h_x_bound' : ‖x‖ ≤ (Real.sqrt n + 1) * (1 + ‖z‖) := h_x_le
                calc ‖x‖ * (2 * n^2 * (C1 * (1 + ‖x‖^m1)) * (C2 * (1 + ‖x‖^m2)))
                    = 2 * n^2 * C1 * C2 * ‖x‖ * (1 + ‖x‖^m1) * (1 + ‖x‖^m2) := by ring
                  _ ≤ 2 * n^2 * C1 * C2 * ((Real.sqrt n + 1) * (1 + ‖z‖)) *
                      ((Real.sqrt n + 1)^m1 * (1 + ‖z‖^m1)) *
                      ((Real.sqrt n + 1)^m2 * (1 + ‖z‖^m2)) := by
                      apply mul_le_mul
                      apply mul_le_mul
                      apply mul_le_mul (le_refl _) h_x_bound' (norm_nonneg _) (by positivity)
                      exact h_x_pow_m1
                      positivity
                      positivity
                      exact h_x_pow_m2
                      positivity
                      positivity
                  _ = 2 * n^2 * C1 * C2 * (Real.sqrt n + 1)^(1 + m1 + m2) *
                      (1 + ‖z‖) * (1 + ‖z‖^m1) * (1 + ‖z‖^m2) := by
                      have hpos : 0 < Real.sqrt n + 1 := by positivity
                      have h_pow : (Real.sqrt n + 1) * (Real.sqrt n + 1)^m1 * (Real.sqrt n + 1)^m2 =
                          (Real.sqrt n + 1)^(1 + m1 + m2) := by
                        calc (Real.sqrt n + 1) * (Real.sqrt n + 1)^m1 * (Real.sqrt n + 1)^m2
                            = (Real.sqrt n + 1)^(1:ℝ) * (Real.sqrt n + 1)^m1 * (Real.sqrt n + 1)^m2 := by
                                rw [Real.rpow_one]
                          _ = (Real.sqrt n + 1)^(1 + m1) * (Real.sqrt n + 1)^m2 := by
                                congr 1
                                exact (Real.rpow_add hpos 1 m1).symm
                          _ = (Real.sqrt n + 1)^(1 + m1 + m2) := (Real.rpow_add hpos (1 + m1) m2).symm
                      exact calc 2 * n^2 * C1 * C2 * ((Real.sqrt n + 1) * (1 + ‖z‖)) *
                          ((Real.sqrt n + 1)^m1 * (1 + ‖z‖^m1)) *
                          ((Real.sqrt n + 1)^m2 * (1 + ‖z‖^m2))
                          = 2 * n^2 * C1 * C2 * ((Real.sqrt n + 1) * (Real.sqrt n + 1)^m1 * (Real.sqrt n + 1)^m2) *
                            (1 + ‖z‖) * (1 + ‖z‖^m1) * (1 + ‖z‖^m2) := by ring
                        _ = 2 * n^2 * C1 * C2 * (Real.sqrt n + 1)^(1 + m1 + m2) *
                            (1 + ‖z‖) * (1 + ‖z‖^m1) * (1 + ‖z‖^m2) := by rw [h_pow]
                  _ = 2 * n^2 * C1 * C2 * (Real.sqrt n + 1)^(m1 + m2 + 1) *
                      (1 + ‖z‖^m1) * (1 + ‖z‖^m2) * (1 + ‖z‖) := by ring_nf
              have h_final_calc := ouGenerator_carreduChampSelf_final_bound hC1 hC2 hC3 hm1 hm2 hm3 h_z_nonneg h_term1 h_term2 h_term3
              exact h_final_calc

end Gaussian
