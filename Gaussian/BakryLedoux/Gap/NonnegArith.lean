import Gaussian.BakryLedoux.Arithmetic

/-!
# Arithmetic helpers for the polynomial growth of `Γ₂`

Elementary exponent and coefficient inequalities used in `Gaussian.BakryLedoux.Gap.Nonneg`.
-/

open Finset

namespace Gaussian

open BigOperators Real Asymptotics

open Classical

/-! ### Arithmetic lemmas for `carreduChamp2Euc_polyGrowth`

Small linear-arithmetic steps, stated separately so that each `linarith`/`nlinarith` call runs
on a small context. -/

namespace ArithHelpers

-- Exponent bounds
lemma m'_nonneg {m : ℝ} (hm : 0 ≤ m) : 0 ≤ 12 * m + 4 := by linarith

lemma m'_ge_one {m : ℝ} (hm : 0 ≤ m) : (1 : ℝ) ≤ 12 * m + 4 := by linarith

lemma m₁_nonneg {m : ℝ} (hm : 0 ≤ m) : 0 ≤ 6 * m + 2 := by linarith

lemma m₁_ge_one {m : ℝ} (hm : 0 ≤ m) : (1 : ℝ) ≤ 6 * m + 2 := by linarith

lemma two_m_le_m₁ {m : ℝ} (hm : 0 ≤ m) : 2 * m ≤ 6 * m + 2 := by linarith

lemma two_m_nonneg {m : ℝ} (hm : 0 ≤ m) : 0 ≤ 2 * m := by linarith

lemma m₁_le_m' {m : ℝ} (hm : 0 ≤ m) : 6 * m + 2 ≤ 12 * m + 4 := by linarith

-- Linear arithmetic in powers of `x`
lemma n3_le_n4_of_n4_eq {x : ℝ} (h : x^4 = x^3 * x) (hn : x^3 * 1 ≤ x^3 * x) : x^3 ≤ x^4 := by
  rw [h]; simp only [mul_one] at hn; exact hn

lemma mul_64_le {x : ℝ} (hn3_le_n4 : x^3 ≤ x^4) : 64 * x^3 ≤ 64 * x^4 := by linarith

lemma half_le_half {a b : ℝ} (h : a ≤ b) : (1:ℝ)/2 * a ≤ (1:ℝ)/2 * b := by linarith

lemma add_half {x : ℝ} : x ≤ x + (1:ℝ)/2 := by linarith

lemma abs_le_of_bounds {a b : ℝ} (h_neg : -a ≤ b) (h_pos : a ≤ b) : |a| ≤ b :=
  abs_le.mpr ⟨by linarith, h_pos⟩

lemma sum_bounds {a b c : ℝ} (h1 : a ≤ c) (h2 : b ≤ c) : a + b ≤ 2 * c := by linarith

-- Scaling lemmas for n^2 ≤ n^4 and n ≤ n^4 bounds
lemma scale_n2_to_n4 {n x k : ℝ} (hn2_le_n4 : n^2 ≤ n^4) (hx_nn : 0 ≤ x) (hk_nn : 0 ≤ k) :
    k * n^2 * x ≤ k * n^4 * x := by
  have h1 : n^2 * x ≤ n^4 * x := mul_le_mul_of_nonneg_right hn2_le_n4 hx_nn
  calc k * n^2 * x = k * (n^2 * x) := by ring
    _ ≤ k * (n^4 * x) := mul_le_mul_of_nonneg_left h1 hk_nn
    _ = k * n^4 * x := by ring

lemma scale_n_to_n4 {n x k : ℝ} (hn_le_n4 : n ≤ n^4) (hx_nn : 0 ≤ x) (hk_nn : 0 ≤ k) :
    k * n * x ≤ k * n^4 * x := by
  have h1 : n * x ≤ n^4 * x := mul_le_mul_of_nonneg_right hn_le_n4 hx_nn
  calc k * n * x = k * (n * x) := by ring
    _ ≤ k * (n^4 * x) := mul_le_mul_of_nonneg_left h1 hk_nn
    _ = k * n^4 * x := by ring

lemma scale_by_le {x y k : ℝ} (hxy : x ≤ y) (hkn4_nn : 0 ≤ k) :
    k * x ≤ k * y := mul_le_mul_of_nonneg_left hxy hkn4_nn

lemma coef_192_le_256_scaled {n P : ℝ} (hp_nn : 0 ≤ n^4 * P) : 192 * n^4 * P ≤ 256 * n^4 * P := by
  have : (192 : ℝ) ≤ 256 := by norm_num
  calc 192 * n^4 * P = 192 * (n^4 * P) := by ring
    _ ≤ 256 * (n^4 * P) := mul_le_mul_of_nonneg_right this hp_nn
    _ = 256 * n^4 * P := by ring

-- m' = 2 * m₁ relationship
lemma m'_eq_two_m₁ {m : ℝ} : 12 * m + 4 = 2 * (6 * m + 2) := by ring

-- Combine sum of D2² + D1D3 terms with squared coefficients
lemma D2sq_D1D3_sum_bound {D2sq D1D3 C₂ C₁ C₃ poly : ℝ}
    (h1 : D2sq ≤ (2 * C₂)^2 * poly) (h2 : D1D3 ≤ (2 * C₁) * (2 * C₃) * poly) :
    D2sq + D1D3 ≤ (4 * C₂^2 + 4 * C₁ * C₃) * poly := by
  have eq1 : (2 * C₂)^2 = 4 * C₂^2 := by ring
  have eq2 : 2 * C₁ * (2 * C₃) = 4 * C₁ * C₃ := by ring
  linarith

lemma D1D2_coef_bound {D1D2 C₁ C₂ poly : ℝ}
    (h : D1D2 ≤ (2 * C₁) * (2 * C₂) * poly) :
    D1D2 ≤ (4 * C₁ * C₂) * poly := by
  have eq : 2 * C₁ * (2 * C₂) = 4 * C₁ * C₂ := by ring
  linarith

-- 128n⁴(C₂² + C₁C₃) ≤ 256n⁴·Pbound
lemma lhs_to_Pbound_bound {n C₂ C₁ C₃ Pbound : ℝ}
    (hC2sq_le : C₂^2 ≤ Pbound) (hC1C3_le : C₁ * C₃ ≤ Pbound) :
    128 * n^4 * (C₂^2 + C₁ * C₃) ≤ 256 * n^4 * Pbound := by
  have h_sum : C₂^2 + C₁ * C₃ ≤ 2 * Pbound := by linarith
  have h1 : 128 * n^4 * (C₂^2 + C₁ * C₃) ≤ 128 * n^4 * (2 * Pbound) :=
    mul_le_mul_of_nonneg_left h_sum (by positivity)
  calc 128 * n^4 * (C₂^2 + C₁ * C₃) ≤ 128 * n^4 * (2 * Pbound) := h1
    _ = 256 * n^4 * Pbound := by ring

-- Bound for the n³ term of `ouGeneratorEuc_carreduChampSelfEuc_polyBound`
lemma n3_term_bound {n C₁ C₂ Pbound : ℝ}
    (hC1_pos : 0 < C₁) (hC2_pos : 0 < C₂)
    (hC1C2_le : C₁ * C₂ ≤ Pbound) (hn3_le_n4 : n^3 ≤ n^4) :
    64 * n^3 * C₁ * C₂ ≤ 64 * n^4 * Pbound := by
  have hC1C2_nn : 0 ≤ C₁ * C₂ := mul_nonneg (le_of_lt hC1_pos) (le_of_lt hC2_pos)
  have step1 : 64 * n^3 * (C₁ * C₂) ≤ 64 * n^4 * (C₁ * C₂) := by
    calc 64 * n^3 * (C₁ * C₂) = 64 * (n^3 * (C₁ * C₂)) := by ring
      _ ≤ 64 * (n^4 * (C₁ * C₂)) := by
        apply mul_le_mul_of_nonneg_left
        exact mul_le_mul_of_nonneg_right hn3_le_n4 hC1C2_nn
        norm_num
      _ = 64 * n^4 * (C₁ * C₂) := by ring
  have step2 : 64 * n^4 * (C₁ * C₂) ≤ 64 * n^4 * Pbound :=
    mul_le_mul_of_nonneg_left hC1C2_le (by positivity)
  linarith

-- (1 + x^m)² ≤ 4(1 + x^m₁), from (1 + x^m)² ≤ 2(1 + x^(2m)) and 1 + x^(2m) ≤ 2(1 + x^m₁)
lemma sq_to_four_lifted {x m m₁ : ℝ}
    (h_sq : (1 + x^m)^2 ≤ 2 * (1 + x^(2*m)))
    (h_2m_lift : 1 + x^(2*m) ≤ 2 * (1 + x^m₁)) :
    (1 + x^m)^2 ≤ 4 * (1 + x^m₁) :=
  calc (1 + x^m)^2 ≤ 2 * (1 + x^(2*m)) := h_sq
    _ ≤ 2 * (2 * (1 + x^m₁)) := by gcongr
    _ = 4 * (1 + x^m₁) := by ring

-- Term bound: k * n^a * c₁ * c₂ * poly² ≤ (4k) * n^a * c₁ * c₂ * lifted_poly
-- when poly² ≤ 4 * lifted_poly
lemma term_sq_to_lifted {k n c₁ c₂ poly lifted : ℝ}
    (h_sq_le : poly ≤ 4 * lifted)
    (hk_pos : 0 < k) (hn_nn : 0 ≤ n) (hc₁_pos : 0 < c₁) (hc₂_pos : 0 < c₂) :
    k * n * c₁ * c₂ * poly ≤ (4 * k) * n * c₁ * c₂ * lifted := by
  calc k * n * c₁ * c₂ * poly ≤ k * n * c₁ * c₂ * (4 * lifted) := by
        apply mul_le_mul_of_nonneg_left h_sq_le; positivity
    _ = (4 * k) * n * c₁ * c₂ * lifted := by ring

-- Combine three scaled terms to total coefficient bound
lemma three_terms_coef_bound {a b c k₁ k₂ k₃ base : ℝ}
    (h1 : a ≤ k₁ * base) (h2 : b ≤ k₂ * base) (h3 : c ≤ k₃ * base) :
    a + b + c ≤ (k₁ + k₂ + k₃) * base := by linarith

-- Combined term scaling: k * n^2 * C * poly → k * n^4 * Pbound
lemma scale_term_n2_to_Pbound {k n C Pbound poly : ℝ}
    (hn2_le_n4 : n^2 ≤ n^4) (hC_le_P : C ≤ Pbound)
    (hC_nn : 0 ≤ C) (hk_nn : 0 ≤ k) (hpoly_nn : 0 ≤ poly) :
    k * n^2 * C * poly ≤ k * n^4 * Pbound * poly := by
  have step1 : k * n^2 * C ≤ k * n^4 * C := by
    calc k * n^2 * C = k * (n^2 * C) := by ring
      _ ≤ k * (n^4 * C) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hn2_le_n4 hC_nn) hk_nn
      _ = k * n^4 * C := by ring
  have step2 : k * n^4 * C ≤ k * n^4 * Pbound := by
    calc k * n^4 * C = k * n^4 * C := rfl
      _ ≤ k * n^4 * Pbound := mul_le_mul_of_nonneg_left hC_le_P (by positivity)
  calc k * n^2 * C * poly = (k * n^2 * C) * poly := by ring
    _ ≤ (k * n^4 * Pbound) * poly := mul_le_mul_of_nonneg_right (by linarith) hpoly_nn
    _ = k * n^4 * Pbound * poly := by ring

-- Combined term scaling: k * n * C * poly → k * n^4 * Pbound
lemma scale_term_n_to_Pbound {k n C Pbound poly : ℝ}
    (hn_le_n4 : n ≤ n^4) (hC_le_P : C ≤ Pbound)
    (hC_nn : 0 ≤ C) (hk_nn : 0 ≤ k) (hpoly_nn : 0 ≤ poly) :
    k * n * C * poly ≤ k * n^4 * Pbound * poly := by
  have step1 : k * n * C ≤ k * n^4 * C := by
    calc k * n * C = k * (n * C) := by ring
      _ ≤ k * (n^4 * C) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hn_le_n4 hC_nn) hk_nn
      _ = k * n^4 * C := by ring
  have step2 : k * n^4 * C ≤ k * n^4 * Pbound := by
    calc k * n^4 * C = k * n^4 * C := rfl
      _ ≤ k * n^4 * Pbound := mul_le_mul_of_nonneg_left hC_le_P (by positivity)
  calc k * n * C * poly = (k * n * C) * poly := by ring
    _ ≤ (k * n^4 * Pbound) * poly := mul_le_mul_of_nonneg_right (by linarith) hpoly_nn
    _ = k * n^4 * Pbound * poly := by ring

-- 0 ≤ 2C when 0 < C
lemma two_mul_pos_nonneg {C : ℝ} (hC : 0 < C) : 0 ≤ 2 * C := by linarith

-- ½(a + b) ≤ ½(c + d)
lemma half_sum_bound {a b c d : ℝ} (ha : a ≤ c) (hb : b ≤ d) :
    (1:ℝ)/2 * (a + b) ≤ (1:ℝ)/2 * (c + d) := by linarith

-- x ≤ x + 1/2
lemma le_add_one_half {x : ℝ} : x ≤ x + (1:ℝ)/2 := by linarith

-- Termwise bound on a sum of three terms
lemma combine_term_bounds {abs_val term1 term2 term3 b1 b2 b3 : ℝ}
    (h_abs : abs_val ≤ term1 + term2 + term3)
    (h1 : term1 ≤ b1) (h2 : term2 ≤ b2) (h3 : term3 ≤ b3) :
    abs_val ≤ b1 + b2 + b3 := by linarith

-- Two bounds by (C/2)·poly give a bound by C·poly
lemma combine_half_bounds {a b C poly : ℝ}
    (h1 : a ≤ (C/2) * poly) (h2 : b ≤ (C/2) * poly) :
    a + b ≤ C * poly := by linarith

-- n² ≤ n⁴ for n ≥ 1
lemma n2_le_n4_of_ge_one {n : ℝ} (hn : 1 ≤ n) : n^2 ≤ n^4 := by
  have h : n^2 * 1 ≤ n^2 * n^2 := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  calc n^2 = n^2 * 1 := by ring
    _ ≤ n^2 * n^2 := h
    _ = n^4 := by ring

-- n ≤ n⁴ for n ≥ 1
lemma n_le_n4_of_ge_one {n : ℝ} (hn : 1 ≤ n) : n ≤ n^4 := by
  have h_n_le_n2 : n ≤ n^2 := by
    calc n = n * 1 := by ring
      _ ≤ n * n := mul_le_mul_of_nonneg_left hn (by linarith)
      _ = n^2 := by ring
  have h_n2_le_n4 : n^2 ≤ n^4 := n2_le_n4_of_ge_one hn
  linarith

-- a * b ≤ b when a ≤ 1 and b ≥ 0
lemma mul_le_of_le_one {a b : ℝ} (ha : a ≤ 1) (hb : 0 ≤ b) : a * b ≤ b := by
  calc a * b ≤ 1 * b := mul_le_mul_of_nonneg_right ha hb
    _ = b := one_mul b

-- 1 + a*b ≤ max(1,a) * (1 + b) when b ≥ 0
lemma one_add_mul_le_max_mul {a b : ℝ} (hb : 0 ≤ b) :
    1 + a * b ≤ max 1 a * (1 + b) := by
  by_cases h : a ≤ 1
  · simp only [max_eq_left h]
    have : a * b ≤ b := mul_le_of_le_one h hb
    linarith
  · push Not at h
    simp only [max_eq_right (le_of_lt h)]
    have : 1 ≤ a := le_of_lt h
    nlinarith

-- C₁C₂x ≤ 4C₁C₂x
lemma poly_product_coef_bound {C₁ C₂ x : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hx : 0 ≤ x) :
    C₁ * C₂ * x ≤ 4 * C₁ * C₂ * x := by
  have h4 : (1 : ℝ) ≤ 4 := by norm_num
  calc C₁ * C₂ * x = 1 * (C₁ * C₂ * x) := by ring
    _ ≤ 4 * (C₁ * C₂ * x) := by
      apply mul_le_mul_of_nonneg_right h4
      apply mul_nonneg (mul_nonneg (le_of_lt hC₁) (le_of_lt hC₂)) hx
    _ = 4 * C₁ * C₂ * x := by ring

-- Three termwise bounds and a bound on the sum of the right-hand sides
lemma three_term_linarith {t1 t2 t3 b1 b2 b3 total : ℝ}
    (h1 : t1 ≤ b1) (h2 : t2 ≤ b2) (h3 : t3 ≤ b3)
    (h_sum : b1 + b2 + b3 ≤ total) :
    t1 + t2 + t3 ≤ total := by linarith

-- 0 ≤ m₁ + m₂ + 1
lemma sum_exponents_nonneg {m₁ m₂ : ℝ} (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂) :
    0 ≤ m₁ + m₂ + 1 := by linarith

/-! ### Further arithmetic lemmas for `Gaussian.BakryLedoux.Gap.Nonneg` -/

-- (1 + x^m₁)² ≤ 2(1 + x^(2m₁)) = 2(1 + x^m') when m' = 2m₁
lemma m₁_sq_to_m'_eq {x m₁ m' : ℝ}
    (h_sq : (1 + x^m₁)^2 ≤ 2 * (1 + x^(2*m₁)))
    (hm'_eq : m' = 2 * m₁) :
    (1 + x^m₁)^2 ≤ 2 * (1 + x^m') := by rw [hm'_eq]; exact h_sq

-- Three coefficient bounds tᵢ combined into a bound on t₁ + t₂ + t₃
lemma coef_three_terms_192 {n Pbound : ℝ}
    (t1 t2 t3 : ℝ)
    (h1 : t1 ≤ 32 * n^4 * Pbound)
    (h2 : t2 ≤ 32 * n^4 * Pbound)
    (h3 : t3 ≤ 128 * n^4 * Pbound) :
    t1 + t2 + t3 ≤ 192 * n^4 * Pbound := by linarith

-- 160n⁴P ≤ 256n⁴P
lemma scale_160_to_256 {n P : ℝ} (hp : 0 ≤ n^4 * P) : 160 * n^4 * P ≤ 256 * n^4 * P := by
  have : (160 : ℝ) ≤ 256 := by norm_num
  calc 160 * n^4 * P = 160 * (n^4 * P) := by ring
    _ ≤ 256 * (n^4 * P) := mul_le_mul_of_nonneg_right this hp
    _ = 256 * n^4 * P := by ring

-- C * (1 + a) ≤ C * (1 + b) when a ≤ b
lemma mul_one_add_le {C a b : ℝ} (hC : 0 ≤ C) (h : a ≤ b) :
    C * (1 + a) ≤ C * (1 + b) := by
  apply mul_le_mul_of_nonneg_left _ hC
  linarith

-- C(1 + ab) ≤ C·max(1,a)·(1 + b)
lemma mul_max_one_add_bound {C a b result : ℝ}
    (hC : 0 < C)
    (h_key : 1 + a * b ≤ max 1 a * (1 + b))
    (h_result : C * (max 1 a * (1 + b)) = result) :
    C * (1 + a * b) ≤ result := by
  calc C * (1 + a * b) ≤ C * (max 1 a * (1 + b)) := by
        apply mul_le_mul_of_nonneg_left h_key (le_of_lt hC)
    _ = result := h_result

-- The final coefficient step of `mul_polyGrowth`
lemma poly_product_final_bound {C₁ C₂ poly result : ℝ}
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (h_poly_bound : poly ≤ 4 * result) :
    C₁ * C₂ * poly ≤ 4 * C₁ * C₂ * result := by
  have hC1C2 : 0 < C₁ * C₂ := mul_pos hC₁ hC₂
  calc C₁ * C₂ * poly ≤ C₁ * C₂ * (4 * result) := by
        apply mul_le_mul_of_nonneg_left h_poly_bound (le_of_lt hC1C2)
    _ = 4 * C₁ * C₂ * result := by ring

-- t1: 32 * n^2 * C₁ * C₃ ≤ 32 * n^4 * Pbound
lemma coef_term1_bound {n C₁ C₃ Pbound : ℝ}
    (hn2_le_n4 : n^2 ≤ n^4) (hC1C3_le : C₁ * C₃ ≤ Pbound)
    (hC1C3_nn : 0 ≤ C₁ * C₃) :
    32 * n^2 * C₁ * C₃ ≤ 32 * n^4 * Pbound := by
  have s1 : 32 * n^2 * (C₁ * C₃) ≤ 32 * n^4 * (C₁ * C₃) :=
    scale_n2_to_n4 hn2_le_n4 hC1C3_nn (by norm_num)
  have s2 : 32 * n^4 * (C₁ * C₃) ≤ 32 * n^4 * Pbound :=
    scale_by_le hC1C3_le (by positivity)
  linarith

-- t2: 32 * n * C₁^2 ≤ 32 * n^4 * Pbound
lemma coef_term2_bound {n C₁ Pbound : ℝ}
    (hn_le_n4 : n ≤ n^4) (hC1sq_le : C₁^2 ≤ Pbound)
    (hC1sq_nn : 0 ≤ C₁^2) :
    32 * n * C₁^2 ≤ 32 * n^4 * Pbound := by
  have s1 : 32 * n * C₁^2 ≤ 32 * n^4 * C₁^2 :=
    scale_n_to_n4 hn_le_n4 hC1sq_nn (by norm_num)
  have s2 : 32 * n^4 * C₁^2 ≤ 32 * n^4 * Pbound :=
    scale_by_le hC1sq_le (by positivity)
  linarith

-- t3: 128 * n^2 * C₁ * C₂ ≤ 128 * n^4 * Pbound
lemma coef_term3_bound {n C₁ C₂ Pbound : ℝ}
    (hn2_le_n4 : n^2 ≤ n^4) (hC1C2_le : C₁ * C₂ ≤ Pbound)
    (hC1C2_nn : 0 ≤ C₁ * C₂) :
    128 * n^2 * C₁ * C₂ ≤ 128 * n^4 * Pbound := by
  have s1 : 128 * n^2 * (C₁ * C₂) ≤ 128 * n^4 * (C₁ * C₂) :=
    scale_n2_to_n4 hn2_le_n4 hC1C2_nn (by norm_num)
  have s2 : 128 * n^4 * (C₁ * C₂) ≤ 128 * n^4 * Pbound :=
    scale_by_le hC1C2_le (by positivity)
  linarith

end ArithHelpers

end Gaussian
