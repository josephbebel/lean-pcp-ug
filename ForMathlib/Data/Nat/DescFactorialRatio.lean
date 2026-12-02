import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
open Finset

namespace ForMathlib

open BigOperators Real

/-!
# Falling-factorial ratio bounds

Writing `(n)_k = n.descFactorial k = n (n-1) ⋯ (n-k+1)`: the product form
`(n)_k / n^k = ∏_{i<k} (1 - i/n)`, the Weierstrass product inequality
`1 - ∑ xᵢ ≤ ∏ (1 - xᵢ)` for `xᵢ ∈ [0,1]`, and the resulting bounds, for `d² ≤ k`,
`1 - d²/(2k) ≤ (k)_d / k^d ≤ 1` and `|(k)_d / k^d - 1| ≤ d²/k`, and
`|k^d / (k)_d - 1| ≤ 2d²/k` when moreover `d²/k ≤ 1/2`. The file also contains elementary error
bounds for products and inverses of near-one values.
-/

/-- `∑_{i<k} i = k(k-1)/2` (natural-number division). -/
lemma sum_range_eq_half (k : ℕ) : ∑ i ∈ Finset.range k, i = k * (k - 1) / 2 :=
  Finset.sum_range_id k

/-- Product form of the falling factorial: `(n)_k = ∏_{i<k} (n - i)` in `ℕ`. -/
lemma falling_factorial_eq_prod (n k : ℕ) :
    n.descFactorial k = ∏ i ∈ Finset.range k, (n - i) := by
  induction k with
  | zero => simp [Nat.descFactorial]
  | succ m ih =>
    rw [Nat.descFactorial_succ, ih, Finset.prod_range_succ]
    ring

/-- Ratio form `(n)_k / n^k = ∏_{i<k} (1 - i/n)`, assuming `k ≤ n`. -/
lemma falling_factorial_ratio_prod {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    (n.descFactorial k : ℝ) / (n : ℝ)^k = ∏ i ∈ Finset.range k, (1 - (i : ℝ) / n) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  induction k with
  | zero => simp [Nat.descFactorial]
  | succ m ih =>
    have hm : m ≤ n := Nat.le_of_succ_le hk
    have hm_lt : m < n := Nat.lt_of_succ_le hk
    rw [Nat.descFactorial_succ, Finset.prod_range_succ]
    have h_pow_pos : (0 : ℝ) < (n : ℝ) ^ m := pow_pos hn_pos m
    have h_pow_ne : (n : ℝ) ^ m ≠ 0 := ne_of_gt h_pow_pos
    rw [Nat.cast_mul, pow_succ]
    have h_factor : ((n - m : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) :=
      Nat.cast_sub (le_of_lt hm_lt)
    rw [h_factor]
    have h_ih := ih hm
    have h_rearrange :
        ((n : ℝ) - m) * (n.descFactorial m : ℝ) / ((n : ℝ)^m * n) =
          ((n : ℝ) - m) / n * ((n.descFactorial m : ℝ) / (n : ℝ)^m) := by
      have h1 : (n : ℝ)^m * n ≠ 0 := mul_ne_zero h_pow_ne hn_ne
      field_simp
    rw [h_rearrange, h_ih]
    have h_factor_eq : ((n : ℝ) - m) / n = 1 - (m : ℝ) / n := by
      field_simp
    rw [h_factor_eq]
    ring

/-- **Weierstrass product inequality**: if `0 ≤ xᵢ ≤ 1` for `i ∈ s`, then
`1 - ∑_{i∈s} xᵢ ≤ ∏_{i∈s} (1 - xᵢ)`. -/
lemma weierstrass_prod_ineq {ι : Type*} [DecidableEq ι] (s : Finset ι) (x : ι → ℝ)
    (hx_nonneg : ∀ i ∈ s, 0 ≤ x i) (hx_le_one : ∀ i ∈ s, x i ≤ 1) :
    1 - ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 - x i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hx_a_nonneg : 0 ≤ x a := hx_nonneg a (Finset.mem_insert_self a t)
    have hx_a_le_one : x a ≤ 1 := hx_le_one a (Finset.mem_insert_self a t)
    have hx_rest_nonneg : ∀ i ∈ t, 0 ≤ x i := fun i hi =>
      hx_nonneg i (Finset.mem_insert_of_mem hi)
    have hx_rest_le_one : ∀ i ∈ t, x i ≤ 1 := fun i hi =>
      hx_le_one i (Finset.mem_insert_of_mem hi)
    have ih' := ih hx_rest_nonneg hx_rest_le_one
    have h_prod_nonneg : 0 ≤ ∏ i ∈ t, (1 - x i) := by
      apply Finset.prod_nonneg
      intro i hi
      have : x i ≤ 1 := hx_rest_le_one i hi
      linarith
    have h_sum_nonneg : 0 ≤ ∑ i ∈ t, x i :=
      Finset.sum_nonneg (fun i hi => hx_rest_nonneg i hi)
    have h_expand :
        (1 - x a) * (1 - ∑ i ∈ t, x i) =
          1 - x a - ∑ i ∈ t, x i + x a * ∑ i ∈ t, x i := by
      ring
    calc
      1 - (x a + ∑ i ∈ t, x i)
          = 1 - x a - ∑ i ∈ t, x i := by ring
      _ ≤ 1 - x a - ∑ i ∈ t, x i + x a * ∑ i ∈ t, x i := by
            nlinarith
      _ = (1 - x a) * (1 - ∑ i ∈ t, x i) := by ring
      _ ≤ (1 - x a) * ∏ i ∈ t, (1 - x i) := by
            nlinarith

/-- For `0 < k` and `d² ≤ k`, `(k)_d / k^d ≥ 1 - d²/k`. -/
lemma falling_factorial_ratio_lower {k d : ℕ} (hk : 0 < k) (hd : d^2 ≤ k) :
    1 - (d : ℝ)^2 / k ≤ (k.descFactorial d : ℝ) / (k : ℝ)^d := by
  have hdk : d ≤ k := by
    by_contra h
    push Not at h
    have : k < d := h
    have : k < d^2 := Nat.lt_of_lt_of_le this (Nat.le_self_pow (by omega : 2 ≠ 0) d)
    omega
  rw [falling_factorial_ratio_prod hk hdk]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have h_weierstrass := weierstrass_prod_ineq (Finset.range d) (fun i => (i : ℝ) / k)
    (fun i _ => div_nonneg (Nat.cast_nonneg i) (le_of_lt hk_pos))
    (fun i hi => by
      have hi' : i < d := Finset.mem_range.mp hi
      have hik : i < k := Nat.lt_of_lt_of_le hi' hdk
      rw [div_le_one hk_pos]
      exact le_of_lt (Nat.cast_lt.mpr hik))
  have h_sum : ∑ i ∈ Finset.range d, ((i : ℝ) / k) = (d * (d - 1) / 2) / k := by
    rw [← Finset.sum_div]
    congr 1
    have h1 := sum_range_eq_half d
    have h2 : (∑ i ∈ Finset.range d, i : ℕ) = d * (d - 1) / 2 := h1
    have h3 : (∑ i ∈ Finset.range d, (i : ℝ)) = ((d * (d - 1) / 2 : ℕ) : ℝ) := by
      rw [← h2]
      simp only [Nat.cast_sum]
    rw [h3]
    have h_two_dvd : 2 ∣ d * (d - 1) := by
      have h_even : Even (d * (d - 1)) := by
        rcases Nat.even_or_odd d with hd_even | hd_odd
        · exact Even.mul_right hd_even (d - 1)
        · have : Even (d - 1) := Nat.Odd.sub_odd hd_odd (Nat.odd_iff.mpr rfl)
          exact Even.mul_left this d
      exact Even.two_dvd h_even
    have h_two_ne : (2 : ℝ) ≠ 0 := by norm_num
    rw [Nat.cast_div h_two_dvd h_two_ne]
    rcases Nat.eq_zero_or_pos d with hd0 | hd_pos
    · simp [hd0]
    · rw [Nat.cast_mul, Nat.cast_sub hd_pos]
      ring
  rw [h_sum] at h_weierstrass
  have h_ineq : (d : ℝ) * (d - 1) / 2 / k ≤ (d : ℝ)^2 / k := by
    have h1 : (d : ℝ) * (d - 1) / 2 ≤ (d : ℝ)^2 := by
      have : (d : ℝ) * (d - 1) ≤ 2 * (d : ℝ)^2 := by
        nlinarith [sq_nonneg (d : ℝ)]
      linarith
    exact div_le_div_of_nonneg_right h1 (le_of_lt hk_pos)
  linarith

/-- For `0 < k` and `d² ≤ k`, `(k)_d / k^d ≥ 1 - d²/(2k)`. -/
lemma falling_factorial_ratio_lower_half {k d : ℕ} (hk : 0 < k) (hd : d^2 ≤ k) :
    1 - (d : ℝ)^2 / (2 * k) ≤ (k.descFactorial d : ℝ) / (k : ℝ)^d := by
  have hdk : d ≤ k := by
    by_contra h
    push Not at h
    have : k < d := h
    have : k < d^2 := Nat.lt_of_lt_of_le this (Nat.le_self_pow (by omega : 2 ≠ 0) d)
    omega
  rw [falling_factorial_ratio_prod hk hdk]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have h_weierstrass := weierstrass_prod_ineq (Finset.range d) (fun i => (i : ℝ) / k)
    (fun i _ => div_nonneg (Nat.cast_nonneg i) (le_of_lt hk_pos))
    (fun i hi => by
      have hi' : i < d := Finset.mem_range.mp hi
      have hik : i < k := Nat.lt_of_lt_of_le hi' hdk
      rw [div_le_one hk_pos]
      exact le_of_lt (Nat.cast_lt.mpr hik))
  have h_sum : ∑ i ∈ Finset.range d, ((i : ℝ) / k) = (d * (d - 1) / 2) / k := by
    rw [← Finset.sum_div]
    congr 1
    have h1 := sum_range_eq_half d
    have h2 : (∑ i ∈ Finset.range d, i : ℕ) = d * (d - 1) / 2 := h1
    have h3 : (∑ i ∈ Finset.range d, (i : ℝ)) = ((d * (d - 1) / 2 : ℕ) : ℝ) := by
      rw [← h2]
      simp only [Nat.cast_sum]
    rw [h3]
    have h_two_dvd : 2 ∣ d * (d - 1) := by
      have h_even : Even (d * (d - 1)) := by
        rcases Nat.even_or_odd d with hd_even | hd_odd
        · exact Even.mul_right hd_even (d - 1)
        · have : Even (d - 1) := Nat.Odd.sub_odd hd_odd (Nat.odd_iff.mpr rfl)
          exact Even.mul_left this d
      exact Even.two_dvd h_even
    have h_two_ne : (2 : ℝ) ≠ 0 := by norm_num
    rw [Nat.cast_div h_two_dvd h_two_ne]
    rcases Nat.eq_zero_or_pos d with hd0 | hd_pos
    · simp [hd0]
    · rw [Nat.cast_mul, Nat.cast_sub hd_pos]
      ring
  rw [h_sum] at h_weierstrass
  have h_ineq : (d : ℝ) * (d - 1) / 2 / k ≤ (d : ℝ)^2 / (2 * k) := by
    have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
    have hd_nonneg : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
    have hstep : (d : ℝ) - 1 ≤ d := by linarith
    have hmul : (d : ℝ) * (d - 1) ≤ (d : ℝ) * d :=
      mul_le_mul_of_nonneg_left hstep hd_nonneg
    have hdiv2 : (d : ℝ) * (d - 1) / 2 ≤ (d : ℝ) * d / 2 :=
      div_le_div_of_nonneg_right hmul (by norm_num : (0 : ℝ) ≤ 2)
    have hdiv2' : (d : ℝ) * d / 2 = (d : ℝ)^2 / 2 := by ring
    have h1 : (d : ℝ) * (d - 1) / 2 ≤ (d : ℝ)^2 / 2 := by
      simpa [hdiv2'] using hdiv2
    have h2 : (d : ℝ) * (d - 1) / 2 / k ≤ (d : ℝ)^2 / 2 / k :=
      div_le_div_of_nonneg_right h1 (le_of_lt hk_pos)
    have hrw : (d : ℝ)^2 / 2 / k = (d : ℝ)^2 / (2 * k) := by
      field_simp [hk_ne]
    simpa [hrw] using h2
  linarith

/-- For `0 < k` and `d ≤ k`, `(k)_d / k^d ≤ 1`. -/
lemma falling_factorial_ratio_upper {k d : ℕ} (hk : 0 < k) (hdk : d ≤ k) :
    (k.descFactorial d : ℝ) / (k : ℝ)^d ≤ 1 := by
  rw [falling_factorial_ratio_prod hk hdk]
  apply Finset.prod_le_one₀
  · intro i hi
    have hi' : i < d := Finset.mem_range.mp hi
    have hik : i < k := Nat.lt_of_lt_of_le hi' hdk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have h_div_lt : (i : ℝ) / k < 1 := by
      rw [div_lt_one hk_pos]
      exact Nat.cast_lt.mpr hik
    linarith
  · intro i _hi
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have h_div_nonneg : 0 ≤ (i : ℝ) / k :=
      div_nonneg (Nat.cast_nonneg i) (le_of_lt hk_pos)
    linarith

/-- If `|x - 1| ≤ ε₁` and `|y - 1| ≤ ε₂` with `0 ≤ ε₁`, then `|xy - 1| ≤ ε₁ + ε₂ + ε₁ε₂`. -/
lemma near_one_mul_bound {x y ε₁ ε₂ : ℝ} (hx : |x - 1| ≤ ε₁) (hy : |y - 1| ≤ ε₂)
    (hε₁ : 0 ≤ ε₁) :
    |x * y - 1| ≤ ε₁ + ε₂ + ε₁ * ε₂ := by
  have h1 : x * y - 1 = (x - 1) * (y - 1) + (x - 1) + (y - 1) := by ring
  rw [h1]
  calc
    |((x - 1) * (y - 1) + (x - 1) + (y - 1))|
        ≤ |(x - 1) * (y - 1)| + |x - 1| + |y - 1| := abs_add_three _ _ _
    _ = |x - 1| * |y - 1| + |x - 1| + |y - 1| := by rw [abs_mul]
    _ ≤ ε₁ * ε₂ + ε₁ + ε₂ := by
          nlinarith [abs_nonneg (x - 1), abs_nonneg (y - 1)]
    _ = ε₁ + ε₂ + ε₁ * ε₂ := by ring

/-- If `1 - ε ≤ x ≤ 1` with `ε < 1`, then `1 ≤ 1/x`. -/
lemma near_one_inv_lower {x ε : ℝ} (hx_lower : 1 - ε ≤ x) (hx_upper : x ≤ 1)
    (hε_lt_one : ε < 1) :
    1 ≤ 1 / x := by
  have hx_pos : 0 < x := by linarith
  rw [one_le_div hx_pos]
  exact hx_upper

/-- If `1 - ε ≤ x` with `ε < 1`, then `1/x ≤ 1/(1 - ε)`. -/
lemma near_one_inv_upper {x ε : ℝ} (hx_lower : 1 - ε ≤ x) (hε_lt_one : ε < 1) :
    1 / x ≤ 1 / (1 - ε) := by
  have hx_pos : 0 < x := by linarith
  have h1mε_pos : 0 < 1 - ε := by linarith
  rw [one_div_le_one_div hx_pos h1mε_pos]
  exact hx_lower

/-- If `1 - ε ≤ x ≤ 1` with `0 ≤ ε ≤ 1/2`, then `|1/x - 1| ≤ 2ε`. -/
lemma near_one_inv_error {x ε : ℝ} (hx_lower : 1 - ε ≤ x) (hx_upper : x ≤ 1)
    (hε_pos : 0 ≤ ε) (hε_small : ε ≤ 1/2) :
    |1 / x - 1| ≤ 2 * ε := by
  have hε_lt_one : ε < 1 := by linarith
  have hx_pos : 0 < x := by linarith
  have h_eq : 1 / x - 1 = (1 - x) / x := by field_simp
  rw [h_eq, abs_div, abs_of_pos hx_pos]
  have h_num : |1 - x| ≤ ε := by
    rw [abs_le]
    constructor <;> linarith
  have h_denom : x ≥ 1/2 := by linarith
  calc
    |1 - x| / x ≤ ε / x := div_le_div_of_nonneg_right h_num (le_of_lt hx_pos)
    _ ≤ ε / (1/2) :=
          div_le_div_of_nonneg_left hε_pos (by linarith : (0 : ℝ) < 1/2) h_denom
    _ = 2 * ε := by ring

/-- For `0 < k` and `d² ≤ k`, `|(k)_d / k^d - 1| ≤ d²/k`. -/
lemma falling_factorial_ratio_deviation {k d : ℕ} (hk : 0 < k) (hd : d^2 ≤ k) :
    |(k.descFactorial d : ℝ) / (k : ℝ)^d - 1| ≤ (d : ℝ)^2 / k := by
  have hdk : d ≤ k := by
    by_contra h
    push Not at h
    have : k < d := h
    have : k < d^2 := Nat.lt_of_lt_of_le this (Nat.le_self_pow (by omega : 2 ≠ 0) d)
    omega
  have h_lower := falling_factorial_ratio_lower hk hd
  have h_upper := falling_factorial_ratio_upper hk hdk
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [abs_le]
  constructor
  · linarith
  · have h2 : 0 ≤ (d : ℝ)^2 / k := div_nonneg (sq_nonneg _) (le_of_lt hk_pos)
    linarith

/-- For `0 < k` and `d ≤ k`, `(k)_d / k^d > 0`. -/
lemma falling_factorial_ratio_pos {k d : ℕ} (hk : 0 < k) (hdk : d ≤ k) :
    0 < (k.descFactorial d : ℝ) / (k : ℝ)^d := by
  apply div_pos
  · exact Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hdk)
  · exact pow_pos (Nat.cast_pos.mpr hk) d

/-- If `0 < n`, `d² ≤ n` and `d²/n ≤ 1/2`, then `|n^d / (n)_d - 1| ≤ 2d²/n`. -/
lemma inverse_falling_factorial_ratio_deviation {n d : ℕ} (hn : 0 < n)
    (hd_sq : d^2 ≤ n) (hε_small : (d : ℝ)^2 / n ≤ 1/2) :
    |((n : ℝ)^d / (n.descFactorial d : ℝ)) - 1| ≤ 2 * (d : ℝ)^2 / n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have hdk : d ≤ n := by
    by_contra h
    push Not at h
    have hnd : n < d := h
    have : n < d^2 := Nat.lt_of_lt_of_le hnd (Nat.le_self_pow (by omega : 2 ≠ 0) d)
    omega
  have hratio_lower :
      1 - (d : ℝ)^2 / n ≤ (n.descFactorial d : ℝ) / (n : ℝ)^d :=
    falling_factorial_ratio_lower (k := n) (d := d) hn hd_sq
  have hratio_upper : (n.descFactorial d : ℝ) / (n : ℝ)^d ≤ 1 :=
    falling_factorial_ratio_upper (k := n) (d := d) hn hdk
  have hε_pos : 0 ≤ (d : ℝ)^2 / n :=
    div_nonneg (sq_nonneg _) (le_of_lt hn_pos)
  have hinv :
      |1 / ((n.descFactorial d : ℝ) / (n : ℝ)^d) - 1| ≤
        2 * ((d : ℝ)^2 / n) := by
    refine near_one_inv_error (x := (n.descFactorial d : ℝ) / (n : ℝ)^d)
      (ε := (d : ℝ)^2 / n) hratio_lower hratio_upper hε_pos hε_small
  simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm, hn_ne] using hinv

end ForMathlib
