import Slice.Harmonic.CharacterNorm.PLike
import Mathlib.Tactic

/-!
# p-like slice size bounds

Several scalar lemmas of the L² invariance argument (e.g. `characterNorm_plike_combined_bound`)
assume `d ≤ ℓ`. In the similar-slices argument this is derived from
* `p = r/n` with `0 < p ≤ 1/2`;
* `hn_large : (n : ℝ) ≥ (d^2 : ℝ) / (p * (1 - p))`;
* `hplike : isPLikeSlice n ℓ p`, i.e. `|ℓ/n - p| ≤ √(p(1-p)/n)`.

This file proves `|ℓ - pn| ≤ √(p(1-p)n)`, `d² ≤ (1-p) r`, `r - √r ≤ ℓ`, and from these
`d ≤ ℓ` (`d_le_ℓ_of_large_and_plike`).
-/

namespace Invariance.FKMW
open Slice

open Real

/-! ## Basic algebra from the p-like hypothesis -/

/-- Unfolds `isPLikeSlice n ℓ p` to `|ℓ/n - p| ≤ √(p(1-p)/n)`. -/
lemma abs_div_sub_le_sqrt_div_of_isPLikeSlice {n ℓ : ℕ} {p : ℝ} :
    isPLikeSlice n ℓ p →
      |(ℓ : ℝ) / n - p| ≤ Real.sqrt (p * (1 - p) / n) := by
  intro h
  simpa [isPLikeSlice] using h

/-- For `n > 0`, if `ℓ` is p-like then `|ℓ - pn| ≤ √(p(1-p) n)`. -/
lemma abs_sub_mul_n_le_sqrt_mul_n_of_isPLikeSlice {n ℓ : ℕ} {p : ℝ}
    (hn_pos : (0 : ℝ) < n) (hplike : isPLikeSlice n ℓ p) :
    |(ℓ : ℝ) - p * n| ≤ Real.sqrt (p * (1 - p) * n) := by
  -- Multiply `|ℓ/n - p| ≤ √(p(1-p)/n)` by `n`.
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have h0 : |(ℓ : ℝ) / n - p| ≤ Real.sqrt (p * (1 - p) / n) :=
    abs_div_sub_le_sqrt_div_of_isPLikeSlice (n := n) (ℓ := ℓ) (p := p) hplike
  have hrew : (ℓ : ℝ) / n - p = ((ℓ : ℝ) - p * n) / n := by
    field_simp [hn_ne]
  have h0' : |((ℓ : ℝ) - p * n) / n| ≤ Real.sqrt (p * (1 - p) / n) := by
    simpa [hrew] using h0
  have hmul := mul_le_mul_of_nonneg_right h0' (le_of_lt hn_pos)
  -- `|a/n| · n = |a|`.
  have habs : |((ℓ : ℝ) - p * n) / n| * n = |(ℓ : ℝ) - p * n| := by
    simp [abs_of_nonneg (le_of_lt hn_pos), div_eq_mul_inv, hn_ne]
  -- `√(p(1-p)/n) · n = √(p(1-p) n)`.
  have hsqrt :
      Real.sqrt (p * (1 - p) / n) * n = Real.sqrt (p * (1 - p) * n) := by
    have hn_nonneg : 0 ≤ (n : ℝ) := le_of_lt hn_pos
    -- If `p(1-p) < 0`, both square roots are `0`.
    by_cases hp1p : 0 ≤ p * (1 - p)
    · -- Compare the squares.
      have hsq_eq : (Real.sqrt (p * (1 - p) / n) * n) ^ 2 = (Real.sqrt (p * (1 - p) * n)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (div_nonneg hp1p hn_nonneg)]
        rw [Real.sq_sqrt (mul_nonneg hp1p hn_nonneg)]
        field_simp [hn_ne]
      have hL_nonneg : 0 ≤ Real.sqrt (p * (1 - p) / n) * n :=
        mul_nonneg (Real.sqrt_nonneg _) hn_nonneg
      have hR_nonneg : 0 ≤ Real.sqrt (p * (1 - p) * n) := Real.sqrt_nonneg _
      exact sq_eq_sq₀ hL_nonneg hR_nonneg |>.mp hsq_eq
    · have hL : Real.sqrt (p * (1 - p) / n) = 0 := by
        apply Real.sqrt_eq_zero'.mpr
        exact le_of_lt (div_neg_of_neg_of_pos (not_le.mp hp1p) hn_pos)
      have hR : Real.sqrt (p * (1 - p) * n) = 0 := by
        apply Real.sqrt_eq_zero'.mpr
        exact le_of_lt (mul_neg_of_neg_of_pos (not_le.mp hp1p) hn_pos)
      simp [hL, hR]
  calc |(ℓ : ℝ) - p * n| = |((ℓ : ℝ) - p * n) / n| * n := by rw [habs]
    _ ≤ Real.sqrt (p * (1 - p) / n) * n := hmul
    _ = Real.sqrt (p * (1 - p) * n) := hsqrt

lemma le_sub_of_abs_sub_le {a b ε : ℝ} (h : |a - b| ≤ ε) : b - ε ≤ a := by
  have := abs_sub_le_iff.mp h
  linarith

lemma sub_le_of_abs_sub_le {a b ε : ℝ} (h : |a - b| ≤ ε) : a ≤ b + ε := by
  have := abs_sub_le_iff.mp h
  linarith

/-! ## From `hn_large` to `d² ≤ (1-p) r` (for `p = r/n`) -/

lemma sq_le_mul_p1p_n_of_hn_large {n d : ℕ} {p : ℝ}
    (hp1p_pos : 0 < p * (1 - p))
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p))) :
    (d ^ 2 : ℝ) ≤ p * (1 - p) * n := by
  have hmul := mul_le_mul_of_nonneg_left hn_large (le_of_lt hp1p_pos)
  have hsimp : p * (1 - p) * ((d ^ 2 : ℝ) / (p * (1 - p))) = (d ^ 2 : ℝ) :=
    mul_div_cancel₀ _ (ne_of_gt hp1p_pos)
  calc (d ^ 2 : ℝ) = p * (1 - p) * ((d ^ 2 : ℝ) / (p * (1 - p))) := hsimp.symm
    _ ≤ p * (1 - p) * n := hmul

lemma p1p_ge_p_div_two_of_le_half {p : ℝ} (hp_pos : 0 < p) (hp_le_half : p ≤ (1 / 2 : ℝ)) :
    p / 2 ≤ p * (1 - p) := by
  have h1mp : (1 / 2 : ℝ) ≤ 1 - p := by linarith
  have hp_nonneg : 0 ≤ p := le_of_lt hp_pos
  have hmul := mul_le_mul_of_nonneg_left h1mp hp_nonneg
  simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hmul

/-- For `p = r/n ∈ (0, 1)` and `n ≥ d²/(p(1-p))`, `d² ≤ (1-p) r`, since
`d² ≤ p(1-p) n = (1-p) r`. -/
lemma sq_le_one_sub_p_mul_r_of_hn_large {n r d : ℕ} {p : ℝ}
    (hn_pos : (0 : ℝ) < n)
    (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (hp : p = (r : ℝ) / n)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p))) :
    (d ^ 2 : ℝ) ≤ (1 - p) * r := by
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have hp1p_pos : 0 < p * (1 - p) := mul_pos hp_pos (sub_pos.mpr hp_lt_one)
  have hd2_le : (d ^ 2 : ℝ) ≤ p * (1 - p) * n :=
    sq_le_mul_p1p_n_of_hn_large (n := n) (d := d) hp1p_pos hn_large
  have hpn : p * n = r := by rw [hp]; field_simp [hn_ne]
  calc (d ^ 2 : ℝ) ≤ p * (1 - p) * n := hd2_le
    _ = (1 - p) * (p * n) := by ring
    _ = (1 - p) * r := by rw [hpn]

/-! ## The bound `d ≤ ℓ` from p-likeness and `hn_large` -/

/-- For `p = r/n` and `ℓ` p-like, `r - √r ≤ ℓ`. -/
lemma lower_bound_ℓ_real_of_plike {n r ℓ : ℕ} {p : ℝ}
    (hn_pos : (0 : ℝ) < n)
    (hp : p = (r : ℝ) / n)
    (hplike : isPLikeSlice n ℓ p) :
    (r : ℝ) - Real.sqrt r ≤ (ℓ : ℝ) := by
  -- `|ℓ - r| ≤ √(p(1-p)n) ≤ √r`.
  have habs :
      |(ℓ : ℝ) - p * n| ≤ Real.sqrt (p * (1 - p) * n) :=
    abs_sub_mul_n_le_sqrt_mul_n_of_isPLikeSlice (n := n) (ℓ := ℓ) (p := p) hn_pos hplike
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have hp_mul : p * n = (r : ℝ) := by
    simp [hp, div_eq_mul_inv, hn_ne]
  have habs' : |(ℓ : ℝ) - (r : ℝ)| ≤ Real.sqrt (p * (1 - p) * n) := by
    simpa [hp_mul, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using habs
  -- `p(1-p)n = r - pr ≤ r`, using `p = r/n ≥ 0`.
  have hsqrt_le : Real.sqrt (p * (1 - p) * n) ≤ Real.sqrt r := by
    have : p * (1 - p) * n ≤ r := by
      nlinarith [hn_pos]
    exact Real.sqrt_le_sqrt this
  have habs'' : |(ℓ : ℝ) - (r : ℝ)| ≤ Real.sqrt r := le_trans habs' hsqrt_le
  have := le_sub_of_abs_sub_le (a := (ℓ : ℝ)) (b := (r : ℝ)) (ε := Real.sqrt r) habs''
  simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using this

/-- For `p = r/n ∈ (0, 1/2]`, `n ≥ d²/(p(1-p))` and a p-like `ℓ > 0`, `d ≤ ℓ`. -/
lemma d_le_ℓ_of_large_and_plike {n r ℓ d : ℕ} {p : ℝ}
    (hn_pos : (0 : ℝ) < n)
    (hp_pos : 0 < p) (hp_le_half : p ≤ (1 / 2 : ℝ))
    (hp : p = (r : ℝ) / n)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p)))
    (hplike : isPLikeSlice n ℓ p)
    (hℓ_pos : 0 < ℓ) :
    d ≤ ℓ := by
  -- From `hn_large`, `d ≤ √((1-p) r)`; from p-likeness, `r - √r ≤ ℓ`; and
  -- `√((1-p) r) ≤ r - √r` once `r ≥ 4`, which holds when `d ≥ 2`.
  classical
  by_cases hd0 : d = 0
  · subst hd0; exact Nat.zero_le _
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
  by_cases hd1 : d = 1
  · subst hd1; omega
  have hd_ge2 : 2 ≤ d := by omega
  have hp_lt_one : p < 1 := lt_of_le_of_lt hp_le_half (by norm_num)
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp_lt_one
  have hd2_le : (d ^ 2 : ℝ) ≤ (1 - p) * r :=
    sq_le_one_sub_p_mul_r_of_hn_large hn_pos hp_pos hp_lt_one hp hn_large
  have hℓ_lb : (r : ℝ) - Real.sqrt r ≤ (ℓ : ℝ) :=
    lower_bound_ℓ_real_of_plike hn_pos hp hplike
  -- `d ≥ 2` and `d² ≤ (1-p) r` give `(1-p) r ≥ 4`, so `r ≥ 4`.
  have h1p_le_one : 1 - p ≤ 1 := by linarith
  have h4_le : (4 : ℝ) ≤ (1 - p) * r := by
    have hd2_ge4 : (4 : ℝ) ≤ d ^ 2 := by
      have : (2 : ℕ) ^ 2 ≤ d ^ 2 := Nat.pow_le_pow_left hd_ge2 2
      exact_mod_cast this
    exact le_trans hd2_ge4 hd2_le
  have hr_ge4 : (4 : ℝ) ≤ r := by
    have h4_le' : (4 : ℝ) ≤ r * (1 - p) := by rw [mul_comm]; exact h4_le
    calc (4 : ℝ) = 4 / 1 := by ring
      _ ≤ 4 / (1 - p) := by apply div_le_div_of_nonneg_left (by norm_num) h1p_pos h1p_le_one
      _ ≤ r * (1 - p) / (1 - p) := by exact div_le_div_of_nonneg_right h4_le' (le_of_lt h1p_pos)
      _ = r := by field_simp [ne_of_gt h1p_pos]
  have hd_le_sqrt : (d : ℝ) ≤ Real.sqrt ((1 - p) * r) := by
    have hd_nonneg : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
    rw [← Real.sqrt_sq hd_nonneg]
    exact Real.sqrt_le_sqrt hd2_le
  -- `√((1-p) r) ≤ r - √r` for `r ≥ 4`: equivalently `(1-p) r ≤ (r - √r)² = r (r - 2√r + 1)`,
  -- i.e. `r - 2√r + p ≥ 0`, which holds since `√r ≥ 2`.
  have hsqrt_key : Real.sqrt ((1 - p) * r) ≤ (r : ℝ) - Real.sqrt r := by
    have hr_nonneg : (0 : ℝ) ≤ r := by linarith
    have hsqrt_r_nonneg : 0 ≤ Real.sqrt r := Real.sqrt_nonneg r
    have hLHS_nonneg : 0 ≤ Real.sqrt ((1 - p) * r) := Real.sqrt_nonneg _
    have hRHS_nonneg : 0 ≤ (r : ℝ) - Real.sqrt r := by
      -- `√r ≤ r` since `r ≥ 1`.
      have hr_ge1 : (1 : ℝ) ≤ r := by linarith
      have : Real.sqrt r ≤ r := by
        calc Real.sqrt r = Real.sqrt r * 1 := by ring
          _ ≤ Real.sqrt r * Real.sqrt r := by
              apply mul_le_mul_of_nonneg_left _ hsqrt_r_nonneg
              rw [← Real.sqrt_one]
              exact Real.sqrt_le_sqrt hr_ge1
          _ = r := Real.mul_self_sqrt hr_nonneg
      linarith
    have hsq_iff : Real.sqrt ((1 - p) * r) ≤ (r : ℝ) - Real.sqrt r ↔
        (1 - p) * r ≤ ((r : ℝ) - Real.sqrt r) ^ 2 := by
      constructor
      · intro h
        calc (1 - p) * r = Real.sqrt ((1 - p) * r) ^ 2 := by
              rw [Real.sq_sqrt (mul_nonneg (le_of_lt h1p_pos) hr_nonneg)]
          _ ≤ ((r : ℝ) - Real.sqrt r) ^ 2 := sq_le_sq' (by linarith) h
      · intro h
        calc Real.sqrt ((1 - p) * r) ≤ Real.sqrt (((r : ℝ) - Real.sqrt r) ^ 2) :=
              Real.sqrt_le_sqrt h
          _ = |((r : ℝ) - Real.sqrt r)| := Real.sqrt_sq_eq_abs _
          _ = (r : ℝ) - Real.sqrt r := abs_of_nonneg hRHS_nonneg
    rw [hsq_iff]
    have hsqrt_sq : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr_nonneg
    have hexpand : ((r : ℝ) - Real.sqrt r) ^ 2 = r ^ 2 - 2 * r * Real.sqrt r + r := by
      ring_nf
      rw [hsqrt_sq]
      ring
    rw [hexpand]
    have hfactor : (r : ℝ) ^ 2 - 2 * r * Real.sqrt r + r = r * (r - 2 * Real.sqrt r + 1) := by ring
    rw [hfactor]
    have hr_pos : (0 : ℝ) < r := by linarith
    have hgoal : 1 - p ≤ (r : ℝ) - 2 * Real.sqrt r + 1 := by
      have hsqrt_ge2 : Real.sqrt r ≥ 2 := by
        have h4 : Real.sqrt 4 = 2 := by norm_num
        rw [← h4]
        exact Real.sqrt_le_sqrt hr_ge4
      nlinarith [hsqrt_ge2, hr_ge4, hp_pos]
    calc (1 - p) * r ≤ ((r : ℝ) - 2 * Real.sqrt r + 1) * r :=
          mul_le_mul_of_nonneg_right hgoal (le_of_lt hr_pos)
      _ = r * (r - 2 * Real.sqrt r + 1) := by ring
  -- `d ≤ √((1-p) r) ≤ r - √r ≤ ℓ`.
  have hmain : (d : ℝ) ≤ (r : ℝ) - Real.sqrt r := le_trans hd_le_sqrt hsqrt_key
  exact_mod_cast (le_trans hmain hℓ_lb)

end Invariance.FKMW
