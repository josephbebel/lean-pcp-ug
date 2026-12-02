import Slice.Harmonic.DegreeProjection
import Mathlib.Algebra.Order.Monoid.Unbundled.Pow

/-!
# Numeric side conditions for the harmonic projection

Elementary consequences of `p = r/n`, `0 < p < 1` and lower bounds on `n` of the form
`n ≥ d²/(p(1-p))` or `n ≥ d² 2^d/(p(1-p))`, used in the proof of
`harmonic_projection_approximation`: `0 < r < n`, `d² ≤ r`, `d² ≤ n - r`, `d²/n ≤ 1/2`, and
`p(1-p) ≤ 1/4`.
-/

open Finset

namespace Invariance.FKMW

open BigOperators Real

section Numeric

variable {n r d : ℕ} (p : ℝ)

lemma mul_one_sub_le_quarter (p : ℝ) : p * (1 - p) ≤ (1 / 4 : ℝ) := by
  have h : p * (1 - p) = (1 / 4 : ℝ) - (p - 1 / 2) ^ 2 := by ring
  have hsq : 0 ≤ (p - 1 / 2) ^ 2 := sq_nonneg _
  rw [h]
  exact sub_le_self _ hsq

lemma _root_.Invariance.FKMW.HarmonicProjection.hp_lt_one_of_le_half {p : ℝ} (_hp_pos : 0 < p) (hp_le_half : p ≤ (1 / 2 : ℝ)) : p < 1 :=
  lt_of_le_of_lt hp_le_half (by norm_num)

lemma hn_large_drop_pow
    (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (hn_large : (n : ℝ) ≥ (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (p * (1 - p))) :
    (n : ℝ) ≥ (d : ℝ) ^ 2 / (p * (1 - p)) := by
  have hp1p_pos : 0 < p * (1 - p) := mul_pos hp_pos (sub_pos.mpr hp_lt_one)
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ d := by
    simpa using (one_le_pow₀ (n := d) (show (1 : ℝ) ≤ 2 by norm_num))
  have hd2_nonneg : 0 ≤ (d : ℝ) ^ 2 := sq_nonneg (d : ℝ)
  have hmul : (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 * (2 : ℝ) ^ d := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      (mul_le_mul_of_nonneg_left hpow hd2_nonneg)
  have hdiv :
      (d : ℝ) ^ 2 / (p * (1 - p)) ≤ (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (p * (1 - p)) := by
    -- divide by the (positive) common denominator.
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
      (mul_le_mul_of_nonneg_right hmul (inv_nonneg.2 (le_of_lt hp1p_pos)))
  exact le_trans hdiv hn_large

lemma hd_sq_le_n_of_hn_large'
    (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (hn_large : (n : ℝ) ≥ (d : ℝ) ^ 2 / (p * (1 - p))) :
    d ^ 2 ≤ n := by
  have hp1p_pos : 0 < p * (1 - p) := mul_pos hp_pos (sub_pos.mpr hp_lt_one)
  have hp1p_le_one : p * (1 - p) ≤ (1 : ℝ) := by
    exact le_trans (mul_one_sub_le_quarter p) (by norm_num)
  have hden : (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 / (p * (1 - p)) := by
    -- `a ≤ a / q` is `a*q ≤ a` for `q>0`.
    refine (le_div_iff₀ hp1p_pos).2 ?_
    have hd2_nonneg : 0 ≤ (d : ℝ) ^ 2 := sq_nonneg (d : ℝ)
    exact mul_le_of_le_one_right hd2_nonneg hp1p_le_one
  exact_mod_cast (le_trans hden hn_large)

lemma hr_pos_of_hp_pos (hn : 0 < n) (hp : p = r / n) (hp_pos : 0 < p) : 0 < r := by
  have hn_posR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ne0 : (n : ℝ) ≠ 0 := ne_of_gt hn_posR
  have hr_eq : (r : ℝ) = p * n := by
    have : p * (n : ℝ) = (r : ℝ) := by
      -- `p = r/n` so `p*n = r`.
      rw [hp]
      field_simp [hn_ne0]
    exact this.symm
  have hr_posR : (0 : ℝ) < (r : ℝ) := by
    rw [hr_eq]
    exact mul_pos hp_pos hn_posR
  exact Nat.cast_pos.mp hr_posR

lemma hr_lt_n_of_hp_lt_one (hn : 0 < n) (hp : p = r / n) (hp_lt_one : p < 1) : r < n := by
  have hn_posR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have : (r : ℝ) / n < 1 := by simpa [hp] using hp_lt_one
  have : (r : ℝ) < (n : ℝ) := (div_lt_one hn_posR).1 this
  exact_mod_cast this

lemma hd_sq_le_r_of_hn_large'
    (hn : 0 < n) (hp : p = r / n) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (hn_large : (n : ℝ) ≥ (d : ℝ) ^ 2 / (p * (1 - p))) :
    d ^ 2 ≤ r := by
  have hn_posR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ne0 : (n : ℝ) ≠ 0 := ne_of_gt hn_posR
  have hr_eq : (r : ℝ) = p * n := by
    have : p * (n : ℝ) = (r : ℝ) := by
      rw [hp]
      field_simp [hn_ne0]
    exact this.symm
  have h1p_pos : 0 < (1 - p) := sub_pos.mpr hp_lt_one
  have h1p_le_one : (1 - p) ≤ (1 : ℝ) := sub_le_self _ hp_pos.le
  -- Multiply `n ≥ d^2/(p(1-p))` by `p`.
  have hmul : p * ((d : ℝ) ^ 2 / (p * (1 - p))) ≤ p * n :=
    mul_le_mul_of_nonneg_left hn_large (le_of_lt hp_pos)
  have hmul' : (d : ℝ) ^ 2 / (1 - p) ≤ p * n := by
    have : p * ((d : ℝ) ^ 2 / (p * (1 - p))) = (d : ℝ) ^ 2 / (1 - p) := by
      field_simp [hp_pos.ne']
    simpa [this] using hmul
  have hscale : (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 / (1 - p) := by
    refine (le_div_iff₀ h1p_pos).2 ?_
    have hd2_nonneg : 0 ≤ (d : ℝ) ^ 2 := sq_nonneg (d : ℝ)
    exact mul_le_of_le_one_right hd2_nonneg h1p_le_one
  have : (d : ℝ) ^ 2 ≤ (r : ℝ) := by
    exact le_trans hscale (by simpa [hr_eq] using hmul')
  exact_mod_cast this

lemma hd_sq_le_n_sub_r_of_hn_large'
    (hn : 0 < n) (hp : p = r / n) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (hn_large : (n : ℝ) ≥ (d : ℝ) ^ 2 / (p * (1 - p))) :
    d ^ 2 ≤ n - r := by
  have hn_posR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ne0 : (n : ℝ) ≠ 0 := ne_of_gt hn_posR
  have hr_eq : (r : ℝ) = p * n := by
    have : p * (n : ℝ) = (r : ℝ) := by
      rw [hp]
      field_simp [hn_ne0]
    exact this.symm
  have h1p_pos : 0 < (1 - p) := sub_pos.mpr hp_lt_one
  have hp_le_one : p ≤ (1 : ℝ) := le_of_lt hp_lt_one
  -- Multiply by `1 - p` and simplify.
  have hmul : (1 - p) * ((d : ℝ) ^ 2 / (p * (1 - p))) ≤ (1 - p) * n :=
    mul_le_mul_of_nonneg_left hn_large (sub_nonneg.mpr hp_lt_one.le)
  have hmul' : (d : ℝ) ^ 2 / p ≤ (1 - p) * n := by
    have : (1 - p) * ((d : ℝ) ^ 2 / (p * (1 - p))) = (d : ℝ) ^ 2 / p := by
      field_simp [h1p_pos.ne']
    simpa [this] using hmul
  have hscale : (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 / p := by
    refine (le_div_iff₀ hp_pos).2 ?_
    have hd2_nonneg : 0 ≤ (d : ℝ) ^ 2 := sq_nonneg (d : ℝ)
    exact mul_le_of_le_one_right hd2_nonneg hp_le_one
  -- Relate `(1-p)*n` to `n-r` via `r = p*n`.
  have hnr_eq : ((n - r : ℕ) : ℝ) = (1 - p) * n := by
    have hr_lt : r < n := hr_lt_n_of_hp_lt_one (n := n) (r := r) (p := p) hn hp hp_lt_one
    have hcast : ((n - r : ℕ) : ℝ) = (n : ℝ) - (r : ℝ) := Nat.cast_sub (le_of_lt hr_lt)
    calc
      ((n - r : ℕ) : ℝ) = (n : ℝ) - (r : ℝ) := hcast
      _ = (1 - p) * n := by
        -- `n - r = n - p*n = (1-p)*n`.
        calc
          (n : ℝ) - (r : ℝ) = (n : ℝ) - p * n := by simp [hr_eq]
          _ = (1 - p) * n := by ring
  have hd2_le_real : (d : ℝ) ^ 2 ≤ ((n - r : ℕ) : ℝ) := by
    exact le_trans hscale (by simpa [hnr_eq] using hmul')
  have hd2_cast : ((d ^ 2 : ℕ) : ℝ) = (d : ℝ) ^ 2 := by
    simp
  have hd2_le : ((d ^ 2 : ℕ) : ℝ) ≤ ((n - r : ℕ) : ℝ) := by
    simpa [hd2_cast] using hd2_le_real
  exact_mod_cast hd2_le

lemma hd_sq_over_n_le_half_of_hn_large
    (hn : 0 < n) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (hn_large : (n : ℝ) ≥ (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (p * (1 - p))) :
    (d : ℝ) ^ 2 / n ≤ (1 / 2 : ℝ) := by
  have hn_posR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hp1p_pos : 0 < p * (1 - p) := mul_pos hp_pos (sub_pos.mpr hp_lt_one)
  have hp1p_le : p * (1 - p) ≤ (1 / 4 : ℝ) := mul_one_sub_le_quarter p
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ d := by
    simpa using (one_le_pow₀ (n := d) (show (1 : ℝ) ≤ 2 by norm_num))
  have hinv : (4 : ℝ) ≤ (p * (1 - p))⁻¹ := by
    have : ((1 / 4 : ℝ) : ℝ)⁻¹ ≤ (p * (1 - p))⁻¹ :=
      (inv_le_inv₀ (by positivity : (0 : ℝ) < (1 / 4 : ℝ)) hp1p_pos).2 hp1p_le
    -- `((1/4)⁻¹) = 4`.
    simpa using (le_trans (by norm_num : (4 : ℝ) ≤ ((1 / 4 : ℝ) : ℝ)⁻¹) this)
  have h4d2 : (4 : ℝ) * (d : ℝ) ^ 2 ≤ n := by
    have hd2_nonneg : 0 ≤ (d : ℝ) ^ 2 := sq_nonneg (d : ℝ)
    have hstep :
        (4 : ℝ) * (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (p * (1 - p)) := by
      have hinv_pos : 0 ≤ (p * (1 - p))⁻¹ := le_of_lt (inv_pos.2 hp1p_pos)
      have hinv_le : (p * (1 - p))⁻¹ ≤ (p * (1 - p))⁻¹ * (2 : ℝ) ^ d := by
        have := mul_le_mul_of_nonneg_left hpow hinv_pos
        simpa [mul_assoc] using this
      have h4_le : (4 : ℝ) ≤ (p * (1 - p))⁻¹ * (2 : ℝ) ^ d :=
        le_trans hinv (by simpa [mul_comm, mul_left_comm, mul_assoc] using hinv_le)
      have : (4 : ℝ) * (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 * ((p * (1 - p))⁻¹ * (2 : ℝ) ^ d) := by
        have := mul_le_mul_of_nonneg_right h4_le hd2_nonneg
        simpa [mul_assoc, mul_left_comm, mul_comm] using this
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using this
    exact le_trans hstep hn_large
  have h2d2 : (2 : ℝ) * (d : ℝ) ^ 2 ≤ n := by
    have h2le4 : (2 : ℝ) ≤ 4 := by norm_num
    have hstep := mul_le_mul_of_nonneg_right h2le4 (sq_nonneg (d : ℝ))
    exact le_trans (by simpa [mul_assoc, mul_comm, mul_left_comm] using hstep) h4d2
  have : (d : ℝ) ^ 2 / n ≤ (1 / 2 : ℝ) := by
    refine (div_le_iff₀ hn_posR).2 ?_
    have hhalf : (d : ℝ) ^ 2 ≤ n / 2 := by
      refine (le_div_iff₀ (show 0 < (2 : ℝ) by norm_num)).2 ?_
      simpa [mul_assoc, mul_comm, mul_left_comm] using h2d2
    simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hhalf
  simpa using this

end Numeric

end Invariance.FKMW
