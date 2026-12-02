import Invariance.FKMW.Centering.Basic
import Invariance.FKMW.Regime.TauCube
import Invariance.FKMW.Regime.PLikeBounds
import Invariance.FKMW.SimilarSlices.PLikeSizeBounds
import Mathlib.Tactic
open Finset

/-!
# Bounds on the cube-influence bound `τcubeCCC2016`

`τcubeCCC2016 n p d τslice` (defined in `Invariance.FKMW.Regime.TauCube`) is an explicit affine
function of `τslice`. For `0 < p < 1` and `n ≥ d²/(p(1-p))`, this file shows `d ≤ n/2`,
`n/(n - d) ≤ 2` and `d/(n - d) ≤ 2d/n`, and concludes
`τcubeCCC2016 n p d τslice ≤ 20 τslice / (p(1-p)) + 40 (d/n) / (p(1-p))` for `τslice ≥ 0`
(`tauCubeCCC2016_le`), together with nonnegativity (`tauCubeCCC2016_nonneg_of_hn_large`).
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Boolean

lemma d_le_half_n_of_n_large
    {n d : ℕ} {p : ℝ}
    (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p))) :
    (d : ℝ) ≤ (n : ℝ) / 2 := by
  have hd_small : 2 * d ≤ n :=
    two_mul_d_le_of_n_large (n := n) (d := d) (p := p) hp_pos hp_lt_one hn_large
  have hcast : (2 : ℝ) * (d : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast hd_small
  linarith

lemma n_sub_d_ge_half_n_of_n_large
    {n d : ℕ} {p : ℝ}
    (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p))) :
    (n : ℝ) / 2 ≤ (n - d : ℝ) := by
  have hd_le_half := d_le_half_n_of_n_large (n := n) (d := d) (p := p) hp_pos hp_lt_one hn_large
  linarith

lemma n_sub_d_pos_of_n_large
    {n d : ℕ} {p : ℝ}
    (hn_pos : 0 < n)
    (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p))) :
    0 < (n - d : ℝ) := by
  have hhalf_le := n_sub_d_ge_half_n_of_n_large (n := n) (d := d) (p := p) hp_pos hp_lt_one hn_large
  have hn_half_pos : 0 < (n : ℝ) / 2 := by
    have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
    positivity
  exact lt_of_lt_of_le hn_half_pos hhalf_le

lemma n_div_n_sub_d_le_two_of_n_large
    {n d : ℕ} {p : ℝ}
    (hn_pos : 0 < n)
    (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p))) :
    (n : ℝ) / (n - d) ≤ (2 : ℝ) := by
  have hnd_pos := n_sub_d_pos_of_n_large (n := n) (d := d) (p := p) hn_pos hp_pos hp_lt_one hn_large
  have hnd_ge := n_sub_d_ge_half_n_of_n_large (n := n) (d := d) (p := p) hp_pos hp_lt_one hn_large
  have hnum_le : (n : ℝ) ≤ 2 * (n - d : ℝ) := by
    calc
      (n : ℝ) = 2 * ((n : ℝ) / 2) := by ring
      _ ≤ 2 * (n - d : ℝ) := by gcongr
  simpa using (div_le_iff₀ hnd_pos).2 hnum_le

lemma d_div_n_sub_d_le_two_mul_d_div_n_of_n_large
    {n d : ℕ} {p : ℝ}
    (hn_pos : 0 < n)
    (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p))) :
    (d : ℝ) / (n - d) ≤ 2 * ((d : ℝ) / n) := by
  have hn_div :=
    n_div_n_sub_d_le_two_of_n_large (n := n) (d := d) (p := p) hn_pos hp_pos hp_lt_one hn_large
  have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_posR
  have hnd_pos := n_sub_d_pos_of_n_large (n := n) (d := d) (p := p) hn_pos hp_pos hp_lt_one hn_large
  have hnd_ne : (n - d : ℝ) ≠ 0 := ne_of_gt hnd_pos
  have hd_nonneg : 0 ≤ (d : ℝ) := by exact_mod_cast Nat.zero_le d
  have hdn_nonneg : 0 ≤ (d : ℝ) / n := by
    exact div_nonneg hd_nonneg (le_of_lt hn_posR)
  have hfact :
      (d : ℝ) / (n - d) = ((d : ℝ) / n) * ((n : ℝ) / (n - d)) := by
    field_simp [hn_ne, hnd_ne]
  have hmul := mul_le_mul_of_nonneg_left hn_div hdn_nonneg
  simpa [hfact, mul_assoc, mul_left_comm, mul_comm, two_mul] using hmul

lemma tauCube_n_coeff_le
    {n d : ℕ} {p : ℝ}
    (hn_pos : 0 < n)
    (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p))) :
    2 * (n : ℝ) / (p * (1 - p) * (n - d)) ≤ 4 / (p * (1 - p)) := by
  have hn_div :=
    n_div_n_sub_d_le_two_of_n_large (n := n) (d := d) (p := p) hn_pos hp_pos hp_lt_one hn_large
  have hnd_pos := n_sub_d_pos_of_n_large (n := n) (d := d) (p := p) hn_pos hp_pos hp_lt_one hn_large
  have hnd_ne : (n - d : ℝ) ≠ 0 := ne_of_gt hnd_pos
  have hp1_pos : 0 < (1 - p : ℝ) := sub_pos.mpr hp_lt_one
  have hp1p_pos : 0 < p * (1 - p) := mul_pos hp_pos hp1_pos
  have hp1p_nonneg : 0 ≤ p * (1 - p) := le_of_lt hp1p_pos
  have hconst_nonneg : 0 ≤ (2 / (p * (1 - p)) : ℝ) := by
    exact div_nonneg (by norm_num) hp1p_nonneg
  have hEq :
      2 * (n : ℝ) / (p * (1 - p) * (n - d)) =
        (2 / (p * (1 - p))) * ((n : ℝ) / (n - d)) := by
    field_simp [hnd_ne]
  have hmul :
      (2 / (p * (1 - p))) * ((n : ℝ) / (n - d)) ≤ (2 / (p * (1 - p))) * (2 : ℝ) :=
    mul_le_mul_of_nonneg_left hn_div hconst_nonneg
  have h' :
      2 * (n : ℝ) / (p * (1 - p) * (n - d)) ≤ (2 / (p * (1 - p))) * (2 : ℝ) := by
    simp [hEq] at hmul ⊢
    exact hmul
  have hfinal : (2 / (p * (1 - p))) * (2 : ℝ) = (4 / (p * (1 - p)) : ℝ) := by ring
  exact le_trans h' (by simp [hfinal])

lemma tauCube_d_coeff_le
    {n d : ℕ} {p : ℝ}
    (hn_pos : 0 < n)
    (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p))) :
    2 * (d : ℝ) / (p * (1 - p) * (n - d)) ≤ (4 / (p * (1 - p))) * ((d : ℝ) / n) := by
  have hdn_le :=
    d_div_n_sub_d_le_two_mul_d_div_n_of_n_large (n := n) (d := d) (p := p) hn_pos hp_pos hp_lt_one hn_large
  have hnd_pos := n_sub_d_pos_of_n_large (n := n) (d := d) (p := p) hn_pos hp_pos hp_lt_one hn_large
  have hnd_ne : (n - d : ℝ) ≠ 0 := ne_of_gt hnd_pos
  have hp1_pos : 0 < (1 - p : ℝ) := sub_pos.mpr hp_lt_one
  have hp1p_pos : 0 < p * (1 - p) := mul_pos hp_pos hp1_pos
  have hconst_nonneg : 0 ≤ (2 / (p * (1 - p)) : ℝ) := by
    exact div_nonneg (by norm_num) (le_of_lt hp1p_pos)
  have hEq :
      2 * (d : ℝ) / (p * (1 - p) * (n - d)) =
        (2 / (p * (1 - p))) * ((d : ℝ) / (n - d)) := by
    field_simp [hnd_ne]
  have hmul :
      (2 / (p * (1 - p))) * ((d : ℝ) / (n - d)) ≤
        (2 / (p * (1 - p))) * (2 * ((d : ℝ) / n)) :=
    mul_le_mul_of_nonneg_left hdn_le hconst_nonneg
  have h' :
      2 * (d : ℝ) / (p * (1 - p) * (n - d)) ≤
        (2 / (p * (1 - p))) * (2 * ((d : ℝ) / n)) := by
    simp [hEq] at hmul ⊢
    exact hmul
  have hfinal :
      (2 / (p * (1 - p))) * (2 * ((d : ℝ) / n)) = (4 / (p * (1 - p))) * ((d : ℝ) / n) := by
    ring
  exact le_trans h' (by simp [hfinal])

lemma tauCube_tau_term_le
    {n d : ℕ} {p τslice : ℝ}
    (hn_pos : 0 < n)
    (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (hτslice_nonneg : 0 ≤ τslice)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p))) :
    ((2 * (n : ℝ) / (p * (1 - p) * (n - d))) *
          (1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n))) * τslice ≤
      (20 / (p * (1 - p))) * τslice := by
  have hbracket :
      1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n) ≤ (5 : ℝ) :=
    one_add_four_mul_d_sq_div_mul_le_five (n := n) (d := d) (p := p) hn_pos
      (BernoulliPData.of_pos_lt_one hp_pos hp_lt_one) hn_large
  have hcoeff :
      (2 * (n : ℝ) / (p * (1 - p) * (n - d))) *
          (1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n))
        ≤ (20 / (p * (1 - p))) := by
    have hcoeff_nonneg : 0 ≤ (2 * (n : ℝ) / (p * (1 - p) * (n - d)) : ℝ) := by
      have hnd_pos := n_sub_d_pos_of_n_large (n := n) (d := d) (p := p) hn_pos hp_pos hp_lt_one hn_large
      have hp1_pos : 0 < (1 - p : ℝ) := sub_pos.mpr hp_lt_one
      have hp1p_nonneg : 0 ≤ p * (1 - p) := le_of_lt (mul_pos hp_pos hp1_pos)
      positivity [hp1p_nonneg, hnd_pos.le]
    have hstep1 :
        (2 * (n : ℝ) / (p * (1 - p) * (n - d))) *
            (1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n))
          ≤ (2 * (n : ℝ) / (p * (1 - p) * (n - d))) * (5 : ℝ) :=
      mul_le_mul_of_nonneg_left hbracket hcoeff_nonneg
    have hstep2 :
        (2 * (n : ℝ) / (p * (1 - p) * (n - d))) * (5 : ℝ) ≤
          (4 / (p * (1 - p))) * (5 : ℝ) :=
      mul_le_mul_of_nonneg_right
        (tauCube_n_coeff_le (n := n) (d := d) (p := p) hn_pos hp_pos hp_lt_one hn_large)
        (by norm_num : (0 : ℝ) ≤ 5)
    have hfinal : (4 / (p * (1 - p)) : ℝ) * (5 : ℝ) = (20 / (p * (1 - p)) : ℝ) := by
      ring
    exact le_trans hstep1 (by simpa [hfinal, mul_assoc, mul_left_comm, mul_comm] using hstep2)
  exact mul_le_mul_of_nonneg_right hcoeff hτslice_nonneg

lemma bracket_twice_le_ten
    {x : ℝ}
    (hx : x ≤ 5) :
    x * 2 ≤ (10 : ℝ) := by
  linarith

lemma tauCube_degree_term_le
    {n d : ℕ} {p : ℝ}
    (hn_pos : 0 < n)
    (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p))) :
    ((2 * (d : ℝ) / (p * (1 - p) * (n - d))) *
          ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2))
      ≤ (40 / (p * (1 - p))) * ((d : ℝ) / n) := by
  have hbracket :
      1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n) ≤ (5 : ℝ) :=
    one_add_four_mul_d_sq_div_mul_le_five (n := n) (d := d) (p := p) hn_pos
      (BernoulliPData.of_pos_lt_one hp_pos hp_lt_one) hn_large
  have hbracket_twice :
      ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2 : ℝ) ≤ (10 : ℝ) := by
    simpa [plikeVarianceFactor, plikeVarianceBracket] using
      (plikeVarianceFactor_le_ten (n := n) (d := d) (p := p) hn_pos
        (BernoulliPData.of_pos_lt_one hp_pos hp_lt_one) hn_large)
  have hcoeff_nonneg : 0 ≤ (2 * (d : ℝ) / (p * (1 - p) * (n - d)) : ℝ) := by
    have hnd_pos := n_sub_d_pos_of_n_large (n := n) (d := d) (p := p) hn_pos hp_pos hp_lt_one hn_large
    have hp1_pos : 0 < (1 - p : ℝ) := sub_pos.mpr hp_lt_one
    have hp1p_nonneg : 0 ≤ p * (1 - p) := le_of_lt (mul_pos hp_pos hp1_pos)
    have hd_nonneg : 0 ≤ (d : ℝ) := by exact_mod_cast Nat.zero_le d
    positivity [hp1p_nonneg, hnd_pos.le, hd_nonneg]
  have hstep1 :
      (2 * (d : ℝ) / (p * (1 - p) * (n - d))) *
          ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2)
        ≤ (2 * (d : ℝ) / (p * (1 - p) * (n - d))) * (10 : ℝ) :=
    mul_le_mul_of_nonneg_left hbracket_twice hcoeff_nonneg
  have hstep2 :
      (2 * (d : ℝ) / (p * (1 - p) * (n - d))) * (10 : ℝ) ≤
        ((4 / (p * (1 - p))) * ((d : ℝ) / n)) * (10 : ℝ) :=
    mul_le_mul_of_nonneg_right
      (tauCube_d_coeff_le (n := n) (d := d) (p := p) hn_pos hp_pos hp_lt_one hn_large)
      (by norm_num : (0 : ℝ) ≤ 10)
  calc
    (2 * (d : ℝ) / (p * (1 - p) * (n - d))) *
        ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2)
      ≤ (2 * (d : ℝ) / (p * (1 - p) * (n - d))) * (10 : ℝ) := hstep1
    _ ≤ ((4 / (p * (1 - p))) * ((d : ℝ) / n)) * (10 : ℝ) := hstep2
    _ = (40 / (p * (1 - p))) * ((d : ℝ) / n) := by ring

/-- For `0 < p < 1`, `τslice ≥ 0` and `n ≥ d²/(p(1-p))`:
`τcubeCCC2016 n p d τslice ≤ 20 τslice / (p(1-p)) + 40 (d/n) / (p(1-p))`. -/
lemma tauCubeCCC2016_le
    {n : ℕ} {p τslice : ℝ} {d : ℕ}
    (hn_pos : 0 < n)
    (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (hτslice_nonneg : 0 ≤ τslice)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p))) :
    Invariance.FKMW.τcubeCCC2016 n p d τslice ≤
      (20 / (p * (1 - p))) * τslice + (40 / (p * (1 - p))) * ((d : ℝ) / n) := by
  have hτ :=
    tauCube_tau_term_le (n := n) (d := d) (p := p) (τslice := τslice)
      hn_pos hp_pos hp_lt_one hτslice_nonneg hn_large
  have hdn :=
    tauCube_degree_term_le (n := n) (d := d) (p := p) hn_pos hp_pos hp_lt_one hn_large
  simpa [Invariance.FKMW.τcubeCCC2016, add_assoc, add_left_comm, add_comm] using
    add_le_add hτ hdn

lemma tauCubeCCC2016_nonneg_of_hn_large
    {n : ℕ} {p τslice : ℝ} {d : ℕ}
    (hn_pos : 0 < n) (hd_pos : 0 < d)
    (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (hτslice_nonneg : 0 ≤ τslice)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p))) :
    0 ≤ Invariance.FKMW.τcubeCCC2016 n p d τslice := by
  have hp1_pos : 0 < (1 - p : ℝ) := sub_pos.mpr hp_lt_one
  have hp1p_pos : 0 < p * (1 - p) := mul_pos hp_pos hp1_pos
  have hp1p_nonneg : 0 ≤ p * (1 - p) := le_of_lt hp1p_pos
  have hd_le : 2 * d ≤ n :=
    two_mul_d_le_of_n_large (n := n) (d := d) (p := p) hp_pos hp_lt_one hn_large
  have hd_lt_two_d : d < 2 * d := by
    have hd_lt_dd : d < d + d := Nat.lt_add_of_pos_right hd_pos
    exact lt_of_lt_of_eq hd_lt_dd (two_mul d).symm
  have hd_lt_n : d < n := lt_of_lt_of_le hd_lt_two_d hd_le
  have hn_sub_d_pos : 0 < (n - d : ℝ) := by
    have hcast : (n - d : ℝ) = (n : ℝ) - (d : ℝ) := by
      simp
    have hd_lt_nR : (d : ℝ) < (n : ℝ) := by
      exact_mod_cast hd_lt_n
    have : (0 : ℝ) < (n : ℝ) - (d : ℝ) := sub_pos.mpr hd_lt_nR
    simpa [hcast] using this
  have hn_posR : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast hn_pos
  have hn_nonneg : 0 ≤ (n : ℝ) := hn_posR.le
  dsimp [Invariance.FKMW.τcubeCCC2016]
  have hA_nonneg :
      0 ≤
        (2 * (n : ℝ) / (p * (1 - p) * (n - d)) : ℝ) *
          (1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) := by
    positivity [hp1p_nonneg, hn_sub_d_pos.le, hn_nonneg]
  have hB_nonneg :
      0 ≤
        (2 * (d : ℝ) / (p * (1 - p) * (n - d)) : ℝ) *
          ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2) := by
    have hd_nonneg : 0 ≤ (d : ℝ) := by
      exact_mod_cast (Nat.zero_le d)
    positivity [hp1p_nonneg, hn_sub_d_pos.le, hn_nonneg, hd_nonneg]
  have hAτ_nonneg : 0 ≤
      ((2 * (n : ℝ) / (p * (1 - p) * (n - d))) *
            (1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n))) * τslice := by
    exact mul_nonneg hA_nonneg hτslice_nonneg
  simpa [Invariance.FKMW.τcubeCCC2016, add_assoc, add_left_comm, add_comm] using add_nonneg hAτ_nonneg hB_nonneg

end

end

end

end Invariance.FKMW
