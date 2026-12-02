import Invariance.FKMW.Projection.Numeric
import Slice.Harmonic.DegreeProjection

/-!
# Uniform character invariance bound

For every `S` with `|S| ≤ d`, the `p`-biased character `ω_S` restricted to the slice and
harmonically extended differs from `ω_S` in `μ_p`-norm by at most `32 d²/(p(1-p)n)` (squared),
uniformly in `S` (`cubeCharacter_invariance_bound_of_card_le`).
-/

open Finset

namespace Invariance.FKMW

open BigOperators Real

namespace MultilinearPoly
open Boolean.MultilinearPoly Slice

section

variable {n r d : ℕ} [DecidableEq (Fin n)]

/-- Uniform form of `character_invariance_bound`: for `p = r/n ≤ 1/2`, `d ≤ min(r, n - r)` and
`n ≥ d² 2^d / (p(1-p))`, every `p`-biased character `ω_S` with `|S| ≤ d` differs from the harmonic
extension of its slice restriction by at most `32 d² / (p(1-p) n)` in squared `μ_p`-norm. -/
lemma cubeCharacter_invariance_bound_of_card_le
    (hn : 0 < n) (hrn : r ≤ n)
    (hd : d ≤ r) (hd' : d ≤ n - r)
    (p : ℝ) (hp : p = r / n) (hp_pos : 0 < p) (hp_le_half : p ≤ (1 / 2 : ℝ))
    (hn_large : (n : ℝ) ≥ (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (p * (1 - p)))
    (S : Finset (Fin n)) (hSd : S.card ≤ d) :
    let ω_S := cubeCharacter n p S
    let ω_S_slice : Slice n r → ℝ := fun T => ω_S (fun i => i ∈ T.1)
    let ω_S_harmonic := harmonicExtension (n := n) (r := r) ω_S_slice
    let errorSq :=
      Boolean.cubeL2Sq n p (fun x => ω_S x - ω_S_harmonic (fun i => if x i then 1 else 0))
    errorSq ≤ (32 : ℝ) * ((d : ℝ) ^ 2 / (p * (1 - p) * n)) := by
  intro ω_S ω_S_slice ω_S_harmonic errorSq
  classical
  -- Normalize the `DecidableEq` instance to avoid definitional equality issues in `simp`/`simpa`.
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := Subsingleton.elim _ _
  subst hinst

  have hp_lt_one : p < 1 :=
    Invariance.FKMW.HarmonicProjection.hp_lt_one_of_le_half (p := p) hp_pos hp_le_half
  have hr : 0 < r :=
    Invariance.FKMW.hr_pos_of_hp_pos (n := n) (r := r) (p := p) hn hp hp_pos
  have hr_lt_n : r < n :=
    Invariance.FKMW.hr_lt_n_of_hp_lt_one (n := n) (r := r) (p := p) hn hp hp_lt_one
  have hnr : 0 < n - r := Nat.sub_pos_of_lt hr_lt_n

  have hn_large' :
      (n : ℝ) ≥ (d : ℝ) ^ 2 / (p * (1 - p)) :=
    Invariance.FKMW.hn_large_drop_pow (n := n) (d := d) (p := p) hp_pos hp_lt_one hn_large

  have hd_sq_n : d ^ 2 ≤ n :=
    Invariance.FKMW.hd_sq_le_n_of_hn_large' (n := n) (d := d) (p := p) hp_pos hp_lt_one hn_large'
  have hd_sq_r : d ^ 2 ≤ r :=
    Invariance.FKMW.hd_sq_le_r_of_hn_large' (n := n) (r := r) (d := d) (p := p) hn hp hp_pos hp_lt_one hn_large'
  have hd_sq_nr : d ^ 2 ≤ n - r :=
    Invariance.FKMW.hd_sq_le_n_sub_r_of_hn_large' (n := n) (r := r) (d := d) (p := p) hn hp hp_pos hp_lt_one hn_large'
  have hε_small : (d : ℝ) ^ 2 / n ≤ (1 / 2 : ℝ) :=
    Invariance.FKMW.hd_sq_over_n_le_half_of_hn_large (n := n) (d := d) (p := p) hn hp_pos hp_lt_one hn_large

  -- `character_invariance_bound` at `s = |S|`, then `s² ≤ d²` since `|S| ≤ d`.
  set s : ℕ := S.card
  have hs_le_r : s ≤ r := le_trans (by simpa [s] using hSd) hd
  have hs_le_nr : s ≤ n - r := le_trans (by simpa [s] using hSd) hd'
  have hs_sq_r : s ^ 2 ≤ r := le_trans (Nat.pow_le_pow_left (by simpa [s] using hSd) 2) hd_sq_r
  have hs_sq_nr : s ^ 2 ≤ n - r := le_trans (Nat.pow_le_pow_left (by simpa [s] using hSd) 2) hd_sq_nr
  have hs_sq_n : s ^ 2 ≤ n := le_trans (Nat.pow_le_pow_left (by simpa [s] using hSd) 2) hd_sq_n

  have hs_small : (s : ℝ) ^ 2 / n ≤ (1 / 2 : ℝ) := by
    have hs2_le : (s : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 := by
      exact_mod_cast Nat.pow_le_pow_left (by simpa [s] using hSd) 2
    have hn_posR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have := div_le_div_of_nonneg_right hs2_le (le_of_lt hn_posR)
    exact le_trans this hε_small

  have hn_large_s : (n : ℝ) ≥ (s : ℝ) ^ 2 / (p * (1 - p)) := by
    have hs2_le : (s : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 := by
      exact_mod_cast Nat.pow_le_pow_left (by simpa [s] using hSd) 2
    have hp1p_pos : 0 < p * (1 - p) := mul_pos hp_pos (sub_pos.mpr hp_lt_one)
    have := div_le_div_of_nonneg_right hs2_le (le_of_lt hp1p_pos)
    exact le_trans this hn_large'

  have hbound_s :
      errorSq ≤ (32 : ℝ) * ((s : ℝ) ^ 2 / (p * (1 - p) * n)) := by
    -- `character_invariance_bound` expects `S.card = s`, i.e. `rfl`.
    simpa [s, ω_S, ω_S_slice, ω_S_harmonic, errorSq] using
      (character_invariance_bound (n := n) (r := r) (d := s)
        (hn := hn) (hrn := hrn)
        (hd := hs_le_r) (hd' := hs_le_nr)
        (hr := hr) (hnr := hnr)
        (hd_sq_r := hs_sq_r) (hd_sq_nr := hs_sq_nr) (hd_sq_n := hs_sq_n)
        (hε_small := hs_small)
        (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one)
        (hn_large := hn_large_s)
        (S := S) (hS := by simp [s]))

  -- Relax `s^2` to `d^2`.
  have hp1pnn_pos : 0 < p * (1 - p) * n := by
    have hn_posR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    exact mul_pos (mul_pos hp_pos (sub_pos.mpr hp_lt_one)) hn_posR
  have hs2_le_d2 : (s : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 := by
    exact_mod_cast Nat.pow_le_pow_left (by simpa [s] using hSd) 2
  have hscale :
      (32 : ℝ) * ((s : ℝ) ^ 2 / (p * (1 - p) * n)) ≤ (32 : ℝ) * ((d : ℝ) ^ 2 / (p * (1 - p) * n)) := by
    have :=
      div_le_div_of_nonneg_right hs2_le_d2 (le_of_lt hp1pnn_pos)
    exact mul_le_mul_of_nonneg_left this (by norm_num)
  exact le_trans hbound_s hscale

end

end MultilinearPoly

end Invariance.FKMW
