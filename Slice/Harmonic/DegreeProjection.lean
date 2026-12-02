import Boolean.Cube.BernoulliParam
import ForMathlib.Data.Nat.ChooseDescFactorial
import Slice.Harmonic.Gaussian.Measure
import Slice.Harmonic.Equivariant.Kernels
import Slice.Harmonic.Equivariant.Diagonalization
import Slice.Harmonic.Extension.Parseval
import Slice.Harmonic.Equivariant.MonomialCoeff
import Boolean.Cube.MonomialCoeff
import Slice.Harmonic.CharacterNorm.ErrorTerm
import Slice.Johnson.SpectralUtils
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Degree projections and `L²` comparability between slice and cube

This file proves the `L²` comparability of Filmus, Kindler, Mossel and Wimmer (FKMW), *Invariance
principle on the slice* (CCC 2016), Section 4, and the character-invariance estimate of their
Lemma 5.2. A function `f` on the slice of degree at most `d` and its harmonic extension under the
biased product measure `μ_p` have squared `L²` norms within a factor
`1 ± 4 d²/(p(1-p)n)` of each other.

## Main results

* `basis_norm_ratio_bound`, `harmonic_basis_norm_slice`: the slice norm of a degree-`d` harmonic
  basis vector is `(2p(1-p))^d (1 ± d²/(p(1-p)n))` (FKMW Lemma 4.2).
* `exists_gaussianMeanP_harmonicExtension_sq_eq_sum_degreeProj_l2NormSq_mul`: the second moment
  of the harmonic extension under the Gaussian measure `𝒢_p` is diagonal in the degree
  decomposition, `∑_s c_s ‖degreeProj s f‖²`.
* `harmonicExtension_norm_cube_comparable`, `harmonicExtension_norm_comparable`: the `L²`
  comparability (FKMW Lemma 4.3 and Corollary 4.4).
* `character_invariance_bound`: the cube character `ω_S` is close in `L²(μ_p)` to the harmonic
  extension of its restriction to the slice (FKMW Lemma 5.2).
-/

open Finset

set_option backward.isDefEq.respectTransparency false

namespace Slice
open Boolean ForMathlib Probability

open BigOperators Real MeasureTheory Slice.Fourier

variable {n r : ℕ}

/-! #### Elementary bounds for the basis norm ratio -/

/-- If `a ∈ [1-ε₁, 1]` and `b ∈ [1-ε₂, 1]` with `ε₁, ε₂ ≤ 1`, then `ab ≥ 1 - ε₁ - ε₂`. -/
lemma near_one_product_lower {a b ε₁ ε₂ : ℝ}
    (ha_lower : 1 - ε₁ ≤ a) (ha_upper : a ≤ 1)
    (hb_lower : 1 - ε₂ ≤ b) (hb_upper : b ≤ 1)
    (hε₁ : ε₁ ≤ 1) (hε₂ : ε₂ ≤ 1) :
    1 - ε₁ - ε₂ ≤ a * b := by
  have ha_nonneg : 0 ≤ a := by linarith
  have h1mε₂_nonneg : 0 ≤ 1 - ε₂ := by linarith
  have h1 : a * b ≥ (1 - ε₁) * (1 - ε₂) := by
    apply mul_le_mul ha_lower hb_lower h1mε₂_nonneg ha_nonneg
  have h2 : (1 - ε₁) * (1 - ε₂) = 1 - ε₁ - ε₂ + ε₁ * ε₂ := by ring
  have h3 : ε₁ * ε₂ ≥ 0 := mul_nonneg (by linarith) (by linarith)
  linarith

/-- If `a, b ∈ [1-ε, 1]`, `c ∈ [1, 1+δ]` and `ε ≤ 1/2`, then `|abc - 1| ≤ max(2ε, δ)`. -/
lemma three_factor_bound {a b c ε δ : ℝ}
    (ha_lower : 1 - ε ≤ a) (ha_upper : a ≤ 1)
    (hb_lower : 1 - ε ≤ b) (hb_upper : b ≤ 1)
    (hc_lower : 1 ≤ c) (hc_upper : c ≤ 1 + δ)
    (hε_small : ε ≤ 1/2) :
    |a * b * c - 1| ≤ max (2 * ε) δ := by
  have ha_nonneg : 0 ≤ a := by linarith
  have hb_nonneg : 0 ≤ b := by linarith
  have hc_pos : 0 < c := by linarith
  have hab_nonneg : 0 ≤ a * b := mul_nonneg ha_nonneg hb_nonneg
  have hab_le_1 : a * b ≤ 1 := by nlinarith
  -- Upper bound: abc ≤ 1 · c ≤ 1 + δ
  have h_upper : a * b * c ≤ 1 + δ := by
    calc a * b * c ≤ 1 * c := by apply mul_le_mul_of_nonneg_right hab_le_1 (le_of_lt hc_pos)
      _ = c := by ring
      _ ≤ 1 + δ := hc_upper
  -- Lower bound: abc ≥ (1-ε)(1-ε) · 1 ≥ 1 - 2ε
  have hab_lower : (1 - ε) * (1 - ε) ≤ a * b := by
    apply mul_le_mul ha_lower hb_lower (by linarith) (by linarith)
  have h_lower : 1 - 2 * ε ≤ a * b * c := by
    have h1 : (1 - ε)^2 = 1 - 2*ε + ε^2 := by ring
    have h2 : (1 - ε)^2 ≥ 1 - 2*ε := by nlinarith [sq_nonneg ε]
    have h3 : (1 - ε) * (1 - ε) = (1 - ε)^2 := by ring
    calc 1 - 2 * ε ≤ (1 - ε)^2 := h2
      _ = (1 - ε) * (1 - ε) := by ring
      _ ≤ a * b := hab_lower
      _ = a * b * 1 := by ring
      _ ≤ a * b * c := by apply mul_le_mul_of_nonneg_left hc_lower hab_nonneg
  rw [abs_le]
  constructor
  · -- Lower: abc - 1 ≥ -max(2ε, δ) ≥ -2ε
    have : a * b * c - 1 ≥ -2 * ε := by linarith
    calc -(max (2 * ε) δ) ≤ -(2 * ε) := by simp
      _ ≤ a * b * c - 1 := by linarith
  · -- Upper: abc - 1 ≤ δ ≤ max(2ε, δ)
    calc a * b * c - 1 ≤ (1 + δ) - 1 := by linarith
      _ = δ := by ring
      _ ≤ max (2 * ε) δ := le_max_right _ _

/-- `d²/r + d²/(n-r) = d²/(p(1-p)n)` when `p = r/n` and `0 < r < n`. -/
lemma error_sum_identity {n r : ℕ} (hn : 0 < n) (hr_pos : 0 < r) (hnr_pos : 0 < n - r)
    (hrn : r ≤ n) (d : ℕ) (p : ℝ) (hp : p = r / n) :
    (d : ℝ)^2 / r + (d : ℝ)^2 / (n - r) = (d : ℝ)^2 / (p * (1 - p) * n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hr_cast_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr_pos
  have hnr_cast_pos : (0 : ℝ) < (n - r : ℕ) := Nat.cast_pos.mpr hnr_pos
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have hr_ne : (r : ℝ) ≠ 0 := ne_of_gt hr_cast_pos
  have hnr_ne : ((n - r : ℕ) : ℝ) ≠ 0 := ne_of_gt hnr_cast_pos
  -- 1 - p = (n - r) / n
  have h_1mp : 1 - p = (n - r : ℕ) / n := by
    rw [hp, Nat.cast_sub hrn]
    field_simp
  -- p * (1 - p) * n = r * (n - r) / n
  have h_prod : p * (1 - p) * n = r * (n - r : ℕ) / n := by
    rw [hp]
    have h_nr_cast : ((n - r : ℕ) : ℝ) = (n : ℝ) - (r : ℝ) := Nat.cast_sub hrn
    rw [h_nr_cast]
    field_simp
  have h_prod_pos : 0 < p * (1 - p) * n := by
    rw [h_prod]
    apply div_pos
    · apply mul_pos hr_cast_pos hnr_cast_pos
    · exact hn_pos
  have h_prod_ne : p * (1 - p) * n ≠ 0 := ne_of_gt h_prod_pos
  -- LHS = d² * (1/r + 1/(n-r)) = d² * ((n-r+r)/(r(n-r))) = d² * n / (r(n-r))
  have h_lhs : (d : ℝ)^2 / r + (d : ℝ)^2 / (n - r) =
      (d : ℝ)^2 * n / (r * (n - r : ℕ)) := by
    have h_nr_cast : ((n - r : ℕ) : ℝ) = (n : ℝ) - (r : ℝ) := Nat.cast_sub hrn
    rw [h_nr_cast]
    have hnr_pos' : (0 : ℝ) < (n : ℝ) - (r : ℝ) := by rw [← h_nr_cast]; exact hnr_cast_pos
    have hnr_ne' : (n : ℝ) - (r : ℝ) ≠ 0 := ne_of_gt hnr_pos'
    field_simp
    ring
  -- RHS = d² / (r(n-r)/n) = d² * n / (r(n-r))
  have h_rhs : (d : ℝ)^2 / (p * (1 - p) * n) = (d : ℝ)^2 * n / (r * (n - r : ℕ)) := by
    rw [h_prod]
    have h_nr_cast : ((n - r : ℕ) : ℝ) = (n : ℝ) - (r : ℝ) := Nat.cast_sub hrn
    rw [h_nr_cast]
    have hnr_pos' : (0 : ℝ) < (n : ℝ) - (r : ℝ) := by rw [← h_nr_cast]; exact hnr_cast_pos
    have hnr_ne' : (n : ℝ) - (r : ℝ) ≠ 0 := ne_of_gt hnr_pos'
    field_simp
  rw [h_lhs, h_rhs]

/-- The ratio of the slice basis norm `2^d (r)_d (n-r)_d / (n)_{2d}` to the cube basis norm
`(2p(1-p))^d`, with `p = r/n`, factors as
`[(r)_d / r^d] · [(n-r)_d / (n-r)^d] · [n^{2d} / (n)_{2d}]`, where `(a)_k` is the falling
factorial. -/
lemma slice_cube_ratio_factorization {n r d : ℕ} (hn : 0 < n) (hd : 2 * d ≤ n)
    (hr : d ≤ r) (hr' : d ≤ n - r) (hrn : r ≤ n)
    (p : ℝ) (hp : p = r / n) (hpData : BernoulliPData p) :
    let slice_norm := (2 : ℝ)^d * (∏ i ∈ Finset.range d, (r - i : ℝ)) *
                      (∏ i ∈ Finset.range d, (n - r - i : ℝ)) /
                      (∏ i ∈ Finset.range (2 * d), (n - i : ℝ))
    let cube_norm := (2 * p * (1 - p))^d
    slice_norm / cube_norm =
      ((r.descFactorial d : ℝ) / (r : ℝ)^d) *
      (((n - r).descFactorial d : ℝ) / (n - r : ℝ)^d) *
      ((n : ℝ)^(2*d) / (n.descFactorial (2*d) : ℝ)) := by
  intro slice_norm cube_norm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have hr_pos : 0 < r := by
    by_contra h
    push Not at h
    have : r = 0 := Nat.le_zero.mp h
    rw [this] at hp
    simp at hp
    linarith [hpData.pos]
  have hr_cast_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr_pos
  have hr_ne : (r : ℝ) ≠ 0 := ne_of_gt hr_cast_pos
  have hnr_pos : 0 < n - r := by
    have : r < n := by
      have : (r : ℝ) / n < 1 := by
        simpa [hp] using hpData.lt_one
      have h1 : (r : ℝ) < n := by
        rw [div_lt_one hn_pos] at this
        exact this
      exact Nat.cast_lt.mp h1
    omega
  have hnr_cast_pos : (0 : ℝ) < (n - r : ℕ) := Nat.cast_pos.mpr hnr_pos
  have hnr_ne : ((n - r : ℕ) : ℝ) ≠ 0 := ne_of_gt hnr_cast_pos
  have h_r_prod : (∏ i ∈ Finset.range d, (r - i : ℝ)) = (r.descFactorial d : ℝ) :=
    prod_sub_eq_descFactorial hr
  have h_nr_prod : (∏ i ∈ Finset.range d, (n - r - i : ℝ)) = ((n - r).descFactorial d : ℝ) := by
    have : ∏ i ∈ Finset.range d, ((n - r : ℕ) - i : ℝ) = ((n - r).descFactorial d : ℝ) :=
      prod_sub_eq_descFactorial hr'
    convert this using 2 with i _
    simp only [Nat.cast_sub hrn]
  have h_n_prod : (∏ i ∈ Finset.range (2 * d), (n - i : ℝ)) = (n.descFactorial (2*d) : ℝ) :=
    prod_sub_eq_descFactorial hd
  have h_cube : cube_norm = (2 : ℝ)^d * p^d * (1 - p)^d := by
    simp only [cube_norm]
    rw [mul_pow, mul_pow]
  have h_p_pow : p^d = (r : ℝ)^d / (n : ℝ)^d := by
    rw [hp]
    rw [div_pow]
  have h_1mp : 1 - p = (n - r : ℕ) / n := by
    rw [hp]
    rw [Nat.cast_sub hrn]
    field_simp
  have h_1mp_pow : (1 - p)^d = ((n - r : ℕ) : ℝ)^d / (n : ℝ)^d := by
    rw [h_1mp, div_pow]
  have h_n2d_pos : (0 : ℝ) < (n : ℝ)^(2*d) := pow_pos hn_pos (2*d)
  have h_n2d_ne : (n : ℝ)^(2*d) ≠ 0 := ne_of_gt h_n2d_pos
  have h_desc_pos : 0 < n.descFactorial (2*d) := Nat.descFactorial_pos.mpr hd
  have h_desc_cast_pos : (0 : ℝ) < (n.descFactorial (2*d) : ℝ) := Nat.cast_pos.mpr h_desc_pos
  have h_desc_ne : (n.descFactorial (2*d) : ℝ) ≠ 0 := ne_of_gt h_desc_cast_pos
  have h_rd_pos : (0 : ℝ) < (r : ℝ)^d := pow_pos hr_cast_pos d
  have h_rd_ne : (r : ℝ)^d ≠ 0 := ne_of_gt h_rd_pos
  have h_nrd_pos : (0 : ℝ) < ((n - r : ℕ) : ℝ)^d := pow_pos hnr_cast_pos d
  have h_nrd_ne : ((n - r : ℕ) : ℝ)^d ≠ 0 := ne_of_gt h_nrd_pos
  have h_nd_pos : (0 : ℝ) < (n : ℝ)^d := pow_pos hn_pos d
  have h_nd_ne : (n : ℝ)^d ≠ 0 := ne_of_gt h_nd_pos
  have h_2d_ne : (2 : ℝ)^d ≠ 0 := pow_ne_zero d (by norm_num : (2:ℝ) ≠ 0)
  simp only [slice_norm, h_r_prod, h_nr_prod, h_n_prod]
  simp only [cube_norm, h_cube, h_p_pow, h_1mp_pow]
  have h_nr_cast : ((n - r : ℕ) : ℝ)^d = (n - r : ℝ)^d := by
    rw [Nat.cast_sub hrn]
  rw [h_nr_cast]
  field_simp
  ring

/-- The ratio of the slice norm `2^d (r)_d (n-r)_d / (n)_{2d}` of a degree-`d` harmonic basis
vector to its cube norm `(2p(1-p))^d` satisfies
`|slice_norm / cube_norm - 1| ≤ d²/(p(1-p)n)`, for `p = r/n` and `d² ≤ r`, `d² ≤ n - r`,
`(2d)² ≤ n`.

Proof: by `slice_cube_ratio_factorization` the ratio is a product of three factors,
`(r)_d / r^d ∈ [1 - d²/r, 1]`, `(n-r)_d / (n-r)^d ∈ [1 - d²/(n-r), 1]`, and
`n^{2d}/(n)_{2d} ≥ 1` with `n^{2d}/(n)_{2d} - 1 ≤ 4d²/n`. The lower bound uses
`d²/r + d²/(n-r) = d²/(p(1-p)n)` (`error_sum_identity`), the upper bound uses
`4d²/n ≤ d²/(p(1-p)n)`, which holds since `p(1-p) ≤ 1/4`.
-/
lemma basis_norm_ratio_bound {n r d : ℕ} (hn : 0 < n) (hd : 2 * d ≤ n)
    (hr : d ≤ r) (hr' : d ≤ n - r) (hrn : r ≤ n)
    (hd_sq_r : d^2 ≤ r) (hd_sq_nr : d^2 ≤ n - r) (hd_sq_n : (2*d)^2 ≤ n)
    (p : ℝ) (hp : p = r / n) (hpData : BernoulliPData p) :
    let slice_norm := (2 : ℝ)^d * (∏ i ∈ Finset.range d, (r - i : ℝ)) *
                      (∏ i ∈ Finset.range d, (n - r - i : ℝ)) /
                      (∏ i ∈ Finset.range (2 * d), (n - i : ℝ))
    let cube_norm := (2 * p * (1 - p))^d
    |slice_norm / cube_norm - 1| ≤ d^2 / (p * (1 - p) * n) := by
  intro slice_norm cube_norm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have hp_pos : 0 < p := hpData.pos
  have hp_lt_one : p < 1 := hpData.lt_one
  -- For `d = 0` both norms equal `1`.
  by_cases hd_zero : d = 0
  · subst hd_zero
    simp only [slice_norm, cube_norm] at *
    simp
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd_zero
  have hd_sq_pos : 0 < d^2 := Nat.pow_pos hd_pos
  have hr_pos : 0 < r := Nat.lt_of_lt_of_le hd_sq_pos hd_sq_r
  have hnr_pos : 0 < n - r := Nat.lt_of_lt_of_le hd_sq_pos hd_sq_nr
  have h_factor := slice_cube_ratio_factorization hn hd hr hr' hrn p hp hpData
  have h_nr_cast : ((n - r : ℕ) : ℝ) = (n : ℝ) - (r : ℝ) := Nat.cast_sub hrn
  have hr_cast_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr_pos
  have hnr_nat_pos : (0 : ℝ) < ((n - r : ℕ) : ℝ) := Nat.cast_pos.mpr hnr_pos
  -- The three factors (matching the factorization lemma output)
  let factor1 := (r.descFactorial d : ℝ) / (r : ℝ)^d
  let factor2 := ((n-r).descFactorial d : ℝ) / ((n : ℝ) - (r : ℝ))^d
  let factor3 := (n : ℝ)^(2*d) / (n.descFactorial (2*d) : ℝ)
  have h_nr_pow : ((n - r : ℕ) : ℝ)^d = ((n : ℝ) - (r : ℝ))^d := by rw [h_nr_cast]
  have h_f1_lower : 1 - (d : ℝ)^2 / r ≤ factor1 := falling_factorial_ratio_lower hr_pos hd_sq_r
  have h_f1_upper : factor1 ≤ 1 := falling_factorial_ratio_upper hr_pos hr
  have h_f1_pos : 0 < factor1 := falling_factorial_ratio_pos hr_pos hr
  have h_f2_lower : 1 - (d : ℝ)^2 / ((n : ℝ) - (r : ℝ)) ≤ factor2 := by
    have h := falling_factorial_ratio_lower hnr_pos hd_sq_nr
    simp only [h_nr_cast] at h ⊢
    exact h
  have h_f2_upper : factor2 ≤ 1 := by
    have h := falling_factorial_ratio_upper hnr_pos hr'
    simp only [h_nr_pow] at h
    exact h
  have h_f2_pos : 0 < factor2 := by
    have h := falling_factorial_ratio_pos hnr_pos hr'
    simp only [h_nr_pow] at h
    exact h
  -- Factor 3: factor3 ≥ 1 (since (n)_{2d}/n^{2d} ≤ 1)
  have h_f3_ge_1 : 1 ≤ factor3 := by
    have h_denom_pos : (0 : ℝ) < (n.descFactorial (2*d) : ℝ) :=
      (Nat.cast_pos (α := ℝ)).mpr (Nat.descFactorial_pos.mpr hd)
    rw [one_le_div h_denom_pos]
    have h := Nat.descFactorial_le_pow n (2*d)
    calc (n.descFactorial (2*d) : ℝ) ≤ ((n^(2*d) : ℕ) : ℝ) := Nat.cast_le.mpr h
      _ = (n : ℝ)^(2*d) := Nat.cast_pow n (2*d)
  have h_sum : (d : ℝ)^2 / r + (d : ℝ)^2 / ((n : ℝ) - (r : ℝ)) = (d : ℝ)^2 / (p * (1 - p) * n) := by
    have h := error_sum_identity hn hr_pos hnr_pos hrn d p hp
    exact h
  have hε1_le_1 : (d : ℝ)^2 / r ≤ 1 := by
    rw [div_le_one hr_cast_pos]
    have : (d^2 : ℕ) ≤ r := hd_sq_r
    calc (d : ℝ)^2 = ((d^2 : ℕ) : ℝ) := by simp [sq]
      _ ≤ (r : ℝ) := Nat.cast_le.mpr this
  have hε2_le_1 : (d : ℝ)^2 / ((n : ℝ) - (r : ℝ)) ≤ 1 := by
    have hnr_real_pos : (0 : ℝ) < (n : ℝ) - (r : ℝ) := by rw [← h_nr_cast]; exact hnr_nat_pos
    rw [div_le_one hnr_real_pos]
    have : (d^2 : ℕ) ≤ n - r := hd_sq_nr
    calc (d : ℝ)^2 = ((d^2 : ℕ) : ℝ) := by simp [sq]
      _ ≤ ((n - r : ℕ) : ℝ) := Nat.cast_le.mpr this
      _ = (n : ℝ) - (r : ℝ) := h_nr_cast
  -- Lower bound on factor1 * factor2 using near_one_product_lower
  have h_f12_lower : 1 - (d : ℝ)^2 / r - (d : ℝ)^2 / ((n : ℝ) - (r : ℝ)) ≤ factor1 * factor2 :=
    near_one_product_lower h_f1_lower h_f1_upper h_f2_lower h_f2_upper hε1_le_1 hε2_le_1
  have h_ratio_eq : slice_norm / cube_norm = factor1 * factor2 * factor3 := h_factor
  rw [h_ratio_eq]
  -- Lower bound on full product
  have h_prod_lower : 1 - (d : ℝ)^2 / (p * (1 - p) * n) ≤ factor1 * factor2 * factor3 := by
    have h12_lower' : 1 - (d : ℝ)^2 / (p * (1 - p) * n) ≤ factor1 * factor2 := by
      have h_eq : 1 - ((d : ℝ)^2 / r + (d : ℝ)^2 / ((n : ℝ) - (r : ℝ))) =
                  1 - (d : ℝ)^2 / r - (d : ℝ)^2 / ((n : ℝ) - (r : ℝ)) := by ring
      rw [← h_sum, h_eq]
      exact h_f12_lower
    calc 1 - (d : ℝ)^2 / (p * (1 - p) * n) ≤ factor1 * factor2 := h12_lower'
      _ = factor1 * factor2 * 1 := by ring
      _ ≤ factor1 * factor2 * factor3 := by
          apply mul_le_mul_of_nonneg_left h_f3_ge_1
          exact mul_nonneg (le_of_lt h_f1_pos) (le_of_lt h_f2_pos)
  -- Upper bound on full product
  have h_prod_upper : factor1 * factor2 * factor3 ≤ 1 + (d : ℝ)^2 / (p * (1 - p) * n) := by
    -- Since factor1, factor2 ≤ 1 and factor3 ≥ 1: factor1 * factor2 * factor3 ≤ factor3.
    have h_f12_upper : factor1 * factor2 ≤ 1 := by
      calc factor1 * factor2
        _ ≤ 1 * 1 := mul_le_mul h_f1_upper h_f2_upper (le_of_lt h_f2_pos) (by norm_num)
        _ = 1 := by ring
    have h_f3_bound : factor3 ≤ 1 + (d : ℝ)^2 / (p * (1 - p) * n) := by
      have h := inverse_falling_factorial_deviation (n := n) (d := d) hn hd_sq_n
      -- From `|factor3 - 1| ≤ 4d²/n` and `factor3 ≥ 1`, get an upper bound.
      have h' : factor3 - 1 ≤ 4 * (d : ℝ)^2 / n := by
        have hle := (abs_le.mp h).2
        simpa [abs_of_nonneg (sub_nonneg.mpr h_f3_ge_1)] using hle
      have hp1p_pos : 0 < p * (1 - p) := hpData.prod_pos
      have hp1p_le : p * (1 - p) ≤ (1 / 4 : ℝ) := by
        have hsq : 0 ≤ (p - (1 / 2 : ℝ)) ^ 2 := sq_nonneg (p - (1 / 2 : ℝ))
        nlinarith
      have h4_le : (4 : ℝ) ≤ 1 / (p * (1 - p)) := by
        -- Invert `p(1-p) ≤ 1/4`.
        have := one_div_le_one_div_of_le hp1p_pos hp1p_le
        simpa using this
      have h4mul :
          4 * (d : ℝ)^2 / n ≤ (d : ℝ)^2 / (p * (1 - p) * n) := by
        have hdn_nonneg : 0 ≤ (d : ℝ)^2 / n := by
          exact div_nonneg (sq_nonneg (d : ℝ)) (Nat.cast_nonneg n)
        have hrew :
            (d : ℝ)^2 / (p * (1 - p) * n) = (1 / (p * (1 - p))) * ((d : ℝ)^2 / n) := by
          field_simp [hn_ne, (ne_of_gt hp1p_pos)]
        have hrew' : 4 * (d : ℝ)^2 / n = (4 : ℝ) * ((d : ℝ)^2 / n) := by ring
        rw [hrew', hrew]
        exact mul_le_mul_of_nonneg_right h4_le hdn_nonneg
      have : factor3 ≤ 1 + (d : ℝ)^2 / (p * (1 - p) * n) := by linarith [h', h4mul]
      exact this
    calc factor1 * factor2 * factor3
      _ ≤ 1 * factor3 := by
            apply mul_le_mul_of_nonneg_right h_f12_upper
            exact le_of_lt (lt_of_lt_of_le zero_lt_one h_f3_ge_1)
      _ = factor3 := one_mul _
      _ ≤ 1 + (d : ℝ)^2 / (p * (1 - p) * n) := h_f3_bound
  rw [abs_le]
  constructor
  · linarith
  · linarith

/-- The norm `2^d (r)_d (n-r)_d / (n)_{2d}` of a degree-`d` vector of Filmus's harmonic basis of
the slice, written with `Nat.descFactorial`, equals the same expression written as explicit
products `∏_{i<d} (r - i)` etc. The norm formula is Theorem 4.1 of Filmus, *An orthogonal basis
for functions over a slice of the Boolean hypercube*, as cited in FKMW Lemma 4.2. -/
lemma filmus_basis_norm_formula {n r d : ℕ} (hd : 2 * d ≤ n) (hr : d ≤ r) (hr' : d ≤ n - r)
    (hrn : r ≤ n) :
    (2 : ℝ)^d * (r.descFactorial d : ℝ) * ((n - r).descFactorial d : ℝ) /
        (n.descFactorial (2 * d) : ℝ) =
    (2 : ℝ)^d * (∏ i ∈ Finset.range d, (r - i : ℝ)) *
            (∏ i ∈ Finset.range d, (n - r - i : ℝ)) /
            (∏ i ∈ Finset.range (2 * d), (n - i : ℝ)) := by
  have h_nr_cast : ((n - r : ℕ) : ℝ) = (n : ℝ) - (r : ℝ) := Nat.cast_sub hrn
  have h_mid_prod : (∏ i ∈ Finset.range d, ((n : ℝ) - r - i)) =
                    (∏ i ∈ Finset.range d, ((n - r : ℕ) - i : ℝ)) := by
    apply Finset.prod_congr rfl
    intro _ _
    rw [← h_nr_cast]
  rw [h_mid_prod, ← prod_sub_eq_descFactorial hr, ← prod_sub_eq_descFactorial hr',
      ← prod_sub_eq_descFactorial hd]

/-- **Harmonic basis norm on the slice** (FKMW Lemma 4.2).

For a degree-`d` harmonic basis vector `χ_d` under the slice measure `ν_{pn}`, `p = r/n`,
  `‖χ_d‖² = 2^d · (r)_d · (n-r)_d / (n)_{2d}`,
and this exact norm differs from `(2p(1-p))^d` by at most `d²/(p(1-p)n) · (2p(1-p))^d`, provided
`d² ≤ r`, `d² ≤ n - r` and `(2d)² ≤ n`. Here `(a)_k = a(a-1)⋯(a-k+1)` is the falling factorial. -/
lemma harmonic_basis_norm_slice {n r d : ℕ} (hn : 0 < n) (hd : 2 * d ≤ n)
    (hr : d ≤ r) (hr' : d ≤ n - r) (hrn : r ≤ n)
    (hd_sq_r : d^2 ≤ r) (hd_sq_nr : d^2 ≤ n - r) (hd_sq_n : (2*d)^2 ≤ n)
    (p : ℝ) (hp : p = r / n) (hpData : BernoulliPData p) :
    let exact_norm := (2 : ℝ)^d * (∏ i ∈ Finset.range d, (r - i)) *
                      (∏ i ∈ Finset.range d, (n - r - i)) /
                      (∏ i ∈ Finset.range (2 * d), (n - i))
    let approx_norm := (2 * p * (1 - p))^d
    |exact_norm - approx_norm| ≤ (d^2 / (p * (1 - p) * n)) * approx_norm := by
  intro exact_norm approx_norm
  have hp1p_pos : 0 < p * (1 - p) := hpData.prod_pos
  have h_approx_pos : 0 < approx_norm := pow_pos (by linarith : 0 < 2 * p * (1 - p)) d
  have h_approx_ne : approx_norm ≠ 0 := ne_of_gt h_approx_pos
  -- Rewrite `exact_norm` (casts of natural-number products) as the product of real
  -- differences used in `basis_norm_ratio_bound`.
  let slice_norm := (2 : ℝ)^d * (∏ i ∈ Finset.range d, ((r : ℝ) - i)) *
                    (∏ i ∈ Finset.range d, ((n : ℝ) - r - i)) /
                    (∏ i ∈ Finset.range (2 * d), ((n : ℝ) - i))
  have h_exact_eq : exact_norm = slice_norm := by
    simp only [exact_norm, slice_norm]
    congr 2
    · congr 1
      simp only [Nat.cast_prod]
      exact prod_nat_sub_cast_eq hr
    · simp only [Nat.cast_prod]
      exact prod_nat_sub_sub_cast_eq hrn hr'
    · simp only [Nat.cast_prod]
      exact prod_nat_sub_n_cast_eq hd
  have h_ratio := basis_norm_ratio_bound hn hd hr hr' hrn hd_sq_r hd_sq_nr hd_sq_n
                    p hp hpData
  -- Multiply the relative bound by `approx_norm`.
  rw [h_exact_eq]
  have h_key : |slice_norm - approx_norm| = |slice_norm / approx_norm - 1| * approx_norm := by
    have h1 : slice_norm / approx_norm - 1 = (slice_norm - approx_norm) / approx_norm := by
      field_simp
    rw [h1, abs_div, abs_of_pos h_approx_pos, div_mul_eq_mul_div,
        mul_div_assoc, div_self h_approx_ne, mul_one]
  rw [h_key]
  exact mul_le_mul_of_nonneg_right h_ratio (le_of_lt h_approx_pos)

/-! ### Inverse of a number close to `1` -/

open scoped Nat

lemma abs_one_div_sub_one_le_two_mul {x ε : ℝ} (hx : |x - 1| ≤ ε) (hε : ε ≤ 1 / 2) :
    |1 / x - 1| ≤ 2 * ε := by
  have hε_nonneg : 0 ≤ ε := le_trans (abs_nonneg (x - 1)) hx
  have hx_lower : 1 - ε ≤ x := by
    have := (abs_le.mp hx).1
    linarith
  have hx_ge_half : (1 / 2 : ℝ) ≤ x := by linarith [hx_lower, hε]
  have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hx_ge_half
  have h_eq : 1 / x - 1 = (1 - x) / x := by field_simp [hx_pos.ne']
  rw [h_eq, abs_div, abs_of_pos hx_pos]
  have h_num : |1 - x| ≤ ε := by
    simpa [abs_sub_comm] using hx
  calc
    |1 - x| / x ≤ ε / x := div_le_div_of_nonneg_right h_num (le_of_lt hx_pos)
    _ ≤ ε / (1 / 2) := by
          refine div_le_div_of_nonneg_left hε_nonneg (by linarith : (0 : ℝ) < 1 / 2) hx_ge_half
    _ = 2 * ε := by ring

/-! ### Degree truncation from the polynomial filtration

The Corollary 4.4 lemmas below assume `degreeProj s f = 0` for `s > d`. For functions in the
polynomial filtration `polyFilt n r d` this is automatic: higher-degree eigenspaces lie in
`polyLayer s`, which is orthogonal to `polyFilt (s-1)`, and `degreeProj s` preserves `polyFilt`.
-/

lemma degreeProj_mem_polyFilt {n r d s : ℕ}
    (hr : 0 < r) (hrn : r < n)
    (f : Slice n r → ℝ) (hf : f ∈ _root_.Slice.Fourier.polyFilt n r d) :
    degreeProj (m := n) (k := r) s f ∈ _root_.Slice.Fourier.polyFilt n r d := by
  classical
  -- `polyFilt n r d` is stable under `markovOpLinear`, hence under any polynomial in `markovOpLinear`.
  have hstable :
      _root_.Slice.Fourier.polyFilt n r d ≤ (_root_.Slice.Fourier.polyFilt n r d).comap (@markovOpLinear n r _) := by
    intro g hg
    change (@markovOpLinear n r _) g ∈ _root_.Slice.Fourier.polyFilt n r d
    exact (_root_.Slice.Fourier.markovOpLinear_map_polyFilt (m := n) (k := r) (d := d) hr hrn) g hg
  -- `degreeProj s f = aeval markovOpLinear (lagrangeProj ...) f`.
  have hmem :=
    Polynomial.aeval_apply_smul_mem_of_le_comap (q := _root_.Slice.Fourier.polyFilt n r d)
      (m := f) (p := lagrangeProj n r s) (f := @markovOpLinear n r _) hf hstable
  simpa [degreeProj] using hmem

lemma degreeProj_eq_zero_of_mem_polyFilt_of_gt {n r d s : ℕ}
    (hr : 0 < r) (hrn : r < n)
    (f : Slice n r → ℝ) (hf : f ∈ _root_.Slice.Fourier.polyFilt n r d) (hs : d < s) :
    degreeProj (m := n) (k := r) s f = 0 := by
  classical
  by_cases hs_le : s ≤ maxDeg n r
  · -- Put `degreeProj s f` in both `polyFilt (s-1)` and the orthogonal complement.
    have hs_ne0 : s ≠ 0 := by
      intro hs0
      subst hs0
      exact (Nat.not_lt_zero d) hs
    have hd_le : d ≤ s - 1 := Nat.le_pred_of_lt hs
    have hpoly0 :
        degreeProj (m := n) (k := r) s f ∈ _root_.Slice.Fourier.polyFilt n r d :=
      degreeProj_mem_polyFilt (n := n) (r := r) (d := d) (s := s) hr hrn f hf
    have hpoly :
        degreeProj (m := n) (k := r) s f ∈ _root_.Slice.Fourier.polyFilt n r (s - 1) :=
      (_root_.Slice.Fourier.polyFilt_le_of_le (m := n) (k := r) (h := hd_le)) hpoly0
    have hEdeg :
        degreeProj (m := n) (k := r) s f ∈ _root_.Slice.Fourier.Edeg n r s :=
      (degreeProj_as_projection (n := n) (r := r) (d := s) hr hrn hs_le f).1
    have hPolyLayer :
        degreeProj (m := n) (k := r) s f ∈ polyLayer n r s := by
      have hEq :
          _root_.Slice.Fourier.Edeg n r s = polyLayer n r s :=
        Edeg_eq_polyLayer n r s hr hrn hs_le
      simpa [hEq] using hEdeg
    -- Move to Euclidean space, where orthogonal complements are available.
    let e := sliceEuclideanEquiv n r
    have hpolyE :
        e (degreeProj (m := n) (k := r) s f) ∈ polyFiltEuclidean n r (s - 1) :=
      Submodule.mem_map_of_mem hpoly
    have hlayerE :
        e (degreeProj (m := n) (k := r) s f) ∈ polyLayerEuclidean n r s := by
      simpa [polyLayer, e] using hPolyLayer
    have hlayerE' :
        e (degreeProj (m := n) (k := r) s f) ∈
          polyFiltEuclidean n r s ⊓ (polyFiltEuclidean n r (s - 1))ᗮ := by
      have hEq :=
        polyLayerEuclidean_eq_inf (n := n) (m := r) (d := s) (by
          simpa using hs_ne0)
      simpa [hEq] using hlayerE
    have hortho :
        e (degreeProj (m := n) (k := r) s f) ∈
          (polyFiltEuclidean n r (s - 1))ᗮ :=
      (Submodule.mem_inf.mp hlayerE').2
    have hzeroE :
        e (degreeProj (m := n) (k := r) s f) = 0 := by
      have hbot :
          polyFiltEuclidean n r (s - 1) ⊓ (polyFiltEuclidean n r (s - 1))ᗮ =
            (⊥ : Submodule ℝ (SliceEuclidean n r)) := by
        simpa using
          (Submodule.inf_orthogonal_eq_bot (K := polyFiltEuclidean n r (s - 1)))
      have : e (degreeProj (m := n) (k := r) s f) ∈
          (⊥ : Submodule ℝ (SliceEuclidean n r)) := by
        have : e (degreeProj (m := n) (k := r) s f) ∈
            polyFiltEuclidean n r (s - 1) ⊓ (polyFiltEuclidean n r (s - 1))ᗮ :=
          ⟨hpolyE, hortho⟩
        simpa [hbot] using this
      simpa using this
    apply (sliceEuclideanEquiv n r).injective
    simpa using hzeroE
  · have hs_gt : maxDeg n r < s := Nat.lt_of_not_ge hs_le
    exact _root_.Slice.SpectralUtils.degreeProj_eq_zero_of_gt_maxDeg (n := n) (r := r) hr hrn s hs_gt f



/-! ### Diagonalization of the Gaussian quadratic form in the degree decomposition -/

/-- Step of FKMW Corollary 4.4: there are scalars `c s` such that for every `f` on the slice,
the second moment of the harmonic extension of `f` under the Gaussian measure `𝒢_p` is
`∑_{s ≤ maxDeg} c s · ‖degreeProj s f‖²`.

The quadratic form `f ↦ E_{𝒢_p}[f̃²]` is `S_n`-invariant, so the associated operator commutes
with the `S_n` action and is a combination of the degree projections
(`SnCommutant.exists_sum_smul_degreeProjOp_eq_of_isSnEquivariant`). -/
lemma exists_gaussianMeanP_harmonicExtension_sq_eq_sum_degreeProj_l2NormSq_mul {n r : ℕ}
    [Nonempty (Slice n r)]
    (hr : 0 < r) (hrn : r < n)
    (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1) :
    ∃ c : ℕ → ℝ,
      ∀ f : Slice n r → ℝ,
        gaussianMeanP n p (fun x => (harmonicExtension (n := n) (r := r) f x) ^ 2) =
          ∑ s ∈ Finset.range (maxDeg n r + 1), (c s) * l2NormSq (n := n) (m := r) (degreeProj s f) := by
  classical
  have hrn_le : r ≤ n := le_of_lt hrn

  -- Coefficient polynomial of the harmonic extension.
  let coeffPoly : (Slice n r → ℝ) → MultilinearPoly n :=
    fun g => toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) g)
  have coeffPoly_add (g₁ g₂ : Slice n r → ℝ) :
      coeffPoly (g₁ + g₂) = coeffPoly g₁ + coeffPoly g₂ := by
    have hhe :
        harmonicExtension (n := n) (r := r) (g₁ + g₂) =
          harmonicExtension (n := n) (r := r) g₁ + harmonicExtension (n := n) (r := r) g₂ := by
      simpa using harmonicExtension_add (n := n) (r := r) hrn_le g₁ g₂
    simpa [coeffPoly, hhe] using
      (toMultilinearPoly_add (n := n)
        (F := harmonicExtension (n := n) (r := r) g₁)
        (G := harmonicExtension (n := n) (r := r) g₂))
  have coeffPoly_smul (a : ℝ) (g : Slice n r → ℝ) :
      coeffPoly (a • g) = a • coeffPoly g := by
    have hhe :
        harmonicExtension (n := n) (r := r) (a • g) =
          a • harmonicExtension (n := n) (r := r) g := by
      simpa using harmonicExtension_smul (n := n) (r := r) hrn_le a g
    simpa [coeffPoly, hhe] using
      (toMultilinearPoly_smul (n := n) (c := a)
        (F := harmonicExtension (n := n) (r := r) g))

  -- Define the bilinear form by its coefficientwise expression, so that no integrability
  -- conditions arise.
  let Bfun : (Slice n r → ℝ) → (Slice n r → ℝ) → ℝ :=
    fun g h =>
      ∑ S : Finset (Fin n),
        (p * (1 - p)) ^ S.card * (coeffPoly g).coeff S * (coeffPoly h).coeff S
  have hBfun_eq_gauss (g h : Slice n r → ℝ) :
      Bfun g h =
        gaussianMeanP n p (fun x =>
          harmonicExtension (n := n) (r := r) g x *
            harmonicExtension (n := n) (r := r) h x) := by
    symm
    simpa [Bfun, coeffPoly] using
      (gaussianMeanP_harmonicExtension_mul_eq_sum_coeff_mul_weighted (n := n) (r := r)
        (f := g) (g := h) (p := p) hp_pos hp_lt_one)

  let B : (Slice n r → ℝ) →ₗ[ℝ] (Slice n r → ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ
      (fun g h => Bfun g h)
      (by
        intro g₁ g₂ h
        simp [Bfun, coeffPoly_add g₁ g₂, mul_add, add_mul, Finset.sum_add_distrib,
          mul_assoc])
      (by
        intro a g h
        simp [Bfun, coeffPoly_smul a g, Finset.mul_sum, mul_assoc, mul_left_comm])
      (by
        intro g h₁ h₂
        simp [Bfun, coeffPoly_add h₁ h₂, mul_add, Finset.sum_add_distrib, mul_assoc])
      (by
        intro a g h
        simp [Bfun, coeffPoly_smul a h, Finset.mul_sum, mul_assoc, mul_left_comm])

  -- Turn `B` into an `S_n`-equivariant operator `A` normalized for `l2Inner`.
  let A : (Slice n r → ℝ) →ₗ[ℝ] (Slice n r → ℝ) :=
    (Fintype.card (Slice n r) : ℝ) • SliceKernel.bilinOp (n := n) (r := r) B

  have hBA (g h : Slice n r → ℝ) : B g h = l2Inner (n := n) (m := r) g (A h) := by
    have hg :
        g =
          (Finset.univ.sum fun T : Slice n r =>
            g T • SliceKernel.delta (n := n) (r := r) T) := by
      simpa using (SliceKernel.sum_smul_delta_eq (n := n) (r := r) g).symm
    have hBh :
        B g h =
          (Finset.univ.sum fun T : Slice n r =>
            g T * (B (SliceKernel.delta (n := n) (r := r) T) h)) := by
      rw [hg]
      have hsum :
          B ((Finset.univ : Finset (Slice n r)).sum fun T =>
              g T • SliceKernel.delta (n := n) (r := r) T) =
            (Finset.univ : Finset (Slice n r)).sum fun T =>
              B (g T • SliceKernel.delta (n := n) (r := r) T) := by
        simp
      have hsum' := congrArg (fun L : (Slice n r → ℝ) →ₗ[ℝ] ℝ => L h) hsum
      simp [Finset.sum_apply, smul_eq_mul]
    have hcard : (Fintype.card (Slice n r) : ℝ) ≠ 0 := by
      exact_mod_cast (Fintype.card_ne_zero (α := Slice n r))
    have hl2 :
        l2Inner (n := n) (m := r) g (A h) =
          (Finset.univ.sum fun T : Slice n r =>
            g T * (B (SliceKernel.delta (n := n) (r := r) T) h)) := by
      -- Expand `l2Inner` and cancel the normalization with the scaling in `A`.
      unfold l2Inner Probability.avg
      -- `A h T = |Ω| * B(δ_T, h)`.
      have hA_apply (T : Slice n r) :
          (A h) T =
            (Fintype.card (Slice n r) : ℝ) * (B (SliceKernel.delta (n := n) (r := r) T) h) := by
        simp [A, SliceKernel.bilinOp, smul_eq_mul]
      -- Rewrite the average as a sum over the delta basis and cancel.
      calc
        (Finset.univ.sum fun T : Slice n r => g T * (A h) T) / (Fintype.card (Slice n r) : ℝ)
            =
            (Finset.univ.sum fun T : Slice n r =>
                g T * ((Fintype.card (Slice n r) : ℝ) * (B (SliceKernel.delta (n := n) (r := r) T) h)))
              / (Fintype.card (Slice n r) : ℝ) := by
              refine congrArg (fun x => x / (Fintype.card (Slice n r) : ℝ)) ?_
              refine Finset.sum_congr rfl ?_
              intro T _
              simp [hA_apply T]
        _ =
            ((Fintype.card (Slice n r) : ℝ) *
                (Finset.univ.sum fun T : Slice n r => g T * (B (SliceKernel.delta (n := n) (r := r) T) h)))
              / (Fintype.card (Slice n r) : ℝ) := by
              congr 1
              have hfactor :
                  (Finset.univ.sum fun T : Slice n r =>
                      g T * ((Fintype.card (Slice n r) : ℝ) * (B (SliceKernel.delta (n := n) (r := r) T) h))) =
                    (Finset.univ.sum fun T : Slice n r =>
                      (Fintype.card (Slice n r) : ℝ) * (g T * (B (SliceKernel.delta (n := n) (r := r) T) h))) := by
                refine Finset.sum_congr rfl ?_
                intro T _
                ac_rfl
              -- (We keep everything as `Finset.univ.sum` to avoid expensive `simp` on `Fintype` sums.)
              have hmul :
                  (Finset.univ.sum fun T : Slice n r =>
                      (Fintype.card (Slice n r) : ℝ) * (g T * (B (SliceKernel.delta (n := n) (r := r) T) h))) =
                    (Fintype.card (Slice n r) : ℝ) *
                      (Finset.univ.sum fun T : Slice n r =>
                        g T * (B (SliceKernel.delta (n := n) (r := r) T) h)) := by
                simpa using
                  (Finset.mul_sum (s := (Finset.univ : Finset (Slice n r)))
                    (f := fun T : Slice n r =>
                      g T * (B (SliceKernel.delta (n := n) (r := r) T) h))
                    (a := (Fintype.card (Slice n r) : ℝ))).symm
              exact hfactor.trans hmul
        _ =
            (Finset.univ.sum fun T : Slice n r =>
                g T * (B (SliceKernel.delta (n := n) (r := r) T) h)) := by
              exact
                (mul_div_cancel_left₀
                  (b := (Finset.univ.sum fun T : Slice n r =>
                    g T * (B (SliceKernel.delta (n := n) (r := r) T) h)))
                  (a := (Fintype.card (Slice n r) : ℝ))
                  hcard)
    rw [hl2]
    exact hBh

  -- `A` is `S_n`-equivariant since `B` is `S_n`-invariant.
  have hBsn : SliceKernel.IsSnInvariantBilin (n := n) (r := r) B := by
    intro σ g h
    have hg' : B g h =
        gaussianMeanP n p (fun x =>
          harmonicExtension (n := n) (r := r) g x *
            harmonicExtension (n := n) (r := r) h x) := by
      simpa [B, LinearMap.mk₂_apply] using (hBfun_eq_gauss g h)
    have hgσ' :
        B (SliceKernel.permActLinear (n := n) (r := r) σ g)
            (SliceKernel.permActLinear (n := n) (r := r) σ h) =
          gaussianMeanP n p (fun x =>
            harmonicExtension (n := n) (r := r) (_root_.Slice.permAct (m := n) (k := r) σ g) x *
              harmonicExtension (n := n) (r := r) (_root_.Slice.permAct (m := n) (k := r) σ h) x) := by
      have hperm_g :
          SliceKernel.permActLinear (n := n) (r := r) σ g =
            _root_.Slice.permAct (m := n) (k := r) σ g := by
        funext S
        simp [SliceKernel.permActLinear_apply]
      have hperm_h :
          SliceKernel.permActLinear (n := n) (r := r) σ h =
            _root_.Slice.permAct (m := n) (k := r) σ h := by
        funext S
        simp [SliceKernel.permActLinear_apply]
      simpa [B, LinearMap.mk₂_apply, hperm_g, hperm_h] using
        (hBfun_eq_gauss (SliceKernel.permActLinear (n := n) (r := r) σ g)
          (SliceKernel.permActLinear (n := n) (r := r) σ h))
    have hinv :=
      gaussianMeanP_harmonicExtension_mul_permAct_eq (n := n) (r := r) hrn_le (p := p) σ g h
    simpa [hgσ', hg'] using hinv

  have hA_sn :
      SliceKernel.IsSnEquivariant (n := n) (r := r) A := by
    have h0 := SliceKernel.bilinOp_isSnEquivariant (n := n) (r := r) B hBsn
    simpa [A] using
      (SnCommutant.snEquivariant_smul (n := n) (r := r) (a := (Fintype.card (Slice n r) : ℝ))
        (A := SliceKernel.bilinOp (n := n) (r := r) B) h0)

  -- Diagonalize `A` as a degree-projection sum.
  rcases SnCommutant.exists_sum_smul_degreeProjOp_eq_of_isSnEquivariant (n := n) (r := r)
      (hr := hr) (hrn := hrn) A hA_sn with ⟨cFin, hA⟩

  let c : ℕ → ℝ := fun s => if hs : s < maxDeg n r + 1 then cFin ⟨s, hs⟩ else 0

  refine ⟨c, ?_⟩
  intro f

  -- `B f f` is the Gaussian `L²` quantity.
  have hBff :
      B f f =
        gaussianMeanP n p (fun x => (harmonicExtension (n := n) (r := r) f x) ^ 2) := by
    calc
      B f f = Bfun f f := by
        simp [B, LinearMap.mk₂_apply]
      _ =
          gaussianMeanP n p (fun x =>
            harmonicExtension (n := n) (r := r) f x *
              harmonicExtension (n := n) (r := r) f x) := by
        simpa using (hBfun_eq_gauss f f)
      _ = gaussianMeanP n p (fun x => (harmonicExtension (n := n) (r := r) f x) ^ 2) := by
        congr 1
        funext x
        simp [pow_two]

  have hA_apply :
      A f =
        fun S =>
          ∑ s ∈ Finset.range (maxDeg n r + 1), (c s) * degreeProj (m := n) (k := r) s f S := by
    ext S
    have hA' :
        A = ∑ s : Fin (maxDeg n r + 1), (cFin s) • SnCommutant.degreeProjOp (n := n) (r := r) s.1 := by
      simpa using hA
    have hAf : (A f) S =
        (∑ s : Fin (maxDeg n r + 1), (cFin s) • SnCommutant.degreeProjOp (n := n) (r := r) s.1) f S := by
      simp [hA']
    have :
        (∑ s : Fin (maxDeg n r + 1),
              (cFin s) • SnCommutant.degreeProjOp (n := n) (r := r) s.1 f) S =
          ∑ s ∈ Finset.range (maxDeg n r + 1), (c s) * degreeProj (m := n) (k := r) s f S := by
      classical
      let gNat : ℕ → ℝ :=
        fun t => (c t) * degreeProj (m := n) (k := r) t f S
      have hfin :
          (∑ s : Fin (maxDeg n r + 1),
                (cFin s) • SnCommutant.degreeProjOp (n := n) (r := r) s.1 f) S =
            ∑ s : Fin (maxDeg n r + 1), gNat s.1 := by
        have hc : ∀ s : Fin (maxDeg n r + 1), c s.1 = cFin s := by
          intro s
          have hs' : (s : ℕ) < maxDeg n r + 1 := s.is_lt
          have hsle : (s : ℕ) ≤ maxDeg n r := (Nat.lt_succ_iff.mp hs')
          have hs'' : (⟨s.1, hs'⟩ : Fin (maxDeg n r + 1)) = s := by
            ext; rfl
          simp [c, hsle, hs'']
        simp [gNat, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hc]
      calc
        (∑ s : Fin (maxDeg n r + 1),
              (cFin s) • SnCommutant.degreeProjOp (n := n) (r := r) s.1 f) S
            = ∑ s : Fin (maxDeg n r + 1), gNat s.1 := hfin
        _ = ∑ t ∈ Finset.range (maxDeg n r + 1), gNat t := by
              simpa using Fin.sum_univ_eq_sum_range gNat (maxDeg n r + 1)
        _ = ∑ t ∈ Finset.range (maxDeg n r + 1), (c t) * degreeProj (m := n) (k := r) t f S := by
              rfl
    simpa [hAf] using this

  -- `gaussianMeanP (f̃²) = B f f = l2Inner f (A f)`, then diagonalize `A`.
  calc
    gaussianMeanP n p (fun x => (harmonicExtension (n := n) (r := r) f x) ^ 2)
        = B f f := by
              simpa using hBff.symm
    _ = l2Inner (n := n) (m := r) f (A f) := hBA f f
    _ = l2Inner (n := n) (m := r) f
          (fun S => ∑ s ∈ Finset.range (maxDeg n r + 1), (c s) * degreeProj (m := n) (k := r) s f S) := by
          simp [hA_apply]
    _ = ∑ s ∈ Finset.range (maxDeg n r + 1), (c s) * l2NormSq (n := n) (m := r) (degreeProj s f) := by
          simpa using
            (SnCommutant.l2Inner_degreeProjOp_sum_smul_eq (n := n) (r := r) hr hrn f c)

namespace MultilinearPoly

open scoped BigOperators

/-! ### Combinatorial reindexing of coefficient sums (for FKMW Lemma 5.4) -/

lemma sum_ite_mem_eq_card_mul {n : ℕ}
    (A : Finset (Fin n)) (c : ℝ) :
    (∑ j : Fin n, (if j ∈ A then c else 0)) = (A.card : ℝ) * c := by
  classical
  have hfilter : (Finset.univ.filter (fun j : Fin n => j ∈ A)) = A := by
    ext j
    simp
  calc
    (∑ j : Fin n, (if j ∈ A then c else 0))
        = (Finset.univ.filter (fun j : Fin n => j ∈ A)).sum (fun _ => c) := by
            simp
    _ = ((Finset.univ.filter (fun j : Fin n => j ∈ A)).card : ℝ) * c := by
            simp [Finset.sum_const, mul_comm]
    _ = (A.card : ℝ) * c := by
            simp [hfilter]

lemma sum_swapInSet_coeff_sq_eq_sum_card_coeff_sq {n : ℕ}
    (p : MultilinearPoly n) (i : Fin n) :
    (∑ S : Finset (Fin n),
        if _ : i ∈ S then
          ∑ j : Fin n, if j ∈ S then 0 else (p.coeff (insert j (S.erase i))) ^ 2
        else 0) =
      ∑ A : Finset (Fin n), if i ∈ A then 0 else (A.card : ℝ) * (p.coeff A) ^ 2 := by
  classical
  let univS : Finset (Finset (Fin n)) := Finset.univ
  let univJ : Finset (Fin n) := Finset.univ
  let univPairs : Finset ((Finset (Fin n)) × Fin n) := univS ×ˢ univJ
  let X : Finset ((Finset (Fin n)) × Fin n) :=
    univPairs.filter (fun x => i ∈ x.1 ∧ x.2 ∉ x.1)
  let Y : Finset ((Finset (Fin n)) × Fin n) :=
    univPairs.filter (fun x => i ∉ x.1 ∧ x.2 ∈ x.1)
  have hL :
      (∑ S : Finset (Fin n),
          if hi : i ∈ S then
            ∑ j : Fin n, if j ∈ S then 0 else (p.coeff (insert j (S.erase i))) ^ 2
          else 0) =
        Finset.sum X (fun x => (p.coeff (insert x.2 (x.1.erase i))) ^ 2) := by
    have mem_X_iff (x : Finset (Fin n) × Fin n) :
        x ∈ X ↔ i ∈ x.1 ∧ x.2 ∉ x.1 := by
      simp [X, univPairs, univS, univJ]
    -- Rewrite the RHS as a `Fintype`-sum with an indicator on membership in `X`.
    have hX :
        Finset.sum X (fun x => (p.coeff (insert x.2 (x.1.erase i))) ^ 2) =
          ∑ x : (Finset (Fin n) × Fin n),
            if x ∈ X then (p.coeff (insert x.2 (x.1.erase i))) ^ 2 else 0 := by
      simp
    -- Convert the LHS to a sum over pairs `(S,j)`, matching the indicator.
    have hL' :
        (∑ S : Finset (Fin n),
            if hi : i ∈ S then
              ∑ j : Fin n, if j ∈ S then 0 else (p.coeff (insert j (S.erase i))) ^ 2
            else 0) =
          ∑ x : (Finset (Fin n) × Fin n),
            if x ∈ X then (p.coeff (insert x.2 (x.1.erase i))) ^ 2 else 0 := by
      have hNested :
          (∑ S : Finset (Fin n),
              if hi : i ∈ S then
                ∑ j : Fin n, if j ∈ S then 0 else (p.coeff (insert j (S.erase i))) ^ 2
              else 0) =
            ∑ S : Finset (Fin n),
              ∑ j : Fin n,
                if i ∈ S ∧ j ∉ S then (p.coeff (insert j (S.erase i))) ^ 2 else 0 := by
        refine Fintype.sum_congr _ _ (fun S => ?_)
        by_cases hi : i ∈ S
        · simp [hi]
        · simp [hi]
      -- Replace `i ∈ S ∧ j ∉ S` by the equivalent membership test `(S,j) ∈ X`, then swap to a
      -- single sum over the product type.
      have hPred :
          (∑ S : Finset (Fin n),
              ∑ j : Fin n,
                if i ∈ S ∧ j ∉ S then (p.coeff (insert j (S.erase i))) ^ 2 else 0) =
            ∑ S : Finset (Fin n),
              ∑ j : Fin n,
                if (S, j) ∈ X then (p.coeff (insert j (S.erase i))) ^ 2 else 0 := by
        refine Fintype.sum_congr _ _ (fun S => ?_)
        refine Fintype.sum_congr _ _ (fun j => ?_)
        have : (S, j) ∈ X ↔ i ∈ S ∧ j ∉ S := by
          simpa using (mem_X_iff (S, j))
        simp [this]
      have hProd :
          (∑ S : Finset (Fin n),
              ∑ j : Fin n,
                if (S, j) ∈ X then (p.coeff (insert j (S.erase i))) ^ 2 else 0) =
            ∑ x : (Finset (Fin n) × Fin n),
              if x ∈ X then (p.coeff (insert x.2 (x.1.erase i))) ^ 2 else 0 := by
        simpa using
          (Fintype.sum_prod_type (fun x : (Finset (Fin n) × Fin n) =>
            if x ∈ X then (p.coeff (insert x.2 (x.1.erase i))) ^ 2 else 0)).symm
      exact hNested.trans (hPred.trans hProd)
    exact hL'.trans hX.symm
  have hR :
      (∑ A : Finset (Fin n), if i ∈ A then 0 else (A.card : ℝ) * (p.coeff A) ^ 2) =
        Finset.sum Y (fun x => (p.coeff x.1) ^ 2) := by
    have mem_Y_iff (x : Finset (Fin n) × Fin n) :
        x ∈ Y ↔ i ∉ x.1 ∧ x.2 ∈ x.1 := by
      simp [Y, univPairs, univS, univJ]
    -- Rewrite the RHS as a `Fintype`-sum with an indicator on membership in `Y`.
    have hY :
        Finset.sum Y (fun x => (p.coeff x.1) ^ 2) =
          ∑ x : (Finset (Fin n) × Fin n), if x ∈ Y then (p.coeff x.1) ^ 2 else 0 := by
      simp
    -- Rewrite the LHS into a sum over pairs `(A,j)` with indicator `i ∉ A ∧ j ∈ A`.
    have hA :
        (∑ A : Finset (Fin n), if i ∈ A then 0 else (A.card : ℝ) * (p.coeff A) ^ 2) =
          ∑ x : (Finset (Fin n) × Fin n), if x ∈ Y then (p.coeff x.1) ^ 2 else 0 := by
      -- Expand `A.card` as a sum over `j ∈ A`.
      have hCard :
          (∑ A : Finset (Fin n), if i ∈ A then 0 else (A.card : ℝ) * (p.coeff A) ^ 2) =
            ∑ A : Finset (Fin n),
              ∑ j : Fin n,
                if i ∉ A ∧ j ∈ A then (p.coeff A) ^ 2 else 0 := by
        refine Fintype.sum_congr _ _ (fun A => ?_)
        by_cases hi : i ∈ A
        · simp [hi]
        · have hcard :
              (A.card : ℝ) * (p.coeff A) ^ 2 =
                ∑ j : Fin n, if j ∈ A then (p.coeff A) ^ 2 else 0 := by
            simp
          simp [hi]
      -- Replace `i ∉ A ∧ j ∈ A` by the equivalent membership test `(A,j) ∈ Y`, then swap to a
      -- single sum over the product type.
      have hPred :
          (∑ A : Finset (Fin n),
              ∑ j : Fin n,
                if i ∉ A ∧ j ∈ A then (p.coeff A) ^ 2 else 0) =
            ∑ A : Finset (Fin n),
              ∑ j : Fin n,
                if (A, j) ∈ Y then (p.coeff A) ^ 2 else 0 := by
        refine Fintype.sum_congr _ _ (fun A => ?_)
        refine Fintype.sum_congr _ _ (fun j => ?_)
        have : (A, j) ∈ Y ↔ i ∉ A ∧ j ∈ A := by
          simpa using (mem_Y_iff (A, j))
        simp [this]
      have hProd :
          (∑ A : Finset (Fin n),
              ∑ j : Fin n,
                if (A, j) ∈ Y then (p.coeff A) ^ 2 else 0) =
            ∑ x : (Finset (Fin n) × Fin n),
              if x ∈ Y then (p.coeff x.1) ^ 2 else 0 := by
        simpa using
          (Fintype.sum_prod_type (fun x : (Finset (Fin n) × Fin n) =>
            if x ∈ Y then (p.coeff x.1) ^ 2 else 0)).symm
      exact hCard.trans (hPred.trans hProd)
    exact hA.trans hY.symm
  let phi : ((Finset (Fin n)) × Fin n) → ((Finset (Fin n)) × Fin n) :=
    fun x => (insert x.2 (x.1.erase i), x.2)
  let psi : ((Finset (Fin n)) × Fin n) → ((Finset (Fin n)) × Fin n) :=
    fun x => (insert i (x.1.erase x.2), x.2)
  have hBij :
      Finset.sum X (fun x => (p.coeff (insert x.2 (x.1.erase i))) ^ 2) =
        Finset.sum Y (fun x => (p.coeff x.1) ^ 2) := by
    -- Reindex admissible pairs `(S,j)` with `i∈S` and `j∉S` to `(A,j)` with `i∉A` and `j∈A`,
    -- via `A = insert j (S.erase i)`.
    refine Finset.sum_nbij' (s := X) (t := Y) (i := phi) (j := psi) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      have hx' : i ∈ x.1 ∧ x.2 ∉ x.1 := by
        simpa [X, univPairs] using (Finset.mem_filter.mp hx).2
      have hij : i ≠ x.2 := by
        intro h
        subst h
        exact hx'.2 hx'.1
      refine Finset.mem_filter.mpr ?_
      refine ⟨?_, ?_⟩
      · -- `phi x` is in the ambient product finset.
        have : phi x ∈ univPairs := by
          simp [univPairs, univS, univJ, phi]
        exact this
      · -- and it satisfies the `Y`-predicate.
        have hi_not : i ∉ insert x.2 (x.1.erase i) := by
          simp [hij]
        have hj_mem : x.2 ∈ insert x.2 (x.1.erase i) := by
          simp
        simp [phi, hi_not, hj_mem]
    · intro y hy
      have hy' : i ∉ y.1 ∧ y.2 ∈ y.1 := by
        simpa [Y, univPairs] using (Finset.mem_filter.mp hy).2
      have hij : i ≠ y.2 := by
        intro h
        subst h
        exact hy'.1 hy'.2
      refine Finset.mem_filter.mpr ?_
      refine ⟨?_, ?_⟩
      · have : psi y ∈ univPairs := by
          simp [univPairs, univS, univJ, psi]
        exact this
      · have hi_mem : i ∈ insert i (y.1.erase y.2) := by simp
        have hj_not : y.2 ∉ insert i (y.1.erase y.2) := by
          -- `y.2 ∉ y.1.erase y.2` and `y.2 ≠ i`.
          have : y.2 ≠ i := hij.symm
          simp [this]
        simp [psi, hi_mem, hj_not]
    · intro x hx
      have hx' : i ∈ x.1 ∧ x.2 ∉ x.1 := by
        simpa [X, univPairs] using (Finset.mem_filter.mp hx).2
      -- `psi (phi x) = x`
      have hx2_erase : x.2 ∉ x.1.erase i := by
        intro h
        exact hx'.2 (Finset.mem_erase.mp h).2
      ext <;> simp [phi, psi, hx2_erase, Finset.insert_erase hx'.1]
    · intro y hy
      have hy' : i ∉ y.1 ∧ y.2 ∈ y.1 := by
        simpa [Y, univPairs] using (Finset.mem_filter.mp hy).2
      -- `phi (psi y) = y`
      have hi_erase : i ∉ y.1.erase y.2 := by
        intro h
        exact hy'.1 (Finset.mem_erase.mp h).2
      ext <;> simp [phi, psi, hi_erase, Finset.insert_erase hy'.2]
    · intro x hx
      simp [phi]
  calc
    (∑ S : Finset (Fin n),
          if hi : i ∈ S then
            ∑ j : Fin n, if j ∈ S then 0 else (p.coeff (insert j (S.erase i))) ^ 2
          else 0)
        = Finset.sum X (fun x => (p.coeff (insert x.2 (x.1.erase i))) ^ 2) := hL
    _ = Finset.sum Y (fun x => (p.coeff x.1) ^ 2) := hBij
    _ = ∑ A : Finset (Fin n), if i ∈ A then 0 else (A.card : ℝ) * (p.coeff A) ^ 2 := by
          simpa using hR.symm

lemma le_add_mul_of_abs_sub_le_mul {a b ε : ℝ} (h : |a - b| ≤ ε * a) :
    b ≤ a + ε * a := by
  have h' := (abs_sub_le_iff.1 h).2
  linarith

lemma sub_mul_le_of_abs_sub_le_mul {a b ε : ℝ} (h : |a - b| ≤ ε * a) :
    a - ε * a ≤ b := by
  have h' := (abs_sub_le_iff.1 h).1
  linarith

lemma le_one_add_mul_of_abs_sub_le_mul {a b ε : ℝ} (h : |a - b| ≤ ε * a) :
    b ≤ (1 + ε) * a := by
  have h' : b ≤ a + ε * a := le_add_mul_of_abs_sub_le_mul (a := a) (b := b) (ε := ε) h
  have hmul : a + ε * a = (1 + ε) * a := by ring
  linarith

lemma one_sub_mul_le_of_abs_sub_le_mul {a b ε : ℝ} (h : |a - b| ≤ ε * a) :
    (1 - ε) * a ≤ b := by
  have h' : a - ε * a ≤ b := sub_mul_le_of_abs_sub_le_mul (a := a) (b := b) (ε := ε) h
  have hmul : a - ε * a = (1 - ε) * a := by ring
  linarith

lemma sum_card_mul_coeff_sq_le {n d : ℕ}
    (p : MultilinearPoly n)
    (hdeg : ∀ S : Finset (Fin n), d < S.card → p.coeff S = 0) :
    (∑ S : Finset (Fin n), (S.card : ℝ) * (p.coeff S) ^ 2) ≤
      (d : ℝ) * (∑ S : Finset (Fin n), (p.coeff S) ^ 2) := by
  classical
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun S _ => ?_
  by_cases hSd : d < S.card
  · have hcoeff : p.coeff S = 0 := hdeg S hSd
    simp [hcoeff]
  · have hSd' : S.card ≤ d := Nat.le_of_not_lt hSd
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg (p.coeff S))
    exact_mod_cast hSd'

lemma sum_ite_not_mem_mul_coeff_sq_le {n d : ℕ}
    (p : MultilinearPoly n) (i : Fin n)
    (hdeg : ∀ S : Finset (Fin n), d < S.card → p.coeff S = 0) :
    (∑ S : Finset (Fin n), if i ∈ S then 0 else (S.card : ℝ) * (p.coeff S) ^ 2) ≤
      (d : ℝ) * (∑ S : Finset (Fin n), (p.coeff S) ^ 2) := by
  classical
  have hle :
      (∑ S : Finset (Fin n), if i ∈ S then 0 else (S.card : ℝ) * (p.coeff S) ^ 2) ≤
        ∑ S : Finset (Fin n), (S.card : ℝ) * (p.coeff S) ^ 2 := by
    -- Termwise, `if i∈S then 0 else t ≤ t` since `t ≥ 0`.
    refine Finset.sum_le_sum fun S _ => ?_
    by_cases hiS : i ∈ S
    · simp [hiS, mul_nonneg, sq_nonneg]
    · simp [hiS]
  exact hle.trans (sum_card_mul_coeff_sq_le (n := n) (d := d) p hdeg)

end MultilinearPoly

/-! ### Summing relative error bounds -/

lemma abs_sum_sub_sum_le_of_forall_abs_sub_le_mul {ι : Type*} (s : Finset ι)
    (a b : ι → ℝ) (ε : ℝ) (hab : ∀ i ∈ s, |a i - b i| ≤ ε * a i) :
    |(Finset.sum s a) - (Finset.sum s b)| ≤ ε * (Finset.sum s a) := by
  have hsub :
      (Finset.sum s a) - (Finset.sum s b) = Finset.sum s (fun i => a i - b i) := by
    simp [Finset.sum_sub_distrib]
  rw [hsub]
  calc
    |Finset.sum s (fun i => a i - b i)| ≤ Finset.sum s (fun i => |a i - b i|) := by
      simpa using (Finset.abs_sum_le_sum_abs (s := s) (f := fun i => a i - b i))
    _ ≤ Finset.sum s (fun i => ε * a i) := by
      refine Finset.sum_le_sum ?_
      intro i hi
      exact hab i hi
    _ = ε * (Finset.sum s a) := by
      simp [Finset.mul_sum]

/-! ### `degreeProj` on Johnson eigenspaces (`Edeg`) -/

/-- If `A x = μ • x`, then `aeval A p` acts on `x` by scalar `p.eval μ`. -/
lemma aeval_apply_eq_smul_of_apply_eq_smul {R M : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M]
    (A : Module.End R M) (μ : R) (x : M) (hx : A x = μ • x) (p : Polynomial R) :
    (Polynomial.aeval A p) x = (Polynomial.eval μ p) • x := by
  classical
  -- induction on the polynomial: constants, sums, and monomials `C a * X^n`
  refine Polynomial.induction_on (motive := fun q : Polynomial R =>
      (Polynomial.aeval A q) x = (Polynomial.eval μ q) • x) p ?_ ?_ ?_
  · intro a
    simp
  · intro p q hp hq
    simp [hp, hq, add_smul]
  · intro n a hn
    -- Step from `C a * X^n` to `C a * X^(n+1)` by multiplying by `X`.
    have hmul :
        (Polynomial.C a * Polynomial.X ^ (n + 1)) =
          (Polynomial.C a * Polynomial.X ^ n) * Polynomial.X := by
      simp [pow_succ, mul_assoc]
    have hpow' : ∀ t : ℕ, (A ^ t) x = (μ ^ t) • x := by
      intro t
      induction t with
      | zero =>
          simp
      | succ t ih =>
          calc
            (A ^ (t + 1)) x = ((A ^ t) * A) x := by
              simp [pow_succ]
            _ = (A ^ t) (A x) := by
              simp
            _ = (A ^ t) (μ • x) := by
              simp [hx]
            _ = μ • (A ^ t) x := by
              simp
            _ = μ • ((μ ^ t) • x) := by
              simp [ih]
            _ = (μ * μ ^ t) • x := by
              simpa using (smul_smul μ (μ ^ t) x)
            _ = (μ ^ t * μ) • x := by
              simp [mul_comm]
            _ = (μ ^ (t + 1)) • x := by
              simp [pow_succ]
    have hpow : (A ^ n) x = (μ ^ n) • x := hpow' n
    simp [hmul, hx, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, mul_assoc, map_mul]
    rw [hpow]
    simp [smul_smul, mul_left_comm, mul_comm]

lemma degreeProj_eq_ite_of_mem_Edeg {n r s d : ℕ}
    (hr : 0 < r) (hrn : r < n) (hs : s ≤ maxDeg n r) (hd : d ≤ maxDeg n r)
    (f : Slice n r → ℝ) (hf : f ∈ _root_.Slice.Fourier.Edeg n r d) :
    degreeProj (m := n) (k := r) s f = if s = d then f else 0 := by
  have hf_eig : (@markovOpLinear n r _) f = (lambdaDeg n r d) • f := by
    simpa [_root_.Slice.Fourier.Edeg] using (Module.End.mem_eigenspace_iff.mp hf)
  have h :=
    aeval_apply_eq_smul_of_apply_eq_smul (A := (@markovOpLinear n r _)) (μ := lambdaDeg n r d)
      (x := f) hf_eig (p := lagrangeProj n r s)
  -- Evaluate the Lagrange polynomial at the eigenvalue.
  have hl : Polynomial.eval (lambdaDeg n r d) (lagrangeProj n r s) = if s = d then 1 else 0 :=
    lagrangeProj_eval n r s d hr hrn hs hd
  by_cases hsd : s = d
  · subst hsd
    simp [degreeProj, h, hl]
  · simp [degreeProj, h, hl, hsd]

lemma degreeProj_eq_self_of_mem_Edeg {n r d : ℕ}
    (hr : 0 < r) (hrn : r < n) (hd : d ≤ maxDeg n r)
    (f : Slice n r → ℝ) (hf : f ∈ _root_.Slice.Fourier.Edeg n r d) :
    degreeProj (m := n) (k := r) d f = f := by
  simpa using
    (degreeProj_eq_ite_of_mem_Edeg (n := n) (r := r) (s := d) (d := d) hr hrn hd hd f hf)

lemma degreeProj_eq_zero_of_mem_Edeg {n r s d : ℕ}
    (hr : 0 < r) (hrn : r < n) (hs : s ≤ maxDeg n r) (hd : d ≤ maxDeg n r)
    (hsd : s ≠ d) (f : Slice n r → ℝ) (hf : f ∈ _root_.Slice.Fourier.Edeg n r d) :
    degreeProj (m := n) (k := r) s f = 0 := by
  simpa [hsd] using
    (degreeProj_eq_ite_of_mem_Edeg (n := n) (r := r) (s := s) (d := d) hr hrn hs hd f hf)

/-! ### From degreewise to global bounds (FKMW Corollary 4.4) -/

/-- If `f` has no components of degree above `d` and each degree component satisfies
`|‖degreeProj s f‖² - b s| ≤ ε ‖degreeProj s f‖²`, then `|‖f‖² - ∑_s b s| ≤ ε ‖f‖²`, the sum
running over `s ≤ min d (maxDeg n r)`. This is the summation step of FKMW Corollary 4.4. -/
lemma abs_sum_degreeProj_l2NormSq_sub_sum_le_mul {n r d : ℕ}
    (hr : 0 < r) (hrn : r < n) (f : Slice n r → ℝ)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (b : ℕ → ℝ) (ε : ℝ)
    (hb :
      ∀ s ∈ Finset.range (min (d + 1) (maxDeg n r + 1)),
        |l2NormSq (degreeProj s f) - b s| ≤ ε * l2NormSq (degreeProj s f)) :
    |l2NormSq f - ∑ s ∈ Finset.range (min (d + 1) (maxDeg n r + 1)), b s| ≤ ε * l2NormSq f := by
  classical
  -- Expand `l2NormSq f` using truncated Parseval.
  have hpar :
      l2NormSq f =
        ∑ s ∈ Finset.range (min (d + 1) (maxDeg n r + 1)), l2NormSq (degreeProj s f) := by
    simpa using
      (parseval_slice_trunc_inst (n := n) (r := r) (hr := hr) (hrn := hrn) (f := f) (d := d) hdeg)
  have hsum :
      |(∑ s ∈ Finset.range (min (d + 1) (maxDeg n r + 1)), l2NormSq (degreeProj s f)) -
          ∑ s ∈ Finset.range (min (d + 1) (maxDeg n r + 1)), b s| ≤
        ε * (∑ s ∈ Finset.range (min (d + 1) (maxDeg n r + 1)), l2NormSq (degreeProj s f)) := by
    simpa [Finset.sum_sub_distrib] using
      (abs_sum_sub_sum_le_of_forall_abs_sub_le_mul
        (s := Finset.range (min (d + 1) (maxDeg n r + 1)))
        (a := fun s => l2NormSq (degreeProj s f))
        (b := b) (ε := ε) hb)
  rw [hpar]
  simpa [hpar] using hsum

/-- Aggregation step of FKMW Corollary 4.4: if `f` has no components of degree above `d` and
`|1 - c s| ≤ ε` for every `s ≤ min d (maxDeg n r)`, then
`|‖f‖² - ∑_s c s · ‖degreeProj s f‖²| ≤ ε ‖f‖²`.

It is applied with `c s` the eigenvalue of an `S_n`-invariant quadratic form on the degree-`s`
layer. -/
lemma abs_l2NormSq_sub_sum_degreeProj_l2NormSq_mul_le_mul {n r d : ℕ}
    (hr : 0 < r) (hrn : r < n) (f : Slice n r → ℝ)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (c : ℕ → ℝ) (ε : ℝ)
    (hc :
      ∀ s ∈ Finset.range (min (d + 1) (maxDeg n r + 1)),
        |1 - c s| ≤ ε) :
    |l2NormSq f -
        ∑ s ∈ Finset.range (min (d + 1) (maxDeg n r + 1)), (c s) * l2NormSq (degreeProj s f)|
      ≤ ε * l2NormSq f := by
  classical
  refine
    abs_sum_degreeProj_l2NormSq_sub_sum_le_mul (n := n) (r := r) (d := d)
      (hr := hr) (hrn := hrn) (f := f) hdeg
      (b := fun s => (c s) * l2NormSq (degreeProj s f)) (ε := ε) ?_
  intro s hs
  have hnonneg : 0 ≤ l2NormSq (degreeProj s f) := by
    unfold l2NormSq l2Inner Probability.avg
    apply div_nonneg
    · exact Finset.sum_nonneg (fun S _ => mul_self_nonneg (degreeProj s f S))
    · exact Nat.cast_nonneg _
  have hc' : |1 - c s| ≤ ε := hc s hs
  -- `|a - c*a| = |(1-c)*a| ≤ ε*a` for `a ≥ 0`.
  calc
    |l2NormSq (degreeProj s f) - (c s) * l2NormSq (degreeProj s f)|
        = |(1 - c s) * l2NormSq (degreeProj s f)| := by ring_nf
    _ = |1 - c s| * l2NormSq (degreeProj s f) := by
          simp [abs_mul, abs_of_nonneg hnonneg]
    _ ≤ ε * l2NormSq (degreeProj s f) := by
          exact mul_le_mul_of_nonneg_right hc' hnonneg

/-- Final step of FKMW Lemma 5.2: if `errorSq = 1 + ‖ω_T‖² - 2c`, `‖ω_T‖² ≤ 1 + δ/2` and
`c ≥ 1 - δ/4`, then `errorSq ≤ δ`. -/
lemma character_invariance_bound_of_cubeL2Sq_upper_and_coeff_lower
    {n : ℕ} {p : ℝ} (ωT : (Fin n → Bool) → ℝ)
    (errorSq c δ : ℝ)
    (herr : errorSq = 1 + Boolean.cubeL2Sq n p ωT - 2 * c)
    (hωT : Boolean.cubeL2Sq n p ωT ≤ 1 + δ / 2)
    (hc : 1 - δ / 4 ≤ c) :
    errorSq ≤ δ := by
  -- From `hωT`: `1 + ‖ωT‖² ≤ 2 + δ/2`.
  have h1 : (1 : ℝ) + Boolean.cubeL2Sq n p ωT ≤ 2 + δ / 2 := by
    linarith [hωT]
  -- From `hc`: `-2c ≤ -2(1 - δ/4) = -2 + δ/2`.
  have h2 : -2 * c ≤ -2 + δ / 2 := by
    nlinarith [hc]
  have : 1 + Boolean.cubeL2Sq n p ωT - 2 * c ≤ δ := by
    linarith [h1, h2]
  simpa [herr] using this

/-- Version of `character_invariance_bound_of_cubeL2Sq_upper_and_coeff_lower` with constants:
from `‖ω_T‖² ≤ 1 + Aδ` and `c ≥ 1 - Bδ`, `errorSq ≤ (A + 2B)δ`. -/
lemma character_invariance_bound_of_cubeL2Sq_upper_and_coeff_lower_const
    {n : ℕ} {p : ℝ} (ωT : (Fin n → Bool) → ℝ)
    (errorSq c δ A B : ℝ)
    (herr : errorSq = 1 + Boolean.cubeL2Sq n p ωT - 2 * c)
    (hωT : Boolean.cubeL2Sq n p ωT ≤ 1 + A * δ)
    (hc : 1 - B * δ ≤ c) :
    errorSq ≤ (A + 2 * B) * δ := by
  have h1 : (1 : ℝ) + Boolean.cubeL2Sq n p ωT ≤ 2 + A * δ := by
    linarith [hωT]
  have h2 : -2 * c ≤ -2 + 2 * B * δ := by
    nlinarith [hc]
  have : 1 + Boolean.cubeL2Sq n p ωT - 2 * c ≤ (A + 2 * B) * δ := by
    linarith [h1, h2]
  simpa [herr] using this

/-- On the slice `Slice n r` with `p = r/n`, the restriction of the cube character `ω_S` equals
`(1/√(p(1-p)))^|S|` times the centered monomial `monomial S`, the product of the centered
coordinate indicators `ψ_i = 1_{i∈T} - r/n`. In particular restricted cube characters lie in the
polynomial filtration `polyFilt`. -/
lemma cubeCharacter_restrictSlice_eq_smul_monomial {n r : ℕ}
    (p : ℝ) (hp : p = r / n) (S : Finset (Fin n)) :
    let ω_S := Boolean.MultilinearPoly.cubeCharacter n p S
    let ω_S_slice : Slice n r → ℝ := fun T => ω_S (fun i => i ∈ T.1)
    ω_S_slice =
      fun T => (1 / Real.sqrt (p * (1 - p))) ^ S.card * monomial (m := n) (k := r) S T := by
  intro ω_S ω_S_slice
  ext T
  classical
  simp only [ω_S_slice, ω_S, Boolean.MultilinearPoly.cubeCharacter, monomial]
  -- Rewrite each factor in the product using `centeredCoordIndicator` and pull out the constant `c`.
  have hfactor (i : Fin n) :
      (((if decide (i ∈ T.1) then (1 : ℝ) else 0) - p) / Real.sqrt (p * (1 - p))) =
        centeredCoordIndicator (n := n) (m := r) i T * (1 / Real.sqrt (p * (1 - p))) := by
    by_cases hi : i ∈ T.1
    · simp [centeredCoordIndicator, coordIndicator, hp, div_eq_mul_inv, hi, mul_assoc, mul_comm]
    · simp [centeredCoordIndicator, coordIndicator, hp, div_eq_mul_inv, hi, mul_assoc, mul_comm]
  have hrewrite :
      (∏ i ∈ S, (((if decide (i ∈ T.1) then (1 : ℝ) else 0) - p) / Real.sqrt (p * (1 - p)))) =
        ∏ i ∈ S, centeredCoordIndicator (n := n) (m := r) i T * (1 / Real.sqrt (p * (1 - p))) := by
    refine Finset.prod_congr rfl ?_
    intro i hi
    exact hfactor i
  -- `∏ (ψ_i · c) = (∏ ψ_i) · c^{|S|}`
  rw [hrewrite]
  have hsep :
      (∏ i ∈ S, centeredCoordIndicator (n := n) (m := r) i T * (1 / Real.sqrt (p * (1 - p)))) =
        (∏ i ∈ S, centeredCoordIndicator (n := n) (m := r) i T) *
          ((1 / Real.sqrt (p * (1 - p))) ^ S.card) := by
    calc
      (∏ i ∈ S, centeredCoordIndicator (n := n) (m := r) i T * (1 / Real.sqrt (p * (1 - p))))
          = (∏ i ∈ S, centeredCoordIndicator (n := n) (m := r) i T) *
              (∏ _i ∈ S, (1 / Real.sqrt (p * (1 - p)))) := by
              simpa using
                (Finset.prod_mul_distrib (s := S)
                  (f := fun i => centeredCoordIndicator (n := n) (m := r) i T)
                  (g := fun _i => (1 / Real.sqrt (p * (1 - p)))))
      _ = (∏ i ∈ S, centeredCoordIndicator (n := n) (m := r) i T) *
            ((1 / Real.sqrt (p * (1 - p))) ^ S.card) := by
            simp
  rw [hsep]
  exact mul_comm (∏ i ∈ S, centeredCoordIndicator (n := n) (m := r) i T)
    ((1 / Real.sqrt (p * (1 - p))) ^ S.card)

lemma monomial_mem_polyFilt_of_card_le {n r d : ℕ}
    (I : Finset (Fin n)) (hI : I.card ≤ d) :
    monomial (m := n) (k := r) I ∈ Slice.Fourier.polyFilt n r d := by
  -- `polyFilt` is the span of monomials of cardinality ≤ d.
  unfold Slice.Fourier.polyFilt
  exact Submodule.subset_span ⟨I, hI, rfl⟩

lemma cubeCharacter_slice_mem_polyFilt {n r : ℕ}
    (p : ℝ) (hp : p = r / n) (S : Finset (Fin n)) :
    let ω_S := Boolean.MultilinearPoly.cubeCharacter n p S
    let ω_S_slice : Slice n r → ℝ := fun T => ω_S (fun i => i ∈ T.1)
    ω_S_slice ∈ _root_.Slice.Fourier.polyFilt n r S.card := by
  intro ω_S ω_S_slice
  have hmono : monomial (m := n) (k := r) S ∈ _root_.Slice.Fourier.polyFilt n r S.card :=
    monomial_mem_polyFilt_of_card_le (n := n) (r := r) (d := S.card) S (le_rfl)
  have hω :
      ω_S_slice =
        fun T => (1 / Real.sqrt (p * (1 - p))) ^ S.card * monomial (m := n) (k := r) S T :=
    cubeCharacter_restrictSlice_eq_smul_monomial (n := n) (r := r) (p := p) hp S
  have :
      (fun T => (1 / Real.sqrt (p * (1 - p))) ^ S.card * monomial (m := n) (k := r) S T) ∈
        _root_.Slice.Fourier.polyFilt n r S.card := by
    have hsmul :
        ((Real.sqrt (p * (1 - p)) ^ S.card)⁻¹ • monomial (m := n) (k := r) S) =
          fun T => (Real.sqrt (p * (1 - p)) ^ S.card)⁻¹ *
            monomial (m := n) (k := r) S T := by
      funext T
      simp [Pi.smul_apply]
    simpa [hsmul] using
      (Submodule.smul_mem (_root_.Slice.Fourier.polyFilt n r S.card)
        ((Real.sqrt (p * (1 - p)) ^ S.card)⁻¹) hmono)
  simpa [hω] using this

lemma degreeProj_cubeCharacter_slice_eq_zero_of_gt {n r : ℕ}
    (hr : 0 < r) (hrn : r < n)
    (p : ℝ) (hp : p = r / n) (S : Finset (Fin n)) (s : ℕ) (hs : S.card < s) :
    let ω_S := Boolean.MultilinearPoly.cubeCharacter n p S
    let ω_S_slice : Slice n r → ℝ := fun T => ω_S (fun i => i ∈ T.1)
    degreeProj s ω_S_slice = 0 := by
  intro ω_S ω_S_slice
  have hmem : ω_S_slice ∈ _root_.Slice.Fourier.polyFilt n r S.card :=
    cubeCharacter_slice_mem_polyFilt (n := n) (r := r) (p := p) hp S
  exact
    degreeProj_eq_zero_of_mem_polyFilt_of_gt (n := n) (r := r) (hr := hr) (hrn := hrn)
      (f := ω_S_slice) (d := S.card) (s := s) hmem hs

/-- **L² norm of the harmonic extension under the product measure** (FKMW Lemma 4.3 and
Corollary 4.4).

If `f` on `Slice n r` has no components of degree above `d`, `d ≤ min(r, n-r)`
(`harmonicExtensionDegree`), `p = r/n` and `n ≥ d²/(p(1-p))`, then the squared `L²` norms of `f`
under the slice measure `ν_{pn}` and of its harmonic extension `f̃` under the biased product
measure `μ_p` satisfy `|‖f‖²_ν - ‖f̃‖²_μ| ≤ 4 d²/(p(1-p)n) · ‖f‖²_ν`. -/
lemma harmonicExtension_norm_cube_comparable {n r : ℕ}
    (f : Slice n r → ℝ)
    (d : ℕ)
    (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp : p = r / n) (hpData : BernoulliPData p)
    (hn_large : n ≥ d^2 / (p * (1 - p))) :
    let sliceL2sq := avg (fun S : Slice n r => f S ^ 2)
    let cubeL2sq := cubeL2Sq n p (fun x => harmonicExtension f (fun i => if x i then 1 else 0))
    |sliceL2sq - cubeL2sq| ≤ (4 * (d^2 / (p * (1 - p) * n))) * sliceL2sq := by
  intro sliceL2sq cubeL2sq
  -- By `exists_gaussianMeanP_harmonicExtension_sq_eq_sum_degreeProj_l2NormSq_mul`, the
  -- cube quantity is `∑_s c s * ‖degreeProj s f‖²` for scalars `c s`. Testing on
  -- `restrictSlice (chiAB A B)` with `|A| = |B| = s` identifies `c s` with the ratio of the cube
  -- and slice norms of this basis vector, which `basis_norm_ratio_bound` puts within
  -- `4 s²/(p(1-p)n)` of `1`. Summing over the degrees `s ≤ d` gives the bound.
  classical
  have hp_pos : 0 < p := hpData.pos
  have hp_lt_one : p < 1 := hpData.lt_one
  have hn_pos : 0 < n := by
    by_contra hn
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_not_gt hn)
    subst hn0
    simp [hp] at hp_pos
  have hr_pos : 0 < r := by
    by_contra hr
    have hr0 : r = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_not_gt hr)
    subst hr0
    simp [hp] at hp_pos
  have hrn : r < n := by
    by_contra hrn'
    have hnr : n ≤ r := Nat.le_of_not_gt hrn'
    have hn_posR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hp_ge_one : (1 : ℝ) ≤ p := by
      rw [hp]
      exact (one_le_div hn_posR).2 (Nat.cast_le.mpr hnr)
    exact not_lt_of_ge hp_ge_one hp_lt_one
  have hrn_le : r ≤ n := le_of_lt hrn
  have hn_posR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_posR
  have hp1p_pos : 0 < p * (1 - p) := mul_pos hp_pos (by linarith)

  have hslic : sliceL2sq = l2NormSq (n := n) (m := r) f := by
    simp [sliceL2sq, l2NormSq, l2Inner, sq]
  have hcube :
      cubeL2sq =
        gaussianMeanP n p (fun x => (harmonicExtension (n := n) (r := r) f x) ^ 2) := by
    simp [cubeL2sq,
      cubeL2Sq_harmonicExtension_sq_eq_gaussianMeanP (n := n) (r := r) (f := f) (p := p) hp_pos hp_lt_one]

  have : Nonempty (Slice n r) := ⟨⟨baseSet n r, baseSet_card n r hr_pos hrn⟩⟩

  rcases
      exists_gaussianMeanP_harmonicExtension_sq_eq_sum_degreeProj_l2NormSq_mul (n := n) (r := r)
        (hr := hr_pos) (hrn := hrn) (p := p) hp_pos hp_lt_one with
    ⟨c, hc⟩

  -- Truncate the diagonalization sum to degrees `≤ d` using `hdeg`.
  set N : ℕ := maxDeg n r + 1
  set M : ℕ := min (d + 1) N
  have hgauss_trunc :
      gaussianMeanP n p (fun x => (harmonicExtension (n := n) (r := r) f x) ^ 2) =
        ∑ s ∈ Finset.range M, (c s) * l2NormSq (n := n) (m := r) (degreeProj s f) := by
    have hgauss_full :
        gaussianMeanP n p (fun x => (harmonicExtension (n := n) (r := r) f x) ^ 2) =
          ∑ s ∈ Finset.range N, (c s) * l2NormSq (n := n) (m := r) (degreeProj s f) := by
      simpa [N] using hc f
    have hsum :
        (∑ s ∈ Finset.range N, (c s) * l2NormSq (n := n) (m := r) (degreeProj s f)) =
          ∑ s ∈ Finset.range M, (c s) * l2NormSq (n := n) (m := r) (degreeProj s f) := by
      by_cases hMN : d + 1 ≤ N
      · have hM : M = d + 1 := by simpa [M] using (min_eq_left hMN)
        have hN : N = (d + 1) + (N - (d + 1)) := (Nat.add_sub_of_le hMN).symm
        let g : ℕ → ℝ :=
          fun s => (c s) * l2NormSq (n := n) (m := r) (degreeProj s f)
        -- Decompose the sum into the first `d+1` terms and the tail.
        have hsplit := (Finset.sum_range_add (f := g) (m := N - (d + 1)) (n := d + 1))
        have htail :
            (∑ t ∈ Finset.range (N - (d + 1)), g (d + 1 + t)) = 0 := by
          classical
          refine Finset.sum_eq_zero ?_
          intro t ht
          have htd : d < d + 1 + t := by omega
          have hproj : degreeProj (d + 1 + t) f = 0 := hdeg _ htd
          -- `degreeProj (d+1+t) f = 0` so the norm term vanishes.
          dsimp [g]
          rw [hproj]
          have hnorm0 :
              l2NormSq (n := n) (m := r) (0 : Slice n r → ℝ) = 0 := by
            simp [l2NormSq, l2Inner, Probability.avg]
          simp [hnorm0]
        have :
            (∑ s ∈ Finset.range N, g s) =
              ∑ s ∈ Finset.range (d + 1), g s := by
          classical
          have hsplit' :
              (∑ s ∈ Finset.range N, g s) =
                (∑ s ∈ Finset.range (d + 1), g s) +
                  (∑ s ∈ Finset.range (N - (d + 1)), g (s + (d + 1))) := by
            have hadd : d + 1 + (N - (d + 1)) = N := Nat.add_sub_of_le hMN
            simpa [hadd, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hsplit
          have htail' :
              (∑ s ∈ Finset.range (N - (d + 1)), g (s + (d + 1))) = 0 := by
            simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using htail
          calc
            (∑ s ∈ Finset.range N, g s) =
                (∑ s ∈ Finset.range (d + 1), g s) +
                  (∑ s ∈ Finset.range (N - (d + 1)), g (s + (d + 1))) := hsplit'
            _ = ∑ s ∈ Finset.range (d + 1), g s := by simp [htail']
        simpa [g, hM] using this
      · have hM : M = N := by
          have : N ≤ d + 1 := Nat.le_of_not_ge hMN
          simpa [M] using (min_eq_right this)
        simp [hM]
    simpa [N, M] using hgauss_full.trans hsum

  -- A uniform degreewise bound on the scalars `c s` for `s ≤ d`.
  let ε0 : ℝ := d^2 / (p * (1 - p) * n)
  have abs_one_sub_inv_le_four_mul_abs_sub {x : ℝ} (hx : (1 / 4 : ℝ) ≤ x) :
      |1 - 1 / x| ≤ 4 * |x - 1| := by
    have hx_pos : 0 < x := by linarith
    have hx_ne : x ≠ 0 := ne_of_gt hx_pos
    have hx_abs : |x| = x := abs_of_pos hx_pos
    have hone_div_le : 1 / x ≤ (4 : ℝ) := by
      have hquarter_pos : (0 : ℝ) < (1 / 4 : ℝ) := by norm_num
      have := one_div_le_one_div_of_le hquarter_pos hx
      simpa [one_div] using this
    calc
      |1 - 1 / x| = |(x - 1) / x| := by
        field_simp [hx_ne]
      _ = |x - 1| / x := by
        simp [abs_div, hx_abs]
      _ = |x - 1| * (1 / x) := by
        simp [div_eq_mul_inv]
      _ ≤ |x - 1| * 4 := by
        exact mul_le_mul_of_nonneg_left hone_div_le (abs_nonneg (x - 1))
      _ = 4 * |x - 1| := by ring

  have hc_close :
      ∀ s ∈ Finset.range M, |1 - c s| ≤ 4 * ε0 := by
    intro s hs
    have hs_lt_M : s < M := Finset.mem_range.mp hs
    have hs_le_d : s ≤ d := by
      have : s < d + 1 := lt_of_lt_of_le hs_lt_M (min_le_left _ _)
      exact Nat.lt_succ_iff.mp this
    have hs_lt_N : s < N := lt_of_lt_of_le hs_lt_M (min_le_right _ _)
    have hs_le_max : s ≤ maxDeg n r := Nat.lt_succ_iff.mp (by simpa [N] using hs_lt_N)
    have hs_le_r : s ≤ r := le_trans hs_le_max (Nat.min_le_left _ _)
    have hs_le_nr : s ≤ n - r := le_trans hs_le_max (Nat.min_le_right _ _)
    have h2s_le_n : 2 * s ≤ n := by
      have : s + s ≤ r + (n - r) := Nat.add_le_add hs_le_r hs_le_nr
      simpa [two_mul, Nat.add_sub_cancel' hrn_le] using this

    -- Build a disjoint pair `A,B` of size `s` and use `chiAB A B` as a test vector.
    rcases YoungBasis.exists_disjoint_finsets_card_eq_of_two_mul_le (n := n) (s := s) h2s_le_n with
      ⟨A, B, hAB⟩
    rcases hAB with ⟨hAcard, hAB⟩
    rcases hAB with ⟨hBcard, hdisjAB⟩
    have hcardAB : A.card = B.card := by simp [hAcard, hBcard]
    have hdegAB : A.card ≤ min r (n - r) := by
      have : s ≤ min r (n - r) := le_min hs_le_r hs_le_nr
      simpa [hAcard] using this
    let g : Slice n r → ℝ := restrictSlice (n := n) (r := r) (YoungBasis.chiAB A B)

    have hg_memE : g ∈ _root_.Slice.Fourier.Edeg n r s := by
      have hharm : MultilinearPoly.harmonicOp (n := n) (YoungBasis.chiAB A B) = 0 := by
        simpa using YoungBasis.chiAB_harmonic (n := n) A B
      have hpure : MultilinearPoly.hasPureDegree (YoungBasis.chiAB A B) s := by
        simpa [hAcard] using (YoungBasis.chiAB_hasPureDegree (n := n) A B)
      have hsdeg : s ≤ min r (n - r) := le_min hs_le_r hs_le_nr
      simpa [g] using
        (YoungBasis.restrictSlice_mem_Edeg_of_harmonic_pureDegree (n := n) (r := r) (d := s)
          hr_pos hrn (YoungBasis.chiAB A B) hharm hpure hsdeg)

    -- Collapse the diagonalization to `c s * ||g||^2`.
    have hdiag_g :
        gaussianMeanP n p (fun x => (harmonicExtension (n := n) (r := r) g x) ^ 2) =
          (c s) * l2NormSq (n := n) (m := r) g := by
      have hgauss := hc g
      classical
      have hs_mem : s ∈ Finset.range (maxDeg n r + 1) := by
        exact Finset.mem_range.2 (Nat.lt_succ_iff.2 hs_le_max)
      -- all terms except `s` vanish
      have hsum :
          (∑ t ∈ Finset.range (maxDeg n r + 1),
                (c t) * l2NormSq (n := n) (m := r) (degreeProj t g)) =
            (c s) * l2NormSq (n := n) (m := r) (degreeProj s g) := by
        classical
        refine Finset.sum_eq_single s ?_ ?_
        · intro t ht htne
          have ht_le : t ≤ maxDeg n r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
          have hproj : degreeProj (m := n) (k := r) t g = 0 :=
            degreeProj_eq_zero_of_mem_Edeg (n := n) (r := r) (s := t) (d := s)
              hr_pos hrn ht_le hs_le_max htne g hg_memE
          have hnorm0 : l2NormSq (n := n) (m := r) (0 : Slice n r → ℝ) = 0 := by
            simp [l2NormSq, l2Inner, avg]
          simp [hproj, hnorm0]
        · intro hsnot
          exact (hsnot hs_mem).elim
      have hproj_self :
          degreeProj (m := n) (k := r) s g = g :=
        degreeProj_eq_self_of_mem_Edeg (n := n) (r := r) (d := s) (hr := hr_pos) (hrn := hrn)
          (hd := hs_le_max) g hg_memE
      simpa [N, hsum, hproj_self] using hgauss

    -- Compute the slice and cube norms for `g`.
    have hslic_g :
        l2NormSq (n := n) (m := r) g =
          ((2 ^ s : ℝ) * (Nat.choose (n - 2 * s) (r - s) : ℝ)) / (Nat.choose n r : ℝ) := by
      have hA_le_r : A.card ≤ r := by simpa [hAcard] using hs_le_r
      simpa [g, l2NormSq, l2Inner, sq, hAcard] using
        (YoungBasis.avg_restrictSlice_chiAB_sq (n := n) (r := r) (A := A) (B := B)
          hcardAB hdisjAB hA_le_r)
    have hcube_g :
        gaussianMeanP n p (fun x => (harmonicExtension (n := n) (r := r) g x) ^ 2) =
          (2 ^ s : ℝ) * (p * (1 - p)) ^ s := by
      have hsdeg : A.card ≤ min r (n - r) := hdegAB
      simpa [g, hAcard, hBcard] using
        (gaussianMeanP_harmonicExtension_sq_restrictChiAB (n := n) (r := r) (A := A) (B := B)
          hrn_le hsdeg hcardAB hdisjAB p hp_pos hp_lt_one)

    -- Turn the diagonalization identity into `c s = cube/slice`.
    have hslic_g_pos :
        0 < ((2 ^ s : ℝ) * (Nat.choose (n - 2 * s) (r - s) : ℝ)) / (Nat.choose n r : ℝ) := by
      have hchoose_pos : 0 < (Nat.choose (n - 2 * s) (r - s) : ℝ) := by
        have hle : r - s ≤ n - 2 * s := by omega
        have : 0 < Nat.choose (n - 2 * s) (r - s) := Nat.choose_pos hle
        exact Nat.cast_pos.mpr this
      have hden_pos : 0 < (Nat.choose n r : ℝ) := by
        have : 0 < Nat.choose n r := Nat.choose_pos hrn_le
        exact Nat.cast_pos.mpr this
      have hpow_pos : 0 < (2 ^ s : ℝ) := by positivity
      have hnum_pos : 0 < (2 ^ s : ℝ) * (Nat.choose (n - 2 * s) (r - s) : ℝ) :=
        mul_pos hpow_pos hchoose_pos
      exact div_pos hnum_pos hden_pos
    have hslic_g_ne :
        l2NormSq (n := n) (m := r) g ≠ 0 := by
      have : 0 < l2NormSq (n := n) (m := r) g := by
        simpa [hslic_g] using hslic_g_pos
      exact ne_of_gt this
    have hc_s :
        c s = ((2 ^ s : ℝ) * (p * (1 - p)) ^ s) / l2NormSq (n := n) (m := r) g := by
      have hmul :
          (c s) * l2NormSq (n := n) (m := r) g = (2 ^ s : ℝ) * (p * (1 - p)) ^ s := by
        calc
          (c s) * l2NormSq (n := n) (m := r) g =
              gaussianMeanP n p (fun x => (harmonicExtension (n := n) (r := r) g x) ^ 2) := by
                simpa using hdiag_g.symm
          _ = (2 ^ s : ℝ) * (p * (1 - p)) ^ s := by
                simp [hcube_g]
      exact (eq_div_iff hslic_g_ne).2 hmul

    have hc_s' :
        c s = 1 / ((l2NormSq (n := n) (m := r) g) / ((2 ^ s : ℝ) * (p * (1 - p)) ^ s)) := by
      simpa [one_div_div] using hc_s

    -- Put the ratio into the Filmus/basis-ratio normal form.
    let slice_norm0 : ℝ :=
      (2 : ℝ)^s * (∏ i ∈ Finset.range s, (r - i : ℝ)) *
        (∏ i ∈ Finset.range s, (n - r - i : ℝ)) /
          (∏ i ∈ Finset.range (2 * s), (n - i : ℝ))
    let cube_norm0 : ℝ := (2 * p * (1 - p))^s

    have hratio_id :
        (l2NormSq (n := n) (m := r) g) / ((2 ^ s : ℝ) * (p * (1 - p)) ^ s) =
          slice_norm0 / cube_norm0 := by
      have h_desc :
          ((Nat.choose (n - 2 * s) (r - s) : ℝ) / (Nat.choose n r : ℝ)) =
            ((r.descFactorial s : ℝ) * ((n - r).descFactorial s : ℝ)) /
              (n.descFactorial (2 * s) : ℝ) := by
        simpa using choose_ratio_eq_descFactorial_ratio (n := n) (r := r) (d := s) hrn_le hs_le_r hs_le_nr
      have h_fil :
          (2 : ℝ)^s * (r.descFactorial s : ℝ) * ((n - r).descFactorial s : ℝ) /
              (n.descFactorial (2 * s) : ℝ) =
            slice_norm0 := by
        -- Filmus formula identifies this with the product form.
        simpa [slice_norm0, mul_assoc, mul_left_comm, mul_comm] using
          (filmus_basis_norm_formula (n := n) (r := r) (d := s) h2s_le_n hs_le_r hs_le_nr hrn_le)
      have hslic_prod :
          l2NormSq (n := n) (m := r) g =
            slice_norm0 := by
        have : l2NormSq (n := n) (m := r) g =
            (2 : ℝ)^s * ((Nat.choose (n - 2 * s) (r - s) : ℝ) / (Nat.choose n r : ℝ)) := by
          have : ((2 ^ s : ℝ) * (Nat.choose (n - 2 * s) (r - s) : ℝ)) / (Nat.choose n r : ℝ) =
              (2 : ℝ)^s * ((Nat.choose (n - 2 * s) (r - s) : ℝ) / (Nat.choose n r : ℝ)) := by
            have hpow : (2 ^ s : ℝ) = (2 : ℝ)^s := by
              simp
            rw [hpow]
            simp [mul_div_assoc]
          simp [hslic_g, this]
        rw [this, h_desc]
        simpa [mul_assoc, mul_left_comm, mul_comm, div_eq_mul_inv] using h_fil
      -- Cube side: `(2*p*(1-p))^s = (2^s)*(p(1-p))^s`.
      have hcube0 :
          (2 ^ s : ℝ) * (p * (1 - p)) ^ s = cube_norm0 := by
        simp [cube_norm0, mul_assoc, mul_left_comm, mul_comm, mul_pow]
      simp [hslic_prod, hcube0, slice_norm0, cube_norm0, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]

    -- Ratio bound and a uniform lower bound `slice/cube ≥ 1/4`.
    have hratio_bound :
          |slice_norm0 / cube_norm0 - 1| ≤ s^2 / (p * (1 - p) * n) := by
        -- Derive the required `s^2` bounds from `s ≤ d` and `hn_large`.
        have hd_sq_r : d^2 ≤ r := by
          -- `d^2 ≤ p*n = r`.
          have hn_large' : (d^2 : ℝ) / (p * (1 - p)) ≤ n := by simpa using hn_large
          have hmul : (d^2 : ℝ) ≤ p * (1 - p) * n := by
            have hmul0 : (d^2 : ℝ) ≤ (n : ℝ) * (p * (1 - p)) := (div_le_iff₀ hp1p_pos).1 hn_large'
            simpa [mul_assoc, mul_left_comm, mul_comm] using hmul0
          have hp1p_le_p : p * (1 - p) ≤ p := by
            have h : (1 - p) ≤ 1 := by linarith
            exact mul_le_of_le_one_right (le_of_lt hp_pos) h
          have hle : (d^2 : ℝ) ≤ p * n := by
            have hn_nonneg : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
            exact le_trans hmul (by
              have := mul_le_mul_of_nonneg_right hp1p_le_p hn_nonneg
              simpa [mul_assoc, mul_left_comm, mul_comm] using this)
          have hr_eq : (r : ℝ) = p * n := by
            rw [hp]
            field_simp [hn_ne]
          have : (d^2 : ℝ) ≤ (r : ℝ) := by
            simpa [hr_eq] using hle
          exact_mod_cast this
        have hd_sq_nr : d^2 ≤ n - r := by
          -- `d^2 ≤ (1-p)*n = n-r`.
          have hn_large' : (d^2 : ℝ) / (p * (1 - p)) ≤ n := by simpa using hn_large
          have hmul : (d^2 : ℝ) ≤ p * (1 - p) * n := by
            have hmul0 : (d^2 : ℝ) ≤ (n : ℝ) * (p * (1 - p)) := (div_le_iff₀ hp1p_pos).1 hn_large'
            simpa [mul_assoc, mul_left_comm, mul_comm] using hmul0
          have hp1p_le_1mp : p * (1 - p) ≤ (1 - p) := by
            have hp_le_one : p ≤ 1 := le_of_lt hp_lt_one
            have h1mp_nonneg : 0 ≤ (1 - p) := by linarith
            simpa [mul_assoc, mul_left_comm, mul_comm] using
              (mul_le_mul_of_nonneg_right hp_le_one h1mp_nonneg)
          have hle : (d^2 : ℝ) ≤ (1 - p) * n := by
            have hn_nonneg : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
            exact le_trans hmul (by
              have := mul_le_mul_of_nonneg_right hp1p_le_1mp hn_nonneg
              simpa [mul_assoc, mul_left_comm, mul_comm] using this)
          have hnr_eq : ((n - r : ℕ) : ℝ) = (1 - p) * n := by
            have hcast : ((n - r : ℕ) : ℝ) = (n : ℝ) - (r : ℝ) := Nat.cast_sub hrn_le
            have hr_eq : (r : ℝ) = p * n := by
              rw [hp]
              field_simp [hn_ne]
            calc
              ((n - r : ℕ) : ℝ) = (n : ℝ) - (r : ℝ) := hcast
              _ = (1 - p) * (n : ℝ) := by
                    simp [hr_eq]
                    ring
          have : (d^2 : ℝ) ≤ ((n - r : ℕ) : ℝ) := by
            simpa [hnr_eq] using hle
          exact_mod_cast this
        have hs_sq_r : s^2 ≤ r := le_trans (Nat.pow_le_pow_left hs_le_d 2) hd_sq_r
        have hs_sq_nr : s^2 ≤ n - r := le_trans (Nat.pow_le_pow_left hs_le_d 2) hd_sq_nr
        have hs_sq_n : (2 * s)^2 ≤ n := by
          -- from `n ≥ d^2/(p(1-p))` and `p(1-p) ≤ 1/4`, we get `n ≥ 4 d^2 ≥ 4 s^2 = (2s)^2`.
          have hp1p_le_quarter : p * (1 - p) ≤ (1 / 4 : ℝ) := by
            have hsq : 0 ≤ (p - 1 / 2) ^ 2 := sq_nonneg (p - 1 / 2)
            nlinarith
          have hfour_le_inv : (4 : ℝ) ≤ 1 / (p * (1 - p)) := by
            have := one_div_le_one_div_of_le hp1p_pos hp1p_le_quarter
            simpa [one_div] using this
          have hn_large' : (d^2 : ℝ) / (p * (1 - p)) ≤ n := by simpa using hn_large
          have hd2_nonneg : 0 ≤ (d^2 : ℝ) := by positivity
          have h4d2_le : (4 : ℝ) * (d^2 : ℝ) ≤ (d^2 : ℝ) / (p * (1 - p)) := by
            have := mul_le_mul_of_nonneg_left hfour_le_inv hd2_nonneg
            simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using this
          have h4d2_le_n : (4 : ℝ) * (d^2 : ℝ) ≤ n := le_trans h4d2_le hn_large'
          have hs2_le_d2 : (s^2 : ℝ) ≤ (d^2 : ℝ) := by
            exact_mod_cast Nat.pow_le_pow_left hs_le_d 2
          have h4s2_le_n : (4 : ℝ) * (s^2 : ℝ) ≤ n := by
            have := mul_le_mul_of_nonneg_left hs2_le_d2 (by norm_num : (0 : ℝ) ≤ 4)
            exact le_trans (by simpa [mul_assoc] using this) h4d2_le_n
          have h4s2_le_n_nat : 4 * s^2 ≤ n := by
            have : ((4 * s^2 : ℕ) : ℝ) ≤ n := by
              simpa [Nat.cast_mul, Nat.cast_pow, pow_two, mul_assoc, mul_left_comm, mul_comm] using h4s2_le_n
            exact_mod_cast this
          have hpow : (2 * s)^2 = 4 * s^2 := by
            calc
              (2 * s) ^ 2 = 2 ^ 2 * s ^ 2 := by
                simp [Nat.mul_pow, mul_comm]
              _ = 4 * s ^ 2 := by simp
              _ = 4 * s ^ 2 := rfl
          simpa [hpow] using h4s2_le_n_nat
        have hratio_bound0 :=
          basis_norm_ratio_bound (n := n) (r := r) (d := s) hn_pos h2s_le_n hs_le_r hs_le_nr hrn_le
            hs_sq_r hs_sq_nr hs_sq_n p hp hpData
        simpa [slice_norm0, cube_norm0] using hratio_bound0
    have hratio_lower : (1 / 4 : ℝ) ≤ slice_norm0 / cube_norm0 := by
      -- Use the factorization and the `falling_factorial_ratio_lower_half` bound on the first two factors.
      have hfac :=
        (by
          simpa [slice_norm0, cube_norm0] using
            (slice_cube_ratio_factorization (n := n) (r := r) (d := s) hn_pos h2s_le_n hs_le_r hs_le_nr hrn_le
              p hp hpData))
      -- factor1 ≥ 1/2
      have hf1 : (1 / 2 : ℝ) ≤ (r.descFactorial s : ℝ) / (r : ℝ)^s := by
        have hs_sq_r : s^2 ≤ r := by
          have hd_sq_r : d^2 ≤ r := by
            have hn_large' : (d^2 : ℝ) / (p * (1 - p)) ≤ n := by simpa using hn_large
            have hmul : (d^2 : ℝ) ≤ p * (1 - p) * n := by
              have hmul0 : (d^2 : ℝ) ≤ (n : ℝ) * (p * (1 - p)) := (div_le_iff₀ hp1p_pos).1 hn_large'
              simpa [mul_assoc, mul_left_comm, mul_comm] using hmul0
            have hp1p_le_p : p * (1 - p) ≤ p := by
              have h : (1 - p) ≤ 1 := by linarith
              exact mul_le_of_le_one_right (le_of_lt hp_pos) h
            have hle : (d^2 : ℝ) ≤ p * n := by
              have hn_nonneg : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
              exact le_trans hmul (by
                have := mul_le_mul_of_nonneg_right hp1p_le_p hn_nonneg
                simpa [mul_assoc, mul_left_comm, mul_comm] using this)
            have hr_eq : (r : ℝ) = p * n := by
              rw [hp]
              field_simp [hn_ne]
            have : (d^2 : ℝ) ≤ (r : ℝ) := by
              simpa [hr_eq] using hle
            exact_mod_cast this
          exact le_trans (Nat.pow_le_pow_left hs_le_d 2) hd_sq_r
        have hr_posR : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pos
        have hhalf : (1 / 2 : ℝ) ≤ 1 - (s : ℝ)^2 / (2 * r) := by
          have hs2_over : (s : ℝ)^2 / (2 * r) ≤ 1 / 2 := by
            have : (s : ℝ)^2 ≤ r := by exact_mod_cast hs_sq_r
            have h' : (s : ℝ)^2 / (2 * r) ≤ (r : ℝ) / (2 * r) :=
              div_le_div_of_nonneg_right this (by positivity)
            have hr_div : (r : ℝ) / (2 * r) = (1 / 2 : ℝ) := by
                have hr_ne : (r : ℝ) ≠ 0 := ne_of_gt hr_posR
                field_simp [hr_ne]
            simpa [hr_div] using h'
          linarith
        exact le_trans hhalf (falling_factorial_ratio_lower_half (k := r) (d := s) hr_pos hs_sq_r)
      -- factor2 ≥ 1/2
      have hf2 :
          (1 / 2 : ℝ) ≤ ((n - r).descFactorial s : ℝ) / (↑n - ↑r)^s := by
        have hf2_nat :
            (1 / 2 : ℝ) ≤ ((n - r).descFactorial s : ℝ) / (((n - r : ℕ) : ℝ)^s) := by
          have hs_sq_nr : s^2 ≤ n - r := by
            have hd_sq_nr : d^2 ≤ n - r := by
              have hn_large' : (d^2 : ℝ) / (p * (1 - p)) ≤ n := by simpa using hn_large
              have hmul : (d^2 : ℝ) ≤ p * (1 - p) * n := by
                have hmul0 : (d^2 : ℝ) ≤ (n : ℝ) * (p * (1 - p)) := (div_le_iff₀ hp1p_pos).1 hn_large'
                simpa [mul_assoc, mul_left_comm, mul_comm] using hmul0
              have hp1p_le_1mp : p * (1 - p) ≤ (1 - p) := by
                have hp_le_one : p ≤ 1 := le_of_lt hp_lt_one
                have h1mp_nonneg : 0 ≤ (1 - p) := sub_nonneg.mpr (le_of_lt hp_lt_one)
                calc
                  p * (1 - p) ≤ 1 * (1 - p) := mul_le_mul_of_nonneg_right hp_le_one h1mp_nonneg
                  _ = (1 - p) := by rw [one_mul]
              have hle : (d^2 : ℝ) ≤ (1 - p) * n := by
                have hn_nonneg : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
                exact le_trans hmul (by
                  have := mul_le_mul_of_nonneg_right hp1p_le_1mp hn_nonneg
                  simpa [mul_assoc] using this)
              have hnr_eq : ((n - r : ℕ) : ℝ) = (1 - p) * n := by
                have hcast : ((n - r : ℕ) : ℝ) = (n : ℝ) - (r : ℝ) := Nat.cast_sub hrn_le
                have hr_eq : (r : ℝ) = p * n := by
                  rw [hp]
                  field_simp [hn_ne]
                calc
                  ((n - r : ℕ) : ℝ) = (n : ℝ) - (r : ℝ) := hcast
                  _ = (1 - p) * (n : ℝ) := by
                        simp [hr_eq]
                        ring
              have : (d^2 : ℝ) ≤ ((n - r : ℕ) : ℝ) := by
                simpa [hnr_eq] using hle
              exact_mod_cast this
            exact le_trans (Nat.pow_le_pow_left hs_le_d 2) hd_sq_nr
          have hnr_pos : 0 < n - r := Nat.sub_pos_of_lt hrn
          have hnr_posR : (0 : ℝ) < ((n - r : ℕ) : ℝ) := Nat.cast_pos.mpr hnr_pos
          have hhalf : (1 / 2 : ℝ) ≤ 1 - (s : ℝ)^2 / (2 * ((n - r : ℕ) : ℝ)) := by
            have hs2_over : (s : ℝ)^2 / (2 * ((n - r : ℕ) : ℝ)) ≤ 1 / 2 := by
              have hs2_le : (s : ℝ)^2 ≤ ((n - r : ℕ) : ℝ) := by exact_mod_cast hs_sq_nr
              have h' :
                  (s : ℝ)^2 / (2 * ((n - r : ℕ) : ℝ)) ≤
                    ((n - r : ℕ) : ℝ) / (2 * ((n - r : ℕ) : ℝ)) :=
                div_le_div_of_nonneg_right hs2_le (by positivity)
              have hnr_div : ((n - r : ℕ) : ℝ) / (2 * ((n - r : ℕ) : ℝ)) = (1 / 2 : ℝ) := by
                have hnr_ne : ((n - r : ℕ) : ℝ) ≠ 0 := ne_of_gt hnr_posR
                field_simp [hnr_ne]
              simpa [hnr_div] using h'
            linarith
          exact le_trans hhalf (falling_factorial_ratio_lower_half (k := n - r) (d := s) hnr_pos hs_sq_nr)
        simpa [Nat.cast_sub hrn_le] using hf2_nat
      -- factor3 ≥ 1
      have hf3 : (1 : ℝ) ≤ (n : ℝ)^(2 * s) / (n.descFactorial (2 * s) : ℝ) := by
        have h_denom_pos : (0 : ℝ) < (n.descFactorial (2 * s) : ℝ) :=
          (Nat.cast_pos (α := ℝ)).mpr (Nat.descFactorial_pos.mpr h2s_le_n)
        rw [one_le_div h_denom_pos]
        have h := Nat.descFactorial_le_pow n (2 * s)
        calc (n.descFactorial (2 * s) : ℝ) ≤ ((n^(2 * s) : ℕ) : ℝ) := Nat.cast_le.mpr h
          _ = (n : ℝ)^(2 * s) := Nat.cast_pow n (2 * s)
      rw [hfac]
      have : (1 / 4 : ℝ) ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) * (1 : ℝ) := by norm_num
      have hprod :
          (1 / 2 : ℝ) * (1 / 2 : ℝ) * (1 : ℝ) ≤
            ((r.descFactorial s : ℝ) / (r : ℝ)^s) *
              (((n - r).descFactorial s : ℝ) / (↑n - ↑r)^s) *
              ((n : ℝ)^(2 * s) / (n.descFactorial (2 * s) : ℝ)) := by
        -- Multiply the three lower bounds, using nonnegativity.
        have hf1_nonneg : 0 ≤ ((r.descFactorial s : ℝ) / (r : ℝ)^s) :=
          le_trans (by norm_num : (0 : ℝ) ≤ 1 / 2) hf1
        have hf2_nonneg : 0 ≤ ((n - r).descFactorial s : ℝ) / (↑n - ↑r)^s :=
          le_trans (by norm_num : (0 : ℝ) ≤ 1 / 2) hf2
        have hf3_nonneg : 0 ≤ (n : ℝ)^(2 * s) / (n.descFactorial (2 * s) : ℝ) :=
          le_trans (by norm_num : (0 : ℝ) ≤ 1) hf3
        have h12 :
            (1 / 2 : ℝ) * (1 / 2 : ℝ) ≤
              ((r.descFactorial s : ℝ) / (r : ℝ)^s) *
                (((n - r).descFactorial s : ℝ) / (↑n - ↑r)^s) := by
          have : (0 : ℝ) ≤ ((r.descFactorial s : ℝ) / (r : ℝ)^s) := hf1_nonneg
          simpa [mul_assoc, mul_left_comm, mul_comm] using
            (mul_le_mul hf1 hf2 (by norm_num) this)
        have hhalfhalf_nonneg : 0 ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) := by positivity
        have hleft :
            (1 / 2 : ℝ) * (1 / 2 : ℝ) * (1 : ℝ) ≤
              (1 / 2 : ℝ) * (1 / 2 : ℝ) * ((n : ℝ)^(2 * s) / (n.descFactorial (2 * s) : ℝ)) := by
          have := mul_le_mul_of_nonneg_left hf3 hhalfhalf_nonneg
          simpa [mul_assoc, mul_left_comm, mul_comm] using this
        have hright :
            (1 / 2 : ℝ) * (1 / 2 : ℝ) * ((n : ℝ)^(2 * s) / (n.descFactorial (2 * s) : ℝ)) ≤
              ((r.descFactorial s : ℝ) / (r : ℝ)^s) *
                (((n - r).descFactorial s : ℝ) / (↑n - ↑r)^s) *
                ((n : ℝ)^(2 * s) / (n.descFactorial (2 * s) : ℝ)) := by
          have := mul_le_mul_of_nonneg_right h12 hf3_nonneg
          simpa [mul_assoc, mul_left_comm, mul_comm] using this
        exact le_trans hleft hright
      exact le_trans this hprod

    -- Conclude `|1 - c s|` from the ratio bounds.
    have hc_s_abs :
        |1 - c s| ≤ 4 * (s^2 / (p * (1 - p) * n)) := by
      -- `c s = 1 / (slice/cube)` and `slice/cube` is close to `1`.
      have : |1 - c s| = |1 - 1 / (slice_norm0 / cube_norm0)| := by
        simp [hc_s', hratio_id]
      rw [this]
      have h1 := abs_one_sub_inv_le_four_mul_abs_sub (x := slice_norm0 / cube_norm0) hratio_lower
      have h2 : 4 * |slice_norm0 / cube_norm0 - 1| ≤ 4 * (s^2 / (p * (1 - p) * n)) := by
        have := mul_le_mul_of_nonneg_left hratio_bound (by norm_num : (0 : ℝ) ≤ 4)
        simpa [mul_assoc] using this
      exact le_trans h1 h2

    -- Upgrade `s^2` to `d^2` using `s ≤ d`.
    have hs2_le_d2 : (s^2 : ℝ) ≤ (d^2 : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_left hs_le_d 2
    have hp1pnn_pos : 0 < p * (1 - p) * n := by
      have hn_posR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn_pos
      exact mul_pos hp1p_pos hn_posR
    have hscale :
        4 * (s^2 / (p * (1 - p) * n)) ≤ 4 * ε0 := by
      have :
          (s^2 : ℝ) / (p * (1 - p) * n) ≤ (d^2 : ℝ) / (p * (1 - p) * n) :=
        div_le_div_of_nonneg_right hs2_le_d2 (le_of_lt hp1pnn_pos)
      have := mul_le_mul_of_nonneg_left this (by norm_num : (0 : ℝ) ≤ 4)
      simpa [ε0, mul_assoc] using this
    exact le_trans hc_s_abs hscale

  have habs :
      |l2NormSq (n := n) (m := r) f -
          ∑ s ∈ Finset.range M, (c s) * l2NormSq (n := n) (m := r) (degreeProj s f)| ≤
        (4 * ε0) * l2NormSq (n := n) (m := r) f := by
    simpa [M, N] using
      (abs_l2NormSq_sub_sum_degreeProj_l2NormSq_mul_le_mul (n := n) (r := r) (d := d)
        (hr := hr_pos) (hrn := hrn) (f := f) hdeg (c := c) (ε := 4 * ε0) hc_close)

  have habs' :
      |l2NormSq (n := n) (m := r) f -
          gaussianMeanP n p (fun x => (harmonicExtension (n := n) (r := r) f x) ^ 2)| ≤
        (4 * ε0) * l2NormSq (n := n) (m := r) f := by
    simpa [hgauss_trunc] using habs

  rw [← hslic, ← hcube] at habs'
  simpa [ε0, mul_assoc] using habs'

/-- `harmonicExtension_norm_cube_comparable` with the cube `L²` norm written as the Gaussian
mean `gaussianMeanP` of the squared harmonic extension. -/
lemma harmonicExtension_norm_comparable {n r : ℕ}
    (f : Slice n r → ℝ)
    (d : ℕ)
    (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp : p = r / n) (hpData : BernoulliPData p)
    (hn_large : n ≥ d^2 / (p * (1 - p))) :
    let sliceL2sq := avg (fun S : Slice n r => f S ^ 2)
    let gaussL2sq := gaussianMeanP n p (fun x => (harmonicExtension (n := n) (r := r) f x) ^ 2)
    |sliceL2sq - gaussL2sq| ≤ (4 * (d^2 / (p * (1 - p) * n))) * sliceL2sq := by
  simpa [cubeL2Sq_harmonicExtension_sq_eq_gaussianMeanP (n := n) (r := r) (f := f) (p := p)
      hpData.pos hpData.lt_one] using
    (harmonicExtension_norm_cube_comparable (n := n) (r := r) f d hd hdeg p hp hpData hn_large)

set_option maxHeartbeats 250000 in
/-- **Character invariance** (FKMW Lemma 5.2): for `p = r/n` and `|S| = d`, with
`d² ≤ min(r, n-r)`, `d²/n ≤ 1/2` and `n ≥ d²/(p(1-p))`, the `p`-biased cube character `ω_S` and
the harmonic extension of its restriction to `Slice n r` are within squared `L²(μ_p)` distance
`32 d²/(p(1-p)n)`. -/
lemma character_invariance_bound {n r d : ℕ}
    (hn : 0 < n) (hrn : r ≤ n)
    (hd : d ≤ r) (hd' : d ≤ n - r)
    (hr : 0 < r) (hnr : 0 < n - r)
    (hd_sq_r : d ^ 2 ≤ r) (hd_sq_nr : d ^ 2 ≤ n - r) (hd_sq_n : d ^ 2 ≤ n)
    (hε_small : (d : ℝ) ^ 2 / n ≤ 1/2)
    (p : ℝ) (hp : p = r / n) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (hn_large : n ≥ d^2 / (p * (1 - p)))
    (S : Finset (Fin n)) (hS : S.card = d) :
    let ω_S := Boolean.MultilinearPoly.cubeCharacter n p S
    let ω_S_slice : Slice n r → ℝ := fun T => ω_S (fun i => i ∈ T.1)
    let ω_S_harmonic := harmonicExtension ω_S_slice
    let errorSq :=
      Boolean.cubeL2Sq n p (fun x => ω_S x - ω_S_harmonic (fun i => if x i then 1 else 0))
    errorSq ≤ (32 : ℝ) * ((d : ℝ)^2 / (p * (1 - p) * n)) := by
  intro ω_S ω_S_slice ω_S_harmonic errorSq
  classical
  -- Notation from the proof of FKMW Lemma 5.2:
  -- let ω := ω_S and ω̃ := ω_S_harmonic ∘ {0,1}-embedding.
  let ω : (Fin n → Bool) → ℝ := ω_S
  let ωT : (Fin n → Bool) → ℝ := fun x => ω_S_harmonic (fun i => if x i then 1 else 0)
  let c : ℝ := Boolean.MultilinearPoly.cubeFourierCoeff n p ωT S
  have herr :
      errorSq = 1 + Boolean.cubeL2Sq n p ωT - 2 * Boolean.MultilinearPoly.cubeFourierCoeff n p ωT S := by
    -- `errorSq` is `‖ω - ω̃‖²` under `μ_p`, and the mixed term is the Fourier coefficient.
    simpa [errorSq, ω, ωT, ω_S, Boolean.MultilinearPoly.cubeFourierCoeff,
      Boolean.MultilinearPoly.cubeInner_comm] using
      (_root_.Slice.cubeL2Sq_cubeCharacter_sub_eq (n := n) (p := p) (hp_pos := hp_pos)
        (hp_lt_one := hp_lt_one) (S := S) (g := ωT))

  -- On the slice, ω̃ agrees with ω, so their slice second moments coincide.
  have hslice_moment_eq :
      avg (fun T : Slice n r => (ω_S_harmonic (fun i => if i ∈ T.1 then 1 else 0)) ^ 2)
        =
        avg (fun T : Slice n r => (ω_S (fun i => i ∈ T.1)) ^ 2) := by
    have := Boolean.MultilinearPoly.avg_harmonicExtension_sq_on_slice_eq (n := n) (r := r) (f := ω_S_slice)
    simpa [ω_S_slice] using this

  -- Bound the slice second moment of `ω̃`.
  have hslice_upper :
      avg (fun T : Slice n r => (ω_S_harmonic (fun i => if i ∈ T.1 then 1 else 0)) ^ 2)
        ≤ 1 + _root_.Slice.cubeCharacterSqSliceErrorTerm n r d := by
    have h :=
      _root_.Slice.avg_harmonicExtension_cubeCharacter_sq_slice_le_one_add_error (n := n) (r := r) (d := d)
        (hn := hn) (hrn := hrn) (hd := hd) (hd' := hd') (hr := hr) (hnr := hnr) (hd_sq_r := hd_sq_r)
        (hd_sq_nr := hd_sq_nr) (hd_sq_n := hd_sq_n) (hε_small := hε_small) (p := p) (hp := hp)
        (S := S) (hS := hS)
    simpa [ω_S, ω_S_slice, ω_S_harmonic] using h

  have hrn_lt : r < n := by omega
  have hdeg_ω : ∀ s : ℕ, d < s → degreeProj s ω_S_slice = 0 := by
    intro s hs
    have hs' : S.card < s := by simpa [hS] using hs
    have h0 :=
      degreeProj_cubeCharacter_slice_eq_zero_of_gt (n := n) (r := r) (hr := hr) (hrn := hrn_lt)
        (p := p) (hp := hp) (S := S) (s := s) hs'
    simpa [ω_S, ω_S_slice] using h0

  -- Abbreviate the main error parameter δ = d²/(p(1-p)n).
  let δ : ℝ := (d : ℝ) ^ 2 / (p * (1 - p) * n)
  have herr' : errorSq = 1 + Boolean.cubeL2Sq n p ωT - 2 * c := by
    simpa [c, δ] using herr

  have hn_posR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hp1p_pos : 0 < p * (1 - p) := mul_pos hp_pos (by linarith)
  have hδ_le_one : δ ≤ 1 := by
    have hn_large' : (d^2 : ℝ) / (p * (1 - p)) ≤ n := by
      simpa using hn_large
    have hδ' : δ = ((d^2 : ℝ) / (p * (1 - p))) / n := by
      simp [δ, div_mul_eq_div_div]
    have : ((d^2 : ℝ) / (p * (1 - p))) / n ≤ 1 := (div_le_one hn_posR).2 hn_large'
    simpa [hδ'] using this

  -- Bound the slice moment error term by `O(δ)` (coarse constants; the paper uses big-O).
  have hE_le : _root_.Slice.cubeCharacterSqSliceErrorTerm n r d ≤ 5 * δ := by
    have hnr_cast : ((n - r : ℕ) : ℝ) = (n : ℝ) - (r : ℝ) := Nat.cast_sub (le_of_lt hrn_lt)
    have hp1p_le_quarter : p * (1 - p) ≤ (1 / 4 : ℝ) := by
      have h : p * (1 - p) = (1 / 4 : ℝ) - (p - 1 / 2) ^ 2 := by ring
      have hsq : 0 ≤ (p - 1 / 2) ^ 2 := sq_nonneg _
      linarith
    set a : ℝ := (d : ℝ) ^ 2 / r
    set b : ℝ := (d : ℝ) ^ 2 / ((n - r : ℕ) : ℝ)
    have hab : a + b = δ := by
      have h :=
        error_sum_identity hn hr (by exact hnr) (le_of_lt hrn_lt) d p hp
      have h' :
          (d : ℝ) ^ 2 / r + (d : ℝ) ^ 2 / ((n - r : ℕ) : ℝ) =
            (d : ℝ) ^ 2 / (p * (1 - p) * n) := by
        simpa [hnr_cast] using h
      simpa [a, b, δ] using h'
    have ha_nonneg : 0 ≤ a := by
      have hr_posR : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
      exact div_nonneg (sq_nonneg (d : ℝ)) (le_of_lt hr_posR)
    have hb_nonneg : 0 ≤ b := by
      have hnr_posR : 0 < ((n - r : ℕ) : ℝ) := Nat.cast_pos.mpr hnr
      exact div_nonneg (sq_nonneg (d : ℝ)) (le_of_lt hnr_posR)
    have hb_le_one : b ≤ 1 := by
      have hnr_posR : 0 < ((n - r : ℕ) : ℝ) := Nat.cast_pos.mpr hnr
      have hd2_le : (d : ℝ) ^ 2 ≤ ((n - r : ℕ) : ℝ) := by
        exact_mod_cast hd_sq_nr
      have := (div_le_one hnr_posR).2 hd2_le
      simpa [b] using this
    have hab_mul_le : a * b ≤ δ := by
      have hab_le : a * b ≤ a := by
        have := mul_le_mul_of_nonneg_left hb_le_one ha_nonneg
        simpa [one_mul] using this
      have ha_le : a ≤ δ := by linarith [hab, hb_nonneg]
      exact le_trans hab_le ha_le
    have h2d2n_le_one : (2 : ℝ) * (d : ℝ) ^ 2 / n ≤ 1 := by
      have : (2 : ℝ) * ((d : ℝ) ^ 2 / n) ≤ 1 := by
        linarith [hε_small]
      simpa [mul_div_assoc, mul_assoc] using this
    have h2d2n_le_delta_half : (2 : ℝ) * (d : ℝ) ^ 2 / n ≤ δ / 2 := by
      -- Use `p(1-p) ≤ 1/4`, so `1/(p(1-p)) ≥ 4`, hence `δ ≥ 4 * d²/n`.
      have hp1p_inv_ge : (4 : ℝ) ≤ 1 / (p * (1 - p)) := by
        have h :=
          one_div_le_one_div_of_le (a := p * (1 - p)) (b := (1 / 4 : ℝ)) hp1p_pos hp1p_le_quarter
        simpa using h
      set x : ℝ := (d : ℝ) ^ 2 / n
      have hx_nonneg : 0 ≤ x := by
        exact div_nonneg (sq_nonneg (d : ℝ)) (le_of_lt hn_posR)
      have hx4 : (4 : ℝ) * x ≤ δ := by
        have hmul : (4 : ℝ) * x ≤ (1 / (p * (1 - p))) * x :=
          mul_le_mul_of_nonneg_right hp1p_inv_ge hx_nonneg
        have hδ : δ = x / (p * (1 - p)) := by
          simp [δ, x, div_div, mul_comm, mul_left_comm]
        simpa [hδ, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hmul
      have : (2 : ℝ) * x ≤ δ / 2 := by linarith [hx4]
      simpa [x, mul_div_assoc, mul_assoc] using this
    have hlast :
        (a + b + a * b) * (2 * (d : ℝ) ^ 2 / n) ≤ 2 * δ := by
      have hsum_le : a + b + a * b ≤ δ + δ := by
        linarith [hab, hab_mul_le]
      have hmul_le : (2 : ℝ) * (d : ℝ) ^ 2 / n ≤ 1 := h2d2n_le_one
      have hmul_nonneg : 0 ≤ (2 : ℝ) * (d : ℝ) ^ 2 / n := by
        have hn_nonneg : 0 ≤ (n : ℝ) := le_of_lt hn_posR
        have hnum_nonneg : 0 ≤ (2 : ℝ) * (d : ℝ) ^ 2 := by
          exact mul_nonneg (by norm_num) (sq_nonneg (d : ℝ))
        exact div_nonneg hnum_nonneg hn_nonneg
      have hδ_nonneg : 0 ≤ δ := by
        exact div_nonneg (sq_nonneg (d : ℝ)) (le_of_lt (mul_pos hp1p_pos hn_posR))
      have hupper_nonneg : 0 ≤ δ + δ := by linarith [hδ_nonneg]
      have hmul' :
          (a + b + a * b) * ((2 : ℝ) * (d : ℝ) ^ 2 / n) ≤ (δ + δ) * 1 :=
        mul_le_mul hsum_le hmul_le hmul_nonneg hupper_nonneg
      simpa [two_mul, add_assoc, add_left_comm, add_comm] using hmul'
    -- `cubeCharacterSqSliceErrorTerm = a + b + a*b + 2*d²/n + (a + b + a*b)*(2*d²/n)`
    -- and `a + b = δ`.
    have hterm :
        _root_.Slice.cubeCharacterSqSliceErrorTerm n r d ≤
          δ + δ + δ / 2 + 2 * δ := by
      set t : ℝ := (2 : ℝ) * (d : ℝ) ^ 2 / n
      have ht_le : t ≤ δ / 2 := by
        simpa [t] using h2d2n_le_delta_half
      have hsum_le' : a + b + a * b ≤ δ + δ := by
        linarith [hab, hab_mul_le]
      have :
          a + b + a * b + t + (a + b + a * b) * t ≤ δ + δ + δ / 2 + 2 * δ := by
        linarith [hab, hab_mul_le, ht_le, hlast]
      -- `cubeCharacterSqSliceErrorTerm = (a+b+a*b) + t + (a+b+a*b)*t`.
      simpa [_root_.Slice.cubeCharacterSqSliceErrorTerm, a, b, t, add_assoc, add_left_comm, add_comm,
        mul_assoc] using this
    linarith [hterm]

  -- Bound `‖ω̃‖²` by Corollary 4.4 (`harmonicExtension_norm_cube_comparable`) for `ω_S_slice`.
  have hωT : Boolean.cubeL2Sq n p ωT ≤ 1 + 29 * δ := by
    have hd_deg : d ≤ harmonicExtensionDegree ω_S_slice := by
      simpa [harmonicExtensionDegree] using le_min hd hd'
    have habs :=
      harmonicExtension_norm_cube_comparable (n := n) (r := r) (f := ω_S_slice) (d := d)
        hd_deg hdeg_ω p hp (BernoulliPData.of_pos_lt_one hp_pos hp_lt_one) hn_large
    have habs' :
        |avg (fun T : Slice n r => (ω_S_slice T) ^ 2) - Boolean.cubeL2Sq n p ωT| ≤
          (4 * δ) * avg (fun T : Slice n r => (ω_S_slice T) ^ 2) := by
      simpa [δ, ωT, ω_S_harmonic] using habs
    have hcube_le :
        Boolean.cubeL2Sq n p ωT ≤ (1 + 4 * δ) * avg (fun T : Slice n r => (ω_S_slice T) ^ 2) := by
      have := _root_.Slice.MultilinearPoly.le_one_add_mul_of_abs_sub_le_mul
        (a := avg (fun T : Slice n r => (ω_S_slice T) ^ 2))
        (b := Boolean.cubeL2Sq n p ωT) (ε := 4 * δ) habs'
      simpa [mul_assoc, add_mul] using this
    have hslice_upper' :
        avg (fun T : Slice n r => (ω_S_slice T) ^ 2) ≤ 1 + 5 * δ := by
      have h := hslice_upper
      rw [hslice_moment_eq] at h
      have h' :
          avg (fun T : Slice n r => (ω_S (fun i => i ∈ T.1)) ^ 2) ≤
            1 + 5 * δ := by
        have : _root_.Slice.cubeCharacterSqSliceErrorTerm n r d ≤ 5 * δ := hE_le
        linarith
      simpa [ω_S_slice] using h'
    have htmp :
        Boolean.cubeL2Sq n p ωT ≤ (1 + 4 * δ) * (1 + 5 * δ) := by
      have hδ_nonneg : 0 ≤ δ := by
        exact div_nonneg (sq_nonneg (d : ℝ)) (le_of_lt (mul_pos hp1p_pos hn_posR))
      have hnonneg : 0 ≤ 1 + 4 * δ := by linarith [hδ_nonneg]
      have := mul_le_mul_of_nonneg_left hslice_upper' hnonneg
      exact le_trans hcube_le this
    calc
      Boolean.cubeL2Sq n p ωT ≤ (1 + 4 * δ) * (1 + 5 * δ) := htmp
      _ = 1 + 9 * δ + 20 * (δ ^ 2) := by ring
      _ ≤ 1 + 9 * δ + 20 * δ := by
            have hδ2 : δ ^ 2 ≤ δ := by
              have hδ_nonneg : 0 ≤ δ := by
                exact div_nonneg (sq_nonneg (d : ℝ)) (le_of_lt (mul_pos hp1p_pos hn_posR))
              have := mul_le_mul_of_nonneg_left hδ_le_one hδ_nonneg
              simpa [pow_two, mul_assoc] using this
            have : 20 * (δ ^ 2) ≤ 20 * δ := by
              have : (0 : ℝ) ≤ (20 : ℝ) := by norm_num
              exact mul_le_mul_of_nonneg_left hδ2 this
            linarith
      _ = 1 + 29 * δ := by ring

  have hc : 1 - (1 / 4 : ℝ) * δ ≤ c := by
    classical
    by_cases hd0 : d = 0
    · subst hd0
      have hS0 : S = ∅ := by
        apply Finset.card_eq_zero.mp
        simpa using hS
      subst hS0
      have hωS_slice : ω_S_slice = fun _ => (1 : ℝ) := by
        funext T
        simp [ω_S_slice, ω_S, MultilinearPoly.cubeCharacter]
      have hωT_eq : ωT = MultilinearPoly.cubeCharacter n p ∅ := by
        funext x
        have hconst :
            ω_S_harmonic = fun _ => (1 : ℝ) := by
          simpa [ω_S_harmonic, hωS_slice] using
            (harmonicExtension_const (n := n) (r := r) hrn (1 : ℝ))
        simp [ωT, ω_S_harmonic, hconst, MultilinearPoly.cubeCharacter]
      have hc0 : c = 1 := by
        simp [c, hωT_eq, MultilinearPoly.cubeFourierCoeff_cubeCharacter, hp_pos, hp_lt_one]
      simp [δ, hc0]
    · have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
      have hd_le_n : d ≤ n := le_trans hd hrn
      have h2d_le_n : 2 * d ≤ n := by
        have h := Nat.add_le_add hd hd'
        -- `d + d ≤ r + (n-r) = n`.
        simpa [two_mul, Nat.add_sub_of_le hrn, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h

      -- Let `q` be the multilinear polynomial representing the harmonic extension.
      let q : MultilinearPoly n := toMultilinearPoly (n := n) ω_S_harmonic

      have hq_deg : q.hasDegreeAtMost d := by
        have hd_deg : d ≤ harmonicExtensionDegree ω_S_slice := by
          simpa [harmonicExtensionDegree] using le_min hd hd'
        have h :=
          harmonicExtension_hasDegreeAtMost (n := n) (r := r) (f := ω_S_slice) d hd_deg hdeg_ω
        simpa [q, ω_S_harmonic] using h

      have hωT_eq :
          ωT =
            fun x : Fin n → Bool =>
              q.eval (fun i => if x i then 1 else 0) := by
        funext x
        have hmulti : IsMultilinearFn ω_S_harmonic :=
          (harmonicExtension_spec (n := n) (r := r) ω_S_slice).multilinear
        have hinterp :
            q.eval (fun i => if x i then 1 else 0) =
              ω_S_harmonic (fun i => if x i then 1 else 0) := by
          simpa [q] using
            (toMultilinearPoly_eval_eq_of_multilinear (n := n) (F := ω_S_harmonic) hmulti
              (fun i => if x i then 1 else 0))
        simp [ωT, hinterp]

      -- Compute the top coefficient `q.coeff S` by expanding `ω_S` in the monomial basis.
      have hq_coeff :
          q.coeff S =
            ((Nat.choose n d - Nat.choose n (d - 1) : ℝ) / (Nat.choose n d : ℝ)) /
              (Real.sqrt (p * (1 - p)) ^ d) := by
        let L : (Slice n r → ℝ) →ₗ[ℝ] MultilinearPoly n :=
          (toMultilinearPolyLinearMap n).comp
            (harmonicExtensionLinearMap (n := n) (r := r) (Nat.le_of_lt hrn_lt))
        have hqL : q = L ω_S_slice := by
          rfl

        -- `a U`: the coefficient of the monomial `∏_{i∈U} x_i` in `ω_S`, for `U ⊆ S`.
        let a : Finset (Fin n) → ℝ :=
          fun U =>
            ((-p) ^ (d - U.card)) / (Real.sqrt (p * (1 - p)) ^ d)

        have hω_expand :
            ω_S_slice =
              ∑ U ∈ S.powerset, (a U) •
                (restrictSlice (n := n) (r := r) (MultilinearPoly.basisPoly (n := n) U)) := by
          funext T
          -- Expand the product ∏_{i∈S} ((x_i - p)/sqrt(p(1-p))) by binomial expansion.
          have hden : Real.sqrt (p * (1 - p)) ^ d =
              ∏ _i ∈ S, Real.sqrt (p * (1 - p)) := by
            simp [hS]
          have hω :
              ω_S_slice T =
                (∏ i ∈ S, ((if i ∈ T.1 then (1 : ℝ) else 0) - p) / Real.sqrt (p * (1 - p))) := by
            simp [ω_S_slice, ω_S, MultilinearPoly.cubeCharacter]
          -- Pull out the common denominator `sqrt(p(1-p))^d`.
          have hω' :
              ω_S_slice T =
                (∏ i ∈ S, ((if i ∈ T.1 then (1 : ℝ) else 0) - p)) /
                  (Real.sqrt (p * (1 - p)) ^ d) := by
            -- `∏ (x_i / c) = (∏ x_i) / c^|S|`.
            have hconst :
                (∏ _i ∈ S, (Real.sqrt (p * (1 - p)))⁻¹) =
                  (Real.sqrt (p * (1 - p)) ^ d)⁻¹ := by
              simp [hden, Finset.prod_const]
            have hprod :
                (∏ i ∈ S, ((if i ∈ T.1 then (1 : ℝ) else 0) - p) / Real.sqrt (p * (1 - p))) =
                  (∏ i ∈ S, ((if i ∈ T.1 then (1 : ℝ) else 0) - p)) *
                    (Real.sqrt (p * (1 - p)) ^ d)⁻¹ := by
              simp [div_eq_mul_inv, Finset.prod_mul_distrib, hconst]
            calc
              ω_S_slice T =
                  (∏ i ∈ S, ((if i ∈ T.1 then (1 : ℝ) else 0) - p) / Real.sqrt (p * (1 - p))) := hω
              _ =
                  (∏ i ∈ S, ((if i ∈ T.1 then (1 : ℝ) else 0) - p)) *
                    (Real.sqrt (p * (1 - p)) ^ d)⁻¹ := hprod
              _ =
                  (∏ i ∈ S, ((if i ∈ T.1 then (1 : ℝ) else 0) - p)) /
                    (Real.sqrt (p * (1 - p)) ^ d) := by
                simp [div_eq_mul_inv]
          have hexpand :=
            (Finset.prod_add
              (fun i : Fin n => (if i ∈ T.1 then (1 : ℝ) else 0))
              (fun _ : Fin n => (-p)) S)
          have hexpand' :
              (∏ i ∈ S, ((if i ∈ T.1 then (1 : ℝ) else 0) - p)) =
                ∑ U ∈ S.powerset,
                  (∏ i ∈ U, (if i ∈ T.1 then (1 : ℝ) else 0)) *
                    (∏ i ∈ S \ U, (-p)) := by
            simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hexpand
          -- the constant product over `S \ U` is a power
          have hconst_pow :
              ∀ U ∈ S.powerset,
                (∏ i ∈ S \ U, (-p)) = (-p) ^ (d - U.card) := by
            intro U hU
            have hUsub : U ⊆ S := Finset.mem_powerset.mp hU
            have hcard : (S \ U).card = d - U.card := by
              have hcard' : (S \ U).card = S.card - U.card := Finset.card_sdiff_of_subset hUsub
              simpa [hS] using hcard'
            simp [hcard]
          -- Identify the `U`-product with `restrictSlice (basisPoly U)` at `T`.
          have hprod_eq :
              ∀ U : Finset (Fin n),
                (∏ i ∈ U, (if i ∈ T.1 then (1 : ℝ) else 0)) =
                  restrictSlice (n := n) (r := r) (MultilinearPoly.basisPoly (n := n) U) T := by
            intro U
            classical
            -- `basisPoly U` evaluates to `∏_{i∈U} x_i`.
            unfold restrictSlice
            simp [MultilinearPoly.eval, MultilinearPoly.basisPoly, indicatorVec]
          simp [hω', div_eq_mul_inv, a, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rw [hexpand']
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl ?_
          intro U hU
          have hUsub : U ⊆ S := Finset.mem_powerset.mp hU
          have hcard : (S \ U).card = d - U.card := by
            have hcard' : (S \ U).card = S.card - U.card := Finset.card_sdiff_of_subset hUsub
            simpa [hS] using hcard'
          simp [hcard, hprod_eq U, mul_assoc, mul_left_comm, mul_comm]

        -- Apply the linear map `L` to the expansion and take the coefficient at `S`.
        have hq_sum :
            q.coeff S =
              ∑ U ∈ S.powerset, (a U) *
                (L (restrictSlice (n := n) (r := r) (MultilinearPoly.basisPoly (n := n) U))).coeff S := by
          have : q = L (∑ U ∈ S.powerset, (a U) •
              restrictSlice (n := n) (r := r) (MultilinearPoly.basisPoly (n := n) U)) := by
            simp [hqL, hω_expand]
          rw [this]
          simp [MultilinearPoly.coeff_sum]

        -- All terms except `U = S` vanish at coefficient `S`.
        have hterm0 :
            ∀ U ∈ S.powerset, U ≠ S →
              (L (restrictSlice (n := n) (r := r) (MultilinearPoly.basisPoly (n := n) U))).coeff S = 0 := by
          intro U hU hUS
          have hUsub : U ⊆ S := Finset.mem_powerset.mp hU
          have hUcard_lt : U.card < d := by
            have hss : U ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hUsub, hUS⟩
            have : U.card < S.card := Finset.card_lt_card hss
            simpa [hS] using this
          have hb_deg : (MultilinearPoly.basisPoly (n := n) U).hasDegreeAtMost U.card := by
            intro T hT
            by_cases hTU : T = U
            · subst hTU; exfalso; exact lt_irrefl _ hT
            · simp [MultilinearPoly.basisPoly, hTU]
          have hmem_poly :
              restrictSlice (n := n) (r := r) (MultilinearPoly.basisPoly (n := n) U) ∈
                _root_.Slice.Fourier.polyFilt n r U.card := by
            exact restrictSlice_mem_polyFilt_of_hasDegreeAtMost_degree (n := n) (r := r)
              (p := MultilinearPoly.basisPoly (n := n) U) (d := U.card) hb_deg
          have hdegU :
              ∀ s : ℕ, U.card < s →
                degreeProj (m := n) (k := r) s
                    (restrictSlice (n := n) (r := r) (MultilinearPoly.basisPoly (n := n) U)) = 0 := by
            intro s hs
            exact degreeProj_eq_zero_of_mem_polyFilt_of_gt (n := n) (r := r) (d := U.card) (s := s)
              hr hrn_lt _ hmem_poly hs
          have hUd_deg : U.card ≤ harmonicExtensionDegree
              (restrictSlice (n := n) (r := r) (MultilinearPoly.basisPoly (n := n) U)) := by
            -- `harmonicExtensionDegree` is `min r (n-r)`.
            have hUle : U.card ≤ d := by
              exact le_trans (by simpa using (Finset.card_le_card hUsub)) (le_of_eq hS)
            have : U.card ≤ min r (n - r) := le_trans hUle (le_min hd hd')
            simpa [harmonicExtensionDegree] using this
          have hcoeff0 :
              (toMultilinearPoly (n := n)
                  (harmonicExtension (n := n) (r := r)
                    (restrictSlice (n := n) (r := r) (MultilinearPoly.basisPoly (n := n) U)))).coeff S = 0 := by
            have hScard : U.card < S.card := by simpa [hS] using hUcard_lt
            exact harmonicExtension_coeff_zero_of_high_degree (n := n) (r := r)
              (f := restrictSlice (n := n) (r := r) (MultilinearPoly.basisPoly (n := n) U))
              (d := U.card) hUd_deg hdegU S hScard
          simpa [L, LinearMap.comp_apply, harmonicExtensionLinearMap,
            toMultilinearPolyLinearMap] using hcoeff0

        have hmain :
            q.coeff S =
              (a S) *
                (L (restrictSlice (n := n) (r := r) (MultilinearPoly.basisPoly (n := n) S))).coeff S := by
          have hS_mem : S ∈ S.powerset := by simp
          have :
              (∑ U ∈ S.powerset, a U *
                  (L (restrictSlice (n := n) (r := r) (MultilinearPoly.basisPoly (n := n) U))).coeff S) =
                a S *
                  (L (restrictSlice (n := n) (r := r) (MultilinearPoly.basisPoly (n := n) S))).coeff S := by
            classical
            refine Finset.sum_eq_single S ?_ ?_
            · intro U hU hUS
              have h0 := hterm0 U hU hUS
              simp [h0]
            · intro hnot
              exfalso
              exact hnot hS_mem
          simpa [hq_sum] using congrArg (fun z => z) this

        -- Evaluate the two remaining factors.
        have haS : a S = 1 / (Real.sqrt (p * (1 - p)) ^ d) := by
          have hcard : d - S.card = 0 := by
            simp [hS]
          unfold a
          rw [hcard]
          simp
        have hcoeffS :
            (L (restrictSlice (n := n) (r := r) (MultilinearPoly.basisPoly (n := n) S))).coeff S =
              (Nat.choose n d - Nat.choose n (d - 1) : ℝ) / (Nat.choose n d : ℝ) := by
          have :
              (L (restrictSlice (n := n) (r := r) (MultilinearPoly.basisPoly (n := n) S))).coeff S =
                (toMultilinearPoly (n := n)
                  (harmonicExtension (n := n) (r := r)
                    (restrictSlice (n := n) (r := r) (MultilinearPoly.basisPoly (n := n) S)))).coeff S := by
            rfl
          rw [this]
          have hrn_le : r ≤ n := Nat.le_of_lt hrn_lt
          exact
            (MultilinearPoly.basisPoly_harmonicProjection_coeff_self_eq_choose_ratio (n := n) (r := r) (d := d)
              (hrn := hrn_le) hd hd' hdpos h2d_le_n S hS)

        have : q.coeff S = (a S) * ((Nat.choose n d - Nat.choose n (d - 1) : ℝ) / (Nat.choose n d : ℝ)) := by
          have hmain' := hmain
          rw [hcoeffS] at hmain'
          exact hmain'
        calc
          q.coeff S =
              (a S) * ((Nat.choose n d - Nat.choose n (d - 1) : ℝ) / (Nat.choose n d : ℝ)) := this
          _ =
              (1 / (Real.sqrt (p * (1 - p)) ^ d)) *
                ((Nat.choose n d - Nat.choose n (d - 1) : ℝ) / (Nat.choose n d : ℝ)) := by
            rw [haS]
          _ =
              ((Nat.choose n d - Nat.choose n (d - 1) : ℝ) / (Nat.choose n d : ℝ)) /
                (Real.sqrt (p * (1 - p)) ^ d) := by
            calc
              (1 / (Real.sqrt (p * (1 - p)) ^ d)) *
                  ((Nat.choose n d - Nat.choose n (d - 1) : ℝ) / (Nat.choose n d : ℝ)) =
                  (Real.sqrt (p * (1 - p)) ^ d)⁻¹ *
                    ((Nat.choose n d - Nat.choose n (d - 1) : ℝ) / (Nat.choose n d : ℝ)) := by
                simp [div_eq_mul_inv]
              _ =
                  ((Nat.choose n d - Nat.choose n (d - 1) : ℝ) / (Nat.choose n d : ℝ)) *
                    (Real.sqrt (p * (1 - p)) ^ d)⁻¹ := by
                simpa using
                  (mul_comm
                    ((Real.sqrt (p * (1 - p)) ^ d)⁻¹)
                    ((Nat.choose n d - Nat.choose n (d - 1) : ℝ) / (Nat.choose n d : ℝ)))
              _ =
                  ((Nat.choose n d - Nat.choose n (d - 1) : ℝ) / (Nat.choose n d : ℝ)) /
                    (Real.sqrt (p * (1 - p)) ^ d) := by
                simp [div_eq_mul_inv]

      have hc_eq :
          c = (Nat.choose n d - Nat.choose n (d - 1) : ℝ) / (Nat.choose n d : ℝ) := by
        -- Convert `cubeFourierCoeff` to a monomial coefficient using `q`.
        have hS' : S.card = d := hS
        have hq_deg' : q.hasDegreeAtMost S.card := by simpa [hS'] using hq_deg
        have hcube :
            MultilinearPoly.cubeFourierCoeff n p (fun x : Fin n → Bool =>
              q.eval (fun i => if x i then 1 else 0)) S =
              (Real.sqrt (p * (1 - p))) ^ S.card * q.coeff S := by
          simpa using
            (MultilinearPoly.cubeFourierCoeff_eval_eq_sqrt_pow_mul_coeff_of_hasDegreeAtMost
              (n := n) (p := p) hp_pos hp_lt_one q S hq_deg')
        have hsqrt_ne :
            Real.sqrt (p * (1 - p)) ^ d ≠ 0 := by
          have hp1p_pos : 0 < p * (1 - p) := mul_pos hp_pos (sub_pos.mpr hp_lt_one)
          have hsqrt_ne' : Real.sqrt (p * (1 - p)) ≠ 0 := Real.sqrt_ne_zero'.mpr hp1p_pos
          exact pow_ne_zero d hsqrt_ne'
        have hc_eq' :
            c = (Real.sqrt (p * (1 - p)) ^ d) * q.coeff S := by
          simpa [c, hωT_eq, hS] using hcube
        calc
          c = (Real.sqrt (p * (1 - p)) ^ d) * q.coeff S := hc_eq'
          _ =
              (Real.sqrt (p * (1 - p)) ^ d) *
                (((Nat.choose n d - Nat.choose n (d - 1) : ℝ) / (Nat.choose n d : ℝ)) /
                  (Real.sqrt (p * (1 - p)) ^ d)) := by
            simp [hq_coeff]
          _ = (Nat.choose n d - Nat.choose n (d - 1) : ℝ) / (Nat.choose n d : ℝ) := by
            simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc, hsqrt_ne]

      -- Turn the exact value of `c` into the desired lower bound.
      have hp1p_pos : 0 < p * (1 - p) := mul_pos hp_pos (sub_pos.mpr hp_lt_one)
      have hp1p_le : p * (1 - p) ≤ (1 / 4 : ℝ) := by
        have hsq : 0 ≤ (p - (1 / 2 : ℝ)) ^ 2 := sq_nonneg (p - (1 / 2 : ℝ))
        nlinarith
      have hchoose_ne : (Nat.choose n d : ℝ) ≠ 0 := by
        have : 0 < Nat.choose n d := Nat.choose_pos hd_le_n
        exact_mod_cast (ne_of_gt this)
      have hratio :
          (Nat.choose n (d - 1) : ℝ) / (Nat.choose n d : ℝ) =
            (d : ℝ) / (n - d + 1 : ℝ) := by
        -- `C(n, d) · d = C(n, d - 1) · (n - d + 1)`
        have hnat :
            Nat.choose n d * d = Nat.choose n (d - 1) * (n - d + 1) := by
          have h :=
            Nat.choose_succ_right_eq n (d - 1)
          have hd1 : d - 1 + 1 = d := Nat.sub_add_cancel (Nat.succ_le_iff.mp hdpos)
          have hnd : n - (d - 1) = n - d + 1 := by
            omega
          simpa [hd1, hnd, Nat.mul_comm] using h
        have hnatR :
            (Nat.choose n d : ℝ) * (d : ℝ) =
              (Nat.choose n (d - 1) : ℝ) * (n - d + 1 : ℝ) := by
          exact_mod_cast hnat
        have hnd_pos : 0 < (n : ℝ) - d + 1 := by
          have hnd_pos_nat : 0 < n - d + 1 := by omega
          have hnd_pos' : 0 < (n - d + 1 : ℝ) := by exact_mod_cast hnd_pos_nat
          simpa [Nat.cast_add, Nat.cast_sub, hd_le_n] using hnd_pos'
        field_simp [hchoose_ne, hnd_pos.ne']
        simpa [mul_comm, mul_left_comm, mul_assoc] using hnatR.symm

      have hc_lower :
          1 - (1 / 4 : ℝ) * δ ≤ (Nat.choose n d - Nat.choose n (d - 1) : ℝ) / (Nat.choose n d : ℝ) := by
        have :
            (Nat.choose n d - Nat.choose n (d - 1) : ℝ) / (Nat.choose n d : ℝ) =
              1 - (Nat.choose n (d - 1) : ℝ) / (Nat.choose n d : ℝ) := by
          field_simp [hchoose_ne]
        rw [this, hratio]
        -- Bound `d/(n-d+1)` by `d^2/(4p(1-p)n)`.
        have hn_posR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
        have hnd_pos : 0 < (n : ℝ) - d + 1 := by
          have hnd_pos_nat : 0 < n - d + 1 := by omega
          have hnd_pos' : 0 < (n - d + 1 : ℝ) := by exact_mod_cast hnd_pos_nat
          simpa [Nat.cast_add, Nat.cast_sub, hd_le_n] using hnd_pos'
        have hNat_le : (n : ℝ) ≤ (d : ℝ) * (n - d + 1 : ℝ) := by
          have hNat : n ≤ d * (n - d + 1) := by
            have hNat' : n ≤ n + (d - 1) * (n - d) := by
              exact Nat.le_add_right _ _
            have hNat'' : d * (n - d + 1) = n + (d - 1) * (n - d) := by
              have hd1 : d = (d - 1) + 1 := (Nat.sub_add_cancel (Nat.succ_le_iff.mp hdpos)).symm
              calc
                d * (n - d + 1) = d * (n - d) + d := by
                  simp [Nat.mul_add]
                _ = ((d - 1) + 1) * (n - d) + d := by
                  nth_rewrite 1 [hd1]
                  rfl
                _ = (d - 1) * (n - d) + (n - d) + d := by
                  simp [Nat.add_mul, Nat.add_assoc]
                _ = (d - 1) * (n - d) + (n - d + d) := by
                  exact (Nat.add_assoc ((d - 1) * (n - d)) (n - d) d)
                _ = (d - 1) * (n - d) + n := by
                  simp [Nat.sub_add_cancel hd_le_n]
                _ = n + (d - 1) * (n - d) := by
                  simpa using (Nat.add_comm ((d - 1) * (n - d)) n)
            have hNat''symm : n + (d - 1) * (n - d) = d * (n - d + 1) := hNat''.symm
            simp [hNat''symm] at hNat'
            exact hNat'
          exact_mod_cast hNat
        have hfrac_le_d2n :
            (d : ℝ) / (n - d + 1 : ℝ) ≤ (d : ℝ) ^ 2 / (n : ℝ) := by
          have hd_nonneg : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
          have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_posR
          have hnd_ne : (n - d + 1 : ℝ) ≠ 0 := ne_of_gt hnd_pos
          -- From `n ≤ d*(n-d+1)`, divide by `n*(n-d+1)` and multiply by `d`.
          have :
              (1 : ℝ) / (n - d + 1 : ℝ) ≤ (d : ℝ) / (n : ℝ) := by
            have hpos : 0 < (n : ℝ) * (n - d + 1 : ℝ) := mul_pos hn_posR hnd_pos
            have :
                (n : ℝ) / ((n : ℝ) * (n - d + 1 : ℝ)) ≤
                  ((d : ℝ) * (n - d + 1 : ℝ)) / ((n : ℝ) * (n - d + 1 : ℝ)) := by
              exact div_le_div_of_nonneg_right hNat_le (le_of_lt hpos)
            have hL : (n : ℝ) / ((n : ℝ) * (n - d + 1 : ℝ)) = (1 : ℝ) / (n - d + 1 : ℝ) := by
              field_simp [hn_ne, hnd_ne, mul_assoc]
            have hR :
                ((d : ℝ) * (n - d + 1 : ℝ)) / ((n : ℝ) * (n - d + 1 : ℝ)) = (d : ℝ) / (n : ℝ) := by
              field_simp [hn_ne, hnd_ne, mul_assoc]
            simpa [hL, hR] using this
          have : (d : ℝ) * ((1 : ℝ) / (n - d + 1 : ℝ)) ≤ (d : ℝ) * ((d : ℝ) / (n : ℝ)) :=
            mul_le_mul_of_nonneg_left this hd_nonneg
          simpa [div_eq_mul_inv, pow_two, mul_assoc, mul_left_comm, mul_comm] using this
        have hfrac_le_delta4 :
            (d : ℝ) ^ 2 / (n : ℝ) ≤ (1 / 4 : ℝ) * δ := by
          -- `δ/4 = d^2 / (4 p(1-p) n) ≥ d^2 / n` since `p(1-p) ≤ 1/4`.
          have hp1p_ne : (p * (1 - p)) ≠ 0 := ne_of_gt hp1p_pos
          have h4_le : (1 : ℝ) ≤ (1 / (4 * (p * (1 - p)))) := by
            have hpos : 0 < (4 * (p * (1 - p))) := by nlinarith [hp1p_pos]
            have hle : 4 * (p * (1 - p)) ≤ 1 := by nlinarith [hp1p_le]
            have := one_div_le_one_div_of_le hpos hle
            simpa [one_div, mul_assoc, mul_left_comm, mul_comm] using this
          have hδ :
              (1 / 4 : ℝ) * δ = (1 / (4 * (p * (1 - p)))) * ((d : ℝ) ^ 2 / (n : ℝ)) := by
            simp [δ, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
          rw [hδ]
          have hnonneg : 0 ≤ (d : ℝ) ^ 2 / (n : ℝ) :=
            div_nonneg (sq_nonneg (d : ℝ)) (le_of_lt hn_posR)
          have := mul_le_mul_of_nonneg_right h4_le hnonneg
          simpa [one_mul] using this
        have hratio_le :
            (d : ℝ) / (n - d + 1 : ℝ) ≤ (1 / 4 : ℝ) * δ :=
          le_trans hfrac_le_d2n hfrac_le_delta4
        linarith

      simpa [hc_eq] using hc_lower

  -- Combine the two bounds. (The paper states `O(δ)`; we keep an explicit constant.)
  have hfinal0 :
      errorSq ≤ (29 + 2 * (1 / 4 : ℝ)) * δ := by
    have := character_invariance_bound_of_cubeL2Sq_upper_and_coeff_lower_const
      (ωT := ωT) (errorSq := errorSq) (c := c) (δ := δ) (A := 29) (B := (1 / 4 : ℝ))
      herr' hωT hc
    simpa using this
  have hfinal : errorSq ≤ (32 : ℝ) * δ := by
    -- `29 + 2*(1/4) = 59/2 ≤ 32`.
    have hδ_nonneg : 0 ≤ δ := by
      exact div_nonneg (sq_nonneg (d : ℝ)) (le_of_lt (mul_pos hp1p_pos hn_posR))
    have hconst : (29 + 2 * (1 / 4 : ℝ)) ≤ (32 : ℝ) := by norm_num
    have : (29 + 2 * (1 / 4 : ℝ)) * δ ≤ (32 : ℝ) * δ :=
      mul_le_mul_of_nonneg_right hconst hδ_nonneg
    exact le_trans hfinal0 this
  simpa [δ, mul_assoc] using hfinal
