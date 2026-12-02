import Invariance.FKMW.L2Invariance.ScalarPLikeBound
import Slice.Harmonic.NormComparison
open Finset

/-!
# Step C of Lemma 5.2: L2 invariance for p-like slice sizes

This file proves Step C of the proof of Lemma 5.2 of Filmus–Kindler–Mossel–Wimmer in the form
used by the similar-slices argument (Lemma 5.5):

* `sliceL2Scalar(ℓ,s)` is the degree-`s` scalar for the quadratic form
  `Q_ℓ(f) = E_{T∼ν_ℓ}[(harmonicExtension f)(1_T)^2]` (see
  `Invariance.FKMW.L2Invariance.Eigenvalues`).
* `degreeDiagConst n r p s` is the explicit degree scalar for the cube/product measure
  (see `Slice.Harmonic.NormComparison`).

Under the p-like hypothesis `isPLikeSlice n ℓ p`, for degrees `s ≤ d` the scalars satisfy
`sliceL2Scalar(ℓ,s) ≤ K(d) * degreeDiagConst(p,s)` with `K(d) = plikeScalarFactor n p d`. Summed
over degrees, this gives `Q_ℓ(f) ≤ K(d) * E_{μ_p}[(harmonicExtension f)^2]` for every function
supported on degrees `≤ d`.
-/

namespace Invariance.FKMW
open Slice Boolean

open BigOperators Real

/-! ## Relating slice scalars to the `sliceChooseRatio` -/

lemma degreeDiagConst_eq_pMulOneSub_mul_inv_sliceChooseRatio
    {n r s : ℕ} (p : ℝ) :
    degreeDiagConst n r p s =
      (p * (1 - p)) ^ s * (sliceChooseRatio n r s)⁻¹ := by
  -- `sliceChooseRatio n r s = choose(n-2s,r-s)/choose(n,r)`, so its inverse is
  -- `choose(n,r)/choose(n-2s,r-s)`.
  simp [degreeDiagConst, sliceChooseRatio, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]

lemma sliceL2Scalar_eq_sliceChooseRatio_div_sliceChooseRatio
    {n r ℓ s : ℕ} [DecidableEq (Fin n)] [Nonempty (Slice n r)]
    (hr : 0 < r) (hrn : r < n) (hℓn : ℓ ≤ n)
    (hsdeg : s ≤ min r (n - r)) (hsℓ : s ≤ ℓ) :
    sliceL2Scalar (n := n) (r := r) (ℓ := ℓ) hr hrn hℓn s =
      sliceChooseRatio n ℓ s / sliceChooseRatio n r s := by
  -- Use the explicit choose-ratio expression for `sliceL2Scalar` and regroup.
  have h :=
    sliceL2Scalar_eq_choose_ratio_div_choose_ratio (n := n) (r := r) (ℓ := ℓ) (s := s)
      (hr := hr) (hrn := hrn) (hℓn := hℓn) hsdeg hsℓ
  simpa [sliceChooseRatio, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using h

/-! ## A coarse scalar comparison (p-like) -/

/-- The comparison factor `K(d) = (1 + 4d²/n) * (1 + d * (sqrt(p(1-p)/n) / (p(1-p))) * (e - 1))`
between the slice and product-measure degree-`d` scalars for a p-like slice size. -/
noncomputable def plikeScalarFactor (n : ℕ) (p : ℝ) (d : ℕ) : ℝ :=
  (1 + 4 * (d : ℝ) ^ 2 / n) *
    (1 + ((d : ℝ) * (Real.sqrt (p * (1 - p) / n) / (p * (1 - p)))) * (Real.exp 1 - 1))

lemma sliceChooseRatio_le_mul_pMulOneSub_p_pow_of_isPLikeSlice
    {n ℓ d : ℕ} (p : ℝ)
    (hn : 0 < n) (hℓ_pos : 0 < ℓ) (hℓ_lt : ℓ < n) (hℓn : ℓ ≤ n)
    (hp : BernoulliPData p)
    (hplike : isPLikeSlice n ℓ p)
    (hd : d ≤ ℓ) (hd' : d ≤ n - ℓ)
    (hd_sq_n : (2 * d) ^ 2 ≤ n)
    (hdx : (d : ℝ) * (Real.sqrt (p * (1 - p) / n) / (p * (1 - p))) ≤ 1) :
    sliceChooseRatio n ℓ d ≤
      plikeScalarFactor n p d * (p * (1 - p)) ^ d := by
  classical
  -- Step 1: compare the choose ratio to `(q(1-q))^d`, up to `1 + 4 d^2/n`.
  set q : ℝ := (ℓ : ℝ) / n
  have hq_le :
      sliceChooseRatio n ℓ d ≤ (1 + 4 * (d : ℝ) ^ 2 / n) * (q * (1 - q)) ^ d := by
    simpa [q, plikeScalarFactor] using
      (sliceChooseRatio_le_one_add_mul_qMulOneSub_q_pow (n := n) (ℓ := ℓ) (d := d)
        hn hℓ_pos hℓn hd hd' hd_sq_n)
  -- Step 2: compare `(q(1-q))^d` to `(p(1-p))^d` using p-likeness.
  have hqpp :
      (q * (1 - q)) ^ d ≤
        (p * (1 - p)) ^ d *
          (1 + ((d : ℝ) * (Real.sqrt (p * (1 - p) / n) / (p * (1 - p)))) *
            (Real.exp 1 - 1)) := by
    simpa [q] using
      (qMulOneSub_q_pow_le_pMulOneSub_p_pow_of_isPLikeSlice (n := n) (ℓ := ℓ) (d := d) p
        hp hℓ_pos hℓ_lt hplike hdx)
  have hnonneg :
      0 ≤ 1 + 4 * (d : ℝ) ^ 2 / n := by
    have : 0 ≤ 4 * (d : ℝ) ^ 2 / n := by positivity
    linarith
  calc
    sliceChooseRatio n ℓ d
        ≤ (1 + 4 * (d : ℝ) ^ 2 / n) * (q * (1 - q)) ^ d := hq_le
    _ ≤ (1 + 4 * (d : ℝ) ^ 2 / n) *
          ((p * (1 - p)) ^ d *
            (1 + ((d : ℝ) * (Real.sqrt (p * (1 - p) / n) / (p * (1 - p)))) *
              (Real.exp 1 - 1))) := by
          exact mul_le_mul_of_nonneg_left hqpp hnonneg
    _ = plikeScalarFactor n p d * (p * (1 - p)) ^ d := by
          simp [plikeScalarFactor, mul_left_comm, mul_comm]

/-- For a p-like slice size `ℓ` and `d ≤ min r (n - r)`, `d ≤ ℓ, n - ℓ`, `(2d)² ≤ n` and
`d * sqrt(p(1-p)/n) / (p(1-p)) ≤ 1`, the degree-`d` slice scalar is at most
`plikeScalarFactor n p d * degreeDiagConst n r p d`. -/
lemma sliceL2Scalar_le_mul_degreeDiagConst_of_isPLikeSlice
    {n r ℓ d : ℕ} [DecidableEq (Fin n)] [Nonempty (Slice n r)]
    (hr : 0 < r) (hrn : r < n) (hℓn : ℓ ≤ n)
    (p : ℝ)
    (hn : 0 < n) (hℓ_pos : 0 < ℓ) (hℓ_lt : ℓ < n)
    (hp : BernoulliPData p)
    (hplike : isPLikeSlice n ℓ p)
    (hdℓ : d ≤ ℓ) (hdnℓ : d ≤ n - ℓ)
    (hsdeg : d ≤ min r (n - r))
    (hd_sq_n : (2 * d) ^ 2 ≤ n)
    (hdx : (d : ℝ) * (Real.sqrt (p * (1 - p) / n) / (p * (1 - p))) ≤ 1) :
    sliceL2Scalar (n := n) (r := r) (ℓ := ℓ) hr hrn hℓn d ≤
      plikeScalarFactor n p d * degreeDiagConst n r p d := by
  -- Rewrite both scalars using `sliceChooseRatio`.
  have hsdeg' : d ≤ min r (n - r) := hsdeg
  have hsℓ : d ≤ ℓ := hdℓ
  have hslice :=
    sliceL2Scalar_eq_sliceChooseRatio_div_sliceChooseRatio (n := n) (r := r) (ℓ := ℓ) (s := d)
      (hr := hr) (hrn := hrn) (hℓn := hℓn) hsdeg' hsℓ
  -- `degreeDiagConst = (p(1-p))^d * (sliceChooseRatio n r d)⁻¹`.
  have hdeg := degreeDiagConst_eq_pMulOneSub_mul_inv_sliceChooseRatio (n := n) (r := r) (s := d) p
  -- Compare the numerators `sliceChooseRatio n ℓ d ≤ K * (p(1-p))^d` and multiply by `1/sliceChooseRatio n r d`.
  have hnum :
      sliceChooseRatio n ℓ d ≤ plikeScalarFactor n p d * (p * (1 - p)) ^ d :=
    sliceChooseRatio_le_mul_pMulOneSub_p_pow_of_isPLikeSlice (n := n) (ℓ := ℓ) (d := d) p
      hn hℓ_pos hℓ_lt hℓn hp hplike hdℓ hdnℓ hd_sq_n hdx
  -- `sliceChooseRatio n r d` is positive for `d ≤ min r (n-r)`.
  have hrn_le : r ≤ n := le_of_lt hrn
  have hd_le_r : d ≤ r := le_trans hsdeg (Nat.min_le_left _ _)
  have hd_le_nr : d ≤ n - r := le_trans hsdeg (Nat.min_le_right _ _)
  have hchoose_pos : 0 < Nat.choose (n - 2 * d) (r - d) := by
    have hle : r - d ≤ n - 2 * d := by omega
    exact Nat.choose_pos hle
  have hchoose_posR : (0 : ℝ) < (Nat.choose (n - 2 * d) (r - d) : ℝ) := Nat.cast_pos.mpr hchoose_pos
  have hchoose_nr_pos : 0 < Nat.choose n r := Nat.choose_pos hrn_le
  have hchoose_nr_posR : (0 : ℝ) < (Nat.choose n r : ℝ) := Nat.cast_pos.mpr hchoose_nr_pos
  have hden_pos : 0 < sliceChooseRatio n r d := by
    unfold sliceChooseRatio
    exact div_pos hchoose_posR hchoose_nr_posR
  have hden_nonneg : 0 ≤ (sliceChooseRatio n r d)⁻¹ := by
    exact inv_nonneg.2 (le_of_lt hden_pos)
  have hmul := mul_le_mul_of_nonneg_right hnum hden_nonneg
  -- `hslice` gives `sliceL2Scalar = sliceChooseRatio ℓ * inv(sliceChooseRatio r)` and `hdeg`
  -- gives `degreeDiagConst = (p(1-p))^d * inv(sliceChooseRatio r)`, so `hmul` is the claim up
  -- to the order of multiplication.
  simpa [hslice, hdeg, div_eq_mul_inv, plikeScalarFactor, mul_assoc, mul_left_comm, mul_comm] using hmul

lemma plikeScalarFactor_mono_d
    {n d d' : ℕ} {p : ℝ} (hn : 0 < n) (hdd' : d ≤ d')
    (hp : BernoulliPData p) :
    plikeScalarFactor n p d ≤ plikeScalarFactor n p d' := by
  -- Both factors are monotone in `d` since they are `1 + const * d` / `1 + const * d^2`.
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hp1p_nonneg : 0 ≤ p * (1 - p) := hp.prod_nonneg
  have h1 :
      1 + 4 * (d : ℝ) ^ 2 / n ≤ 1 + 4 * (d' : ℝ) ^ 2 / n := by
    have hsq : (d : ℝ) ^ 2 ≤ (d' : ℝ) ^ 2 := by
      have hdd'R : (d : ℝ) ≤ d' := by exact_mod_cast hdd'
      exact sq_le_sq' (by linarith) hdd'R
    have hmul : 4 * (d : ℝ) ^ 2 / n ≤ 4 * (d' : ℝ) ^ 2 / n := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num)) (le_of_lt hn_pos)
    linarith
  have hδ_nonneg : 0 ≤ Real.sqrt (p * (1 - p) / n) / (p * (1 - p)) :=
    div_nonneg (Real.sqrt_nonneg _) hp1p_nonneg
  have hnonnegC : 0 ≤ (Real.exp 1 - 1) := by
    have : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)
    linarith
  have h2 :
      1 + ((d : ℝ) * (Real.sqrt (p * (1 - p) / n) / (p * (1 - p)))) * (Real.exp 1 - 1) ≤
        1 + ((d' : ℝ) * (Real.sqrt (p * (1 - p) / n) / (p * (1 - p)))) * (Real.exp 1 - 1) := by
    have hdd'R : (d : ℝ) ≤ d' := by exact_mod_cast hdd'
    have hmul' :
        (d : ℝ) * (Real.sqrt (p * (1 - p) / n) / (p * (1 - p))) ≤
          (d' : ℝ) * (Real.sqrt (p * (1 - p) / n) / (p * (1 - p))) :=
      mul_le_mul_of_nonneg_right hdd'R hδ_nonneg
    have hmul'' :
        ((d : ℝ) * (Real.sqrt (p * (1 - p) / n) / (p * (1 - p)))) * (Real.exp 1 - 1) ≤
          ((d' : ℝ) * (Real.sqrt (p * (1 - p) / n) / (p * (1 - p)))) * (Real.exp 1 - 1) :=
      mul_le_mul_of_nonneg_right hmul' hnonnegC
    linarith
  have hnonneg1 : 0 ≤ 1 + 4 * (d : ℝ) ^ 2 / n := by positivity
  have hnonneg2 : 0 ≤ 1 + ((d : ℝ) * (Real.sqrt (p * (1 - p) / n) / (p * (1 - p)))) * (Real.exp 1 - 1) := by
    have hterm : 0 ≤ ((d : ℝ) * (Real.sqrt (p * (1 - p) / n) / (p * (1 - p)))) * (Real.exp 1 - 1) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hδ_nonneg) hnonnegC
    linarith
  have hnonneg2' : 0 ≤ 1 + 4 * (d' : ℝ) ^ 2 / n := by positivity
  calc plikeScalarFactor n p d
      = (1 + 4 * (d : ℝ) ^ 2 / n) *
          (1 + ((d : ℝ) * (Real.sqrt (p * (1 - p) / n) / (p * (1 - p)))) * (Real.exp 1 - 1)) := rfl
    _ ≤ (1 + 4 * (d' : ℝ) ^ 2 / n) *
          (1 + ((d' : ℝ) * (Real.sqrt (p * (1 - p) / n) / (p * (1 - p)))) * (Real.exp 1 - 1)) := by
        apply mul_le_mul h1 h2 hnonneg2 hnonneg2'
    _ = plikeScalarFactor n p d' := rfl

/-- The bound of `sliceL2Scalar_le_mul_degreeDiagConst_of_isPLikeSlice` at every degree `s ≤ d`,
with the factor `plikeScalarFactor n p d` for the top degree `d`. -/
lemma sliceL2Scalar_le_mul_degreeDiagConst_of_isPLikeSlice_of_le
    {n r ℓ d s : ℕ} [DecidableEq (Fin n)] [Nonempty (Slice n r)]
    (hr : 0 < r) (hrn : r < n) (hℓn : ℓ ≤ n)
    (p : ℝ)
    (hn : 0 < n) (hℓ_pos : 0 < ℓ) (hℓ_lt : ℓ < n)
    (hp : BernoulliPData p)
    (hplike : isPLikeSlice n ℓ p)
    (hdℓ : d ≤ ℓ) (hdnℓ : d ≤ n - ℓ)
    (hsdeg : d ≤ min r (n - r))
    (hd_sq_n : (2 * d) ^ 2 ≤ n)
    (hs_le : s ≤ d)
    (hdx : (d : ℝ) * (Real.sqrt (p * (1 - p) / n) / (p * (1 - p))) ≤ 1) :
    sliceL2Scalar (n := n) (r := r) (ℓ := ℓ) hr hrn hℓn s ≤
      plikeScalarFactor n p d * degreeDiagConst n r p s := by
  have hsdeg' : s ≤ min r (n - r) := le_trans hs_le hsdeg
  have hsℓ : s ≤ ℓ := le_trans hs_le hdℓ
  have hsnℓ : s ≤ n - ℓ := le_trans hs_le hdnℓ
  have hs_sq_n : (2 * s) ^ 2 ≤ n := by
    have hsd : 2 * s ≤ 2 * d := Nat.mul_le_mul_left 2 hs_le
    have hsd2 : (2 * s) ^ 2 ≤ (2 * d) ^ 2 := Nat.pow_le_pow_left hsd 2
    exact le_trans hsd2 hd_sq_n
  have hsx :
      (s : ℝ) * (Real.sqrt (p * (1 - p) / n) / (p * (1 - p))) ≤ 1 := by
    have hs_leR : (s : ℝ) ≤ d := by exact_mod_cast hs_le
    have hδ_nonneg : 0 ≤ Real.sqrt (p * (1 - p) / n) / (p * (1 - p)) := by
      exact div_nonneg (Real.sqrt_nonneg _) hp.prod_nonneg
    have := mul_le_mul_of_nonneg_right hs_leR hδ_nonneg
    exact le_trans this hdx
  have hbase :=
    sliceL2Scalar_le_mul_degreeDiagConst_of_isPLikeSlice (n := n) (r := r) (ℓ := ℓ) (d := s)
      (hr := hr) (hrn := hrn) (hℓn := hℓn) (p := p) hn hℓ_pos hℓ_lt hp hplike
      hsℓ hsnℓ hsdeg' hs_sq_n hsx
  -- Enlarge the prefactor from `s` to `d`.
  have hmono : plikeScalarFactor n p s ≤ plikeScalarFactor n p d :=
    plikeScalarFactor_mono_d (n := n) (p := p) hn hs_le hp
  have hdeg_nonneg : 0 ≤ degreeDiagConst n r p s := by
    -- `degreeDiagConst` is nonnegative when `0<p<1`.
    have hp1p_nonneg : 0 ≤ p * (1 - p) := hp.prod_nonneg
    have hpow_nonneg : 0 ≤ (p * (1 - p)) ^ s := pow_nonneg hp1p_nonneg _
    simp only [degreeDiagConst]
    exact div_nonneg (mul_nonneg hpow_nonneg (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  -- Apply monotonicity: `K(s) * c(s) ≤ K(d) * c(s)` and chain.
  have hbase' :
      sliceL2Scalar (n := n) (r := r) (ℓ := ℓ) hr hrn hℓn s ≤
        plikeScalarFactor n p d * degreeDiagConst n r p s := by
    have := le_trans hbase (by
      exact mul_le_mul_of_nonneg_right hmono hdeg_nonneg)
    simpa [mul_assoc, mul_left_comm, mul_comm] using this
  exact hbase'

end Invariance.FKMW
