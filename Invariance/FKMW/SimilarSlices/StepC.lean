import Invariance.FKMW.L2Invariance.PLike
import Slice.Harmonic.NormComparison
import Invariance.FKMW.L2Invariance.Diagonalization
import Invariance.FKMW.SimilarSlices.PLikeSizeBounds
import Slice.Harmonic.Gaussian.Measure
import Slice.Harmonic.DegreeProjection
open Finset

/-!
# L² invariance on p-like slices, by degree decomposition

The upper bound of Lemma 5.2 of Filmus–Kindler–Mossel–Wimmer in the form used by the
similar-slices argument (`l2_invariance_plike_slices_size`): for `g` on the `r`-slice of degree
at most `d`, `p = r/n ∈ (0, 1/2]`, `n ≥ d²/(p(1-p))` and a p-like `ℓ` with `0 < ℓ < n`,
  `E_{T∼ν_ℓ}[P(1_T)²] ≤ plikeScalarFactor n p d · gaussianMeanP n p (P²)`,
where `P` is the harmonic extension of `g`. The proof combines
1. the diagonalization of `Q_ℓ(f) = E_{T∼ν_ℓ}[(harmonicExtension f)(1_T)²]` by degree;
2. the diagonalization of the Gaussian quadratic form `gaussianMeanP n p (P²)` by `degreeDiagConst`;
3. the scalar comparison for p-like slice sizes (`Invariance.FKMW.L2Invariance.PLike`).

The file also derives the side condition `d ≤ n - ℓ` and the smallness condition
`d · √(p(1-p)/n) / (p(1-p)) ≤ 1` from `hn_large : n ≥ d²/(p(1-p))` and `p ≤ 1/2`.
-/

namespace Invariance.FKMW
open Slice Boolean

open BigOperators Real

/-! ## Basic `hn_large` consequences -/

/-- `p(1-p) ≤ 1/4` for every real `p`. -/
lemma p_mul_one_sub_le_quarter (p : ℝ) : p * (1 - p) ≤ (1 / 4 : ℝ) := by
  have hsq : 0 ≤ (p - (1 / 2 : ℝ)) ^ 2 := sq_nonneg (p - (1 / 2 : ℝ))
  nlinarith

/-- For `0 < p < 1`, `n ≥ d²/(p(1-p))` implies `n ≥ 4d²`. -/
lemma n_ge_four_mul_d2_of_hn_large {n d : ℕ} {p : ℝ}
    (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p))) :
    (4 : ℝ) * (d ^ 2 : ℝ) ≤ n := by
  have hp1p_pos : 0 < p * (1 - p) := mul_pos hp_pos (sub_pos.mpr hp_lt_one)
  have hp1p_le : p * (1 - p) ≤ (1 / 4 : ℝ) := p_mul_one_sub_le_quarter p
  have h4_le : (4 : ℝ) ≤ (p * (1 - p))⁻¹ := by
    have h := one_div_le_one_div_of_le hp1p_pos hp1p_le
    simpa [one_div] using h
  have hmul := mul_le_mul_of_nonneg_right h4_le (by positivity : (0 : ℝ) ≤ (d ^ 2 : ℝ))
  have hsimp : (p * (1 - p))⁻¹ * (d ^ 2 : ℝ) = (d ^ 2 : ℝ) / (p * (1 - p)) := by
    simp [div_eq_mul_inv, mul_comm, mul_left_comm]
  calc (4 : ℝ) * (d ^ 2 : ℝ) ≤ (p * (1 - p))⁻¹ * (d ^ 2 : ℝ) := hmul
    _ = (d ^ 2 : ℝ) / (p * (1 - p)) := hsimp
    _ ≤ n := hn_large

/-- For `n > 0`, `0 < p < 1` and `n ≥ d²/(p(1-p))`, `d · √(p(1-p)/n) / (p(1-p)) ≤ 1`. -/
lemma hdx_of_hn_large {n d : ℕ} {p : ℝ}
    (hn_pos : (0 : ℝ) < n)
    (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p))) :
    (d : ℝ) * (Real.sqrt (p * (1 - p) / n) / (p * (1 - p))) ≤ 1 := by
  -- `hn_large` gives `d² ≤ p(1-p)n`, hence `d ≤ √(p(1-p)n)`; and
  -- `√(p(1-p)/n)/(p(1-p)) = 1/√(p(1-p)n)`.
  have hp1p_pos : 0 < p * (1 - p) := mul_pos hp_pos (sub_pos.mpr hp_lt_one)
  have hpn : (d ^ 2 : ℝ) ≤ p * (1 - p) * n :=
    sq_le_mul_p1p_n_of_hn_large (n := n) (d := d) hp1p_pos hn_large
  have hden_pos : 0 < Real.sqrt (p * (1 - p) * n) := by positivity
  have hp1p_nn : 0 ≤ p * (1 - p) := by positivity
  have hn_nn : 0 ≤ (n : ℝ) := le_of_lt hn_pos
  have hsqrt_eq :
      Real.sqrt (p * (1 - p) / n) / (p * (1 - p)) =
        1 / Real.sqrt (p * (1 - p) * n) := by
    have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    have hp1p_ne : p * (1 - p) ≠ 0 := ne_of_gt hp1p_pos
    have hprod_pos : 0 < p * (1 - p) * n := mul_pos hp1p_pos hn_pos
    have hlhs_pos : 0 < Real.sqrt (p * (1 - p) / n) / (p * (1 - p)) := by
      apply div_pos
      · exact Real.sqrt_pos.mpr (div_pos hp1p_pos hn_pos)
      · exact hp1p_pos
    have hrhs_pos : 0 < 1 / Real.sqrt (p * (1 - p) * n) := by
      exact div_pos one_pos (Real.sqrt_pos.mpr hprod_pos)
    rw [← Real.sqrt_sq (le_of_lt hlhs_pos), ← Real.sqrt_sq (le_of_lt hrhs_pos)]
    congr 1
    -- Both sides squared equal `1/(n p(1-p))`.
    have hlhs_sq : (Real.sqrt (p * (1 - p) / n) / (p * (1 - p))) ^ 2 =
        1 / (n * (p * (1 - p))) := by
      rw [div_pow, Real.sq_sqrt (div_nonneg hp1p_nn (le_of_lt hn_pos))]
      field_simp
    have hrhs_sq : (1 / Real.sqrt (p * (1 - p) * n)) ^ 2 = 1 / (p * (1 - p) * n) := by
      rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hprod_pos)]
    rw [hlhs_sq, hrhs_sq]
    ring
  rw [hsqrt_eq, mul_one_div]
  rw [div_le_one hden_pos]
  have hd_nonneg : 0 ≤ (d : ℝ) := Nat.cast_nonneg _
  rw [← Real.sqrt_sq hd_nonneg]
  exact Real.sqrt_le_sqrt hpn

/-! ## The side condition `d ≤ n - ℓ` for p-like `ℓ` when `p ≤ 1/2` and `n` is large -/

/-- For `p = r/n ∈ (0, 1/2]`, `n ≥ d²/(p(1-p))` and a p-like `ℓ < n`, `d ≤ n - ℓ`. -/
lemma d_le_n_sub_ℓ_of_large_and_plike {n r ℓ d : ℕ} {p : ℝ}
    (hn_pos : (0 : ℝ) < n)
    (hp_pos : 0 < p) (hp_le_half : p ≤ (1 / 2 : ℝ))
    (hp : p = (r : ℝ) / n)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p)))
    (hplike : isPLikeSlice n ℓ p)
    (hℓ_lt : ℓ < n) :
    d ≤ n - ℓ := by
  -- Outline:
  -- 1. p-likeness gives `ℓ ≤ r + √(p(1-p)n)`.
  -- 2. Since `p ≤ 1/2`, `r ≤ n/2` and `√(p(1-p)n) ≤ √n/2`.
  -- 3. So `n - ℓ ≥ n/2 - √n/2`.
  -- 4. `hn_large` gives `n ≥ 4d²`, so `n/2 - √n/2 ≥ d` for `d ≥ 1`.
  classical
  by_cases hd0 : d = 0
  · subst hd0; exact Nat.zero_le _
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
  have hp_lt_one : p < 1 := lt_of_le_of_lt hp_le_half (by norm_num)
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have habs :
      |(ℓ : ℝ) - p * n| ≤ Real.sqrt (p * (1 - p) * n) :=
    abs_sub_mul_n_le_sqrt_mul_n_of_isPLikeSlice (n := n) (ℓ := ℓ) (p := p) hn_pos hplike
  have hℓ_ub : (ℓ : ℝ) ≤ p * n + Real.sqrt (p * (1 - p) * n) :=
    sub_le_of_abs_sub_le (a := (ℓ : ℝ)) (b := p * n) (ε := Real.sqrt (p * (1 - p) * n)) habs
  have hp_mul : p * n = (r : ℝ) := by
    simp [hp, div_eq_mul_inv, hn_ne]
  have hℓ_ub' : (ℓ : ℝ) ≤ (r : ℝ) + Real.sqrt (p * (1 - p) * n) := by
    simpa [hp_mul, add_assoc, add_left_comm, add_comm] using hℓ_ub
  -- `r ≤ n/2` from `p ≤ 1/2` and `p = r/n`.
  have hr_le_half : (r : ℝ) ≤ n / 2 := by
    have h := mul_le_mul_of_nonneg_right hp_le_half (le_of_lt hn_pos)
    have hpn : p * n = (r : ℝ) := by
      rw [hp]
      field_simp [hn_ne]
    calc (r : ℝ) = p * n := hpn.symm
      _ ≤ (1 / 2) * n := h
      _ = n / 2 := by ring
  -- `√(p(1-p)n) ≤ √n/2` since `p(1-p) ≤ 1/4`.
  have hsqrt_le : Real.sqrt (p * (1 - p) * n) ≤ Real.sqrt n / 2 := by
    have hp1p_le : p * (1 - p) ≤ (1 / 4 : ℝ) := p_mul_one_sub_le_quarter p
    have hn_nn : 0 ≤ (n : ℝ) := le_of_lt hn_pos
    have hmul_le : p * (1 - p) * n ≤ (1 / 4 : ℝ) * n := by
      exact mul_le_mul_of_nonneg_right hp1p_le hn_nn
    have h1 := Real.sqrt_le_sqrt hmul_le
    have h2 : Real.sqrt ((1 / 4 : ℝ) * n) = Real.sqrt n / 2 := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ (1 / 4 : ℝ))]
      have hsq4 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
        have h1 : (1 / 2 : ℝ) ^ 2 = 1 / 4 := by norm_num
        have h2 : (0 : ℝ) ≤ 1 / 2 := by norm_num
        rw [← h1, Real.sqrt_sq h2]
      rw [hsq4]
      ring
    exact le_trans h1 (le_of_eq h2)
  have hℓ_ub'' : (ℓ : ℝ) ≤ n / 2 + Real.sqrt n / 2 := by
    calc (ℓ : ℝ) ≤ (r : ℝ) + Real.sqrt (p * (1 - p) * n) := hℓ_ub'
      _ ≤ n / 2 + Real.sqrt n / 2 := by
            exact add_le_add hr_le_half hsqrt_le
  have hnlb : (n : ℝ) - (ℓ : ℝ) ≥ n / 2 - Real.sqrt n / 2 := by linarith
  have hn_ge : (4 : ℝ) * (d ^ 2 : ℝ) ≤ n :=
    n_ge_four_mul_d2_of_hn_large (n := n) (d := d) (p := p) hp_pos hp_lt_one hn_large
  -- `n/2 - √n/2 ≥ d` for `n ≥ 4d²` and `d ≥ 1`:
  have hd_le_rhs : (d : ℝ) ≤ n / 2 - Real.sqrt n / 2 := by
    -- with `t = √n ≥ 2d`, `(t² - t)/2 ≥ (4d² - 2d)/2 = 2d² - d ≥ d`.
    set t := Real.sqrt n with ht_def
    have hn_nonneg : 0 ≤ (n : ℝ) := le_of_lt hn_pos
    have ht_sq : t ^ 2 = n := Real.sq_sqrt hn_nonneg
    have ht_ge : t ≥ 2 * d := by
      have h4d2 : (2 * d : ℝ) ^ 2 ≤ n := by
        have : (4 : ℝ) * (d ^ 2 : ℝ) = (2 * d : ℝ) ^ 2 := by ring
        simpa [this] using hn_ge
      have := Real.sqrt_le_sqrt h4d2
      simpa [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (2 * (d : ℝ)))] using this
    have hd_ge1R : (1 : ℝ) ≤ d := by exact_mod_cast (Nat.succ_le_iff.2 hd_pos)
    have ht_nonneg : 0 ≤ t := Real.sqrt_nonneg _
    have hgoal_eq : (n : ℝ) / 2 - t / 2 = (t ^ 2 - t) / 2 := by
      rw [← ht_sq]
      ring
    rw [hgoal_eq]
    have h1 : (t ^ 2 - t) / 2 ≥ ((2 * (d : ℝ)) ^ 2 - 2 * (d : ℝ)) / 2 := by
      have : t ^ 2 - t ≥ (2 * (d : ℝ)) ^ 2 - 2 * (d : ℝ) := by nlinarith [ht_ge, ht_nonneg]
      linarith
    have h2 : ((2 * (d : ℝ)) ^ 2 - 2 * (d : ℝ)) / 2 = 2 * (d : ℝ) ^ 2 - (d : ℝ) := by ring
    have h3 : 2 * (d : ℝ) ^ 2 - (d : ℝ) ≥ (d : ℝ) := by nlinarith [hd_ge1R]
    linarith
  have hnℓ_nat : (d : ℝ) ≤ (n - ℓ : ℕ) := by
    have hcast : (n : ℝ) - (ℓ : ℝ) = ((n - ℓ : ℕ) : ℝ) := by
      have : ℓ ≤ n := Nat.le_of_lt hℓ_lt
      simp [Nat.cast_sub this]
    have : (d : ℝ) ≤ (n : ℝ) - (ℓ : ℝ) := le_trans hd_le_rhs hnlb
    simpa [hcast] using this
  exact_mod_cast hnℓ_nat

/-! ## The L² invariance bound -/

/-- L² invariance on p-like slices: for `g` on the `r`-slice of degree at most `d` (with
`d ≤ min(r, n-r)`), `p = r/n ∈ (0, 1/2]`, `n ≥ d²/(p(1-p))` and a p-like `ℓ` with `0 < ℓ < n`,
  `harmonicExtensionL2OnSliceSize n r ℓ g ≤ plikeScalarFactor n p d · gaussianMeanP n p (P²)`,
where `P` is the harmonic extension of `g`. Both sides are decomposed by degree and compared
termwise. -/
lemma l2_invariance_plike_slices_size
    {n r ℓ : ℕ} [DecidableEq (Fin n)]
    (g : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree g)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s g = 0)
    (p : ℝ) (hp : p = r / n) (hp_pos : 0 < p) (hp_le_half : p ≤ 1/2)
    (hℓ_plike : isPLikeSlice n ℓ p)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p)))
    (hℓ_pos : 0 < ℓ) (hℓ_lt : ℓ < n) :
    harmonicExtensionL2OnSliceSize n r ℓ g ≤
      plikeScalarFactor n p d *
        gaussianMeanP n p (fun x => (harmonicExtension (n := n) (r := r) g x) ^ 2) := by
  classical
  have hn_posR : (0 : ℝ) < n := by
    have : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ_pos
    have : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le this (Nat.cast_le.mpr (Nat.le_of_lt hℓ_lt))
    simpa using this
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_posR
  have hr_pos : 0 < r := by
    by_contra hr0
    have hr0' : r = 0 := Nat.eq_zero_of_not_pos hr0
    subst hr0'
    simp [hp] at hp_pos
  have hr_lt : r < n := by
    -- `p = r/n ∈ (0, 1)` gives `0 < r < n`.
    have hp_lt_one : p < 1 := lt_of_le_of_lt hp_le_half (by norm_num)
    have : (r : ℝ) < n := by
      have hn_posR : (0 : ℝ) < n := hn_posR
      have : (r : ℝ) / n < 1 := by simpa [hp] using hp_lt_one
      exact (div_lt_one hn_posR).1 this
    exact Nat.cast_lt.1 this
  have hℓn : ℓ ≤ n := Nat.le_of_lt hℓ_lt
  have hp_lt_one : p < 1 := lt_of_le_of_lt hp_le_half (by norm_num)
  have : Nonempty (Slice n r) := ⟨⟨baseSet n r, _root_.Slice.Fourier.baseSet_card n r hr_pos hr_lt⟩⟩

  -- Decompose both sides by degree.
  have hQ :=
    harmonicExtensionL2OnSliceSize_eq_sum_degreeProj_l2NormSq_mul
      (n := n) (r := r) (ℓ := ℓ) (hr := hr_pos) (hrn := hr_lt) (hℓn := hℓn) g
  have hG :=
    gaussianMeanP_harmonicExtension_sq_eq_sum_degreeProj_l2NormSq_mul_degreeDiagConst
      (n := n) (r := r) (hr := hr_pos) (hrn := hr_lt) p hp_pos hp_lt_one g

  -- Side conditions for the scalar comparison.
  have hdℓ : d ≤ ℓ :=
    d_le_ℓ_of_large_and_plike (n := n) (r := r) (ℓ := ℓ) (d := d) (p := p)
      hn_posR hp_pos hp_le_half (by simp [hp]) hn_large hℓ_plike hℓ_pos
  have hdnℓ : d ≤ n - ℓ :=
    d_le_n_sub_ℓ_of_large_and_plike (n := n) (r := r) (ℓ := ℓ) (d := d) (p := p)
      hn_posR hp_pos hp_le_half (by simp [hp]) hn_large hℓ_plike hℓ_lt
  have hdx :
      (d : ℝ) * (Real.sqrt (p * (1 - p) / n) / (p * (1 - p))) ≤ 1 :=
    hdx_of_hn_large (n := n) (d := d) (p := p) hn_posR hp_pos hp_lt_one hn_large

  -- Termwise inequality on the degree sum.
  have hterm :
      ∀ s ∈ Finset.range (maxDeg n r + 1),
        (sliceL2Scalar (n := n) (r := r) (ℓ := ℓ) hr_pos hr_lt hℓn s) *
            l2NormSq (n := n) (m := r) (degreeProj s g)
          ≤ plikeScalarFactor n p d *
              ((degreeDiagConst n r p s) *
                l2NormSq (n := n) (m := r) (degreeProj s g)) := by
    intro s hs
    by_cases hs_le : s ≤ d
    · have hsdeg : d ≤ min r (n - r) := by simpa [harmonicExtensionDegree, maxDeg] using hd
      have hsdeg' : s ≤ min r (n - r) := le_trans hs_le hsdeg
      -- The scalar comparison for `s ≤ d`.
      have hpData : BernoulliPData p := ⟨hp_pos, hp_lt_one⟩
      have hscalar :=
        sliceL2Scalar_le_mul_degreeDiagConst_of_isPLikeSlice_of_le
          (n := n) (r := r) (ℓ := ℓ) (d := d) (s := s)
          (hr := hr_pos) (hrn := hr_lt) (hℓn := hℓn) (p := p)
          (hn := Nat.cast_pos.mp hn_posR) hℓ_pos hℓ_lt hpData hℓ_plike hdℓ hdnℓ hsdeg
          (hd_sq_n := by
            have hn_ge : (4 : ℝ) * (d ^ 2 : ℝ) ≤ n :=
              n_ge_four_mul_d2_of_hn_large (n := n) (d := d) (p := p) hp_pos hp_lt_one hn_large
            have : ((2 * d) ^ 2 : ℝ) ≤ n := by
              have : ((2 * d : ℝ) ^ 2) = (4 : ℝ) * (d ^ 2 : ℝ) := by ring
              simpa [this] using hn_ge
            exact_mod_cast this)
          hs_le hdx
      have hnorm_nonneg :
          0 ≤ l2NormSq (n := n) (m := r) (degreeProj s g) :=
        l2NormSq_nonneg (n := n) (r := r) (degreeProj s g)
      have := mul_le_mul_of_nonneg_right hscalar hnorm_nonneg
      simpa [mul_assoc, mul_left_comm, mul_comm] using this
    · -- For `s > d`, `degreeProj s g = 0`, so both sides vanish.
      have hs_gt : d < s := lt_of_not_ge hs_le
      have hproj : degreeProj s g = 0 := hdeg s hs_gt
      simp [hproj, l2NormSq, l2Inner, Probability.avg]

  rw [hQ, hG]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro s hs
  have := hterm s hs
  simpa [mul_assoc, mul_left_comm, mul_comm] using this

end Invariance.FKMW
