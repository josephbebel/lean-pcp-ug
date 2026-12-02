import Invariance.FKMW.Sigma.Choice
import Invariance.FKMW.Lipschitz.MollifierConstants
import Invariance.FKMW.Lipschitz.Mollify
import Mathlib.Algebra.Order.Field.Basic
open Finset

/-!
# Side conditions for the paper's `σ`

The Gaussian-versus-slice bound at cutoff width `σ` assumes

- `0 < σ` and `σ < 1`, and
- a Berry–Esseen-type largeness condition `cutoffMassConst p · σ⁻⁷ ≤ √n`.

This file gives sufficient conditions for both at `σ = sigmaPaper p d τ n`, in terms of a lower
bound on `n` and an upper bound on `τ`.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section

open CubeGaussian

/-! ### The constant appearing in the cutoff-mass largeness hypothesis -/

/-- The constant `64 · 130³ · berryEsseenKernelConst p 0` in the cutoff-mass largeness
condition `cutoffMassConst p · σ⁻⁷ ≤ √n`. -/
noncomputable def cutoffMassConst (p : ℝ) : ℝ :=
  (64 : ℝ) * ((130 : ℝ) ^ (3 : ℕ) * berryEsseenKernelConst p 0)

lemma cutoffMassConst_nonneg (p : ℝ) : 0 ≤ cutoffMassConst p := by
  have h64_nonneg : 0 ≤ (64 : ℝ) := by positivity
  have hmain_nonneg : 0 ≤ (130 : ℝ) ^ (3 : ℕ) * berryEsseenKernelConst p 0 := by
    exact mul_nonneg (by positivity) (by
      have hsqrt_nonneg : 0 ≤ Real.sqrt (p * (1 - p)) := Real.sqrt_nonneg _
      have hinv_nonneg : 0 ≤ (1 / Real.sqrt (p * (1 - p)) : ℝ) := by
        simp [one_div]
      have hkernel_nonneg : 0 ≤ (1 / Real.sqrt (p * (1 - p)) : ℝ) + 3 :=
        add_nonneg hinv_nonneg (by norm_num)
      simpa [berryEsseenKernelConst] using mul_nonneg
        (div_nonneg (mollifierI3_nonneg 0) (by norm_num : (0 : ℝ) ≤ 6))
        hkernel_nonneg)
  simpa [cutoffMassConst, mul_assoc] using mul_nonneg h64_nonneg hmain_nonneg

/-! ### Bounding `sigmaPaper` by 1 from simple regime assumptions -/

/-- If `1 ≤ I`, `τ ≤ I^{-d}`, `I^d ≤ n` and `2 ρ_p^{1/5} ≤ I^{1/60}` (with `0 ≤ τ`, `0 < n`,
`0 < d`), then `sigmaPaper p d τ n < 1`. -/
lemma sigmaPaper_lt_one_of_tau_le_and_n_ge
    {p τ : ℝ} {n d : ℕ}
    (hn_pos : 0 < n) (hd_pos : 0 < d)
    (hτ_nonneg : 0 ≤ τ)
    (I : ℝ) (hI_ge_one : (1 : ℝ) ≤ I)
    (hτ_le : τ ≤ I ^ (-(d : ℝ)))
    (hn_ge : (I ^ (d : ℝ)) ≤ (n : ℝ))
    (hI_big : (2 : ℝ) * (CubeGaussian.replaceOnK p) ^ ((1 : ℝ) / 5) ≤ I ^ ((1 : ℝ) / 60)) :
    sigmaPaper p d τ n < 1 := by
  have hρ_ge_one : (1 : ℝ) ≤ CubeGaussian.replaceOnK p := one_le_replaceOnK (p0 := p)
  have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hI_pos : 0 < I := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hI_ge_one

  -- `n ^ (-(1/24)) ≤ I ^ (-(d/24))` from `I^d ≤ n` (invert after taking `rpow (1/24)`).
  have hn_term_le : (n : ℝ) ^ (-(1 : ℝ) / 24) ≤ I ^ (-(d : ℝ) / 24) := by
    have hId_le_n : I ^ (d : ℝ) ≤ (n : ℝ) := hn_ge
    have hI_pow_nonneg : 0 ≤ I ^ (d : ℝ) := by
      exact Real.rpow_nonneg (le_of_lt hI_pos) _
    have hpow_le :
        (I ^ (d : ℝ)) ^ ((1 : ℝ) / 24) ≤ (n : ℝ) ^ ((1 : ℝ) / 24) :=
      Real.rpow_le_rpow hI_pow_nonneg hId_le_n (by norm_num : (0 : ℝ) ≤ (1 / 24))
    have hI_simp :
        (I ^ (d : ℝ)) ^ ((1 : ℝ) / 24) = I ^ ((d : ℝ) / 24) := by
      have :=
        (Real.rpow_mul (hx := le_of_lt hI_pos) (x := I) (y := (d : ℝ)) (z := (1 : ℝ) / 24)).symm
      simpa [div_eq_mul_inv, mul_assoc] using this
    have hn_pos_pow : 0 < (n : ℝ) ^ ((1 : ℝ) / 24) := by
      simpa using Real.rpow_pos_of_pos hn_posR ((1 : ℝ) / 24)
    have hI_le : I ^ ((d : ℝ) / 24) ≤ (n : ℝ) ^ ((1 : ℝ) / 24) := by
      have hI_le' := hpow_le
      rw [hI_simp] at hI_le'
      exact hI_le'
    have hI_pos_pow : 0 < I ^ ((d : ℝ) / 24) := by
      simpa using Real.rpow_pos_of_pos hI_pos ((d : ℝ) / 24)
    have hinv :
        ((n : ℝ) ^ ((1 : ℝ) / 24))⁻¹ ≤ (I ^ ((d : ℝ) / 24))⁻¹ :=
      (inv_le_inv₀ hn_pos_pow hI_pos_pow).2 hI_le
    have hn_neg :
        (n : ℝ) ^ (-(1 : ℝ) / 24) = ((n : ℝ) ^ ((1 : ℝ) / 24))⁻¹ := by
      have h :=
        (Real.rpow_neg (x := (n : ℝ)) (hx := le_of_lt hn_posR) ((1 : ℝ) / 24))
      have : (-(1 : ℝ) / 24) = -((1 : ℝ) / 24) := by ring_nf
      simpa [this] using h
    have hI_neg :
        I ^ (-(d : ℝ) / 24) = (I ^ ((d : ℝ) / 24))⁻¹ := by
      have h := (Real.rpow_neg (x := I) (hx := le_of_lt hI_pos) ((d : ℝ) / 24))
      have : (-(d : ℝ) / 24) = -((d : ℝ) / 24) := by ring_nf
      simpa [this] using h
    simpa [hn_neg, hI_neg] using hinv

  -- `τ^(1/12) ≤ I^(-d/12) ≤ I^(-d/24)`.
  have hτ_term_le : τ ^ ((1 : ℝ) / 12) ≤ I ^ (-(d : ℝ) / 24) := by
    have hI_nonneg : 0 ≤ I := le_of_lt hI_pos
    have hIneg_nonneg : 0 ≤ I ^ (-(d : ℝ)) := Real.rpow_nonneg hI_nonneg _
    have hτ_le' : τ ^ ((1 : ℝ) / 12) ≤ (I ^ (-(d : ℝ))) ^ ((1 : ℝ) / 12) :=
      Real.rpow_le_rpow hτ_nonneg hτ_le (by norm_num : (0 : ℝ) ≤ (1 / 12))
    have hI_simp :
        (I ^ (-(d : ℝ))) ^ ((1 : ℝ) / 12) = I ^ (-(d : ℝ) / 12) := by
      have hrpow :=
        (Real.rpow_mul (hx := le_of_lt hI_pos) (x := I) (y := (-(d : ℝ))) (z := (1 : ℝ) / 12)).symm
      have hexp : (-(d : ℝ)) * ((1 : ℝ) / 12) = (-(d : ℝ) / 12) := by ring_nf
      simpa [hexp, div_eq_mul_inv, mul_assoc] using hrpow
    have hI_mono :
        I ^ (-(d : ℝ) / 12) ≤ I ^ (-(d : ℝ) / 24) := by
      have hd_nonneg : 0 ≤ (d : ℝ) := by positivity
      have hdiv : (d : ℝ) / 24 ≤ (d : ℝ) / 12 := by
        simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
          (mul_le_mul_of_nonneg_left (by norm_num : (1 / 24 : ℝ) ≤ 1 / 12) hd_nonneg)
      have hexp' : (-(d : ℝ) / 12) ≤ (-(d : ℝ) / 24) := by
        calc
          (-(d : ℝ) / 12) = -((d : ℝ) / 12) := by ring
          _ ≤ -((d : ℝ) / 24) := neg_le_neg hdiv
          _ = (-(d : ℝ) / 24) := by ring
      exact Real.rpow_le_rpow_of_exponent_le hI_ge_one hexp'
    have hτ_le'' := hτ_le'
    rw [hI_simp] at hτ_le''
    exact le_trans hτ_le'' hI_mono

  have hsum_le :
      (τ ^ ((1 : ℝ) / 12) + (n : ℝ) ^ (-(1 : ℝ) / 24))
        ≤ (2 : ℝ) * I ^ (-(d : ℝ) / 24) := by
    calc
      τ ^ ((1 : ℝ) / 12) + (n : ℝ) ^ (-(1 : ℝ) / 24)
          ≤ I ^ (-(d : ℝ) / 24) + I ^ (-(d : ℝ) / 24) := by
                gcongr
      _ = (2 : ℝ) * I ^ (-(d : ℝ) / 24) := by ring

  have hsum_nonneg :
      0 ≤ τ ^ ((1 : ℝ) / 12) + (n : ℝ) ^ (-(1 : ℝ) / 24) := by
    have hτ_term_nonneg : 0 ≤ τ ^ ((1 : ℝ) / 12) := by
      simpa using Real.rpow_nonneg hτ_nonneg ((1 : ℝ) / 12)
    have hn_term_nonneg : 0 ≤ (n : ℝ) ^ (-(1 : ℝ) / 24) := by
      exact Real.rpow_nonneg (le_of_lt hn_posR) _
    exact add_nonneg hτ_term_nonneg hn_term_nonneg

  have hsum_rpow_le :
      (τ ^ ((1 : ℝ) / 12) + (n : ℝ) ^ (-(1 : ℝ) / 24)) ^ ((2 : ℝ) / 5)
        ≤ (2 : ℝ) ^ ((2 : ℝ) / 5) * I ^ (-(d : ℝ) / 60) := by
    have h :=
      Real.rpow_le_rpow hsum_nonneg hsum_le (by norm_num : (0 : ℝ) ≤ (2 / 5))
    have hIterm_nonneg : 0 ≤ I ^ (-(d : ℝ) / 24) :=
      Real.rpow_nonneg (le_of_lt hI_pos) _
    have hmul :
        (2 * I ^ (-(d : ℝ) / 24)) ^ ((2 : ℝ) / 5) =
          (2 : ℝ) ^ ((2 : ℝ) / 5) * (I ^ (-(d : ℝ) / 24)) ^ ((2 : ℝ) / 5) :=
      Real.mul_rpow (x := (2 : ℝ)) (y := I ^ (-(d : ℝ) / 24)) (z := (2 : ℝ) / 5)
        (by norm_num : (0 : ℝ) ≤ 2) hIterm_nonneg
    have hI_simp :
        (I ^ (-(d : ℝ) / 24)) ^ ((2 : ℝ) / 5) = I ^ (-(d : ℝ) / 60) := by
      have hrpow :=
        (Real.rpow_mul (hx := le_of_lt hI_pos) (x := I) (y := (-(d : ℝ) / 24)) (z := (2 : ℝ) / 5)).symm
      have hexp : (-(d : ℝ) / 24) * ((2 : ℝ) / 5) = (-(d : ℝ) / 60) := by ring_nf
      simpa [hexp] using hrpow
    calc
      (τ ^ ((1 : ℝ) / 12) + (n : ℝ) ^ (-(1 : ℝ) / 24)) ^ ((2 : ℝ) / 5)
          ≤ (2 * I ^ (-(d : ℝ) / 24)) ^ ((2 : ℝ) / 5) := h
      _ = (2 : ℝ) ^ ((2 : ℝ) / 5) * I ^ (-(d : ℝ) / 60) := by
            simp [hmul, hI_simp]

  -- Drop the denominator `d^(1/5) ≥ 1`.
  have hden_ge_one : (1 : ℝ) ≤ (d : ℝ) ^ ((1 : ℝ) / 5) := by
    have hd_ge_one : (1 : ℝ) ≤ (d : ℝ) := by
      have : (1 : ℕ) ≤ d := Nat.succ_le_iff.2 hd_pos
      exact_mod_cast this
    simpa using (Real.one_le_rpow hd_ge_one (by positivity : (0 : ℝ) ≤ (1 : ℝ) / 5))

  have hσ_le :
      sigmaPaper p d τ n ≤
        (CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 5) *
          ((2 : ℝ) ^ ((2 : ℝ) / 5) * I ^ (-(d : ℝ) / 60)) := by
    have hnum_nonneg :
        0 ≤
          (CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 5) *
            (τ ^ ((1 : ℝ) / 12) + (n : ℝ) ^ (-(1 : ℝ) / 24)) ^ ((2 : ℝ) / 5) := by
      have : 0 ≤ (CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 5) :=
        Real.rpow_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 1) hρ_ge_one) _
      exact mul_nonneg this (Real.rpow_nonneg hsum_nonneg _)
    have hdrop :
        sigmaPaper p d τ n ≤
          (CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 5) *
              (τ ^ ((1 : ℝ) / 12) + (n : ℝ) ^ (-(1 : ℝ) / 24)) ^ ((2 : ℝ) / 5) := by
      simpa [sigmaPaper, div_eq_mul_inv, mul_assoc] using
        (div_le_self hnum_nonneg hden_ge_one)
    refine le_trans hdrop ?_
    have hρ_nonneg : 0 ≤ (CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 5) :=
      Real.rpow_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 1) hρ_ge_one) _
    have := mul_le_mul_of_nonneg_left hsum_rpow_le hρ_nonneg
    simpa [mul_assoc, mul_left_comm, mul_comm] using this

  -- Rearrange `2 ρ^{1/5} ≤ I^{1/60}`.
  have hratio_le_half :
      (CubeGaussian.replaceOnK p) ^ ((1 : ℝ) / 5) * I ^ (-(1 : ℝ) / 60) ≤ (1 / 2 : ℝ) := by
    -- Keep exponents in `x⁻¹` form to match simp's normalization.
    set a : ℝ := (60 : ℝ)⁻¹
    have hIinv_pos : 0 < I ^ (-(1 : ℝ) / 60) := by
      simpa using Real.rpow_pos_of_pos hI_pos (-(1 : ℝ) / 60)
    have h' : (CubeGaussian.replaceOnK p) ^ ((1 : ℝ) / 5) ≤ I ^ ((1 : ℝ) / 60) / 2 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
      simpa [mul_comm] using hI_big
    have hmul :
        (CubeGaussian.replaceOnK p) ^ ((1 : ℝ) / 5) * I ^ (-(1 : ℝ) / 60) ≤
          (I ^ ((1 : ℝ) / 60) / 2) * I ^ (-(1 : ℝ) / 60) :=
      mul_le_mul_of_nonneg_right h' (le_of_lt hIinv_pos)
    have hcancel : I ^ a * I ^ (-a) = (1 : ℝ) := by
      have hIa_pos : 0 < I ^ a := Real.rpow_pos_of_pos hI_pos a
      have hIa_ne : I ^ a ≠ 0 := ne_of_gt hIa_pos
      have hneg : I ^ (-a) = (I ^ a)⁻¹ := by
        simpa using (Real.rpow_neg (x := I) (hx := le_of_lt hI_pos) a)
      simp [hneg, hIa_ne]
    calc
      (CubeGaussian.replaceOnK p) ^ ((1 : ℝ) / 5) * I ^ (-(1 : ℝ) / 60)
          ≤ (I ^ ((1 : ℝ) / 60) / 2) * I ^ (-(1 : ℝ) / 60) := hmul
      _ = (1 / 2 : ℝ) := by
            simp [a, div_eq_mul_inv, mul_assoc, mul_comm, hcancel]

  have hpow_le :
      (CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 5) * I ^ (-(d : ℝ) / 60) ≤ (1 / 2 : ℝ) ^ d := by
    have hbase_nonneg :
        0 ≤ (CubeGaussian.replaceOnK p) ^ ((1 : ℝ) / 5) * I ^ (-(1 : ℝ) / 60) := by
      exact mul_nonneg
        (Real.rpow_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 1) hρ_ge_one) _)
        (Real.rpow_nonneg (le_of_lt hI_pos) _)
    have hpow := pow_le_pow_left₀ hbase_nonneg hratio_le_half d
    have hρ_simp :
        ((CubeGaussian.replaceOnK p) ^ ((5 : ℝ)⁻¹)) ^ d =
          (CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 5) := by
      have hρ_nonneg : 0 ≤ CubeGaussian.replaceOnK p :=
        le_trans (by norm_num : (0 : ℝ) ≤ 1) hρ_ge_one
      calc
        ((CubeGaussian.replaceOnK p) ^ ((5 : ℝ)⁻¹)) ^ d =
            ((CubeGaussian.replaceOnK p) ^ ((5 : ℝ)⁻¹)) ^ ((d : ℕ) : ℝ) := by
              simp
        _ = (CubeGaussian.replaceOnK p) ^ (((5 : ℝ)⁻¹) * (d : ℝ)) := by
              simpa [Real.rpow_mul, mul_assoc] using
                (Real.rpow_mul (hx := hρ_nonneg) (x := CubeGaussian.replaceOnK p)
                  (y := (5 : ℝ)⁻¹) (z := (d : ℝ))).symm
        _ = (CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 5) := by ring_nf
    have hI_simp :
        (I ^ (-(1 : ℝ) / 60)) ^ d = I ^ (-(d : ℝ) / 60) := by
      calc
        (I ^ (-(1 : ℝ) / 60)) ^ d = (I ^ (-(1 : ℝ) / 60)) ^ ((d : ℕ) : ℝ) := by
          simp
        _ = I ^ ((-(1 : ℝ) / 60) * (d : ℝ)) := by
          simpa [Real.rpow_mul, mul_assoc] using
            (Real.rpow_mul (hx := le_of_lt hI_pos) (x := I) (y := (-(1 : ℝ) / 60))
              (z := (d : ℝ))).symm
        _ = I ^ (-(d : ℝ) / 60) := by ring_nf
    simpa [one_div, mul_pow, mul_assoc, mul_left_comm, mul_comm, hρ_simp, hI_simp] using hpow

  have hσ_final_le :
      sigmaPaper p d τ n ≤ (2 : ℝ) ^ ((2 : ℝ) / 5) * ((1 / 2 : ℝ) ^ d) := by
    have h := le_trans hσ_le (by
      have hnonneg : 0 ≤ (2 : ℝ) ^ ((2 : ℝ) / 5) := by positivity
      have := mul_le_mul_of_nonneg_left hpow_le hnonneg
      simpa [mul_assoc, mul_left_comm, mul_comm] using this)
    simpa [mul_assoc, mul_left_comm, mul_comm] using h

  -- `2^(2/5) < 2`, hence `2^(2/5) * (1/2) < 1`.
  have h2pow_lt_two : (2 : ℝ) ^ ((2 : ℝ) / 5) < 2 := by
    have h :=
      Real.rpow_lt_rpow_of_exponent_lt (x := (2 : ℝ)) (y := (2 : ℝ) / 5) (z := (1 : ℝ))
        (by norm_num) (by norm_num)
    simpa [Real.rpow_one] using h
  have hlt1 : (2 : ℝ) ^ ((2 : ℝ) / 5) * (1 / 2 : ℝ) < 1 := by
    have :=
      mul_lt_mul_of_pos_right h2pow_lt_two (by norm_num : (0 : ℝ) < 1 / 2)
    simpa using this
  have hd1 : (1 : ℕ) ≤ d := Nat.succ_le_iff.2 hd_pos
  have hpow_le_half : (1 / 2 : ℝ) ^ d ≤ (1 / 2 : ℝ) := by
    simpa using (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ (1 / 2 : ℝ))
      (by norm_num : (1 / 2 : ℝ) ≤ 1) hd1)
  have hle :
      (2 : ℝ) ^ ((2 : ℝ) / 5) * ((1 / 2 : ℝ) ^ d) ≤ (2 : ℝ) ^ ((2 : ℝ) / 5) * (1 / 2 : ℝ) := by
    have hnonneg : 0 ≤ (2 : ℝ) ^ ((2 : ℝ) / 5) := by positivity
    exact mul_le_mul_of_nonneg_left hpow_le_half hnonneg
  exact lt_of_le_of_lt (le_trans hσ_final_le hle) hlt1

/-! ### Cutoff-mass largeness from a single `n`-vs-`d` growth inequality -/

/-- If `cutoffMassConst p · d^{7/5} ≤ n^{23/60}` (with `0 ≤ τ`, `0 < n`, `0 < d`), then the
cutoff-mass condition `cutoffMassConst p · σ⁻⁷ ≤ √n` holds at `σ = sigmaPaper p d τ n`. The proof
uses the lower bound `σ ≥ n^{-1/60} / d^{1/5}`. -/
lemma cutoffMass_large_of_sigmaPaper_of_rpow_bound
    {p τ : ℝ} {n d : ℕ}
    (hn_pos : 0 < n) (hd_pos : 0 < d)
    (hτ_nonneg : 0 ≤ τ)
    (hnd :
      cutoffMassConst p * (d : ℝ) ^ ((7 : ℝ) / 5) ≤ (n : ℝ) ^ ((23 : ℝ) / 60)) :
    cutoffMassConst p * ((sigmaPaper p d τ n)⁻¹ ^ (7 : ℕ)) ≤ Real.sqrt (n : ℝ) := by
  set a5 : ℝ := (5 : ℝ)⁻¹
  set a60 : ℝ := (60 : ℝ)⁻¹
  have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hρ_ge_one : (1 : ℝ) ≤ CubeGaussian.replaceOnK p := one_le_replaceOnK (p0 := p)
  have hσ_pos : 0 < sigmaPaper p d τ n :=
    sigmaPaper_pos (p := p) (τ := τ) (n := n) (d := d) hn_pos hd_pos hτ_nonneg
  have hd_rpow_pos : 0 < (d : ℝ) ^ a5 := by
    simpa [a5] using Real.rpow_pos_of_pos hd_posR a5

  -- A lower bound on `σ`: drop `τ^(1/12)` and `ρ_p^{d/5}` (both only increase `σ`).
  have hsum_nonneg :
      0 ≤ τ ^ ((1 : ℝ) / 12) + (n : ℝ) ^ (-(1 : ℝ) / 24) := by
    have hτ_term_nonneg : 0 ≤ τ ^ ((1 : ℝ) / 12) := by
      simpa using Real.rpow_nonneg hτ_nonneg ((1 : ℝ) / 12)
    have hn_term_nonneg : 0 ≤ (n : ℝ) ^ (-(1 : ℝ) / 24) := by
      exact Real.rpow_nonneg (le_of_lt hn_posR) _
    exact add_nonneg hτ_term_nonneg hn_term_nonneg
  have hn60_le :
      (n : ℝ) ^ (-a60) ≤
        (τ ^ ((1 : ℝ) / 12) + (n : ℝ) ^ (-(1 : ℝ) / 24)) ^ ((2 : ℝ) / 5) := by
    have hsum_ge :
        (n : ℝ) ^ (-(1 : ℝ) / 24) ≤ τ ^ ((1 : ℝ) / 12) + (n : ℝ) ^ (-(1 : ℝ) / 24) :=
      le_add_of_nonneg_left (by
        simpa using Real.rpow_nonneg hτ_nonneg ((1 : ℝ) / 12))
    have hn_term_nonneg : 0 ≤ (n : ℝ) ^ (-(1 : ℝ) / 24) := by
      exact Real.rpow_nonneg (le_of_lt hn_posR) _
    have :=
      Real.rpow_le_rpow hn_term_nonneg hsum_ge (by norm_num : (0 : ℝ) ≤ (2 / 5))
    have hn_nonneg : 0 ≤ (n : ℝ) := le_of_lt hn_posR
    have hn_simp :
        ((n : ℝ) ^ (-(1 : ℝ) / 24)) ^ ((2 : ℝ) / 5) = (n : ℝ) ^ (-a60) := by
      have hrpow :=
        (Real.rpow_mul (hx := hn_nonneg) (x := (n : ℝ)) (y := (-(1 : ℝ) / 24)) (z := (2 : ℝ) / 5)).symm
      have hexp : (-(1 : ℝ) / 24) * ((2 : ℝ) / 5) = (-a60) := by
        simp [a60]
        norm_num
      simpa [hexp] using hrpow
    simpa [hn_simp] using this
  have hρ_term_ge :
      (1 : ℝ) ≤ (CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 5) := by
    have hd_div_nonneg : 0 ≤ (d : ℝ) / 5 := by positivity
    simpa using (Real.one_le_rpow hρ_ge_one hd_div_nonneg)
  have hmul_ge :
      (n : ℝ) ^ (-a60) ≤
        (CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 5) *
          (τ ^ ((1 : ℝ) / 12) + (n : ℝ) ^ (-(1 : ℝ) / 24)) ^ ((2 : ℝ) / 5) := by
    refine le_trans hn60_le ?_
    have hnonneg : 0 ≤
        (τ ^ ((1 : ℝ) / 12) + (n : ℝ) ^ (-(1 : ℝ) / 24)) ^ ((2 : ℝ) / 5) :=
      Real.rpow_nonneg hsum_nonneg _
    have := le_mul_of_one_le_left hnonneg hρ_term_ge
    simpa [mul_assoc, mul_left_comm, mul_comm] using this
  have hσ_ge :
      (n : ℝ) ^ (-a60) / (d : ℝ) ^ a5 ≤ sigmaPaper p d τ n := by
    have hden_inv_nonneg : 0 ≤ ((d : ℝ) ^ a5)⁻¹ :=
      (inv_nonneg.2 (le_of_lt hd_rpow_pos))
    have := mul_le_mul_of_nonneg_right hmul_ge hden_inv_nonneg
    simpa [sigmaPaper, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using this

  -- Turn the lower bound on `σ` into an upper bound on `σ⁻¹`.
  have hpos_lb : 0 < (n : ℝ) ^ (-a60) / (d : ℝ) ^ a5 := by
    have hn60_pos : 0 < (n : ℝ) ^ (-a60) := by
      simpa using Real.rpow_pos_of_pos hn_posR (-a60)
    exact div_pos hn60_pos hd_rpow_pos
  have hσ_inv_le :
      (sigmaPaper p d τ n)⁻¹ ≤ ((n : ℝ) ^ (-a60) / (d : ℝ) ^ a5)⁻¹ :=
    (inv_le_inv₀ hσ_pos hpos_lb).2 hσ_ge
  have hσ_inv_le' :
      (sigmaPaper p d τ n)⁻¹ ≤ (d : ℝ) ^ a5 * (n : ℝ) ^ a60 := by
    have :
        ((n : ℝ) ^ (-a60) / (d : ℝ) ^ a5)⁻¹ = (d : ℝ) ^ a5 * (n : ℝ) ^ a60 := by
      -- `((n^(-1/60))/d^(1/5))⁻¹ = d^(1/5) * n^(1/60)`.
      have hn_nonneg : 0 ≤ (n : ℝ) := le_of_lt hn_posR
      have hn_inv : ((n : ℝ) ^ (-a60))⁻¹ = (n : ℝ) ^ a60 := by
        have h := Real.rpow_neg (x := (n : ℝ)) (hx := hn_nonneg) a60
        have := congrArg (fun z : ℝ => z⁻¹) h
        simpa using this
      calc
        ((n : ℝ) ^ (-a60) / (d : ℝ) ^ a5)⁻¹
            = (d : ℝ) ^ a5 / (n : ℝ) ^ (-a60) := by
                simp [div_eq_mul_inv, mul_comm]
        _ = (d : ℝ) ^ a5 * ((n : ℝ) ^ (-a60))⁻¹ := by
              simp [div_eq_mul_inv]
        _ = (d : ℝ) ^ a5 * (n : ℝ) ^ a60 := by
              simp [hn_inv]
    simpa [this] using hσ_inv_le

  have hpow7 :
      (sigmaPaper p d τ n)⁻¹ ^ (7 : ℕ) ≤
        ((d : ℝ) ^ a5 * (n : ℝ) ^ a60) ^ (7 : ℕ) := by
    have hσ_inv_nonneg : (0 : ℝ) ≤ (sigmaPaper p d τ n)⁻¹ := (inv_nonneg.2 (le_of_lt hσ_pos))
    exact pow_le_pow_left₀ hσ_inv_nonneg hσ_inv_le' 7

  -- Simplify the RHS power to `d^(7/5) * n^(7/60)`.
  have hpow_simp :
      ((d : ℝ) ^ a5 * (n : ℝ) ^ a60) ^ (7 : ℕ) =
        (d : ℝ) ^ ((7 : ℝ) / 5) * (n : ℝ) ^ ((7 : ℝ) / 60) := by
    have hd_simp :
        ((d : ℝ) ^ a5) ^ (7 : ℕ) = (d : ℝ) ^ ((7 : ℝ) / 5) := by
      calc
        ((d : ℝ) ^ a5) ^ (7 : ℕ) = ((d : ℝ) ^ a5) ^ ((7 : ℕ) : ℝ) := by
          simp
        _ = (d : ℝ) ^ (a5 * (7 : ℝ)) := by
              have hd_nonneg : 0 ≤ (d : ℝ) := by
                exact_mod_cast (Nat.zero_le d)
              simp [Real.rpow_mul]
        _ = (d : ℝ) ^ ((7 : ℝ) / 5) := by
          simp [a5]
          ring_nf
    have hn_simp :
        ((n : ℝ) ^ a60) ^ (7 : ℕ) = (n : ℝ) ^ ((7 : ℝ) / 60) := by
      calc
        ((n : ℝ) ^ a60) ^ (7 : ℕ) = ((n : ℝ) ^ a60) ^ ((7 : ℕ) : ℝ) := by
          simp
        _ = (n : ℝ) ^ (a60 * (7 : ℝ)) := by
              have hn_nonneg : 0 ≤ (n : ℝ) := le_of_lt hn_posR
              simp [Real.rpow_mul]
        _ = (n : ℝ) ^ ((7 : ℝ) / 60) := by
          simp [a60]
          ring_nf
    simp [mul_pow, hd_simp, hn_simp]

  -- Now compare to `√n = n^(1/2)` using `hnd`.
  have hsqrt_eq : Real.sqrt (n : ℝ) = (n : ℝ) ^ ((2 : ℝ)⁻¹) := by
    simp [Real.sqrt_eq_rpow, one_div]
  have hn7_nonneg : 0 ≤ (n : ℝ) ^ ((7 : ℝ) / 60) := by
    exact Real.rpow_nonneg (le_of_lt hn_posR) _
  have hn_decomp :
      (n : ℝ) ^ ((2 : ℝ)⁻¹) =
        (n : ℝ) ^ ((7 : ℝ) / 60) * (n : ℝ) ^ ((23 : ℝ) / 60) := by
    have := Real.rpow_add hn_posR ((7 : ℝ) / 60) ((23 : ℝ) / 60)
    have hexp : ((7 : ℝ) / 60) + ((23 : ℝ) / 60) = (2 : ℝ)⁻¹ := by
      have hexp' : ((7 : ℝ) / 60) + ((23 : ℝ) / 60) = (1 : ℝ) / 2 := by norm_num
      simpa [one_div] using hexp'
    simpa [hexp, mul_assoc, mul_left_comm, mul_comm] using this

  have hconst_nonneg : 0 ≤ cutoffMassConst p := cutoffMassConst_nonneg (p := p)
  calc
    cutoffMassConst p * ((sigmaPaper p d τ n)⁻¹ ^ (7 : ℕ))
        ≤ cutoffMassConst p *
            (((d : ℝ) ^ a5 * (n : ℝ) ^ a60) ^ (7 : ℕ)) := by
              exact mul_le_mul_of_nonneg_left hpow7 hconst_nonneg
    _ = cutoffMassConst p * ((d : ℝ) ^ ((7 : ℝ) / 5) * (n : ℝ) ^ ((7 : ℝ) / 60)) := by
          simp [hpow_simp, mul_assoc, mul_comm]
    _ = (cutoffMassConst p * (d : ℝ) ^ ((7 : ℝ) / 5)) * (n : ℝ) ^ ((7 : ℝ) / 60) := by
          ring_nf
    _ ≤ (n : ℝ) ^ ((23 : ℝ) / 60) * (n : ℝ) ^ ((7 : ℝ) / 60) := by
          have := mul_le_mul_of_nonneg_right hnd hn7_nonneg
          simpa [mul_assoc, mul_left_comm, mul_comm] using this
    _ = (n : ℝ) ^ ((7 : ℝ) / 60) * (n : ℝ) ^ ((23 : ℝ) / 60) := by
          ring_nf
    _ = (n : ℝ) ^ ((2 : ℝ)⁻¹) := by
          simp [hn_decomp]
    _ = Real.sqrt (n : ℝ) := by
          simp [hsqrt_eq]

end

end

end

end Invariance.FKMW
