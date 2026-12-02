import Invariance.FKMW.SmoothError.Main.Expr
import Invariance.FKMW.Helpers.Arithmetic
import Invariance.FKMW.Helpers.LinearArith
import Invariance.FKMW.Sigma.Denominator.Bound
import Invariance.FKMW.Regime.DeltaBounds
import Invariance.FKMW.Regime.DeltaPowersK120
import Invariance.FKMW.Regime.TauCubeBounds
import Invariance.FKMW.Influence.Poincare
open Finset

/-!
# The `T₂` and `T₄` summands are `O_p(δ)` (`K = 120`)

At `σ = sigmaPaper p d τslice n`, the main smooth-error term of the slice invariance proof is
bounded by `√(enSmoothMainPref p) · (√T₁/σ + √T₂/σ + √T₃/σ + √T₄/σ)`, with
`Tᵢ = enSmoothMainTi`. This file proves:

* closed forms of `√magTerm`, `√magTerm_twoThird` and `√magTerm_oneThird` in terms of
  `ρ_p = CubeGaussian.replaceOnK p` and the sum-of-influences bound `enSmoothT p d`;
* lower bounds on `sigmaPaper` (equivalently, upper bounds on `1/σ`) obtained by discarding one
  of its two summands;
* `enSmoothMainT4_pref_mul_over_sigmaPaper_le_const_mul_delta_K120` and
  `enSmoothMainT2_pref_mul_over_sigmaPaper_le_const_mul_delta_K120`: if `Ip^d / δ^120 ≤ n`, the
  `T₄` and `T₂` parts of the split sum are at most explicit constants times `δ`.

The `T₁` and `T₃` estimates are in `Invariance.FKMW.SmoothError.Main.T1CoreK120` and
`Invariance.FKMW.SmoothError.Main.T3CoreK120`, and the four-term bound
`enSmoothMain_split_pref_mul_over_sigmaPaper_le_const_mul_delta_K120` is in
`Invariance.FKMW.SmoothError.SplitTermAssemblyK120`.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section

open CubeGaussian LipschitzSmoothApprox1D

/-! ### Closed forms of the `magTerm` square roots and bounds on `1/sigmaPaper` -/

lemma sqrt_enSmoothA_eq_replaceOnK_pow (p : ℝ) (d : ℕ) :
    Real.sqrt (enSmoothA p d) = (CubeGaussian.replaceOnK p) ^ d := by
  -- `enSmoothA = (ρ^2)^d = (ρ^d)^2`, and `ρ ≥ 0`.
  have hρ_ge_one : (1 : ℝ) ≤ CubeGaussian.replaceOnK p := one_le_replaceOnK (p0 := p)
  have hρ_nonneg : 0 ≤ CubeGaussian.replaceOnK p := le_trans (by norm_num : (0 : ℝ) ≤ 1) hρ_ge_one
  have hpow :
      (CubeGaussian.replaceOnK p ^ (2 : ℕ)) ^ d = (CubeGaussian.replaceOnK p ^ d) ^ (2 : ℕ) := by
    calc
      (CubeGaussian.replaceOnK p ^ (2 : ℕ)) ^ d = CubeGaussian.replaceOnK p ^ (2 * d) := by
        simp [pow_mul]
      _ = CubeGaussian.replaceOnK p ^ (d * 2) := by
        simp [Nat.mul_comm]
      _ = (CubeGaussian.replaceOnK p ^ d) ^ (2 : ℕ) := by
        simp [pow_mul]
  calc
    Real.sqrt (enSmoothA p d)
        = Real.sqrt ((CubeGaussian.replaceOnK p ^ d) ^ (2 : ℕ)) := by
            simp [enSmoothA, hpow]
    _ = |CubeGaussian.replaceOnK p ^ d| := by
          simpa [pow_two] using (Real.sqrt_sq_eq_abs (CubeGaussian.replaceOnK p ^ d))
    _ = CubeGaussian.replaceOnK p ^ d := by
          simp [abs_of_nonneg (pow_nonneg hρ_nonneg d)]

lemma sqrt_replaceOnK_pow_eq_rpow (p : ℝ) (d : ℕ) :
    Real.sqrt ((CubeGaussian.replaceOnK p) ^ d) =
      (CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 2) := by
  have hρ_ge_one : (1 : ℝ) ≤ CubeGaussian.replaceOnK p := one_le_replaceOnK (p0 := p)
  have hρ_nonneg : 0 ≤ CubeGaussian.replaceOnK p := le_trans (by norm_num : (0 : ℝ) ≤ 1) hρ_ge_one
  calc
    Real.sqrt ((CubeGaussian.replaceOnK p) ^ d)
        = ((CubeGaussian.replaceOnK p) ^ d) ^ ((2 : ℝ)⁻¹) := by
            simp [Real.sqrt_eq_rpow, one_div]
    _ = ((CubeGaussian.replaceOnK p) ^ (d : ℝ)) ^ ((2 : ℝ)⁻¹) := by
          simp [Real.rpow_natCast]
    _ = (CubeGaussian.replaceOnK p) ^ ((d : ℝ) * ((2 : ℝ)⁻¹)) := by
          simpa using
            (Real.rpow_mul (hx := hρ_nonneg) (x := CubeGaussian.replaceOnK p) (y := (d : ℝ))
              (z := ((2 : ℝ)⁻¹))).symm
    _ = (CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 2) := by
          simp [div_eq_mul_inv]

lemma sqrt_sqrt_eq_rpow_quarter {x : ℝ} (hx : 0 ≤ x) :
    Real.sqrt (Real.sqrt x) = x ^ ((4 : ℝ)⁻¹) := by
  have hmul : ((2 : ℝ)⁻¹) * ((2 : ℝ)⁻¹) = ((4 : ℝ)⁻¹) := by ring_nf
  calc
    Real.sqrt (Real.sqrt x) = (Real.sqrt x) ^ ((2 : ℝ)⁻¹) := by
      simp [Real.sqrt_eq_rpow, one_div]
    _ = (x ^ ((2 : ℝ)⁻¹)) ^ ((2 : ℝ)⁻¹) := by
      simp [Real.sqrt_eq_rpow, one_div]
    _ = x ^ (((2 : ℝ)⁻¹) * ((2 : ℝ)⁻¹)) := by
      simpa using
        (Real.rpow_mul (hx := hx) (x := x) (y := ((2 : ℝ)⁻¹)) (z := ((2 : ℝ)⁻¹))).symm
    _ = x ^ ((4 : ℝ)⁻¹) := by
      simp [hmul]

/-- `√(magTerm p τ d) = ρ_p^{d/2} · τ^{1/4} · √(enSmoothT p d)` for `0 < p < 1` and `τ ≥ 0`. -/
lemma sqrt_magTerm_eq
    {p τ : ℝ} {d : ℕ}
    (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (hτ_nonneg : 0 ≤ τ) :
    Real.sqrt (magTerm p τ d) =
      (CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 2) * τ ^ ((1 : ℝ) / 4) *
        Real.sqrt (enSmoothT p d) := by
  have hρ_ge_one : (1 : ℝ) ≤ CubeGaussian.replaceOnK p := one_le_replaceOnK (p0 := p)
  have hρ_nonneg : 0 ≤ CubeGaussian.replaceOnK p := le_trans (by norm_num : (0 : ℝ) ≤ 1) hρ_ge_one
  have hρpow_nonneg : 0 ≤ (CubeGaussian.replaceOnK p) ^ d := pow_nonneg hρ_nonneg d
  have hsqrtτ_nonneg : 0 ≤ Real.sqrt τ := Real.sqrt_nonneg _
  have hT_nonneg : 0 ≤ enSmoothT p d := enSmoothT_nonneg (p := p) (d := d) hp_pos hp_lt_one
  dsimp [magTerm]
  rw [sqrt_enSmoothA_eq_replaceOnK_pow (p := p) (d := d)]
  have hmul1 :
      Real.sqrt ((CubeGaussian.replaceOnK p) ^ d * Real.sqrt τ * enSmoothT p d) =
        Real.sqrt ((CubeGaussian.replaceOnK p) ^ d) * Real.sqrt (Real.sqrt τ * enSmoothT p d) := by
    have hL_nonneg : 0 ≤ (CubeGaussian.replaceOnK p) ^ d := hρpow_nonneg
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      (Real.sqrt_mul hL_nonneg (Real.sqrt τ * enSmoothT p d))
  have hmul2 :
      Real.sqrt (Real.sqrt τ * enSmoothT p d) =
        Real.sqrt (Real.sqrt τ) * Real.sqrt (enSmoothT p d) := by
    simp
  have hsqrtρ : Real.sqrt ((CubeGaussian.replaceOnK p) ^ d) = (CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 2) :=
    sqrt_replaceOnK_pow_eq_rpow (p := p) (d := d)
  have hsqrtτ : Real.sqrt (Real.sqrt τ) = τ ^ ((1 : ℝ) / 4) := by
    have : Real.sqrt (Real.sqrt τ) = τ ^ ((4 : ℝ)⁻¹) := sqrt_sqrt_eq_rpow_quarter (x := τ) hτ_nonneg
    simpa [one_div] using this
  calc
    Real.sqrt ((CubeGaussian.replaceOnK p) ^ d * Real.sqrt τ * enSmoothT p d)
        = Real.sqrt ((CubeGaussian.replaceOnK p) ^ d) * Real.sqrt (Real.sqrt τ * enSmoothT p d) := by
            simpa [mul_assoc] using hmul1
    _ = (CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 2) * (Real.sqrt (Real.sqrt τ) * Real.sqrt (enSmoothT p d)) := by
          rw [hsqrtρ, hmul2]
    _ = (CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 2) * (τ ^ ((1 : ℝ) / 4) * Real.sqrt (enSmoothT p d)) := by
          rw [hsqrtτ]
    _ = (CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 2) * τ ^ ((1 : ℝ) / 4) * Real.sqrt (enSmoothT p d) := by
          ac_rfl

/-- `√(magTerm_twoThird p d) = ρ_p^{d/3} · √(enSmoothT p d)` for `0 < p < 1`. -/
lemma sqrt_magTerm_twoThird_eq
    {p : ℝ} {d : ℕ}
    (hp_pos : 0 < p) (hp_lt_one : p < 1) :
    Real.sqrt (magTerm_twoThird p d) =
      (CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 3) * Real.sqrt (enSmoothT p d) := by
  have hρ_ge_one : (1 : ℝ) ≤ CubeGaussian.replaceOnK p := one_le_replaceOnK (p0 := p)
  have hρ_nonneg : 0 ≤ CubeGaussian.replaceOnK p := le_trans (by norm_num : (0 : ℝ) ≤ 1) hρ_ge_one
  have hT_nonneg : 0 ≤ enSmoothT p d := enSmoothT_nonneg (p := p) (d := d) hp_pos hp_lt_one
  have hρpow_nonneg : 0 ≤ (CubeGaussian.replaceOnK p) ^ d := pow_nonneg hρ_nonneg d
  dsimp [magTerm_twoThird]
  rw [sqrt_enSmoothA_eq_replaceOnK_pow (p := p) (d := d)]
  -- `sqrt ((ρ^d)^(2/3) * T) = (ρ^d)^(1/3) * sqrt T`
  have hfac_nonneg : 0 ≤ ((CubeGaussian.replaceOnK p) ^ d) ^ ((2 : ℝ) / 3) := by
    exact Real.rpow_nonneg hρpow_nonneg _
  have hsqrt_mul :
      Real.sqrt ((((CubeGaussian.replaceOnK p) ^ d) ^ ((2 : ℝ) / 3)) * enSmoothT p d) =
        Real.sqrt (((CubeGaussian.replaceOnK p) ^ d) ^ ((2 : ℝ) / 3)) * Real.sqrt (enSmoothT p d) := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using (Real.sqrt_mul hfac_nonneg (enSmoothT p d))
  have hsqrt_rpow :
      Real.sqrt (((CubeGaussian.replaceOnK p) ^ d) ^ ((2 : ℝ) / 3)) =
        ((CubeGaussian.replaceOnK p) ^ d) ^ ((1 : ℝ) / 3) := by
    -- `sqrt(x^(2/3)) = x^(1/3)` for `x ≥ 0`.
    have h0 : 0 ≤ (CubeGaussian.replaceOnK p) ^ d := hρpow_nonneg
    calc
      Real.sqrt (((CubeGaussian.replaceOnK p) ^ d) ^ ((2 : ℝ) / 3))
          = (((CubeGaussian.replaceOnK p) ^ d) ^ ((2 : ℝ) / 3)) ^ ((2 : ℝ)⁻¹) := by
              simp [Real.sqrt_eq_rpow, one_div]
      _ = ((CubeGaussian.replaceOnK p) ^ d) ^ (((2 : ℝ) / 3) * ((2 : ℝ)⁻¹)) := by
            simpa using
              (Real.rpow_mul (hx := h0) (x := (CubeGaussian.replaceOnK p) ^ d)
                (y := ((2 : ℝ) / 3)) (z := ((2 : ℝ)⁻¹))).symm
      _ = ((CubeGaussian.replaceOnK p) ^ d) ^ ((1 : ℝ) / 3) := by ring_nf
  have hρ_rpow :
      ((CubeGaussian.replaceOnK p) ^ d) ^ ((1 : ℝ) / 3) =
        (CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 3) := by
    have := (Real.rpow_natCast_mul (hx := hρ_nonneg) (n := d) (z := ((1 : ℝ) / 3))
      (x := CubeGaussian.replaceOnK p)).symm
    simpa [mul_assoc, div_eq_mul_inv] using this
  calc
    Real.sqrt (((CubeGaussian.replaceOnK p) ^ d) ^ ((2 : ℝ) / 3) * enSmoothT p d)
        = Real.sqrt (((CubeGaussian.replaceOnK p) ^ d) ^ ((2 : ℝ) / 3)) * Real.sqrt (enSmoothT p d) := by
            simpa using hsqrt_mul
    _ = ((CubeGaussian.replaceOnK p) ^ d) ^ ((1 : ℝ) / 3) * Real.sqrt (enSmoothT p d) := by
          rw [hsqrt_rpow]
    _ = (CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 3) * Real.sqrt (enSmoothT p d) := by
          rw [hρ_rpow]

/-- `√(magTerm_oneThird n p d) = ρ_p^{d/6} · √√n · √√(enSmoothT p d)` for `0 < p < 1`. -/
lemma sqrt_magTerm_oneThird_eq
    {n : ℕ} {p : ℝ} {d : ℕ}
    (hp_pos : 0 < p) (hp_lt_one : p < 1) :
    Real.sqrt (magTerm_oneThird n p d) =
      (CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 6) *
        Real.sqrt (Real.sqrt (n : ℝ)) *
        Real.sqrt (Real.sqrt (enSmoothT p d)) := by
  have hρ_ge_one : (1 : ℝ) ≤ CubeGaussian.replaceOnK p := one_le_replaceOnK (p0 := p)
  have hρ_nonneg : 0 ≤ CubeGaussian.replaceOnK p := le_trans (by norm_num : (0 : ℝ) ≤ 1) hρ_ge_one
  have hT_nonneg : 0 ≤ enSmoothT p d := enSmoothT_nonneg (p := p) (d := d) hp_pos hp_lt_one
  have hρpow_nonneg : 0 ≤ (CubeGaussian.replaceOnK p) ^ d := pow_nonneg hρ_nonneg d
  have hn_nonneg : 0 ≤ (n : ℝ) := by exact_mod_cast (Nat.zero_le n)
  dsimp [magTerm_oneThird]
  rw [sqrt_enSmoothA_eq_replaceOnK_pow (p := p) (d := d)]
  have hfacA_nonneg : 0 ≤ ((CubeGaussian.replaceOnK p) ^ d) ^ ((1 : ℝ) / 3) := by
    exact Real.rpow_nonneg hρpow_nonneg _
  have hmul1 :
      Real.sqrt (((CubeGaussian.replaceOnK p) ^ d) ^ ((1 : ℝ) / 3) * Real.sqrt (n : ℝ) * Real.sqrt (enSmoothT p d)) =
        Real.sqrt (((CubeGaussian.replaceOnK p) ^ d) ^ ((1 : ℝ) / 3)) *
          Real.sqrt (Real.sqrt (n : ℝ) * Real.sqrt (enSmoothT p d)) := by
    simp [mul_assoc, mul_left_comm, mul_comm]
  have hmul2 :
      Real.sqrt (Real.sqrt (n : ℝ) * Real.sqrt (enSmoothT p d)) =
        Real.sqrt (Real.sqrt (n : ℝ)) * Real.sqrt (Real.sqrt (enSmoothT p d)) := by
    have hn' : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
    have hT' : 0 ≤ Real.sqrt (enSmoothT p d) := Real.sqrt_nonneg _
    simp
  have hsqrtA :
      Real.sqrt (((CubeGaussian.replaceOnK p) ^ d) ^ ((1 : ℝ) / 3)) =
        (CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 6) := by
    -- `sqrt((ρ^d)^(1/3)) = ρ^(d/6)`.
    have h0 : 0 ≤ (CubeGaussian.replaceOnK p) ^ d := hρpow_nonneg
    have h1 :
        Real.sqrt (((CubeGaussian.replaceOnK p) ^ d) ^ ((1 : ℝ) / 3)) =
          ((CubeGaussian.replaceOnK p) ^ d) ^ ((1 : ℝ) / 6) := by
      calc
        Real.sqrt (((CubeGaussian.replaceOnK p) ^ d) ^ ((1 : ℝ) / 3))
            = (((CubeGaussian.replaceOnK p) ^ d) ^ ((1 : ℝ) / 3)) ^ ((2 : ℝ)⁻¹) := by
                simp [Real.sqrt_eq_rpow, one_div]
        _ = ((CubeGaussian.replaceOnK p) ^ d) ^ (((1 : ℝ) / 3) * ((2 : ℝ)⁻¹)) := by
              simpa using
                (Real.rpow_mul (hx := h0) (x := (CubeGaussian.replaceOnK p) ^ d)
                  (y := ((1 : ℝ) / 3)) (z := ((2 : ℝ)⁻¹))).symm
        _ = ((CubeGaussian.replaceOnK p) ^ d) ^ ((1 : ℝ) / 6) := by ring_nf
    have h2 :
        ((CubeGaussian.replaceOnK p) ^ d) ^ ((1 : ℝ) / 6) =
          (CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 6) := by
      have := (Real.rpow_natCast_mul (hx := hρ_nonneg) (x := CubeGaussian.replaceOnK p)
        (n := d) (z := ((1 : ℝ) / 6))).symm
      simpa [mul_assoc, div_eq_mul_inv] using this
    exact h1.trans h2
  calc
    Real.sqrt ((((CubeGaussian.replaceOnK p) ^ d) ^ ((1 : ℝ) / 3)) * Real.sqrt (n : ℝ) * Real.sqrt (enSmoothT p d))
        = Real.sqrt (((CubeGaussian.replaceOnK p) ^ d) ^ ((1 : ℝ) / 3)) *
            Real.sqrt (Real.sqrt (n : ℝ) * Real.sqrt (enSmoothT p d)) := by
              simpa [mul_assoc] using hmul1
    _ = (CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 6) *
          (Real.sqrt (Real.sqrt (n : ℝ)) * Real.sqrt (Real.sqrt (enSmoothT p d))) := by
          rw [hsqrtA, hmul2]
    _ = (CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 6) *
          Real.sqrt (Real.sqrt (n : ℝ)) * Real.sqrt (Real.sqrt (enSmoothT p d)) := by
          ac_rfl

/-- Discarding the `τ` summand: `ρ_p^{d/5} n^{-1/60} / d^{1/5} ≤ sigmaPaper p d τ n` for `n > 0`
and `τ ≥ 0`. -/
lemma sigmaPaper_ge_replaceOnK_mul_n_rpow_div_d
    {p τ : ℝ} {n d : ℕ}
    (hn_pos : 0 < n) (hτ_nonneg : 0 ≤ τ) :
    (CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 5) * (n : ℝ) ^ (-(1 : ℝ) / 60) /
        (d : ℝ) ^ ((1 : ℝ) / 5) ≤
      Invariance.FKMW.sigmaPaper p d τ n := by
  have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hn_nonneg : 0 ≤ (n : ℝ) := hn_posR.le
  have hτ_nonneg' : 0 ≤ τ ^ ((1 : ℝ) / 12) := by
    simpa using Real.rpow_nonneg hτ_nonneg ((1 : ℝ) / 12)
  have hn_term_nonneg : 0 ≤ (n : ℝ) ^ (-(1 : ℝ) / 24) := Real.rpow_nonneg hn_nonneg _
  have hbase_le :
      (n : ℝ) ^ (-(1 : ℝ) / 24) ≤ τ ^ ((1 : ℝ) / 12) + (n : ℝ) ^ (-(1 : ℝ) / 24) :=
    le_add_of_nonneg_left hτ_nonneg'
  have hpow_le :
      ((n : ℝ) ^ (-(1 : ℝ) / 24)) ^ ((2 : ℝ) / 5)
        ≤ (τ ^ ((1 : ℝ) / 12) + (n : ℝ) ^ (-(1 : ℝ) / 24)) ^ ((2 : ℝ) / 5) := by
    exact Real.rpow_le_rpow hn_term_nonneg hbase_le (by positivity)
  have hn_simp :
      ((n : ℝ) ^ (-(1 : ℝ) / 24)) ^ ((2 : ℝ) / 5) = (n : ℝ) ^ (-(1 : ℝ) / 60) := by
    have :=
      (Real.rpow_mul (hx := hn_nonneg) (x := (n : ℝ)) (y := (-(1 : ℝ) / 24)) (z := ((2 : ℝ) / 5))).symm
    have hexp : (-(1 : ℝ) / 24) * ((2 : ℝ) / 5) = (-(1 : ℝ) / 60) := by norm_num
    simpa [hexp] using this
  have hmid :
      (n : ℝ) ^ (-(1 : ℝ) / 60) ≤
        (τ ^ ((1 : ℝ) / 12) + (n : ℝ) ^ (-(1 : ℝ) / 24)) ^ ((2 : ℝ) / 5) := by
    simpa [hn_simp] using hpow_le
  have hρ_nonneg : 0 ≤ (CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 5) := by
    have hρ0 : 0 ≤ CubeGaussian.replaceOnK p :=
      le_trans (by norm_num : (0 : ℝ) ≤ 1) (one_le_replaceOnK (p0 := p))
    exact Real.rpow_nonneg hρ0 _
  have hdterm_nonneg : 0 ≤ (d : ℝ) ^ ((1 : ℝ) / 5) := by
    exact Real.rpow_nonneg (by exact_mod_cast (Nat.zero_le d)) _
  have hmul :
      (CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 5) * (n : ℝ) ^ (-(1 : ℝ) / 60) ≤
        (CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 5) *
          (τ ^ ((1 : ℝ) / 12) + (n : ℝ) ^ (-(1 : ℝ) / 24)) ^ ((2 : ℝ) / 5) := by
    exact mul_le_mul_of_nonneg_left hmid hρ_nonneg
  have hdiv := div_le_div_of_nonneg_right hmul hdterm_nonneg
  simpa [Invariance.FKMW.sigmaPaper, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hdiv

/-- `1/sigmaPaper p d τ n ≤ d^{1/5} · ρ_p^{-d/5} · n^{1/60}` for `n, d > 0` and `τ ≥ 0`. -/
lemma inv_sigmaPaper_le_replaceOnK_inv_mul_d_rpow_mul_n_rpow
    {p τ : ℝ} {n d : ℕ}
    (hn_pos : 0 < n) (hd_pos : 0 < d) (hτ_nonneg : 0 ≤ τ) :
    (1 / Invariance.FKMW.sigmaPaper p d τ n : ℝ) ≤
      (d : ℝ) ^ ((1 : ℝ) / 5) *
        ((CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 5))⁻¹ *
        (n : ℝ) ^ ((1 : ℝ) / 60) := by
  have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hn_nonneg : 0 ≤ (n : ℝ) := hn_posR.le
  have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hτ_nonneg' : 0 ≤ τ := hτ_nonneg
  have hσ_pos : 0 < Invariance.FKMW.sigmaPaper p d τ n :=
    Invariance.FKMW.sigmaPaper_pos (p := p) (τ := τ) (n := n) (d := d) hn_pos hd_pos hτ_nonneg'
  have hL :
      0 <
        (CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 5) * (n : ℝ) ^ (-(1 : ℝ) / 60) /
          (d : ℝ) ^ ((1 : ℝ) / 5) := by
    have hρ_pos : 0 < CubeGaussian.replaceOnK p := by
      have hρ_ge_one : (1 : ℝ) ≤ CubeGaussian.replaceOnK p := one_le_replaceOnK (p0 := p)
      exact lt_of_lt_of_le (by norm_num) hρ_ge_one
    have hρterm_pos : 0 < (CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 5) := by
      simpa using Real.rpow_pos_of_pos hρ_pos ((d : ℝ) / 5)
    have hnterm_pos : 0 < (n : ℝ) ^ (-(1 : ℝ) / 60) := by
      simpa using Real.rpow_pos_of_pos hn_posR (-(1 : ℝ) / 60)
    have hdterm_pos : 0 < (d : ℝ) ^ ((1 : ℝ) / 5) := by
      simpa using Real.rpow_pos_of_pos hd_posR ((1 : ℝ) / 5)
    exact div_pos (mul_pos hρterm_pos hnterm_pos) hdterm_pos
  have hσ_ge :
      (CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 5) * (n : ℝ) ^ (-(1 : ℝ) / 60) /
          (d : ℝ) ^ ((1 : ℝ) / 5) ≤
        Invariance.FKMW.sigmaPaper p d τ n :=
    sigmaPaper_ge_replaceOnK_mul_n_rpow_div_d (p := p) (τ := τ) (n := n) (d := d) hn_pos hτ_nonneg
  have hinv :
      (1 : ℝ) / Invariance.FKMW.sigmaPaper p d τ n ≤
        (1 : ℝ) /
          ((CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 5) * (n : ℝ) ^ (-(1 : ℝ) / 60) /
            (d : ℝ) ^ ((1 : ℝ) / 5)) :=
    one_div_le_one_div_of_le hL hσ_ge
  calc
    (1 : ℝ) / Invariance.FKMW.sigmaPaper p d τ n
        ≤ (1 : ℝ) /
            ((CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 5) * (n : ℝ) ^ (-(1 : ℝ) / 60) /
              (d : ℝ) ^ ((1 : ℝ) / 5)) := hinv
    _ =
        (d : ℝ) ^ ((1 : ℝ) / 5) *
          ((CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 5))⁻¹ *
          ((n : ℝ) ^ (-(1 : ℝ) / 60))⁻¹ := by
          simp [div_eq_mul_inv, mul_left_comm, mul_comm]
    _ =
        (d : ℝ) ^ ((1 : ℝ) / 5) *
          ((CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 5))⁻¹ *
          (n : ℝ) ^ ((1 : ℝ) / 60) := by
          have hn_fac0 :
              ((n : ℝ) ^ (-((60 : ℝ)⁻¹)))⁻¹ = (n : ℝ) ^ ((60 : ℝ)⁻¹) := by
            have h' :=
              congrArg (fun t : ℝ => t⁻¹)
                (Real.rpow_neg (x := (n : ℝ)) (hx := hn_nonneg) ((60 : ℝ)⁻¹))
            simpa [inv_inv] using h'
          have hn_fac : ((n : ℝ) ^ (-(1 : ℝ) / 60))⁻¹ = (n : ℝ) ^ ((1 : ℝ) / 60) := by
            have hneg : (-(1 : ℝ) / 60) = -((60 : ℝ)⁻¹) := by
              simp [div_eq_mul_inv]
            simpa [one_div, hneg] using hn_fac0
          rw [hn_fac]

/-- Discarding the `n` summand: `1/sigmaPaper p d τ n ≤ d^{1/5} · ρ_p^{-d/5} · τ^{-1/30}` for
`n, d > 0` and `τ > 0`. -/
lemma inv_sigmaPaper_le_replaceOnK_inv_mul_d_rpow_mul_tau_rpow
    {p τ : ℝ} {n d : ℕ}
    (hn_pos : 0 < n) (hd_pos : 0 < d) (hτ_pos : 0 < τ) :
    (1 / Invariance.FKMW.sigmaPaper p d τ n : ℝ) ≤
      (d : ℝ) ^ ((1 : ℝ) / 5) *
        ((CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 5))⁻¹ *
        τ ^ (-(1 : ℝ) / 30) := by
  have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hn_nonneg : 0 ≤ (n : ℝ) := hn_posR.le
  have hτ_nonneg : 0 ≤ τ := le_of_lt hτ_pos
  have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hρ_pos : 0 < CubeGaussian.replaceOnK p := by
    have hρ_ge_one : (1 : ℝ) ≤ CubeGaussian.replaceOnK p := one_le_replaceOnK (p0 := p)
    exact lt_of_lt_of_le (by norm_num) hρ_ge_one
  have hρterm_pos : 0 < (CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 5) := by
    simpa using Real.rpow_pos_of_pos hρ_pos ((d : ℝ) / 5)
  have hsum_pos :
      0 < τ ^ ((1 : ℝ) / 12) + (n : ℝ) ^ (-(1 : ℝ) / 24) := by
    have hn_term_pos : 0 < (n : ℝ) ^ (-(1 : ℝ) / 24) := by
      simpa using Real.rpow_pos_of_pos hn_posR (-(1 : ℝ) / 24)
    have hτ_term_nonneg : 0 ≤ τ ^ ((1 : ℝ) / 12) := by
      simpa using Real.rpow_nonneg hτ_nonneg ((1 : ℝ) / 12)
    exact lt_of_lt_of_le (by simpa [zero_add] using hn_term_pos) (le_add_of_nonneg_left hτ_term_nonneg)
  have hτ_term_pos : 0 < τ ^ ((1 : ℝ) / 12) := by
    simpa using Real.rpow_pos_of_pos hτ_pos ((1 : ℝ) / 12)
  have hτ_le_sum : τ ^ ((1 : ℝ) / 12) ≤ τ ^ ((1 : ℝ) / 12) + (n : ℝ) ^ (-(1 : ℝ) / 24) :=
    le_add_of_nonneg_right (Real.rpow_nonneg hn_nonneg _)
  have hpow :
      τ ^ ((1 : ℝ) / 30) ≤
        (τ ^ ((1 : ℝ) / 12) + (n : ℝ) ^ (-(1 : ℝ) / 24)) ^ ((2 : ℝ) / 5) := by
    have hbase_nonneg : 0 ≤ τ ^ ((1 : ℝ) / 12) := (Real.rpow_nonneg hτ_nonneg _)
    have h0 :=
      Real.rpow_le_rpow hbase_nonneg hτ_le_sum (by positivity : (0 : ℝ) ≤ ((2 : ℝ) / 5))
    have hexp : ((12 : ℝ)⁻¹) * ((2 : ℝ) / 5) = (30 : ℝ)⁻¹ := by norm_num
    have hL' : (τ ^ ((12 : ℝ)⁻¹)) ^ ((2 : ℝ) / 5) = τ ^ ((30 : ℝ)⁻¹) := by
      have := (Real.rpow_mul (hx := hτ_nonneg) (x := τ) (y := ((12 : ℝ)⁻¹)) (z := ((2 : ℝ) / 5))).symm
      simpa [hexp, mul_assoc] using this
    have h : (τ ^ ((12 : ℝ)⁻¹)) ^ ((2 : ℝ) / 5) ≤
        (τ ^ ((12 : ℝ)⁻¹) + (n : ℝ) ^ (-(1 : ℝ) / 24)) ^ ((2 : ℝ) / 5) := by
      simpa [one_div] using h0
    have : τ ^ ((30 : ℝ)⁻¹) ≤ (τ ^ ((12 : ℝ)⁻¹) + (n : ℝ) ^ (-(1 : ℝ) / 24)) ^ ((2 : ℝ) / 5) := by
      simpa [hL'] using h
    simpa [one_div] using this
  have hσ_pos : 0 < Invariance.FKMW.sigmaPaper p d τ n :=
    Invariance.FKMW.sigmaPaper_pos (p := p) (τ := τ) (n := n) (d := d) hn_pos hd_pos hτ_nonneg
  have hdterm_pos : 0 < (d : ℝ) ^ ((1 : ℝ) / 5) := by
    simpa using Real.rpow_pos_of_pos hd_posR ((1 : ℝ) / 5)
  have hL_pos :
      0 < (CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 5) * τ ^ ((1 : ℝ) / 30) /
            (d : ℝ) ^ ((1 : ℝ) / 5) := by
    exact div_pos (mul_pos hρterm_pos (by simpa using Real.rpow_pos_of_pos hτ_pos ((1 : ℝ) / 30))) hdterm_pos
  have hσ_ge :
      (CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 5) * τ ^ ((1 : ℝ) / 30) /
            (d : ℝ) ^ ((1 : ℝ) / 5) ≤
        Invariance.FKMW.sigmaPaper p d τ n := by
    -- `sigmaPaper` has `sum^(2/5)`; use `hpow : τ^(1/30) ≤ sum^(2/5)`.
    have hmul :
        (CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 5) * τ ^ ((1 : ℝ) / 30) ≤
          (CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 5) *
            (τ ^ ((1 : ℝ) / 12) + (n : ℝ) ^ (-(1 : ℝ) / 24)) ^ ((2 : ℝ) / 5) := by
      have hρ_nonneg : 0 ≤ (CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 5) := by
        have hρ0 : 0 ≤ CubeGaussian.replaceOnK p := le_trans (by norm_num : (0 : ℝ) ≤ 1) (one_le_replaceOnK (p0 := p))
        exact Real.rpow_nonneg hρ0 _
      exact mul_le_mul_of_nonneg_left hpow hρ_nonneg
    have hd_nonneg : 0 ≤ (d : ℝ) := by exact_mod_cast (Nat.zero_le d)
    have hdiv :=
      div_le_div_of_nonneg_right hmul (Real.rpow_nonneg hd_nonneg ((1 : ℝ) / 5))
    simpa [Invariance.FKMW.sigmaPaper, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hdiv
  have hinv :
      (1 : ℝ) / Invariance.FKMW.sigmaPaper p d τ n ≤
        (1 : ℝ) / ((CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 5) * τ ^ ((1 : ℝ) / 30) /
            (d : ℝ) ^ ((1 : ℝ) / 5)) :=
    one_div_le_one_div_of_le hL_pos hσ_ge
  calc
    (1 : ℝ) / Invariance.FKMW.sigmaPaper p d τ n
        ≤ (1 : ℝ) / ((CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 5) * τ ^ ((1 : ℝ) / 30) /
            (d : ℝ) ^ ((1 : ℝ) / 5)) := hinv
    _ =
        (d : ℝ) ^ ((1 : ℝ) / 5) *
          ((CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 5))⁻¹ *
          (τ ^ ((1 : ℝ) / 30))⁻¹ := by
          simp [div_eq_mul_inv, mul_left_comm, mul_comm]
    _ =
        (d : ℝ) ^ ((1 : ℝ) / 5) *
          ((CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 5))⁻¹ *
          τ ^ (-(1 : ℝ) / 30) := by
          have hτinv : (τ ^ ((1 : ℝ) / 30))⁻¹ = τ ^ (-(1 : ℝ) / 30) := by
            calc
              (τ ^ ((1 : ℝ) / 30))⁻¹ = (τ ^ ((30 : ℝ)⁻¹))⁻¹ := by simp [one_div]
              _ = τ ^ (-((30 : ℝ)⁻¹)) := by
                    simpa using (Real.rpow_neg (x := τ) (hx := hτ_nonneg) ((30 : ℝ)⁻¹)).symm
              _ = τ ^ (-(1 : ℝ) / 30) := by
                    have hexp : (-((30 : ℝ)⁻¹)) = (-(1 : ℝ) / 30) := by norm_num
                    simp [hexp]
          rw [hτinv]

/-- The cube-influence bound `τcubeCCC2016 n p d τslice` is nonnegative when `τslice ≥ 0`,
`0 < p < 1` and `n ≥ d²/(p(1-p))`. -/
lemma tauCubeCCC2016_nonneg
    {n : ℕ} {p τslice : ℝ} {d : ℕ}
    (hn_pos : 0 < n) (hd_pos : 0 < d)
    (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (hτslice_nonneg : 0 ≤ τslice)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p))) :
    0 ≤ τcubeCCC2016 n p d τslice := by
  exact Invariance.FKMW.tauCubeCCC2016_nonneg_of_hn_large
    (n := n) (p := p) (τslice := τslice) (d := d)
    hn_pos hd_pos hp_pos hp_lt_one hτslice_nonneg hn_large

/-! ### The `T₄` summand -/

/-- If `Ip^d / δ^120 ≤ n` (with `0 < δ ≤ 1`, `Ip ≥ 1`, `2 ρ_p^{1/5} ≤ Ip^{1/60}`, `d ≥ 1`), then at
`σ = sigmaPaper p d τslice n` the `T₄` part `√pref · √(130³ ∫|K₀'''|) · σ⁻⁷ · √(1/√n)` of the
split sum is at most `√pref · √(130³ ∫|K₀'''|) · δ`. -/
lemma enSmoothMainT4_pref_mul_over_sigmaPaper_le_const_mul_delta_K120
    {n : ℕ} {p τslice δ Ip : ℝ} {d : ℕ}
    (hn_pos : 0 < n) (hd_pos : 0 < d)
    (hτ_nonneg : 0 ≤ τslice)
    (hδ_pos : 0 < δ) (hδ_le_one : δ ≤ 1)
    (hIp_ge_one : (1 : ℝ) ≤ Ip)
    (hIp_big : (2 : ℝ) * (CubeGaussian.replaceOnK p) ^ ((1 : ℝ) / 5) ≤ Ip ^ ((1 : ℝ) / 60))
    (hn_paper : Ip ^ (d : ℝ) / δ ^ (120 : ℝ) ≤ (n : ℝ)) :
    let σ : ℝ := Invariance.FKMW.sigmaPaper p d τslice n
    Real.sqrt (enSmoothMainPref p) *
        ((Real.sqrt ((130 : ℝ) ^ (3 : ℕ) * (∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|))) *
          (σ⁻¹ ^ (7 : ℕ)) * Real.sqrt (1 / Real.sqrt (n : ℝ)))
      ≤
    (Real.sqrt (enSmoothMainPref p) *
          (Real.sqrt ((130 : ℝ) ^ (3 : ℕ) * (∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|)))) * δ := by
  intro σ
  have hσ_pos : 0 < σ := by
    simpa [σ] using
      (Invariance.FKMW.sigmaPaper_pos (p := p) (τ := τslice) (n := n) (d := d) hn_pos hd_pos hτ_nonneg)
  have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hn_nonneg : 0 ≤ (n : ℝ) := le_of_lt hn_posR

  -- `1/σ ≤ d^{1/5} n^{1/60}` (`inv_sigmaPaper_le_d_rpow_mul_n_rpow`).
  have hInv :
      (1 : ℝ) / σ ≤ (d : ℝ) ^ ((1 : ℝ) / 5) * (n : ℝ) ^ ((1 : ℝ) / 60) := by
    simpa [σ] using
      (inv_sigmaPaper_le_d_rpow_mul_n_rpow (p := p) (τ := τslice) (n := n) (d := d) hn_pos hd_pos hτ_nonneg)

  have hInv_nonneg : 0 ≤ (1 : ℝ) / σ := by
    have : 0 ≤ σ := le_of_lt hσ_pos
    exact one_div_nonneg.2 this

  -- Raise to the 7th power.
  have hpow7 :
      ((1 : ℝ) / σ) ^ (7 : ℕ) ≤ ((d : ℝ) ^ ((1 : ℝ) / 5) * (n : ℝ) ^ ((1 : ℝ) / 60)) ^ (7 : ℕ) := by
    exact pow_le_pow_left₀ hInv_nonneg hInv 7

  have hσinv7 : (σ⁻¹ : ℝ) ^ (7 : ℕ) ≤ ((d : ℝ) ^ ((1 : ℝ) / 5) * (n : ℝ) ^ ((1 : ℝ) / 60)) ^ (7 : ℕ) := by
    simpa [one_div] using hpow7

  -- Rewrite `Real.sqrt (1 / Real.sqrt n)` as `n^(-1/4)`.
  have hsqrt_n :
      Real.sqrt (1 / Real.sqrt (n : ℝ)) = (n : ℝ) ^ (-(1 : ℝ) / 4) := by
    have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
    have hn0 : 0 ≤ (n : ℝ) := hn_posR.le
    have hsqrt_sqrt :
        Real.sqrt (Real.sqrt (n : ℝ)) = (n : ℝ) ^ ((1 : ℝ) / 4) := by
      calc
        Real.sqrt (Real.sqrt (n : ℝ))
            = (Real.sqrt (n : ℝ)) ^ ((1 : ℝ) / 2) := by simp [Real.sqrt_eq_rpow]
        _ = ((n : ℝ) ^ ((1 : ℝ) / 2)) ^ ((1 : ℝ) / 2) := by simp [Real.sqrt_eq_rpow]
        _ = (n : ℝ) ^ (((1 : ℝ) / 2) * ((1 : ℝ) / 2)) := by
              simpa using
                (Real.rpow_mul (hx := hn0) (x := (n : ℝ)) (y := ((1 : ℝ) / 2)) (z := ((1 : ℝ) / 2))).symm
        _ = (n : ℝ) ^ ((1 : ℝ) / 4) := by ring_nf
    calc
      Real.sqrt (1 / Real.sqrt (n : ℝ))
          = Real.sqrt ((1 : ℝ) / Real.sqrt (n : ℝ)) := by simp
      _ = Real.sqrt (1 : ℝ) / Real.sqrt (Real.sqrt (n : ℝ)) := by
            simp
      _ = (Real.sqrt (Real.sqrt (n : ℝ)))⁻¹ := by simp [one_div]
      _ = ((n : ℝ) ^ ((1 : ℝ) / 4))⁻¹ := by simp [hsqrt_sqrt]
      _ = (n : ℝ) ^ (-(1 : ℝ) / 4) := by
            have hneg :
                ((n : ℝ) ^ ((4 : ℝ)⁻¹))⁻¹ = (n : ℝ) ^ (-((4 : ℝ)⁻¹)) := by
              simpa using (Real.rpow_neg (x := (n : ℝ)) (hx := hn0) ((4 : ℝ)⁻¹)).symm
            have hexp : (-((4 : ℝ)⁻¹)) = (-(1 : ℝ) / 4) := by norm_num
            simp [one_div, hneg, hexp]

  have hcore :
      (σ⁻¹ : ℝ) ^ (7 : ℕ) * Real.sqrt (1 / Real.sqrt (n : ℝ))
        ≤ ((d : ℝ) ^ ((1 : ℝ) / 5) * (n : ℝ) ^ ((1 : ℝ) / 60)) ^ (7 : ℕ) *
            (n : ℝ) ^ (-(1 : ℝ) / 4) := by
    have hmul_nonneg : 0 ≤ Real.sqrt (1 / Real.sqrt (n : ℝ)) := by positivity
    have h := mul_le_mul_of_nonneg_right hσinv7 hmul_nonneg
    have hR :
        ((d : ℝ) ^ ((1 : ℝ) / 5) * (n : ℝ) ^ ((1 : ℝ) / 60)) ^ (7 : ℕ) *
              Real.sqrt (1 / Real.sqrt (n : ℝ))
          =
        ((d : ℝ) ^ ((1 : ℝ) / 5) * (n : ℝ) ^ ((1 : ℝ) / 60)) ^ (7 : ℕ) *
              (n : ℝ) ^ (-(1 : ℝ) / 4) := by
      rw [hsqrt_n]
    exact le_trans h (le_of_eq hR)

  have hn_rpow_neg :
      (n : ℝ) ^ (-(2 : ℝ) / 15) ≤ δ ^ (16 : ℝ) * Ip ^ (-((d : ℝ) * ((2 : ℝ) / 15))) := by
    exact paperRegimeNRpowNegLe_two_fifteenths_K120 hδ_pos hIp_ge_one hn_paper

  have hn_rpow_neg' :
      (n : ℝ) ^ (-(2 : ℝ) / 15) ≤ δ ^ (16 : ℝ) * Ip ^ (-((d : ℝ) * ((2 : ℝ) / 15))) := by
    exact hn_rpow_neg

  have hmain :
      (σ⁻¹ : ℝ) ^ (7 : ℕ) * Real.sqrt (1 / Real.sqrt (n : ℝ)) ≤ δ := by
    have hd_nonneg : 0 ≤ (d : ℝ) := by exact_mod_cast (Nat.zero_le d)
    have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos

    -- Step 1: bound by `d^{7/5} n^{-2/15}`.
    have hstep1 :
        (σ⁻¹ : ℝ) ^ (7 : ℕ) * Real.sqrt (1 / Real.sqrt (n : ℝ))
          ≤ (d : ℝ) ^ ((7 : ℝ) / 5) * (n : ℝ) ^ (-(2 : ℝ) / 15) := by
      have hpow :
          (σ⁻¹ : ℝ) ^ (7 : ℕ) * Real.sqrt (1 / Real.sqrt (n : ℝ))
            ≤ ((d : ℝ) ^ ((1 : ℝ) / 5) * (n : ℝ) ^ ((1 : ℝ) / 60)) ^ (7 : ℕ) *
                (n : ℝ) ^ (-(1 : ℝ) / 4) := by
        simpa [hsqrt_n] using hcore
      have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
      have hn_nonneg' : 0 ≤ (n : ℝ) := le_of_lt hn_posR
      have hpow_d :
          ((d : ℝ) ^ ((1 : ℝ) / 5)) ^ (7 : ℕ) = (d : ℝ) ^ ((7 : ℝ) / 5) := by
        have h :=
          (Real.rpow_mul (hx := hd_nonneg) (x := (d : ℝ)) (y := ((1 : ℝ) / 5)) (z := (7 : ℝ))).symm
        have hnat :
            ((d : ℝ) ^ ((1 : ℝ) / 5)) ^ (7 : ℕ) = ((d : ℝ) ^ ((1 : ℝ) / 5)) ^ (7 : ℝ) := by
          simp
        calc
          ((d : ℝ) ^ ((1 : ℝ) / 5)) ^ (7 : ℕ)
              = ((d : ℝ) ^ ((1 : ℝ) / 5)) ^ (7 : ℝ) := hnat
          _ = (d : ℝ) ^ (((1 : ℝ) / 5) * (7 : ℝ)) := by
                simp [Real.rpow_mul hd_nonneg]
          _ = (d : ℝ) ^ ((7 : ℝ) / 5) := by
                have hexp : ((5 : ℝ)⁻¹) * (7 : ℝ) = (7 : ℝ) / 5 := by norm_num
                simp [one_div, hexp]
      have hpow_n :
          ((n : ℝ) ^ ((1 : ℝ) / 60)) ^ (7 : ℕ) = (n : ℝ) ^ ((7 : ℝ) / 60) := by
        have h :=
          (Real.rpow_mul (hx := hn_nonneg') (x := (n : ℝ)) (y := ((1 : ℝ) / 60)) (z := (7 : ℝ))).symm
        have hnat :
            ((n : ℝ) ^ ((1 : ℝ) / 60)) ^ (7 : ℕ) = ((n : ℝ) ^ ((1 : ℝ) / 60)) ^ (7 : ℝ) := by
          simp
        calc
          ((n : ℝ) ^ ((1 : ℝ) / 60)) ^ (7 : ℕ)
              = ((n : ℝ) ^ ((1 : ℝ) / 60)) ^ (7 : ℝ) := hnat
          _ = (n : ℝ) ^ (((1 : ℝ) / 60) * (7 : ℝ)) := by
                simp [Real.rpow_mul hn_nonneg']
          _ = (n : ℝ) ^ ((7 : ℝ) / 60) := by
                have hexp : ((60 : ℝ)⁻¹) * (7 : ℝ) = (7 : ℝ) / 60 := by norm_num
                simp [one_div, hexp]
      have hn_exp :
          (n : ℝ) ^ ((7 : ℝ) / 60) * (n : ℝ) ^ (-(1 : ℝ) / 4) = (n : ℝ) ^ (-(2 : ℝ) / 15) := by
        have h :=
          (Real.rpow_add (hx := hn_posR) (x := (n : ℝ)) (y := (7 : ℝ) / 60) (z := (-(1 : ℝ) / 4))).symm
        have hexp : (7 : ℝ) / 60 + (-(1 : ℝ) / 4) = (-(2 : ℝ) / 15) := by norm_num
        simpa [hexp, mul_assoc, mul_left_comm, mul_comm] using h
      have hsimp :
          ((d : ℝ) ^ ((1 : ℝ) / 5) * (n : ℝ) ^ ((1 : ℝ) / 60)) ^ (7 : ℕ) *
              (n : ℝ) ^ (-(1 : ℝ) / 4)
            =
          (d : ℝ) ^ ((7 : ℝ) / 5) * (n : ℝ) ^ (-(2 : ℝ) / 15) := by
        rw [mul_pow]
        rw [hpow_d, hpow_n]
        calc
          (d : ℝ) ^ ((7 : ℝ) / 5) * (n : ℝ) ^ ((7 : ℝ) / 60) * (n : ℝ) ^ (-(1 : ℝ) / 4)
              =
              (d : ℝ) ^ ((7 : ℝ) / 5) * ((n : ℝ) ^ ((7 : ℝ) / 60) * (n : ℝ) ^ (-(1 : ℝ) / 4)) := by
                ring_nf
          _ = (d : ℝ) ^ ((7 : ℝ) / 5) * (n : ℝ) ^ (-(2 : ℝ) / 15) := by
                simp [hn_exp]
      have := le_trans hpow (le_of_eq hsimp)
      simpa [mul_assoc, mul_left_comm, mul_comm] using this

    -- Step 2: `n^{-2/15} ≤ δ^16 Ip^{-2d/15}`, from `Ip^d / δ^120 ≤ n`.
    have hstep2 :
        (d : ℝ) ^ ((7 : ℝ) / 5) * (n : ℝ) ^ (-(2 : ℝ) / 15)
          ≤ (d : ℝ) ^ ((7 : ℝ) / 5) * (δ ^ (16 : ℝ) * Ip ^ (-((d : ℝ) * ((2 : ℝ) / 15)))) := by
      have hd_nonneg' : 0 ≤ (d : ℝ) ^ ((7 : ℝ) / 5) := Real.rpow_nonneg hd_nonneg _
      exact mul_le_mul_of_nonneg_left hn_rpow_neg' hd_nonneg'

    -- Step 3: absorb the `d`-power into the `Ip` exponential decay (using `hIp_big`).
    have hIp_nonneg : 0 ≤ Ip := le_trans (by norm_num : (0 : ℝ) ≤ 1) hIp_ge_one
    have hρ_ge_one : (1 : ℝ) ≤ CubeGaussian.replaceOnK p := one_le_replaceOnK (p0 := p)
    have hIp_rpow_ge_two : (2 : ℝ) ≤ Ip ^ ((1 : ℝ) / 60) :=
      two_le_Ip_rpow_one_sixtieth_of_hIp_big hIp_big
    have hIp_rpow_ge_256 : (256 : ℝ) ≤ Ip ^ ((2 : ℝ) / 15) := by
      -- `Ip^(2/15) = (Ip^(1/60))^8` and `Ip^(1/60) ≥ 2`.
      have hpow : (2 : ℝ) ^ (8 : ℕ) ≤ (Ip ^ ((60 : ℝ)⁻¹)) ^ (8 : ℕ) := by
        simpa [one_div] using
          (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ (2 : ℝ)) hIp_rpow_ge_two 8)
      have h256 : (2 : ℝ) ^ (8 : ℕ) = (256 : ℝ) := by norm_num
      have hIp8 :
          (Ip ^ ((60 : ℝ)⁻¹)) ^ (8 : ℕ) = Ip ^ ((2 : ℝ) / 15) := by
        calc
          (Ip ^ ((60 : ℝ)⁻¹)) ^ (8 : ℕ) = (Ip ^ ((60 : ℝ)⁻¹)) ^ (8 : ℝ) := by
            simp
          _ = Ip ^ (((60 : ℝ)⁻¹) * (8 : ℝ)) := by
            simpa using
              (Real.rpow_mul (hx := hIp_nonneg) (x := Ip) (y := ((60 : ℝ)⁻¹)) (z := (8 : ℝ))).symm
          _ = Ip ^ ((2 : ℝ) / 15) := by norm_num
      have : (256 : ℝ) ≤ (Ip ^ ((60 : ℝ)⁻¹)) ^ (8 : ℕ) := by
        simpa [h256] using hpow
      simpa [hIp8] using this
    have hIp_rpow_ge_four : (4 : ℝ) ≤ Ip ^ ((2 : ℝ) / 15) := le_trans (by norm_num) hIp_rpow_ge_256
    have hd_le_IpPow :
        (d : ℝ) ^ ((7 : ℝ) / 5) ≤ Ip ^ ((d : ℝ) * ((2 : ℝ) / 15)) := by
      -- `d^(7/5) ≤ 4^d ≤ (Ip^(2/15))^d = Ip^((2/15)*d)`.
      have hd75_le_four : (d : ℝ) ^ ((7 : ℝ) / 5) ≤ (4 : ℝ) ^ d :=
        d_rpow_seven_fifths_le_four_pow (d := d) hd_pos
      have hfour_le : (4 : ℝ) ^ d ≤ (Ip ^ ((2 : ℝ) / 15)) ^ d := by
        exact pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (4 : ℝ)) hIp_rpow_ge_four d
      have hpow :
          (Ip ^ ((2 : ℝ) / 15)) ^ d = Ip ^ ((d : ℝ) * ((2 : ℝ) / 15)) := by
        calc
          (Ip ^ ((2 : ℝ) / 15)) ^ d = (Ip ^ ((2 : ℝ) / 15)) ^ (d : ℝ) := by
            simp
          _ = Ip ^ (((2 : ℝ) / 15) * (d : ℝ)) := by
            simpa using
              (Real.rpow_mul (hx := hIp_nonneg) (x := Ip) (y := ((2 : ℝ) / 15)) (z := (d : ℝ))).symm
          _ = Ip ^ ((d : ℝ) * ((2 : ℝ) / 15)) := by
            have hexp : ((2 : ℝ) / 15) * (d : ℝ) = (d : ℝ) * ((2 : ℝ) / 15) := by ring
            simp [hexp]
      exact le_trans hd75_le_four (le_trans hfour_le (by simp [hpow]))
    have hmul_le_one :
        (d : ℝ) ^ ((7 : ℝ) / 5) * Ip ^ (-((d : ℝ) * ((2 : ℝ) / 15))) ≤ 1 := by
      have hIpPow_pos : 0 < Ip ^ ((d : ℝ) * ((2 : ℝ) / 15)) := by
        have hIp_pos : 0 < Ip := lt_of_lt_of_le (by norm_num) hIp_ge_one
        exact Real.rpow_pos_of_pos hIp_pos _
      have hIp_neg :
          Ip ^ (-((d : ℝ) * ((2 : ℝ) / 15))) = (Ip ^ ((d : ℝ) * ((2 : ℝ) / 15)))⁻¹ := by
        simpa [mul_comm] using
          (Real.rpow_neg (x := Ip) (hx := hIp_nonneg) ((d : ℝ) * ((2 : ℝ) / 15)))
      have hdiv : (d : ℝ) ^ ((7 : ℝ) / 5) / (Ip ^ ((d : ℝ) * ((2 : ℝ) / 15))) ≤ 1 := by
        exact (div_le_one hIpPow_pos).2 hd_le_IpPow
      have hdiv_mul :
          (d : ℝ) ^ ((7 : ℝ) / 5) * (Ip ^ ((d : ℝ) * ((2 : ℝ) / 15)))⁻¹ ≤ 1 := by
        simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hdiv
      have hIp_neg' :
          (Ip ^ ((d : ℝ) * ((2 : ℝ) / 15)))⁻¹ = Ip ^ (-((d : ℝ) * ((2 : ℝ) / 15))) := by
        simpa using hIp_neg.symm
      simpa [hIp_neg', mul_assoc, mul_left_comm, mul_comm] using hdiv_mul

    -- Step 4: `δ^16 ≤ δ`.
    have hδ16_le_δ : δ ^ (16 : ℝ) ≤ δ := by
      exact delta_rpow_sixteen_le_self hδ_pos hδ_le_one

    calc
      (σ⁻¹ : ℝ) ^ (7 : ℕ) * Real.sqrt (1 / Real.sqrt (n : ℝ))
          ≤ (d : ℝ) ^ ((7 : ℝ) / 5) * (n : ℝ) ^ (-(2 : ℝ) / 15) := hstep1
      _ ≤ (d : ℝ) ^ ((7 : ℝ) / 5) * (δ ^ (16 : ℝ) * Ip ^ (-((d : ℝ) * ((2 : ℝ) / 15)))) := hstep2
      _ = δ ^ (16 : ℝ) * ((d : ℝ) ^ ((7 : ℝ) / 5) * Ip ^ (-((d : ℝ) * ((2 : ℝ) / 15)))) := by
            ring
      _ ≤ δ ^ (16 : ℝ) * 1 := by
            have hδ_nonneg : 0 ≤ δ ^ (16 : ℝ) := Real.rpow_nonneg (le_of_lt hδ_pos) _
            exact mul_le_mul_of_nonneg_left hmul_le_one hδ_nonneg
      _ = δ ^ (16 : ℝ) := by ring
      _ ≤ δ := hδ16_le_δ

  -- Multiply the `δ`-bound by the nonnegative constant factors.
  have hconst_nonneg :
      0 ≤ Real.sqrt (enSmoothMainPref p) *
        Real.sqrt ((130 : ℝ) ^ (3 : ℕ) * (∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|)) := by
    positivity
  have hδ_nonneg : 0 ≤ δ := le_of_lt hδ_pos
  calc
    Real.sqrt (enSmoothMainPref p) *
        (Real.sqrt ((130 : ℝ) ^ (3 : ℕ) * (∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|)) *
          (σ⁻¹ ^ (7 : ℕ)) * Real.sqrt (1 / Real.sqrt (n : ℝ)))
        ≤ Real.sqrt (enSmoothMainPref p) *
            (Real.sqrt ((130 : ℝ) ^ (3 : ℕ) * (∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|)) *
              δ) := by
            have hmul_nonneg :
                0 ≤ Real.sqrt (enSmoothMainPref p) *
                  Real.sqrt ((130 : ℝ) ^ (3 : ℕ) * (∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|)) := by
              positivity
            have :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hmain (by positivity : 0 ≤ Real.sqrt ((130 : ℝ) ^ (3 : ℕ) * (∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|))))
                (by positivity : 0 ≤ Real.sqrt (enSmoothMainPref p))
            simpa [mul_assoc, mul_left_comm, mul_comm] using this
    _ = (Real.sqrt (enSmoothMainPref p) *
          Real.sqrt ((130 : ℝ) ^ (3 : ℕ) * (∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|))) * δ := by
          ring

/-! ### The `T₂` summand -/

/-- If `Ip^d / δ^120 ≤ n` (with `0 < δ ≤ 1`, `Ip ≥ 1`, `2 ρ_p^{1/5} ≤ Ip^{1/60}`, `d ≥ 1`), then at
`σ = sigmaPaper p d τslice n` the `T₂` part `√pref · κ · σ⁻⁵ · √(1/√n) · √(magTerm_twoThird p d)`
of the split sum is at most `√pref · κ · √(10/(p(1-p))) · δ`, where
`κ = √(3 · 130² ∫|K₀''| · 130 ∫|K₀'|)`. -/
lemma enSmoothMainT2_pref_mul_over_sigmaPaper_le_const_mul_delta_K120
    {n : ℕ} {p τslice δ Ip : ℝ} {d : ℕ}
    (hn_pos : 0 < n) (hd_pos : 0 < d)
    (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (hτ_nonneg : 0 ≤ τslice)
    (hδ_pos : 0 < δ) (hδ_le_one : δ ≤ 1)
    (hIp_ge_one : (1 : ℝ) ≤ Ip)
    (hIp_big : (2 : ℝ) * (CubeGaussian.replaceOnK p) ^ ((1 : ℝ) / 5) ≤ Ip ^ ((1 : ℝ) / 60))
    (hn_paper : Ip ^ (d : ℝ) / δ ^ (120 : ℝ) ≤ (n : ℝ)) :
    let σ : ℝ := Invariance.FKMW.sigmaPaper p d τslice n
    Real.sqrt (enSmoothMainPref p) *
        ((Real.sqrt
              ((3 : ℝ) *
                (((130 : ℝ) ^ (2 : ℕ) * (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel 0) t|)) *
                  (130 : ℝ) * (∫ t : ℝ, |deriv (mollifierKernel 0) t|)))) *
            (σ⁻¹ ^ (5 : ℕ)) *
            Real.sqrt (1 / Real.sqrt (n : ℝ)) *
            Real.sqrt (magTerm_twoThird p d))
      ≤
    (Real.sqrt (enSmoothMainPref p) *
          (Real.sqrt
              ((3 : ℝ) *
                (((130 : ℝ) ^ (2 : ℕ) * (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel 0) t|)) *
                  (130 : ℝ) * (∫ t : ℝ, |deriv (mollifierKernel 0) t|)))) *
          Real.sqrt (10 / (p * (1 - p)))) * δ := by
  intro σ
  have hσ_pos : 0 < σ := by
    simpa [σ] using
      (Invariance.FKMW.sigmaPaper_pos (p := p) (τ := τslice) (n := n) (d := d) hn_pos hd_pos hτ_nonneg)
  have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hn_nonneg : 0 ≤ (n : ℝ) := hn_posR.le
  have hd_nonneg : 0 ≤ (d : ℝ) := by exact_mod_cast (Nat.zero_le d)
  have hd_ge_one : (1 : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast (Nat.succ_le_iff.2 hd_pos)
  have hp1_pos : 0 < (1 - p : ℝ) := sub_pos.mpr hp_lt_one
  have hp1p_pos : 0 < p * (1 - p) := mul_pos hp_pos hp1_pos
  have hp1p_nonneg : 0 ≤ p * (1 - p) := le_of_lt hp1p_pos

  have hsqrt_n :
      Real.sqrt (1 / Real.sqrt (n : ℝ)) = (n : ℝ) ^ (-(1 : ℝ) / 4) := by
    have hn0 : 0 ≤ (n : ℝ) := hn_nonneg
    have hsqrt_sqrt :
        Real.sqrt (Real.sqrt (n : ℝ)) = (n : ℝ) ^ ((1 : ℝ) / 4) := by
      calc
        Real.sqrt (Real.sqrt (n : ℝ))
            = (Real.sqrt (n : ℝ)) ^ ((1 : ℝ) / 2) := by simp [Real.sqrt_eq_rpow]
        _ = ((n : ℝ) ^ ((1 : ℝ) / 2)) ^ ((1 : ℝ) / 2) := by simp [Real.sqrt_eq_rpow]
        _ = (n : ℝ) ^ (((1 : ℝ) / 2) * ((1 : ℝ) / 2)) := by
              simpa using
                (Real.rpow_mul (hx := hn0) (x := (n : ℝ)) (y := ((1 : ℝ) / 2)) (z := ((1 : ℝ) / 2))).symm
        _ = (n : ℝ) ^ ((1 : ℝ) / 4) := by ring_nf
    calc
      Real.sqrt (1 / Real.sqrt (n : ℝ))
          = Real.sqrt (1 : ℝ) / Real.sqrt (Real.sqrt (n : ℝ)) := by
              simp
      _ = (Real.sqrt (Real.sqrt (n : ℝ)))⁻¹ := by simp [one_div]
      _ = ((n : ℝ) ^ ((1 : ℝ) / 4))⁻¹ := by simp [hsqrt_sqrt]
      _ = (n : ℝ) ^ (-(1 : ℝ) / 4) := by
            have hneg :
                ((n : ℝ) ^ ((4 : ℝ)⁻¹))⁻¹ = (n : ℝ) ^ (-((4 : ℝ)⁻¹)) := by
              simpa using (Real.rpow_neg (x := (n : ℝ)) (hx := hn0) ((4 : ℝ)⁻¹)).symm
            have hexp : (-((4 : ℝ)⁻¹)) = (-(1 : ℝ) / 4) := by norm_num
            simp [one_div, hneg, hexp]

  -- Rewrite `sqrt(magTerm_twoThird)` into a `ρ^(d/3)` factor and `sqrt(enSmoothT)`.
  have hmag :
      Real.sqrt (magTerm_twoThird p d) =
        (CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 3) * Real.sqrt (enSmoothT p d) := by
    simpa using (sqrt_magTerm_twoThird_eq (p := p) (d := d) hp_pos hp_lt_one)

  -- Bound `σ⁻¹` by discarding the `τ` summand in `sigmaPaper`.
  have hInv :
      (1 : ℝ) / σ ≤
        (d : ℝ) ^ ((1 : ℝ) / 5) *
          ((CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 5))⁻¹ *
          (n : ℝ) ^ ((1 : ℝ) / 60) := by
    simpa [σ] using
      (inv_sigmaPaper_le_replaceOnK_inv_mul_d_rpow_mul_n_rpow (p := p) (τ := τslice) (n := n) (d := d)
        hn_pos hd_pos hτ_nonneg)
  have hInv_nonneg : 0 ≤ (1 : ℝ) / σ := by
    have : 0 ≤ σ := le_of_lt hσ_pos
    exact one_div_nonneg.2 this
  have hpow5 :
      ((1 : ℝ) / σ) ^ (5 : ℕ) ≤
        ((d : ℝ) ^ ((1 : ℝ) / 5) *
            ((CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 5))⁻¹ *
            (n : ℝ) ^ ((1 : ℝ) / 60)) ^ (5 : ℕ) := by
    exact pow_le_pow_left₀ hInv_nonneg hInv 5
  have hσinv5 :
      (σ⁻¹ : ℝ) ^ (5 : ℕ) ≤
        ((d : ℝ) ^ ((1 : ℝ) / 5) *
            ((CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 5))⁻¹ *
            (n : ℝ) ^ ((1 : ℝ) / 60)) ^ (5 : ℕ) := by
    simpa [one_div] using hpow5

  -- `n^{-1/6} ≤ δ^20 Ip^{-d/6}`, from `Ip^d / δ^120 ≤ n`.
  have hn_rpow :
      (n : ℝ) ^ (-(1 : ℝ) / 6) ≤ δ ^ (20 : ℝ) * Ip ^ (-(d : ℝ) / 6) := by
    exact paperRegimeNRpowNegLe_one_sixth_K120 hδ_pos hIp_ge_one hn_paper

  -- `δ^20 ≤ δ` since `0 < δ ≤ 1`.
  have hδ20_le : δ ^ (20 : ℝ) ≤ δ := by
    exact delta_rpow_twenty_le_self hδ_pos hδ_le_one

  -- Main bound, through `d² n^{-1/6} √(10/(p(1-p)))`.
  have hmain :
      (σ⁻¹ : ℝ) ^ (5 : ℕ) * Real.sqrt (1 / Real.sqrt (n : ℝ)) * Real.sqrt (magTerm_twoThird p d)
        ≤ Real.sqrt (10 / (p * (1 - p))) * δ := by
    have h1 :
        (σ⁻¹ : ℝ) ^ (5 : ℕ) * Real.sqrt (1 / Real.sqrt (n : ℝ)) * Real.sqrt (magTerm_twoThird p d)
          =
        (σ⁻¹ : ℝ) ^ (5 : ℕ) * (n : ℝ) ^ (-(1 : ℝ) / 4) *
          ((CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 3) * Real.sqrt (enSmoothT p d)) := by
      rw [hsqrt_n, hmag]
    have hmul_nonneg : 0 ≤ (n : ℝ) ^ (-(1 : ℝ) / 4) * ((CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 3) * Real.sqrt (enSmoothT p d)) := by
      have hn0 : 0 ≤ (n : ℝ) ^ (-(1 : ℝ) / 4) := Real.rpow_nonneg hn_nonneg _
      have hρ_ge_one : (1 : ℝ) ≤ CubeGaussian.replaceOnK p := one_le_replaceOnK (p0 := p)
      have hρ0 : 0 ≤ CubeGaussian.replaceOnK p := le_trans (by norm_num : (0 : ℝ) ≤ 1) hρ_ge_one
      have hρpow0 : 0 ≤ (CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 3) := Real.rpow_nonneg hρ0 _
      have hsqrt0 : 0 ≤ Real.sqrt (enSmoothT p d) := Real.sqrt_nonneg _
      have hmid0 : 0 ≤ (CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 3) * Real.sqrt (enSmoothT p d) :=
        mul_nonneg hρpow0 hsqrt0
      exact mul_nonneg hn0 hmid0
    have h2 := mul_le_mul_of_nonneg_right hσinv5 hmul_nonneg
    have h3 :
        ((d : ℝ) ^ ((1 : ℝ) / 5) *
              ((CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 5))⁻¹ *
              (n : ℝ) ^ ((1 : ℝ) / 60)) ^ (5 : ℕ) *
            (n : ℝ) ^ (-(1 : ℝ) / 4) *
            ((CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 3) * Real.sqrt (enSmoothT p d))
          ≤ (d : ℝ) ^ (2 : ℕ) * (n : ℝ) ^ (-(1 : ℝ) / 6) * Real.sqrt (10 / (p * (1 - p))) := by
      -- Bound the `ρ` factors by `1` and use `√(enSmoothT p d) ≤ d √(10/(p(1-p)))`.
      have hρ_ge_one : (1 : ℝ) ≤ CubeGaussian.replaceOnK p := one_le_replaceOnK (p0 := p)
      have hρ_nonneg : 0 ≤ CubeGaussian.replaceOnK p := le_trans (by norm_num : (0 : ℝ) ≤ 1) hρ_ge_one
      -- `(σ⁻¹)^5` upper bound expands to a product of three powers.
      have hA :
          ((d : ℝ) ^ ((1 : ℝ) / 5) *
              ((CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 5))⁻¹ *
              (n : ℝ) ^ ((1 : ℝ) / 60)) ^ (5 : ℕ)
            ≤ (d : ℝ) * (CubeGaussian.replaceOnK p) ^ (-(d : ℝ)) * (n : ℝ) ^ ((1 : ℝ) / 12) := by
        have hd0 : 0 ≤ (d : ℝ) ^ ((1 : ℝ) / 5) := Real.rpow_nonneg hd_nonneg _
        have hρ0 : 0 ≤ ((CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 5))⁻¹ := by
          exact inv_nonneg.2 (Real.rpow_nonneg hρ_nonneg _)
        have hn0 : 0 ≤ (n : ℝ) ^ ((1 : ℝ) / 60) := Real.rpow_nonneg hn_nonneg _
        have hEq :
            ((d : ℝ) ^ ((1 : ℝ) / 5) *
                  ((CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 5))⁻¹ *
                  (n : ℝ) ^ ((1 : ℝ) / 60)) ^ (5 : ℕ)
              =
            (d : ℝ) * (CubeGaussian.replaceOnK p) ^ (-(d : ℝ)) * (n : ℝ) ^ ((1 : ℝ) / 12) := by
          calc
            ((d : ℝ) ^ ((1 : ℝ) / 5) *
                  ((CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 5))⁻¹ *
                  (n : ℝ) ^ ((1 : ℝ) / 60)) ^ (5 : ℕ)
                = ((d : ℝ) ^ ((1 : ℝ) / 5)) ^ (5 : ℕ) *
                    (((CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 5))⁻¹) ^ (5 : ℕ) *
                    ((n : ℝ) ^ ((1 : ℝ) / 60)) ^ (5 : ℕ) := by
                      simp [mul_pow, mul_left_comm, mul_comm]
            _ = (d : ℝ) * (CubeGaussian.replaceOnK p) ^ (-(d : ℝ)) * (n : ℝ) ^ ((1 : ℝ) / 12) := by
                  have hd_simp : ((d : ℝ) ^ ((1 : ℝ) / 5)) ^ (5 : ℕ) = (d : ℝ) := by
                    have hnat :
                        ((d : ℝ) ^ ((1 : ℝ) / 5)) ^ (5 : ℕ) = ((d : ℝ) ^ ((1 : ℝ) / 5)) ^ (5 : ℝ) := by
                      simp
                    have h' :=
                      (Real.rpow_mul (hx := hd_nonneg) (x := (d : ℝ)) (y := ((1 : ℝ) / 5)) (z := (5 : ℝ))).symm
                    have hexp : ((1 : ℝ) / 5) * (5 : ℝ) = (1 : ℝ) := by norm_num
                    calc
                      ((d : ℝ) ^ ((1 : ℝ) / 5)) ^ (5 : ℕ)
                          = ((d : ℝ) ^ ((1 : ℝ) / 5)) ^ (5 : ℝ) := hnat
                      _ = (d : ℝ) ^ (((1 : ℝ) / 5) * (5 : ℝ)) := by
                            simpa [Real.rpow_mul hd_nonneg, mul_assoc] using h'
                      _ = (d : ℝ) := by simp [Real.rpow_one]
                  have hn_simp : ((n : ℝ) ^ ((1 : ℝ) / 60)) ^ (5 : ℕ) = (n : ℝ) ^ ((1 : ℝ) / 12) := by
                    have hnat :
                        ((n : ℝ) ^ ((1 : ℝ) / 60)) ^ (5 : ℕ) = ((n : ℝ) ^ ((1 : ℝ) / 60)) ^ (5 : ℝ) := by
                      simp
                    have h' :=
                      (Real.rpow_mul (hx := hn_nonneg) (x := (n : ℝ)) (y := ((1 : ℝ) / 60)) (z := (5 : ℝ))).symm
                    have hexp : ((60 : ℝ)⁻¹) * (5 : ℝ) = (12 : ℝ)⁻¹ := by norm_num
                    calc
                      ((n : ℝ) ^ ((1 : ℝ) / 60)) ^ (5 : ℕ)
                          = ((n : ℝ) ^ ((1 : ℝ) / 60)) ^ (5 : ℝ) := hnat
                      _ = (n : ℝ) ^ (((1 : ℝ) / 60) * (5 : ℝ)) := by
                            simp [Real.rpow_mul hn_nonneg]
                      _ = (n : ℝ) ^ ((12 : ℝ)⁻¹) := by
                            simp [hexp]
                      _ = (n : ℝ) ^ ((1 : ℝ) / 12) := by simp
                  have hρ_simp :
                      (((CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 5))⁻¹) ^ (5 : ℕ) =
                        (CubeGaussian.replaceOnK p) ^ (-(d : ℝ)) := by
                    -- `(a⁻¹)^5 = (a^5)⁻¹` and `(ρ^(d/5))^5 = ρ^d`.
                    have hρ_ge_one : (1 : ℝ) ≤ CubeGaussian.replaceOnK p := one_le_replaceOnK (p0 := p)
                    have hρ0 : 0 ≤ CubeGaussian.replaceOnK p := le_trans (by norm_num : (0 : ℝ) ≤ 1) hρ_ge_one
                    have hinv : (((CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 5))⁻¹) ^ (5 : ℕ) =
                        (((CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 5)) ^ (5 : ℕ))⁻¹ := by
                      simp
                    have hpow :
                        ((CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 5)) ^ (5 : ℕ) = (CubeGaussian.replaceOnK p) ^ (d : ℝ) := by
                      have hnat :
                          ((CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 5)) ^ (5 : ℕ) =
                            ((CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 5)) ^ (5 : ℝ) := by
                        simp
                      have hmul :=
                        (Real.rpow_mul (hx := hρ0) (x := CubeGaussian.replaceOnK p) (y := ((d : ℝ) / 5)) (z := (5 : ℝ))).symm
                      have hexp : ((d : ℝ) / 5) * (5 : ℝ) = (d : ℝ) := by
                        have h5 : (5 : ℝ) ≠ 0 := by norm_num
                        calc
                          ((d : ℝ) / 5) * (5 : ℝ) = (d : ℝ) * ((5 : ℝ)⁻¹ * 5) := by
                            simp [div_eq_mul_inv]
                          _ = (d : ℝ) := by simp [h5]
                      calc
                        ((CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 5)) ^ (5 : ℕ)
                            = ((CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 5)) ^ (5 : ℝ) := hnat
                        _ = (CubeGaussian.replaceOnK p) ^ (((d : ℝ) / 5) * (5 : ℝ)) := by
                              simpa [Real.rpow_mul hρ0, mul_assoc] using hmul
                        _ = (CubeGaussian.replaceOnK p) ^ (d : ℝ) := by simp [hexp]
                    calc
                      (((CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 5))⁻¹) ^ (5 : ℕ)
                          = (((CubeGaussian.replaceOnK p) ^ (d : ℝ))⁻¹) := by simp [hinv, hpow]
                      _ = (CubeGaussian.replaceOnK p) ^ (-(d : ℝ)) := by
                            simp [Real.rpow_neg_eq_inv_rpow]
                  rw [hd_simp, hρ_simp, hn_simp]
        exact le_of_eq hEq
      -- `√(enSmoothT p d) ≤ d √(10/(p(1-p)))` for `d ≥ 1`.
      have hsqrtT :
          Real.sqrt (enSmoothT p d) ≤ (d : ℝ) * Real.sqrt (10 / (p * (1 - p))) := by
        have hT_eq : enSmoothT p d = (d : ℝ) * (10 / (p * (1 - p))) := by
          dsimp [enSmoothT]
          ring_nf
        have hconst_nonneg : 0 ≤ (10 / (p * (1 - p)) : ℝ) := by
          exact div_nonneg (by norm_num) hp1p_nonneg
        have hsqrt_mul :
            Real.sqrt (enSmoothT p d) = Real.sqrt (d : ℝ) * Real.sqrt (10 / (p * (1 - p))) := by
          rw [hT_eq]
          simp
        have hsqrt_d_le : Real.sqrt (d : ℝ) ≤ (d : ℝ) := by
          have : Real.sqrt (d : ℝ) ≤ (d : ℝ) := by
            have h0 : 0 ≤ (d : ℝ) := hd_nonneg
            have : (Real.sqrt (d : ℝ)) ≤ (d : ℝ) := by
              have := (Real.sqrt_le_iff (x := (d : ℝ)) (y := (d : ℝ))).2 ?_
              · simpa using this
              · refine ⟨h0, ?_⟩
                simpa [pow_two] using self_le_mul_of_one_le_of_nonneg h0 hd_ge_one
            exact this
          exact this
        calc
          Real.sqrt (enSmoothT p d) = Real.sqrt (d : ℝ) * Real.sqrt (10 / (p * (1 - p))) := hsqrt_mul
          _ ≤ (d : ℝ) * Real.sqrt (10 / (p * (1 - p))) := by
                exact mul_le_mul_of_nonneg_right hsqrt_d_le (Real.sqrt_nonneg _)
      -- Collect the `n` powers; the `ρ` powers are at most `1`.
      have hρ_ge_one : (1 : ℝ) ≤ CubeGaussian.replaceOnK p := one_le_replaceOnK (p0 := p)
      have hρterm_le_one :
          (CubeGaussian.replaceOnK p) ^ (-(d : ℝ) + (d : ℝ) / 3) ≤ (1 : ℝ) := by
        have hexp : (-(d : ℝ) + (d : ℝ) / 3) = -((2 : ℝ) / 3) * (d : ℝ) := by ring_nf
        have hpow : (-(d : ℝ) + (d : ℝ) / 3) ≤ 0 := by
          rw [hexp]
          exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) hd_nonneg
        have := Real.rpow_le_rpow_of_exponent_le hρ_ge_one hpow
        simpa [hexp] using (le_trans this (by simp))
      -- Finish with `n`-power arithmetic: `n^(1/12) * n^(-1/4) = n^(-1/6)`.
      have hn_pow :
          (n : ℝ) ^ ((1 : ℝ) / 12) * (n : ℝ) ^ (-(1 : ℝ) / 4) = (n : ℝ) ^ (-(1 : ℝ) / 6) := by
        have := (Real.rpow_add hn_posR ((1 : ℝ) / 12) (-(1 : ℝ) / 4)).symm
        have hexp : ((12 : ℝ)⁻¹) + (- (1 : ℝ) / 4) = (-(1 : ℝ) / 6) := by norm_num
        simpa [one_div, hexp] using this

      have hn' : 0 ≤ (n : ℝ) ^ (-(1 : ℝ) / 4) := Real.rpow_nonneg hn_nonneg _
      have hρ' : 0 ≤ (CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 3) :=
        Real.rpow_nonneg hρ_nonneg _
      have hsqrt' : 0 ≤ Real.sqrt (enSmoothT p d) := Real.sqrt_nonneg _
      have hmid' :
          0 ≤ (CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 3) * Real.sqrt (enSmoothT p d) :=
        mul_nonneg hρ' hsqrt'
      have hBC_nonneg :
          0 ≤ (n : ℝ) ^ (-(1 : ℝ) / 4) *
            ((CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 3) * Real.sqrt (enSmoothT p d)) :=
        mul_nonneg hn' hmid'
      have hstepA :
          ((d : ℝ) ^ ((1 : ℝ) / 5) *
                ((CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 5))⁻¹ *
                (n : ℝ) ^ ((1 : ℝ) / 60)) ^ (5 : ℕ) *
              (n : ℝ) ^ (-(1 : ℝ) / 4) *
              ((CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 3) * Real.sqrt (enSmoothT p d))
              ≤ (d : ℝ) * (CubeGaussian.replaceOnK p) ^ (-(d : ℝ)) * (n : ℝ) ^ ((1 : ℝ) / 12) *
                  (n : ℝ) ^ (-(1 : ℝ) / 4) *
                  ((CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 3) * Real.sqrt (enSmoothT p d)) := by
        have hmul := mul_le_mul_of_nonneg_right hA hBC_nonneg
        simpa [mul_assoc, mul_left_comm, mul_comm] using hmul

      have hρ_pos : 0 < CubeGaussian.replaceOnK p := lt_of_lt_of_le (by norm_num) hρ_ge_one
      have hρ_mul :
          (CubeGaussian.replaceOnK p) ^ (-(d : ℝ)) * (CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 3) =
            (CubeGaussian.replaceOnK p) ^ (-(d : ℝ) + (d : ℝ) / 3) := by
        simpa [add_comm, add_left_comm, add_assoc] using
          (Real.rpow_add hρ_pos (-(d : ℝ)) ((d : ℝ) / 3)).symm

      have hregroup :
          (d : ℝ) * (CubeGaussian.replaceOnK p) ^ (-(d : ℝ)) * (n : ℝ) ^ ((1 : ℝ) / 12) *
                (n : ℝ) ^ (-(1 : ℝ) / 4) *
                ((CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 3) * Real.sqrt (enSmoothT p d))
            =
          (d : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 6) *
                ((CubeGaussian.replaceOnK p) ^ (-(d : ℝ) + (d : ℝ) / 3) * Real.sqrt (enSmoothT p d)) := by
        calc
          (d : ℝ) * (CubeGaussian.replaceOnK p) ^ (-(d : ℝ)) * (n : ℝ) ^ ((1 : ℝ) / 12) *
                  (n : ℝ) ^ (-(1 : ℝ) / 4) *
                  ((CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 3) * Real.sqrt (enSmoothT p d))
              =
            (d : ℝ) * ((n : ℝ) ^ ((1 : ℝ) / 12) * (n : ℝ) ^ (-(1 : ℝ) / 4)) *
                ((CubeGaussian.replaceOnK p) ^ (-(d : ℝ)) *
                  (CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 3) * Real.sqrt (enSmoothT p d)) := by
                  ac_rfl
          _ =
            (d : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 6) *
                ((CubeGaussian.replaceOnK p) ^ (-(d : ℝ)) *
                  (CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 3) * Real.sqrt (enSmoothT p d)) := by
                  rw [hn_pow]
          _ =
            (d : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 6) *
                ((CubeGaussian.replaceOnK p) ^ (-(d : ℝ) + (d : ℝ) / 3) * Real.sqrt (enSmoothT p d)) := by
                  rw [hρ_mul]

      have hfinalA :
          ((d : ℝ) ^ ((1 : ℝ) / 5) *
                ((CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 5))⁻¹ *
                (n : ℝ) ^ ((1 : ℝ) / 60)) ^ (5 : ℕ) *
              (n : ℝ) ^ (-(1 : ℝ) / 4) *
              ((CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 3) * Real.sqrt (enSmoothT p d))
            ≤ (d : ℝ) ^ (2 : ℕ) * (n : ℝ) ^ (-(1 : ℝ) / 6) * Real.sqrt (10 / (p * (1 - p))) := by
        have hA' := le_trans hstepA (le_of_eq hregroup)
        have hfac_nonneg :
            0 ≤ (d : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 6) := by
          exact mul_nonneg hd_nonneg (Real.rpow_nonneg hn_nonneg _)
        have hprod_le :
            (CubeGaussian.replaceOnK p) ^ (-(d : ℝ) + (d : ℝ) / 3) * Real.sqrt (enSmoothT p d)
              ≤ (1 : ℝ) * ((d : ℝ) * Real.sqrt (10 / (p * (1 - p)))) := by
          have hsqrt_nonneg : 0 ≤ Real.sqrt (enSmoothT p d) := Real.sqrt_nonneg _
          have hmul :=
            mul_le_mul hρterm_le_one hsqrtT hsqrt_nonneg (by norm_num : (0 : ℝ) ≤ (1 : ℝ))
          simpa [mul_assoc, mul_left_comm, mul_comm] using hmul
        have hstep :
            (d : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 6) *
                ((CubeGaussian.replaceOnK p) ^ (-(d : ℝ) + (d : ℝ) / 3) * Real.sqrt (enSmoothT p d))
              ≤
            (d : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 6) * (1 * ((d : ℝ) * Real.sqrt (10 / (p * (1 - p))))) :=
          mul_le_mul_of_nonneg_left hprod_le hfac_nonneg
        have hstep' :
            (d : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 6) * (1 * ((d : ℝ) * Real.sqrt (10 / (p * (1 - p)))))
              =
            (d : ℝ) ^ (2 : ℕ) * (n : ℝ) ^ (-(1 : ℝ) / 6) * Real.sqrt (10 / (p * (1 - p))) := by
          simp [pow_two, mul_assoc, mul_left_comm]
        exact le_trans hA' (le_trans hstep (le_of_eq hstep'))
      exact hfinalA
    -- Combine `h1`, `h2`, `h3` with `n^{-1/6} ≤ δ^20 Ip^{-d/6}`.
    calc
      (σ⁻¹ : ℝ) ^ (5 : ℕ) * Real.sqrt (1 / Real.sqrt (n : ℝ)) * Real.sqrt (magTerm_twoThird p d)
          = (σ⁻¹ : ℝ) ^ (5 : ℕ) * (n : ℝ) ^ (-(1 : ℝ) / 4) *
              ((CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 3) * Real.sqrt (enSmoothT p d)) := by
                exact h1
      _ ≤ ((d : ℝ) ^ ((1 : ℝ) / 5) *
                ((CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 5))⁻¹ *
                (n : ℝ) ^ ((1 : ℝ) / 60)) ^ (5 : ℕ) *
              (n : ℝ) ^ (-(1 : ℝ) / 4) *
              ((CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 3) * Real.sqrt (enSmoothT p d)) := by
                simpa [mul_assoc, mul_left_comm, mul_comm] using h2
      _ ≤ (d : ℝ) ^ (2 : ℕ) * (n : ℝ) ^ (-(1 : ℝ) / 6) * Real.sqrt (10 / (p * (1 - p))) := h3
      _ ≤ (d : ℝ) ^ (2 : ℕ) * (δ ^ (20 : ℝ) * Ip ^ (-(d : ℝ) / 6)) * Real.sqrt (10 / (p * (1 - p))) := by
            gcongr
      _ ≤ Real.sqrt (10 / (p * (1 - p))) * δ := by
            -- Absorb `d²` into the decay of `Ip^{-d/6}`, then use `δ^20 ≤ δ`.
            have hIp_nonneg : 0 ≤ Ip := le_trans (by norm_num : (0 : ℝ) ≤ 1) hIp_ge_one
            have hρ_ge_one : (1 : ℝ) ≤ CubeGaussian.replaceOnK p := one_le_replaceOnK (p0 := p)
            have hρ15 : (1 : ℝ) ≤ (CubeGaussian.replaceOnK p) ^ ((1 : ℝ) / 5) := by
              exact Real.one_le_rpow hρ_ge_one (by positivity)
            have h2_le : (2 : ℝ) ≤ Ip ^ ((1 : ℝ) / 60) := by
              have : (2 : ℝ) ≤ (2 : ℝ) * (CubeGaussian.replaceOnK p) ^ ((1 : ℝ) / 5) := by
                simpa [mul_comm] using self_le_mul_of_one_le_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) hρ15
              exact le_trans this hIp_big
            have hd_le_Ip : (d : ℝ) ≤ Ip ^ ((d : ℝ) / 60) := by
              have hd_le_two : (d : ℝ) ≤ (2 : ℝ) ^ d := by
                have hn : d ≤ 2 ^ d := nat_le_two_pow d
                exact_mod_cast hn
              have hpow : (2 : ℝ) ^ d ≤ (Ip ^ ((1 : ℝ) / 60)) ^ d := by
                have h2_nonneg : 0 ≤ (2 : ℝ) := by norm_num
                exact pow_le_pow_left₀ h2_nonneg h2_le d
              have hIp_pow :
                  (Ip ^ ((1 : ℝ) / 60)) ^ d = Ip ^ ((d : ℝ) / 60) := by
                have hnat :
                    (Ip ^ ((1 : ℝ) / 60)) ^ d = (Ip ^ ((1 : ℝ) / 60)) ^ (d : ℝ) := by
                  simp
                have h' :=
                  (Real.rpow_mul (hx := hIp_nonneg) (x := Ip) (y := ((1 : ℝ) / 60)) (z := (d : ℝ))).symm
                calc
                  (Ip ^ ((1 : ℝ) / 60)) ^ d = (Ip ^ ((1 : ℝ) / 60)) ^ (d : ℝ) := hnat
                  _ = Ip ^ (((1 : ℝ) / 60) * (d : ℝ)) := by
                        simpa using h'
                  _ = Ip ^ ((d : ℝ) / 60) := by ring_nf
              have : (2 : ℝ) ^ d ≤ Ip ^ ((d : ℝ) / 60) := by
                have hIp_pow' : (Ip ^ ((60 : ℝ)⁻¹)) ^ d = Ip ^ ((d : ℝ) / 60) := by
                  simpa [one_div] using hIp_pow
                have hpow' : (2 : ℝ) ^ d ≤ (Ip ^ ((60 : ℝ)⁻¹)) ^ d := by
                  simpa [one_div] using hpow
                simpa [hIp_pow'] using hpow'
              exact le_trans hd_le_two this
            have hd2_le_Ip : (d : ℝ) ^ (2 : ℕ) ≤ Ip ^ ((d : ℝ) / 30) := by
              have hd_nonneg : 0 ≤ (d : ℝ) := hd_nonneg
              have hpow2 := pow_le_pow_left₀ hd_nonneg hd_le_Ip 2
              have hIp_nonneg : 0 ≤ Ip := hIp_nonneg
              have hIp_simp : (Ip ^ ((d : ℝ) / 60)) ^ (2 : ℕ) = Ip ^ ((d : ℝ) / 30) := by
                have hnat :
                    (Ip ^ ((d : ℝ) / 60)) ^ (2 : ℕ) = (Ip ^ ((d : ℝ) / 60)) ^ (2 : ℝ) := by
                  simp
                have h' :=
                  (Real.rpow_mul (hx := hIp_nonneg) (x := Ip) (y := ((d : ℝ) / 60)) (z := (2 : ℝ))).symm
                have hexp : ((d : ℝ) / 60) * (2 : ℝ) = (d : ℝ) / 30 := by ring_nf
                calc
                  (Ip ^ ((d : ℝ) / 60)) ^ (2 : ℕ) = (Ip ^ ((d : ℝ) / 60)) ^ (2 : ℝ) := hnat
                  _ = Ip ^ (((d : ℝ) / 60) * (2 : ℝ)) := by
                        simpa using h'
                  _ = Ip ^ ((d : ℝ) / 30) := by simp [hexp]
              exact le_trans hpow2 (le_of_eq hIp_simp)
            have habs :
                (d : ℝ) ^ (2 : ℕ) * (δ ^ (20 : ℝ) * Ip ^ (-(d : ℝ) / 6)) ≤ δ := by
              have hIp_pos : 0 < Ip := lt_of_lt_of_le (by norm_num) hIp_ge_one
              have hIp_pow :
                  Ip ^ ((d : ℝ) / 30) * Ip ^ (-(d : ℝ) / 6) =
                    Ip ^ ((d : ℝ) / 30 + (-(d : ℝ) / 6)) := by
                have hadd := Real.rpow_add (hx := hIp_pos) (x := Ip) (y := ((d : ℝ) / 30)) (z := (-(d : ℝ) / 6))
                simpa [mul_assoc, mul_left_comm, mul_comm] using hadd.symm
              have hIp_term_le : Ip ^ ((d : ℝ) / 30 + (-(d : ℝ) / 6)) ≤ (1 : ℝ) := by
                have hexp : (d : ℝ) / 30 + (-(d : ℝ) / 6) ≤ 0 := by
                  have hcoeff : (d : ℝ) / 30 + (-(d : ℝ) / 6) = (-(2 : ℝ) / 15) * d := by ring
                  rw [hcoeff]
                  exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) hd_nonneg
                have := Real.rpow_le_rpow_of_exponent_le hIp_ge_one hexp
                simpa [Real.rpow_zero] using this
              have hδ20 : δ ^ (20 : ℝ) ≤ δ := hδ20_le
              calc
                (d : ℝ) ^ (2 : ℕ) * (δ ^ (20 : ℝ) * Ip ^ (-(d : ℝ) / 6))
                    ≤ (Ip ^ ((d : ℝ) / 30)) * (δ ^ (20 : ℝ) * Ip ^ (-(d : ℝ) / 6)) := by
                          gcongr
                _ = δ ^ (20 : ℝ) * (Ip ^ ((d : ℝ) / 30) * Ip ^ (-(d : ℝ) / 6)) := by
                      ring
                _ = δ ^ (20 : ℝ) * Ip ^ ((d : ℝ) / 30 + (-(d : ℝ) / 6)) := by
                      rw [hIp_pow]
                _ ≤ δ ^ (20 : ℝ) * (1 : ℝ) := by
                      gcongr
                _ ≤ δ := by
                      simpa [mul_one] using hδ20
            have hconst0 : 0 ≤ Real.sqrt (10 / (p * (1 - p))) := by
              positivity [hp1p_nonneg]
            have hmul := mul_le_mul_of_nonneg_left habs hconst0
            simpa [mul_assoc, mul_left_comm, mul_comm] using hmul

  have hK_nonneg :
      0 ≤ Real.sqrt
          ((3 : ℝ) *
            (((130 : ℝ) ^ (2 : ℕ) * (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel 0) t|)) *
              (130 : ℝ) * (∫ t : ℝ, |deriv (mollifierKernel 0) t|))) := by
    positivity
  have hPref_nonneg : 0 ≤ Real.sqrt (enSmoothMainPref p) := by positivity
  have h0 := mul_le_mul_of_nonneg_left hmain hK_nonneg
  have hmul := mul_le_mul_of_nonneg_left h0 hPref_nonneg
  convert hmul using 1 <;> ac_rfl

end

end

end

end Invariance.FKMW
