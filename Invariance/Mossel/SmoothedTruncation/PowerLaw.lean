import Invariance.Mossel.SmoothedTruncation.TailBudget

/-!
# Power-law degree choice for Mossel's smoothed truncation theorem

This file proves the scalar parameter optimization in Theorem 4.2 of Mossel, *Gaussian bounds for
noise correlation of functions*. The low-degree invariance argument gives an error
`A^d τ^β` (with `β = 1/3` for `ζ = trunc`) and the coefficient tail gives `e^{-γd}`. Choosing
`d = ⌊c log(1/τ) / K⌋` turns the sum into `C τ^{cγ/K}`, provided `K ≥ log A + 1` and `c` is
small enough relative to `β`.
-/

namespace Invariance.Mossel

noncomputable section

/--
The degree cutoff `d = ⌊c log(1/τ) / K⌋` used in the proof of Mossel's Theorem 4.2.
-/
def smoothedTruncationPowerDegree (c K τ : ℝ) : ℕ :=
  Nat.floor (c * Real.log (1 / τ) / K)

/--
For `K, c > 0`, the high-degree tail is a power of `τ` under the degree choice: with
`d = smoothedTruncationPowerDegree c K τ`, `e^{-γd} ≤ C τ^{cγ/K}` for all `0 < γ < 1` and
`0 < τ < 1/2`, for some `C > 0`.
-/
theorem exp_neg_gamma_smoothedTruncationPowerDegree_le
    {K c : ℝ} (hK : 0 < K) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧
      ∀ γ τ : ℝ,
        0 < γ →
        γ < 1 →
        0 < τ →
        τ < 1 / 2 →
        Real.exp (-γ * smoothedTruncationPowerDegree c K τ)
          ≤ C * τ ^ (c * γ / K) := by
  refine ⟨Real.exp 1, Real.exp_pos 1, ?_⟩
  intro γ τ hγ0 hγ1 hτ0 hτ1
  let d : ℕ := smoothedTruncationPowerDegree c K τ
  have hτlt1 : τ < 1 := by
    linarith
  have hx_nonneg : 0 ≤ c * Real.log (1 / τ) / K := by
    have hgt : 1 < 1 / τ := one_lt_one_div hτ0 hτlt1
    have hloginv : 0 < Real.log (1 / τ) := Real.log_pos hgt
    positivity
  have hfloor_ge : c * Real.log (1 / τ) / K - 1 ≤ d := by
    have hlt :
        c * Real.log (1 / τ) / K < d + 1 := by
      simpa [d, smoothedTruncationPowerDegree] using
        Nat.lt_floor_add_one (c * Real.log (1 / τ) / K)
    linarith
  have hbound :
      -γ * d ≤ γ - γ * (c * Real.log (1 / τ) / K) := by
    nlinarith
  have hexp :
      Real.exp (-γ * d)
        ≤ Real.exp (γ - γ * (c * Real.log (1 / τ) / K)) :=
    Real.exp_le_exp.mpr hbound
  have hrewrite :
      Real.exp (γ - γ * (c * Real.log (1 / τ) / K))
        = Real.exp γ * τ ^ (c * γ / K) := by
    rw [sub_eq_add_neg, Real.exp_add]
    congr 1
    rw [Real.rpow_def_of_pos hτ0]
    have hlog_inv : Real.log (1 / τ) = -Real.log τ := by
      simp [one_div, Real.log_inv]
    have hEq :
        -(γ * (c * Real.log (1 / τ) / K))
          = Real.log τ * (c * γ / K) := by
      rw [hlog_inv]
      ring
    rw [hEq]
  have hγexp : Real.exp γ ≤ Real.exp 1 :=
    Real.exp_le_exp.mpr (le_of_lt hγ1)
  calc
    Real.exp (-γ * smoothedTruncationPowerDegree c K τ)
        = Real.exp (-γ * d) := rfl
    _ ≤ Real.exp (γ - γ * (c * Real.log (1 / τ) / K)) := hexp
    _ = Real.exp γ * τ ^ (c * γ / K) := hrewrite
    _ ≤ Real.exp 1 * τ ^ (c * γ / K) := by
          gcongr

/--
For `A > 1` and `K ≥ log A + 1`, with `d = smoothedTruncationPowerDegree (1/6) K τ`, the
low-degree term satisfies `A^d τ^{1/3} ≤ A τ^{γ/(6K)}` for `0 < γ < 1` and `0 < τ < 1/2`.
-/
theorem lowDegreeError_smoothedTruncationPowerDegree_le
    {A K : ℝ} (hA : 1 < A) (hK : Real.log A + 1 ≤ K) :
    ∀ γ τ : ℝ,
      0 < γ →
      γ < 1 →
      0 < τ →
      τ < 1 / 2 →
      A ^ smoothedTruncationPowerDegree (1 / 6) K τ * τ ^ (1 / 3 : ℝ)
        ≤ A * τ ^ ((1 / 6 : ℝ) * γ / K) := by
  intro γ τ hγ0 hγ1 hτ0 hτ1
  have hτlt1 : τ < 1 := by
    linarith
  have hτle1 : τ ≤ 1 := le_of_lt hτlt1
  have hApos : 0 < A := lt_trans zero_lt_one hA
  have hlogA : 0 < Real.log A := Real.log_pos hA
  have hKpos : 0 < K := by
    linarith
  have hx_nonneg :
      0 ≤ (1 / 6 : ℝ) * Real.log (1 / τ) / K := by
    have hgt : 1 < 1 / τ := one_lt_one_div hτ0 hτlt1
    have hloginv : 0 < Real.log (1 / τ) := Real.log_pos hgt
    positivity
  have hpow_floor :
      A ^ smoothedTruncationPowerDegree (1 / 6) K τ
        ≤ A ^ ((1 / 6 : ℝ) * Real.log (1 / τ) / K) := by
    rw [smoothedTruncationPowerDegree, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le
      (le_of_lt hA) (Nat.floor_le hx_nonneg)
  have hrew :
      A ^ ((1 / 6 : ℝ) * Real.log (1 / τ) / K)
        = (1 / τ) ^ ((1 / 6 : ℝ) * Real.log A / K) := by
    rw [Real.rpow_def_of_pos hApos,
      Real.rpow_def_of_pos (one_div_pos.mpr hτ0)]
    congr 1
    ring
  have hmul :
      A ^ ((1 / 6 : ℝ) * Real.log (1 / τ) / K) *
          τ ^ (1 / 3 : ℝ)
        =
      τ ^ (1 / 3 - (1 / 6 : ℝ) * Real.log A / K) := by
    rw [hrew, one_div, Real.inv_rpow hτ0.le, ← Real.rpow_neg hτ0.le]
    rw [← Real.rpow_add hτ0]
    ring_nf
  have hsum_div : (Real.log A + 1) / K ≤ 1 := by
    exact (div_le_one hKpos).mpr hK
  have hleft_sum :
      (1 / 6 : ℝ) / K + (1 / 6 : ℝ) * Real.log A / K ≤ 1 / 6 := by
    have hscaled :
        (1 / 6 : ℝ) * ((Real.log A + 1) / K) ≤
          (1 / 6 : ℝ) * 1 := by
      exact mul_le_mul_of_nonneg_left hsum_div (by norm_num)
    have hEq :
        (1 / 6 : ℝ) / K + (1 / 6 : ℝ) * Real.log A / K
          = (1 / 6 : ℝ) * ((Real.log A + 1) / K) := by
      ring
    linarith
  have hgamma_div :
      (1 / 6 : ℝ) * γ / K ≤ (1 / 6 : ℝ) / K := by
    calc
      (1 / 6 : ℝ) * γ / K
          = ((1 / 6 : ℝ) * γ) * K⁻¹ := by ring
      _ ≤ (1 / 6 : ℝ) * K⁻¹ := by
            have hmulγ : (1 / 6 : ℝ) * γ ≤ (1 / 6 : ℝ) := by
              simpa using
                (mul_le_mul_of_nonneg_left (le_of_lt hγ1) (by norm_num : (0 : ℝ) ≤ 1 / 6))
            exact mul_le_mul_of_nonneg_right hmulγ (inv_nonneg.mpr hKpos.le)
      _ = (1 / 6 : ℝ) / K := by ring
  have hexponent :
      (1 / 6 : ℝ) * γ / K
        ≤ 1 / 3 - (1 / 6 : ℝ) * Real.log A / K := by
    have hsix_le_third : (1 / 6 : ℝ) ≤ 1 / 3 := by norm_num
    linarith
  have hmono :
      τ ^ (1 / 3 - (1 / 6 : ℝ) * Real.log A / K)
        ≤ τ ^ ((1 / 6 : ℝ) * γ / K) := by
    apply Real.rpow_le_rpow_of_exponent_ge hτ0 hτle1
    exact hexponent
  calc
    A ^ smoothedTruncationPowerDegree (1 / 6) K τ * τ ^ (1 / 3 : ℝ)
        ≤ A ^ ((1 / 6 : ℝ) * Real.log (1 / τ) / K) *
            τ ^ (1 / 3 : ℝ) := by
          gcongr
    _ = τ ^ (1 / 3 - (1 / 6 : ℝ) * Real.log A / K) := hmul
    _ ≤ τ ^ ((1 / 6 : ℝ) * γ / K) := hmono
    _ ≤ A * τ ^ ((1 / 6 : ℝ) * γ / K) := by
          have hA1 : 1 ≤ A := le_of_lt hA
          have hpow_nonneg : 0 ≤ τ ^ ((1 / 6 : ℝ) * γ / K) := by
            positivity
          nlinarith

/--
Version of `lowDegreeError_smoothedTruncationPowerDegree_le` for any low-degree exponent
`β > 0`: with `d = smoothedTruncationPowerDegree (β/2) K τ`,
`A^d τ^β ≤ A τ^{(β/2)γ/K}` for `0 < γ < 1` and `0 < τ < 1/2`.

The `ζ = trunc` approximation gives `β = 1/3` and the `χ = truncProd` approximation a smaller
`β`; any fixed `β > 0` suffices once the cutoff constant is `β/2`.
-/
theorem lowDegreeError_smoothedTruncationPowerDegree_le_of_exponent
    {A K β : ℝ} (hA : 1 < A) (hK : Real.log A + 1 ≤ K) (hβ : 0 < β) :
    ∀ γ τ : ℝ,
      0 < γ →
      γ < 1 →
      0 < τ →
      τ < 1 / 2 →
      A ^ smoothedTruncationPowerDegree (β / 2) K τ * τ ^ β
        ≤ A * τ ^ ((β / 2) * γ / K) := by
  intro γ τ hγ0 hγ1 hτ0 hτ1
  have hτlt1 : τ < 1 := by
    linarith
  have hτle1 : τ ≤ 1 := le_of_lt hτlt1
  have hApos : 0 < A := lt_trans zero_lt_one hA
  have hlogA : 0 < Real.log A := Real.log_pos hA
  have hKpos : 0 < K := by
    linarith
  have hhalfβ : 0 < β / 2 := by positivity
  have hx_nonneg :
      0 ≤ (β / 2) * Real.log (1 / τ) / K := by
    have hgt : 1 < 1 / τ := one_lt_one_div hτ0 hτlt1
    have hloginv : 0 < Real.log (1 / τ) := Real.log_pos hgt
    positivity
  have hpow_floor :
      A ^ smoothedTruncationPowerDegree (β / 2) K τ
        ≤ A ^ ((β / 2) * Real.log (1 / τ) / K) := by
    rw [smoothedTruncationPowerDegree, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le
      (le_of_lt hA) (Nat.floor_le hx_nonneg)
  have hrew :
      A ^ ((β / 2) * Real.log (1 / τ) / K)
        = (1 / τ) ^ ((β / 2) * Real.log A / K) := by
    rw [Real.rpow_def_of_pos hApos,
      Real.rpow_def_of_pos (one_div_pos.mpr hτ0)]
    congr 1
    ring
  have hmul :
      A ^ ((β / 2) * Real.log (1 / τ) / K) * τ ^ β
        =
      τ ^ (β - (β / 2) * Real.log A / K) := by
    rw [hrew, one_div, Real.inv_rpow hτ0.le, ← Real.rpow_neg hτ0.le]
    rw [← Real.rpow_add hτ0]
    ring_nf
  have hsum_div : (Real.log A + 1) / K ≤ 1 := by
    exact (div_le_one hKpos).mpr hK
  have hleft_sum :
      (β / 2) / K + (β / 2) * Real.log A / K ≤ β / 2 := by
    have hscaled :
        (β / 2) * ((Real.log A + 1) / K) ≤ (β / 2) * 1 := by
      exact mul_le_mul_of_nonneg_left hsum_div hhalfβ.le
    have hEq :
        (β / 2) / K + (β / 2) * Real.log A / K
          = (β / 2) * ((Real.log A + 1) / K) := by
      ring
    linarith
  have hgamma_div :
      (β / 2) * γ / K ≤ (β / 2) / K := by
    calc
      (β / 2) * γ / K = ((β / 2) * γ) * K⁻¹ := by ring
      _ ≤ (β / 2) * K⁻¹ := by
            have hmulγ : (β / 2) * γ ≤ β / 2 := by
              exact mul_le_of_le_one_right hhalfβ.le (le_of_lt hγ1)
            exact mul_le_mul_of_nonneg_right hmulγ (inv_nonneg.mpr hKpos.le)
      _ = (β / 2) / K := by ring
  have hexponent :
      (β / 2) * γ / K ≤ β - (β / 2) * Real.log A / K := by
    have hβhalf_le : β / 2 ≤ β := by linarith
    linarith
  have hmono :
      τ ^ (β - (β / 2) * Real.log A / K)
        ≤ τ ^ ((β / 2) * γ / K) := by
    apply Real.rpow_le_rpow_of_exponent_ge hτ0 hτle1
    exact hexponent
  calc
    A ^ smoothedTruncationPowerDegree (β / 2) K τ * τ ^ β
        ≤ A ^ ((β / 2) * Real.log (1 / τ) / K) * τ ^ β := by
          gcongr
    _ = τ ^ (β - (β / 2) * Real.log A / K) := hmul
    _ ≤ τ ^ ((β / 2) * γ / K) := hmono
    _ ≤ A * τ ^ ((β / 2) * γ / K) := by
          have hA1 : 1 ≤ A := le_of_lt hA
          have hpow_nonneg : 0 ≤ τ ^ ((β / 2) * γ / K) := by
            positivity
          nlinarith

/--
Scalar parameter form of Mossel's Theorem 4.2: for `A > 1` and `K ≥ log A + 1` there are
`c, C > 0` such that `A^d τ^{1/3} + e^{-γd} ≤ C τ^{cγ/K}` for all `0 < γ < 1` and `0 < τ < 1/2`,
where `d = smoothedTruncationPowerDegree c K τ`.
-/
theorem smoothedTruncationRawError_le_powerLaw
    {A K : ℝ} (hA : 1 < A) (hK : Real.log A + 1 ≤ K) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ γ τ : ℝ,
        0 < γ →
        γ < 1 →
        0 < τ →
        τ < 1 / 2 →
        let d := smoothedTruncationPowerDegree c K τ
        A ^ d * τ ^ (1 / 3 : ℝ) + Real.exp (-γ * d)
          ≤ C * τ ^ (c * γ / K) := by
  have hlogA : 0 < Real.log A := Real.log_pos hA
  have hKpos : 0 < K := by
    linarith
  rcases exp_neg_gamma_smoothedTruncationPowerDegree_le
      (K := K) (c := (1 / 6 : ℝ)) hKpos (by norm_num) with
    ⟨Ctail, hCtail, htail⟩
  refine ⟨1 / 6, A + Ctail, by norm_num, by positivity, ?_⟩
  intro γ τ hγ0 hγ1 hτ0 hτ1 d
  have hlow :
      A ^ d * τ ^ (1 / 3 : ℝ)
        ≤ A * τ ^ ((1 / 6 : ℝ) * γ / K) := by
    simpa [d] using
      lowDegreeError_smoothedTruncationPowerDegree_le
        (A := A) (K := K) hA hK γ τ hγ0 hγ1 hτ0 hτ1
  have htail' :
      Real.exp (-γ * d) ≤ Ctail * τ ^ ((1 / 6 : ℝ) * γ / K) := by
    simpa [d] using htail γ τ hγ0 hγ1 hτ0 hτ1
  have hpow_nonneg : 0 ≤ τ ^ ((1 / 6 : ℝ) * γ / K) := by
    positivity
  nlinarith

/--
Scalar parameter form with a general low-degree exponent `β > 0` and tail coefficient `M ≥ 0`:
there are `c, C > 0` such that `A^d τ^β + M e^{-γd} ≤ C τ^{cγ/K}` for all `0 < γ < 1` and
`0 < τ < 1/2`, where `d = smoothedTruncationPowerDegree c K τ`. The product truncation
approximation needs this version, since its low-degree exponent is smaller than `1/3`.
-/
theorem smoothedTruncationRawErrorWithExponentTailCoeff_le_powerLaw
    {A K M β : ℝ} (hA : 1 < A) (hK : Real.log A + 1 ≤ K)
    (hM : 0 ≤ M) (hβ : 0 < β) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ γ τ : ℝ,
        0 < γ →
        γ < 1 →
        0 < τ →
        τ < 1 / 2 →
        let d := smoothedTruncationPowerDegree c K τ
        A ^ d * τ ^ β + M * Real.exp (-γ * d)
          ≤ C * τ ^ (c * γ / K) := by
  have hlogA : 0 < Real.log A := Real.log_pos hA
  have hKpos : 0 < K := by
    linarith
  have hc : 0 < β / 2 := by positivity
  rcases exp_neg_gamma_smoothedTruncationPowerDegree_le
      (K := K) (c := β / 2) hKpos hc with
    ⟨Ctail, hCtail, htail⟩
  refine ⟨β / 2, A + M * Ctail, hc, ?_, ?_⟩
  · have hApos : 0 < A := lt_trans zero_lt_one hA
    have hMC_nonneg : 0 ≤ M * Ctail := mul_nonneg hM hCtail.le
    linarith
  · intro γ τ hγ0 hγ1 hτ0 hτ1 d
    have hlow :
        A ^ d * τ ^ β
          ≤ A * τ ^ ((β / 2) * γ / K) := by
      simpa [d] using
        lowDegreeError_smoothedTruncationPowerDegree_le_of_exponent
          (A := A) (K := K) (β := β) hA hK hβ γ τ hγ0 hγ1 hτ0 hτ1
    have htail' :
        Real.exp (-γ * d)
          ≤ Ctail * τ ^ ((β / 2) * γ / K) := by
      simpa [d] using htail γ τ hγ0 hγ1 hτ0 hτ1
    have htailM :
        M * Real.exp (-γ * d)
          ≤ M * (Ctail * τ ^ ((β / 2) * γ / K)) :=
      mul_le_mul_of_nonneg_left htail' hM
    have hpow_nonneg : 0 ≤ τ ^ ((β / 2) * γ / K) := by
      positivity
    nlinarith

/--
Scalar parameter form with constants `L, M ≥ 0` on both terms: there are `c, C > 0` such that
`L A^d τ^β + M e^{-γd} ≤ C τ^{cγ/K}` for all `0 < γ < 1` and `0 < τ < 1/2`, where
`d = smoothedTruncationPowerDegree c K τ`. This is the normalization produced by the smooth
approximation step in Mossel's Theorem 4.2.
-/
theorem smoothedTruncationRawErrorWithCoeffsExponentTailCoeff_le_powerLaw
    {A K L M β : ℝ} (hA : 1 < A) (hK : Real.log A + 1 ≤ K)
    (hL : 0 ≤ L) (hM : 0 ≤ M) (hβ : 0 < β) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ γ τ : ℝ,
        0 < γ →
        γ < 1 →
        0 < τ →
        τ < 1 / 2 →
        let d := smoothedTruncationPowerDegree c K τ
        L * (A ^ d * τ ^ β) + M * Real.exp (-γ * d)
          ≤ C * τ ^ (c * γ / K) := by
  have hlogA : 0 < Real.log A := Real.log_pos hA
  have hKpos : 0 < K := by
    linarith
  have hc : 0 < β / 2 := by positivity
  rcases exp_neg_gamma_smoothedTruncationPowerDegree_le
      (K := K) (c := β / 2) hKpos hc with
    ⟨Ctail, hCtail, htail⟩
  refine ⟨β / 2, A + L * A + M * Ctail, hc, ?_, ?_⟩
  · have hApos : 0 < A := lt_trans zero_lt_one hA
    have hLA_nonneg : 0 ≤ L * A := mul_nonneg hL hApos.le
    have hMC_nonneg : 0 ≤ M * Ctail := mul_nonneg hM hCtail.le
    linarith
  · intro γ τ hγ0 hγ1 hτ0 hτ1 d
    have hlow :
        A ^ d * τ ^ β
          ≤ A * τ ^ ((β / 2) * γ / K) := by
      simpa [d] using
        lowDegreeError_smoothedTruncationPowerDegree_le_of_exponent
          (A := A) (K := K) (β := β) hA hK hβ γ τ hγ0 hγ1 hτ0 hτ1
    have hlowL :
        L * (A ^ d * τ ^ β)
          ≤ L * (A * τ ^ ((β / 2) * γ / K)) :=
      mul_le_mul_of_nonneg_left hlow hL
    have htail' :
        Real.exp (-γ * d)
          ≤ Ctail * τ ^ ((β / 2) * γ / K) := by
      simpa [d] using htail γ τ hγ0 hγ1 hτ0 hτ1
    have htailM :
        M * Real.exp (-γ * d)
          ≤ M * (Ctail * τ ^ ((β / 2) * γ / K)) :=
      mul_le_mul_of_nonneg_left htail' hM
    have hpow_nonneg : 0 ≤ τ ^ ((β / 2) * γ / K) := by
      positivity
    nlinarith

end

end Invariance.Mossel
