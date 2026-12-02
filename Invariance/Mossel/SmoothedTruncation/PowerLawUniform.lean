import Invariance.Mossel.SmoothedTruncation.PowerLaw

/-!
# Smoothed truncation power bounds without a prefactor

The scalar power-law lemmas in `Invariance.Mossel.SmoothedTruncation.PowerLaw` carry a
multiplicative prefactor `A` (or an unspecified constant). For the explicit `τ` parameter in
Theorem 6.3 of Mossel, *Gaussian bounds for noise correlation of functions*, that prefactor
matters: `A` depends on the atom parameter `α`, and converting it into a power of `ε` costs an
extra factor `log(1/α)`.

This file proves the sharper statements: the tail bound holds with the explicit constant `e`,
and when `K ≥ log A + 1` the low-degree term `A^d τ^{1/3}` is at most `τ^{γ/(6K)}`, with no
leading `A`.
-/

namespace Invariance.Mossel

noncomputable section

/--
Version of `exp_neg_gamma_smoothedTruncationPowerDegree_le` with the explicit constant `e`: for
`K, c > 0`, `0 < γ < 1` and `0 < τ < 1/2`, `e^{-γd} ≤ e · τ^{cγ/K}` where
`d = smoothedTruncationPowerDegree c K τ`.
-/
theorem exp_neg_gamma_smoothedTruncationPowerDegree_le_exp_one
    {K c : ℝ} (hK : 0 < K) (hc : 0 < c) :
    ∀ γ τ : ℝ,
      0 < γ →
      γ < 1 →
      0 < τ →
      τ < 1 / 2 →
      Real.exp (-γ * smoothedTruncationPowerDegree c K τ)
        ≤ Real.exp 1 * τ ^ (c * γ / K) := by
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
Version of `lowDegreeError_smoothedTruncationPowerDegree_le` without the prefactor: for `A > 1`,
`K ≥ log A + 1`, `0 < γ < 1` and `0 < τ < 1/2`, `A^d τ^{1/3} ≤ τ^{γ/(6K)}` where
`d = smoothedTruncationPowerDegree (1/6) K τ`.
-/
theorem lowDegreeError_smoothedTruncationPowerDegree_le_no_prefactor
    {A K : ℝ} (hA : 1 < A) (hK : Real.log A + 1 ≤ K) :
    ∀ γ τ : ℝ,
      0 < γ →
      γ < 1 →
      0 < τ →
      τ < 1 / 2 →
      A ^ smoothedTruncationPowerDegree (1 / 6) K τ * τ ^ (1 / 3 : ℝ)
        ≤ τ ^ ((1 / 6 : ℝ) * γ / K) := by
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
                (mul_le_mul_of_nonneg_left (le_of_lt hγ1)
                  (by norm_num : (0 : ℝ) ≤ 1 / 6))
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

end

end Invariance.Mossel
