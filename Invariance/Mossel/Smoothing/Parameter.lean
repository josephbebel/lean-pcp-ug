import Invariance.Mossel.Smoothing.DiagonalError

/-!
# The cutoff condition in Mossel's smoothing lemma

This file proves the cutoff step of Lemma 6.1 of Mossel, "Gaussian bounds for noise correlation
of functions": if `ρ, θ ∈ [0,1]` and `D` satisfies `ρ^D ≤ ε` and `1 - θ^D ≤ ε`, then the
smoothing multiplier `ρ^r (1 - θ^r)` is at most `ε` for every degree `r ≥ 1`. Combined with
`Invariance.Mossel.Smoothing.DiagonalError` this gives Lemma 6.1 under the cutoff condition.
-/

namespace Invariance.Mossel

open scoped BigOperators

noncomputable section

namespace MultilinearCoefficientModel

variable {n m : ℕ} (Q : MultilinearCoefficientModel n m)

theorem degree_pos_of_ne_zeroMultiIndex {σ : MultiIndex n m}
    (hσ : σ ≠ zeroMultiIndex n m) :
    0 < Q.degree σ := by
  classical
  have hnot_all_zero : ¬∀ i : Fin n, σ i = 0 := by
    intro hall
    apply hσ
    funext i
    exact hall i
  rcases not_forall.mp hnot_all_zero with ⟨i, hi⟩
  have hi_mem : i ∈ Q.support σ := by
    simpa [support] using hi
  unfold degree
  exact Finset.card_pos.mpr ⟨i, hi_mem⟩

theorem smoothingDifferenceWeight_abs_le_of_cutoff
    {ρ θ ε : ℝ} {D : ℕ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hρD : ρ ^ D ≤ ε)
    (hθD : 1 - θ ^ D ≤ ε)
    (σ : MultiIndex n m) (hσ : σ ≠ zeroMultiIndex n m) :
    |smoothingDifferenceWeight Q ρ θ σ| ≤ ε := by
  let r : ℕ := Q.degree σ
  have hrpos : 0 < r := Q.degree_pos_of_ne_zeroMultiIndex hσ
  have hρpow_nonneg : 0 ≤ ρ ^ r := pow_nonneg hρ0 _
  have hρpow_le_one : ρ ^ r ≤ 1 := pow_le_one₀ hρ0 hρ1
  have hθpow_nonneg : 0 ≤ θ ^ r := pow_nonneg hθ0 _
  have hθpow_le_one : θ ^ r ≤ 1 := pow_le_one₀ hθ0 hθ1
  have hθerr_nonneg : 0 ≤ 1 - θ ^ r := by linarith
  have habs :
      |smoothingDifferenceWeight Q ρ θ σ| =
        ρ ^ r * (1 - θ ^ r) := by
    have hprod_nonneg : 0 ≤ ρ ^ r * (1 - θ ^ r) :=
      mul_nonneg hρpow_nonneg hθerr_nonneg
    simp [smoothingDifferenceWeight, r, abs_of_nonneg hprod_nonneg]
  rw [habs]
  by_cases hDr : D ≤ r
  · have hρr_le : ρ ^ r ≤ ρ ^ D :=
      pow_le_pow_of_le_one hρ0 hρ1 hDr
    have hprod_le_rho : ρ ^ r * (1 - θ ^ r) ≤ ρ ^ r * 1 := by
      exact mul_le_mul_of_nonneg_left (by linarith) hρpow_nonneg
    calc
      ρ ^ r * (1 - θ ^ r) ≤ ρ ^ r * 1 := hprod_le_rho
      _ = ρ ^ r := by ring
      _ ≤ ρ ^ D := hρr_le
      _ ≤ ε := hρD
  · have hrD : r ≤ D := Nat.le_of_lt (Nat.lt_of_not_ge hDr)
    have hθD_le_r : θ ^ D ≤ θ ^ r :=
      pow_le_pow_of_le_one hθ0 hθ1 hrD
    have hθerr_le : 1 - θ ^ r ≤ 1 - θ ^ D := by linarith
    have hprod_le_theta : ρ ^ r * (1 - θ ^ r) ≤ 1 * (1 - θ ^ r) := by
      exact mul_le_mul_of_nonneg_right hρpow_le_one hθerr_nonneg
    calc
      ρ ^ r * (1 - θ ^ r) ≤ 1 * (1 - θ ^ r) := hprod_le_theta
      _ = 1 - θ ^ r := by ring
      _ ≤ 1 - θ ^ D := hθerr_le
      _ ≤ ε := hθD

/--
Mossel's Lemma 6.1 under the cutoff condition: for `ρ, θ ∈ [0,1]` with `ρ^D ≤ ε` and
`1 - θ^D ≤ ε`, smoothing one factor by `T_θ` changes the `ρ`-correlation by at most
`ε √Var P √Var Q`.

Degrees `r ≤ D` have smoothing error `1 - θ^r ≤ 1 - θ^D`; degrees `r ≥ D` have correlation
`ρ^r ≤ ρ^D`.
-/
theorem abs_correlated_sub_smoothed_le_of_cutoff
    (P Q : MultilinearCoefficientModel n m)
    {ρ θ ε : ℝ} {D : ℕ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hρD : ρ ^ D ≤ ε)
    (hθD : 1 - θ ^ D ≤ ε) :
    |correlatedDiagonalForm P Q ρ - smoothedCorrelatedDiagonalForm P Q ρ θ|
      ≤ ε * (Real.sqrt P.variance * Real.sqrt Q.variance) := by
  have hε : 0 ≤ ε := (pow_nonneg hρ0 D).trans hρD
  exact abs_correlated_sub_smoothed_le P Q hε
    (P.smoothingDifferenceWeight_abs_le_of_cutoff
      hρ0 hρ1 hθ0 hθ1 hρD hθD)

/--
Two-sided version of Mossel's Lemma 6.1 under the cutoff condition: smoothing both factors changes
the `ρ`-correlation by at most `2ε √Var P √Var Q`.
-/
theorem abs_correlated_sub_twoSidedSmoothed_le_of_cutoff
    (P Q : MultilinearCoefficientModel n m)
    {ρ θ ε : ℝ} {D : ℕ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hρD : ρ ^ D ≤ ε)
    (hθD : 1 - θ ^ D ≤ ε) :
    |correlatedDiagonalForm P Q ρ - twoSidedSmoothedCorrelatedDiagonalForm P Q ρ θ|
      ≤ 2 * ε * (Real.sqrt P.variance * Real.sqrt Q.variance) := by
  have hε : 0 ≤ ε := (pow_nonneg hρ0 D).trans hρD
  exact abs_correlated_sub_twoSidedSmoothed_le P Q hθ0 hθ1 hε
    (P.smoothingDifferenceWeight_abs_le_of_cutoff
      hρ0 hρ1 hθ0 hθ1 hρD hθD)

theorem abs_correlated_sub_smoothed_le_of_cutoff_of_variance_le_one
    (P Q : MultilinearCoefficientModel n m)
    {ρ θ ε : ℝ} {D : ℕ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hρD : ρ ^ D ≤ ε)
    (hθD : 1 - θ ^ D ≤ ε)
    (hPvar : P.variance ≤ 1) (hQvar : Q.variance ≤ 1) :
    |correlatedDiagonalForm P Q ρ - smoothedCorrelatedDiagonalForm P Q ρ θ|
      ≤ ε := by
  have hε : 0 ≤ ε := (pow_nonneg hρ0 D).trans hρD
  exact abs_correlated_sub_smoothed_le_of_variance_le_one P Q hε hPvar hQvar
    (P.smoothingDifferenceWeight_abs_le_of_cutoff
      hρ0 hρ1 hθ0 hθ1 hρD hθD)

theorem abs_correlated_sub_twoSidedSmoothed_le_of_cutoff_of_variance_le_one
    (P Q : MultilinearCoefficientModel n m)
    {ρ θ ε : ℝ} {D : ℕ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hρD : ρ ^ D ≤ ε)
    (hθD : 1 - θ ^ D ≤ ε)
    (hPvar : P.variance ≤ 1) (hQvar : Q.variance ≤ 1) :
    |correlatedDiagonalForm P Q ρ - twoSidedSmoothedCorrelatedDiagonalForm P Q ρ θ|
      ≤ 2 * ε := by
  have hε : 0 ≤ ε := (pow_nonneg hρ0 D).trans hρD
  exact abs_correlated_sub_twoSidedSmoothed_le_of_variance_le_one
    P Q hθ0 hθ1 hε hPvar hQvar
    (P.smoothingDifferenceWeight_abs_le_of_cutoff
      hρ0 hρ1 hθ0 hθ1 hρD hθD)

end MultilinearCoefficientModel

end

end Invariance.Mossel
