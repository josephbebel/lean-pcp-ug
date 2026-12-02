import Invariance.Mossel.Multilinear.Vector

/-!
# Coefficient-level smoothing estimates

This file proves the Cauchy–Schwarz core of Lemma 6.1 of Mossel, "Gaussian bounds for noise
correlation of functions". In the multilinear (Efron–Stein) expansion, the correlation operator
`T_ρ` and the Bonami–Beckner smoothing `T_θ` act diagonally, multiplying the coefficient of a
monomial of degree `d` by `ρ^d` and `θ^d`. If the difference multiplier `ρ^d (1 - θ^d)` is at most
`ε` on nonconstant monomials, smoothing one factor changes the correlation `⟨P, T_ρ Q⟩` by at
most `ε √Var P √Var Q`, and smoothing both by at most twice that.

## Main results

* `abs_diagonalCenteredBilinear_le`: the diagonal Cauchy–Schwarz estimate.
* `abs_correlated_sub_smoothed_le`, `abs_correlated_sub_twoSidedSmoothed_le`: Lemma 6.1 at the
  coefficient level, one- and two-sided.
-/

namespace Invariance.Mossel

open scoped BigOperators

noncomputable section

namespace MultilinearCoefficientModel

variable {n m : ℕ}

/--
The diagonal bilinear form `∑_{σ ≠ 0} w σ · P.coeff σ · Q.coeff σ` over the nonconstant
monomials.
-/
def diagonalCenteredBilinear
    (P Q : MultilinearCoefficientModel n m) (w : MultiIndex n m → ℝ) : ℝ :=
  ∑ σ : MultiIndex n m,
    if σ = zeroMultiIndex n m then 0 else w σ * P.coeff σ * Q.coeff σ

/--
The `ρ`-correlation `⟨P, T_ρ Q⟩` of the centered parts: the diagonal form with weight `ρ^|σ|`.
-/
def correlatedDiagonalForm
    (P Q : MultilinearCoefficientModel n m) (ρ : ℝ) : ℝ :=
  diagonalCenteredBilinear P Q fun σ => ρ ^ P.degree σ

/--
The diagonal form with weight `ρ^|σ| θ^|σ|`: the correlation after smoothing one factor by `T_θ`.
-/
def smoothedCorrelatedDiagonalForm
    (P Q : MultilinearCoefficientModel n m) (ρ θ : ℝ) : ℝ :=
  diagonalCenteredBilinear P Q fun σ => ρ ^ P.degree σ * θ ^ P.degree σ

/--
The diagonal form with weight `ρ^|σ| θ^|σ| θ^|σ|`: the correlation after smoothing both factors.
-/
def twoSidedSmoothedCorrelatedDiagonalForm
    (P Q : MultilinearCoefficientModel n m) (ρ θ : ℝ) : ℝ :=
  diagonalCenteredBilinear P Q fun σ => ρ ^ P.degree σ * θ ^ P.degree σ * θ ^ P.degree σ

/-- The difference multiplier `ρ^|σ| (1 - θ^|σ|)` from replacing `Q` by `T_θ Q`. -/
def smoothingDifferenceWeight
    (P : MultilinearCoefficientModel n m) (ρ θ : ℝ)
    (σ : MultiIndex n m) : ℝ :=
  ρ ^ P.degree σ * (1 - θ ^ P.degree σ)

/-- The diagonal form with weight `smoothingDifferenceWeight`, equal to the smoothing error. -/
def smoothingDifferenceForm
    (P Q : MultilinearCoefficientModel n m) (ρ θ : ℝ) : ℝ :=
  diagonalCenteredBilinear P Q (smoothingDifferenceWeight P ρ θ)

/--
The diagonal Cauchy–Schwarz estimate, the main analytic step of Mossel's Lemma 6.1: if
`|w σ| ≤ ε` for every nonconstant `σ`, then `|∑_{σ ≠ 0} w σ P_σ Q_σ| ≤ ε √Var P √Var Q`.
-/
theorem abs_diagonalCenteredBilinear_le
    (P Q : MultilinearCoefficientModel n m)
    {w : MultiIndex n m → ℝ} {ε : ℝ}
    (hε : 0 ≤ ε)
    (hw : ∀ σ : MultiIndex n m, σ ≠ zeroMultiIndex n m → |w σ| ≤ ε) :
    |diagonalCenteredBilinear P Q w|
      ≤ ε * (Real.sqrt P.variance * Real.sqrt Q.variance) := by
  classical
  let a : MultiIndex n m → ℝ :=
    fun σ => if σ = zeroMultiIndex n m then 0 else |P.coeff σ|
  let b : MultiIndex n m → ℝ :=
    fun σ => if σ = zeroMultiIndex n m then 0 else |Q.coeff σ|
  have habs_sum :
      |diagonalCenteredBilinear P Q w|
        ≤ ∑ σ : MultiIndex n m,
          |if σ = zeroMultiIndex n m then 0 else w σ * P.coeff σ * Q.coeff σ| := by
    unfold diagonalCenteredBilinear
    exact Finset.abs_sum_le_sum_abs _ _
  have hpoint :
      ∀ σ : MultiIndex n m,
        |if σ = zeroMultiIndex n m then 0 else w σ * P.coeff σ * Q.coeff σ|
          ≤ ε * (a σ * b σ) := by
    intro σ
    by_cases hzero : σ = zeroMultiIndex n m
    · simp [a, b, hzero]
    · have hwσ : |w σ| ≤ ε := hw σ hzero
      have hprod_nonneg : 0 ≤ |P.coeff σ| * |Q.coeff σ| :=
        mul_nonneg (abs_nonneg _) (abs_nonneg _)
      calc
        |if σ = zeroMultiIndex n m then 0 else w σ * P.coeff σ * Q.coeff σ|
            = |w σ| * (|P.coeff σ| * |Q.coeff σ|) := by
            simp [hzero, abs_mul, mul_assoc]
        _ ≤ ε * (|P.coeff σ| * |Q.coeff σ|) :=
            mul_le_mul_of_nonneg_right hwσ hprod_nonneg
        _ = ε * (a σ * b σ) := by
            simp [a, b, hzero]
  have hweighted :
      (∑ σ : MultiIndex n m,
          |if σ = zeroMultiIndex n m then 0 else w σ * P.coeff σ * Q.coeff σ|)
        ≤ ε * ∑ σ : MultiIndex n m, a σ * b σ := by
    calc
      (∑ σ : MultiIndex n m,
          |if σ = zeroMultiIndex n m then 0 else w σ * P.coeff σ * Q.coeff σ|)
          ≤ ∑ σ : MultiIndex n m, ε * (a σ * b σ) := by
          exact Finset.sum_le_sum fun σ _hσ => hpoint σ
      _ = ε * ∑ σ : MultiIndex n m, a σ * b σ := by
          rw [Finset.mul_sum]
  have hcs :
      (∑ σ : MultiIndex n m, a σ * b σ)
        ≤ Real.sqrt P.variance * Real.sqrt Q.variance := by
    have h :=
      Real.sum_mul_le_sqrt_mul_sqrt
        (s := (Finset.univ : Finset (MultiIndex n m))) a b
    have ha :
        (∑ σ : MultiIndex n m, a σ ^ (2 : ℕ)) = P.variance := by
      unfold a variance coeffSq
      refine Finset.sum_congr rfl ?_
      intro σ _hσ
      by_cases hzero : σ = zeroMultiIndex n m
      · simp [hzero]
      · simp [hzero, sq_abs]
    have hb :
        (∑ σ : MultiIndex n m, b σ ^ (2 : ℕ)) = Q.variance := by
      unfold b variance coeffSq
      refine Finset.sum_congr rfl ?_
      intro σ _hσ
      by_cases hzero : σ = zeroMultiIndex n m
      · simp [hzero]
      · simp [hzero, sq_abs]
    simpa [ha, hb] using h
  calc
    |diagonalCenteredBilinear P Q w|
        ≤ ∑ σ : MultiIndex n m,
          |if σ = zeroMultiIndex n m then 0 else w σ * P.coeff σ * Q.coeff σ| :=
          habs_sum
    _ ≤ ε * ∑ σ : MultiIndex n m, a σ * b σ := hweighted
    _ ≤ ε * (Real.sqrt P.variance * Real.sqrt Q.variance) :=
          mul_le_mul_of_nonneg_left hcs hε

theorem smoothingDifferenceForm_eq_sub
    (P Q : MultilinearCoefficientModel n m) (ρ θ : ℝ) :
    smoothingDifferenceForm P Q ρ θ =
      correlatedDiagonalForm P Q ρ - smoothedCorrelatedDiagonalForm P Q ρ θ := by
  classical
  unfold smoothingDifferenceForm correlatedDiagonalForm smoothedCorrelatedDiagonalForm
    smoothingDifferenceWeight diagonalCenteredBilinear
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro σ _hσ
  by_cases hzero : σ = zeroMultiIndex n m
  · simp [hzero]
  · simp [hzero]
    ring

/-- One-sided smoothing is the same as applying coefficient noise to the second factor. -/
theorem smoothedCorrelatedDiagonalForm_eq_correlatedDiagonalForm_noise_right
    (P Q : MultilinearCoefficientModel n m) (ρ θ : ℝ) :
    smoothedCorrelatedDiagonalForm P Q ρ θ =
      correlatedDiagonalForm P (Q.noise θ) ρ := by
  classical
  unfold smoothedCorrelatedDiagonalForm correlatedDiagonalForm diagonalCenteredBilinear
  refine Finset.sum_congr rfl ?_
  intro σ _hσ
  by_cases hzero : σ = zeroMultiIndex n m
  · simp [hzero]
  · have hdeg : Q.degree σ = P.degree σ := rfl
    rw [ite_eq_right hzero, ite_eq_right hzero]
    change
      ρ ^ P.degree σ * θ ^ P.degree σ * P.coeff σ * Q.coeff σ =
        ρ ^ P.degree σ * P.coeff σ * (Q.noise θ).coeff σ
    rw [show (Q.noise θ).coeff σ = θ ^ Q.degree σ * Q.coeff σ by rfl]
    rw [hdeg]
    ring

/-- Left-sided smoothing is the same as applying coefficient noise to the first factor. -/
theorem smoothedCorrelatedDiagonalForm_eq_correlatedDiagonalForm_noise_left
    (P Q : MultilinearCoefficientModel n m) (ρ θ : ℝ) :
    smoothedCorrelatedDiagonalForm P Q ρ θ =
      correlatedDiagonalForm (P.noise θ) Q ρ := by
  classical
  unfold smoothedCorrelatedDiagonalForm correlatedDiagonalForm diagonalCenteredBilinear
  refine Finset.sum_congr rfl ?_
  intro σ _hσ
  by_cases hzero : σ = zeroMultiIndex n m
  · simp [hzero]
  · rw [ite_eq_right hzero, ite_eq_right hzero]
    change
      ρ ^ P.degree σ * θ ^ P.degree σ * P.coeff σ * Q.coeff σ =
        ρ ^ (P.noise θ).degree σ * (P.noise θ).coeff σ * Q.coeff σ
    rw [show (P.noise θ).degree σ = P.degree σ by rfl]
    rw [show (P.noise θ).coeff σ = θ ^ P.degree σ * P.coeff σ by rfl]
    ring

/--
Two-sided smoothing is exactly correlation of the two coefficient-noised
multilinear models.
-/
theorem twoSidedSmoothedCorrelatedDiagonalForm_eq_correlatedDiagonalForm_noise
    (P Q : MultilinearCoefficientModel n m) (ρ θ : ℝ) :
    twoSidedSmoothedCorrelatedDiagonalForm P Q ρ θ =
      correlatedDiagonalForm (P.noise θ) (Q.noise θ) ρ := by
  classical
  unfold twoSidedSmoothedCorrelatedDiagonalForm correlatedDiagonalForm
    diagonalCenteredBilinear
  refine Finset.sum_congr rfl ?_
  intro σ _hσ
  by_cases hzero : σ = zeroMultiIndex n m
  · simp [hzero]
  · have hdeg : Q.degree σ = P.degree σ := rfl
    rw [ite_eq_right hzero, ite_eq_right hzero]
    change
      ρ ^ P.degree σ * θ ^ P.degree σ * θ ^ P.degree σ * P.coeff σ * Q.coeff σ =
        ρ ^ (P.noise θ).degree σ * (P.noise θ).coeff σ * (Q.noise θ).coeff σ
    rw [show (P.noise θ).degree σ = P.degree σ by rfl]
    rw [show (P.noise θ).coeff σ = θ ^ P.degree σ * P.coeff σ by rfl]
    rw [show (Q.noise θ).coeff σ = θ ^ Q.degree σ * Q.coeff σ by rfl]
    rw [hdeg]
    ring

/--
The one-sided diagonal form is symmetric because multi-index degree is
independent of the coefficient model.
-/
theorem smoothedCorrelatedDiagonalForm_comm
    (P Q : MultilinearCoefficientModel n m) (ρ θ : ℝ) :
    smoothedCorrelatedDiagonalForm P Q ρ θ =
      smoothedCorrelatedDiagonalForm Q P ρ θ := by
  classical
  unfold smoothedCorrelatedDiagonalForm diagonalCenteredBilinear
  refine Finset.sum_congr rfl ?_
  intro σ _hσ
  by_cases hzero : σ = zeroMultiIndex n m
  · simp [hzero]
  · have hdeg : Q.degree σ = P.degree σ := rfl
    rw [ite_eq_right hzero, ite_eq_right hzero]
    change
      ρ ^ P.degree σ * θ ^ P.degree σ * P.coeff σ * Q.coeff σ =
        ρ ^ Q.degree σ * θ ^ Q.degree σ * Q.coeff σ * P.coeff σ
    rw [hdeg]
    ring

/-- The two-sided diagonal form is symmetric in its two coefficient models. -/
theorem twoSidedSmoothedCorrelatedDiagonalForm_comm
    (P Q : MultilinearCoefficientModel n m) (ρ θ : ℝ) :
    twoSidedSmoothedCorrelatedDiagonalForm P Q ρ θ =
      twoSidedSmoothedCorrelatedDiagonalForm Q P ρ θ := by
  classical
  unfold twoSidedSmoothedCorrelatedDiagonalForm diagonalCenteredBilinear
  refine Finset.sum_congr rfl ?_
  intro σ _hσ
  by_cases hzero : σ = zeroMultiIndex n m
  · simp [hzero]
  · have hdeg : Q.degree σ = P.degree σ := rfl
    rw [ite_eq_right hzero, ite_eq_right hzero]
    change
      ρ ^ P.degree σ * θ ^ P.degree σ * θ ^ P.degree σ * P.coeff σ * Q.coeff σ =
        ρ ^ Q.degree σ * θ ^ Q.degree σ * θ ^ Q.degree σ * Q.coeff σ * P.coeff σ
    rw [hdeg]
    ring

/--
Coefficient-level form of Mossel's Lemma 6.1.

The hypothesis `hdiag` is the finite version of the paper's choice of `γ`:
`|ρ^d (1 - θ^d)| ≤ ε` for every nonconstant Efron-Stein degree `d`.
-/
theorem abs_correlated_sub_smoothed_le
    (P Q : MultilinearCoefficientModel n m) {ρ θ ε : ℝ}
    (hε : 0 ≤ ε)
    (hdiag :
      ∀ σ : MultiIndex n m, σ ≠ zeroMultiIndex n m →
        |smoothingDifferenceWeight P ρ θ σ| ≤ ε) :
    |correlatedDiagonalForm P Q ρ - smoothedCorrelatedDiagonalForm P Q ρ θ|
      ≤ ε * (Real.sqrt P.variance * Real.sqrt Q.variance) := by
  rw [← smoothingDifferenceForm_eq_sub P Q ρ θ]
  exact abs_diagonalCenteredBilinear_le P Q hε hdiag

/--
Two-sided coefficient-level form of Mossel's Lemma 6.1.

The proof in the paper first smooths one factor and then repeats the same
argument for the other factor.  At the diagonal coefficient level this changes
`ρ^degree` to `ρ^degree θ^degree θ^degree`, and costs two copies of the
one-sided Cauchy-Schwarz estimate.
-/
theorem abs_correlated_sub_twoSidedSmoothed_le
    (P Q : MultilinearCoefficientModel n m) {ρ θ ε : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hε : 0 ≤ ε)
    (hdiag :
      ∀ σ : MultiIndex n m, σ ≠ zeroMultiIndex n m →
        |smoothingDifferenceWeight P ρ θ σ| ≤ ε) :
    |correlatedDiagonalForm P Q ρ -
        twoSidedSmoothedCorrelatedDiagonalForm P Q ρ θ|
      ≤ 2 * ε * (Real.sqrt P.variance * Real.sqrt Q.variance) := by
  let middle : ℝ := smoothedCorrelatedDiagonalForm P Q ρ θ
  have hone :
      |correlatedDiagonalForm P Q ρ - middle|
        ≤ ε * (Real.sqrt P.variance * Real.sqrt Q.variance) := by
    exact abs_correlated_sub_smoothed_le P Q hε hdiag
  have hsecond :
      |middle - twoSidedSmoothedCorrelatedDiagonalForm P Q ρ θ|
        ≤ ε * (Real.sqrt P.variance * Real.sqrt Q.variance) := by
    unfold middle smoothedCorrelatedDiagonalForm twoSidedSmoothedCorrelatedDiagonalForm
    have hweight :
        ∀ σ : MultiIndex n m, σ ≠ zeroMultiIndex n m →
          |ρ ^ P.degree σ * θ ^ P.degree σ -
              ρ ^ P.degree σ * θ ^ P.degree σ * θ ^ P.degree σ| ≤ ε := by
      intro σ hσ
      let r : ℕ := P.degree σ
      have hθpow_nonneg : 0 ≤ θ ^ r := pow_nonneg hθ0 r
      have hθpow_le_one : θ ^ r ≤ 1 := pow_le_one₀ hθ0 hθ1
      have hfactor_nonneg : 0 ≤ 1 - θ ^ r := by linarith
      have hdiagσ := hdiag σ hσ
      have hdiff :
          ρ ^ P.degree σ * θ ^ P.degree σ -
              ρ ^ P.degree σ * θ ^ P.degree σ * θ ^ P.degree σ =
            θ ^ r * (ρ ^ P.degree σ * (1 - θ ^ P.degree σ)) := by
        simp [r]
        ring
      calc
        |ρ ^ P.degree σ * θ ^ P.degree σ -
            ρ ^ P.degree σ * θ ^ P.degree σ * θ ^ P.degree σ|
            = |θ ^ r * (ρ ^ P.degree σ * (1 - θ ^ P.degree σ))| := by
              rw [hdiff]
        _ =
          θ ^ r * |smoothingDifferenceWeight P ρ θ σ| := by
            rw [abs_mul, abs_of_nonneg hθpow_nonneg]
            simp [smoothingDifferenceWeight, r]
        _ ≤ 1 * ε := by
            exact mul_le_mul hθpow_le_one hdiagσ
              (abs_nonneg _) (by norm_num)
        _ = ε := by ring
    change
      |diagonalCenteredBilinear P Q (fun σ => ρ ^ P.degree σ * θ ^ P.degree σ) -
          diagonalCenteredBilinear P Q
            (fun σ => ρ ^ P.degree σ * θ ^ P.degree σ * θ ^ P.degree σ)|
        ≤ ε * (Real.sqrt P.variance * Real.sqrt Q.variance)
    rw [show
      diagonalCenteredBilinear P Q (fun σ => ρ ^ P.degree σ * θ ^ P.degree σ) -
          diagonalCenteredBilinear P Q
            (fun σ => ρ ^ P.degree σ * θ ^ P.degree σ * θ ^ P.degree σ) =
        diagonalCenteredBilinear P Q
          (fun σ =>
            ρ ^ P.degree σ * θ ^ P.degree σ -
              ρ ^ P.degree σ * θ ^ P.degree σ * θ ^ P.degree σ) by
      unfold diagonalCenteredBilinear
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl ?_
      intro σ _hσ
      by_cases hzero : σ = zeroMultiIndex n m
      · simp [hzero]
      · simp [hzero]
        ring]
    exact abs_diagonalCenteredBilinear_le P Q hε hweight
  calc
    |correlatedDiagonalForm P Q ρ -
        twoSidedSmoothedCorrelatedDiagonalForm P Q ρ θ|
        ≤ |correlatedDiagonalForm P Q ρ - middle| +
          |middle - twoSidedSmoothedCorrelatedDiagonalForm P Q ρ θ| := by
          calc
            |correlatedDiagonalForm P Q ρ -
                twoSidedSmoothedCorrelatedDiagonalForm P Q ρ θ|
                =
              |(correlatedDiagonalForm P Q ρ - middle) +
                (middle - twoSidedSmoothedCorrelatedDiagonalForm P Q ρ θ)| := by
                congr 1
                ring
            _ ≤ |correlatedDiagonalForm P Q ρ - middle| +
                |middle - twoSidedSmoothedCorrelatedDiagonalForm P Q ρ θ| :=
                abs_add_le _ _
    _ ≤
        ε * (Real.sqrt P.variance * Real.sqrt Q.variance) +
          ε * (Real.sqrt P.variance * Real.sqrt Q.variance) := add_le_add hone hsecond
    _ = 2 * ε * (Real.sqrt P.variance * Real.sqrt Q.variance) := by ring

/--
Mossel's Lemma 6.1, one-sided, for variances at most `1`: under the hypothesis of
`abs_correlated_sub_smoothed_le` the smoothing error is at most `ε`.
-/
theorem abs_correlated_sub_smoothed_le_of_variance_le_one
    (P Q : MultilinearCoefficientModel n m) {ρ θ ε : ℝ}
    (hε : 0 ≤ ε)
    (hPvar : P.variance ≤ 1) (hQvar : Q.variance ≤ 1)
    (hdiag :
      ∀ σ : MultiIndex n m, σ ≠ zeroMultiIndex n m →
        |smoothingDifferenceWeight P ρ θ σ| ≤ ε) :
    |correlatedDiagonalForm P Q ρ - smoothedCorrelatedDiagonalForm P Q ρ θ|
      ≤ ε := by
  have hbase := abs_correlated_sub_smoothed_le P Q hε hdiag
  have hsqrtP : Real.sqrt P.variance ≤ 1 := by
    simpa using Real.sqrt_le_sqrt hPvar
  have hsqrtQ : Real.sqrt Q.variance ≤ 1 := by
    simpa using Real.sqrt_le_sqrt hQvar
  have hprod :
      Real.sqrt P.variance * Real.sqrt Q.variance ≤ 1 := by
    have hPnon : 0 ≤ Real.sqrt P.variance := Real.sqrt_nonneg _
    have hQnon : 0 ≤ Real.sqrt Q.variance := Real.sqrt_nonneg _
    nlinarith
  calc
    |correlatedDiagonalForm P Q ρ - smoothedCorrelatedDiagonalForm P Q ρ θ|
        ≤ ε * (Real.sqrt P.variance * Real.sqrt Q.variance) := hbase
    _ ≤ ε * 1 := mul_le_mul_of_nonneg_left hprod hε
    _ = ε := by ring

/--
Mossel's Lemma 6.1, two-sided, for variances at most `1`: if `0 ≤ θ ≤ 1` and
`|smoothingDifferenceWeight P ρ θ σ| ≤ ε` for every nonconstant `σ`, smoothing both functions by
`T_θ` changes the correlation by at most `2ε`.
-/
theorem abs_correlated_sub_twoSidedSmoothed_le_of_variance_le_one
    (P Q : MultilinearCoefficientModel n m) {ρ θ ε : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hε : 0 ≤ ε)
    (hPvar : P.variance ≤ 1) (hQvar : Q.variance ≤ 1)
    (hdiag :
      ∀ σ : MultiIndex n m, σ ≠ zeroMultiIndex n m →
        |smoothingDifferenceWeight P ρ θ σ| ≤ ε) :
    |correlatedDiagonalForm P Q ρ - twoSidedSmoothedCorrelatedDiagonalForm P Q ρ θ|
      ≤ 2 * ε := by
  have hbase :=
    abs_correlated_sub_twoSidedSmoothed_le P Q hθ0 hθ1 hε hdiag
  have hsqrtP : Real.sqrt P.variance ≤ 1 := by
    simpa using Real.sqrt_le_sqrt hPvar
  have hsqrtQ : Real.sqrt Q.variance ≤ 1 := by
    simpa using Real.sqrt_le_sqrt hQvar
  have hprod :
      Real.sqrt P.variance * Real.sqrt Q.variance ≤ 1 := by
    have hPnon : 0 ≤ Real.sqrt P.variance := Real.sqrt_nonneg _
    have hQnon : 0 ≤ Real.sqrt Q.variance := Real.sqrt_nonneg _
    nlinarith
  have hcoeff_nonneg : 0 ≤ 2 * ε := by nlinarith
  calc
    |correlatedDiagonalForm P Q ρ - twoSidedSmoothedCorrelatedDiagonalForm P Q ρ θ|
        ≤ 2 * ε * (Real.sqrt P.variance * Real.sqrt Q.variance) := hbase
    _ ≤ 2 * ε * 1 := mul_le_mul_of_nonneg_left hprod hcoeff_nonneg
    _ = 2 * ε := by ring

end MultilinearCoefficientModel

end

end Invariance.Mossel
