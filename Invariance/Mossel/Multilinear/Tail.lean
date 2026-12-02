import Invariance.Mossel.Multilinear.Vector

/-!
# Low-degree and high-degree variance

This file defines the variance of a multilinear polynomial at degrees at most `d` and above `d`
(scalar and vector-valued), shows that they add up to the variance, and proves the tail estimate
used in Theorem 4.2 of Mossel, "Gaussian bounds for noise correlation of functions" (the
smoothed invariance theorem): for `0 ≤ θ ≤ 1`, the variance of `T_θ Q` above degree `d` is at
most `θ^(2d) Var(Q)`, where `T_θ` multiplies each degree-`j` coefficient by `θ^j`.
-/

namespace Invariance.Mossel

open scoped BigOperators

noncomputable section

namespace MultilinearCoefficientModel

variable {n m : ℕ} (Q : MultilinearCoefficientModel n m)

/-- The low-degree variance: the sum of the squared coefficients of the nonconstant monomials of
degree at most `d`. -/
def lowDegreeVariance (d : ℕ) : ℝ :=
  ∑ σ : MultiIndex n m,
    if σ = zeroMultiIndex n m then 0 else
      if Q.degree σ ≤ d then Q.coeffSq σ else 0

/-- The high-degree variance: the sum of the squared coefficients of the monomials of degree
greater than `d`. -/
def highDegreeVariance (d : ℕ) : ℝ :=
  ∑ σ : MultiIndex n m, if d < Q.degree σ then Q.coeffSq σ else 0

theorem coeffSq_noise_eq (θ : ℝ) (σ : MultiIndex n m) :
    (Q.noise θ).coeffSq σ =
      (θ ^ Q.degree σ) ^ (2 : ℕ) * Q.coeffSq σ := by
  unfold coeffSq noise
  ring

theorem lowDegreeVariance_nonneg (d : ℕ) :
    0 ≤ Q.lowDegreeVariance d := by
  unfold lowDegreeVariance
  exact Finset.sum_nonneg fun σ _hσ => by
    by_cases hzero : σ = zeroMultiIndex n m
    · simp [hzero]
    · by_cases hdeg : Q.degree σ ≤ d
      · simp [hzero, hdeg, Q.coeffSq_nonneg σ]
      · simp [hzero, hdeg]

theorem highDegreeVariance_nonneg (d : ℕ) :
    0 ≤ Q.highDegreeVariance d := by
  unfold highDegreeVariance
  exact Finset.sum_nonneg fun σ _hσ => by
    by_cases hdeg : d < Q.degree σ
    · simp [hdeg, Q.coeffSq_nonneg σ]
    · simp [hdeg]

theorem degree_zeroMultiIndex :
    Q.degree (zeroMultiIndex n m) = 0 := by
  simp [degree, support, zeroMultiIndex]

theorem highDegreeVariance_le_variance (d : ℕ) :
    Q.highDegreeVariance d ≤ Q.variance := by
  unfold highDegreeVariance variance
  exact Finset.sum_le_sum fun σ _hσ => by
    by_cases hdeg : d < Q.degree σ
    · have hnonzero : σ ≠ zeroMultiIndex n m := by
        intro hσ
        rw [hσ, Q.degree_zeroMultiIndex] at hdeg
        exact Nat.not_lt_zero d hdeg
      simp [hdeg, hnonzero]
    · by_cases hzero : σ = zeroMultiIndex n m
      · subst σ
        simp [Q.degree_zeroMultiIndex]
      · simp [hdeg, hzero, Q.coeffSq_nonneg σ]

theorem variance_eq_lowDegreeVariance_add_highDegreeVariance (d : ℕ) :
    Q.variance = Q.lowDegreeVariance d + Q.highDegreeVariance d := by
  unfold variance lowDegreeVariance highDegreeVariance
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro σ _hσ
  by_cases hzero : σ = zeroMultiIndex n m
  · have hnot_high : ¬ d < Q.degree σ := by
      rw [hzero, Q.degree_zeroMultiIndex]
      exact Nat.not_lt_zero d
    subst σ
    simp [Q.degree_zeroMultiIndex]
  · by_cases hle : Q.degree σ ≤ d
    · have hnot_high : ¬ d < Q.degree σ := not_lt.mpr hle
      simp [hzero, hle, hnot_high]
    · have hhigh : d < Q.degree σ := Nat.lt_of_not_ge hle
      simp [hzero, hle, hhigh]

theorem highDegreeVariance_noise_le_pow_mul_highDegreeVariance
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (d : ℕ) :
    (Q.noise θ).highDegreeVariance d
      ≤ θ ^ (2 * d) * Q.highDegreeVariance d := by
  unfold highDegreeVariance
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun σ _hσ => by
    by_cases hdeg : d < Q.degree σ
    · have hd_le : 2 * d ≤ 2 * Q.degree σ := by
        exact Nat.mul_le_mul_left 2 (Nat.le_of_lt hdeg)
      have hpow :
          θ ^ (2 * Q.degree σ) ≤ θ ^ (2 * d) :=
        pow_le_pow_of_le_one hθ0 hθ1 hd_le
      have hpowsq :
          (θ ^ Q.degree σ) ^ (2 : ℕ) = θ ^ (2 * Q.degree σ) := by
        calc
          (θ ^ Q.degree σ) ^ (2 : ℕ) = θ ^ (Q.degree σ * 2) := by
            rw [pow_mul]
          _ = θ ^ (2 * Q.degree σ) := by
            rw [Nat.mul_comm]
      calc
        (if d < (Q.noise θ).degree σ then (Q.noise θ).coeffSq σ else 0)
            = (θ ^ Q.degree σ) ^ (2 : ℕ) * Q.coeffSq σ := by
            simp [hdeg, Q.coeffSq_noise_eq θ σ]
        _ = θ ^ (2 * Q.degree σ) * Q.coeffSq σ := by
            rw [hpowsq]
        _ ≤ θ ^ (2 * d) * Q.coeffSq σ :=
            mul_le_mul_of_nonneg_right hpow (Q.coeffSq_nonneg σ)
        _ = θ ^ (2 * d) * (if d < Q.degree σ then Q.coeffSq σ else 0) := by
            simp [hdeg]
    · simp [hdeg]

/-- For `0 ≤ θ ≤ 1`, the variance of `T_θ Q` above degree `d` is at most `θ^(2d) Var(Q)`. -/
theorem highDegreeVariance_noise_le_pow_mul_variance
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (d : ℕ) :
    (Q.noise θ).highDegreeVariance d
      ≤ θ ^ (2 * d) * Q.variance := by
  have htail :=
    Q.highDegreeVariance_noise_le_pow_mul_highDegreeVariance hθ0 hθ1 d
  have hpow_nonneg : 0 ≤ θ ^ (2 * d) := pow_nonneg hθ0 _
  exact htail.trans
    (mul_le_mul_of_nonneg_left (Q.highDegreeVariance_le_variance d) hpow_nonneg)

end MultilinearCoefficientModel

namespace VectorMultilinearCoefficientModel

variable {n m k : ℕ} (Q : VectorMultilinearCoefficientModel n m k)

/-- Vector-valued low-degree variance, summed over components. -/
def lowDegreeVariance (d : ℕ) : ℝ :=
  ∑ j : Fin k, (Q.coord j).lowDegreeVariance d

/-- Vector-valued high-degree variance, summed over components. -/
def highDegreeVariance (d : ℕ) : ℝ :=
  ∑ j : Fin k, (Q.coord j).highDegreeVariance d

theorem lowDegreeVariance_nonneg (d : ℕ) :
    0 ≤ Q.lowDegreeVariance d := by
  unfold lowDegreeVariance
  exact Finset.sum_nonneg fun j _hj => (Q.coord j).lowDegreeVariance_nonneg d

theorem highDegreeVariance_nonneg (d : ℕ) :
    0 ≤ Q.highDegreeVariance d := by
  unfold highDegreeVariance
  exact Finset.sum_nonneg fun j _hj => (Q.coord j).highDegreeVariance_nonneg d

theorem highDegreeVariance_le_variance (d : ℕ) :
    Q.highDegreeVariance d ≤ Q.variance := by
  unfold highDegreeVariance variance
  exact Finset.sum_le_sum fun j _hj =>
    (Q.coord j).highDegreeVariance_le_variance d

theorem variance_eq_lowDegreeVariance_add_highDegreeVariance (d : ℕ) :
    Q.variance = Q.lowDegreeVariance d + Q.highDegreeVariance d := by
  unfold variance lowDegreeVariance highDegreeVariance
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro j _hj
  exact (Q.coord j).variance_eq_lowDegreeVariance_add_highDegreeVariance d

theorem highDegreeVariance_noise_le_pow_mul_highDegreeVariance
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (d : ℕ) :
    (Q.noise θ).highDegreeVariance d
      ≤ θ ^ (2 * d) * Q.highDegreeVariance d := by
  unfold highDegreeVariance noise
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _hj =>
    (Q.coord j).highDegreeVariance_noise_le_pow_mul_highDegreeVariance hθ0 hθ1 d

theorem highDegreeVariance_noise_le_pow_mul_variance
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (d : ℕ) :
    (Q.noise θ).highDegreeVariance d
      ≤ θ ^ (2 * d) * Q.variance := by
  have htail :=
    Q.highDegreeVariance_noise_le_pow_mul_highDegreeVariance hθ0 hθ1 d
  have hpow_nonneg : 0 ≤ θ ^ (2 * d) := pow_nonneg hθ0 _
  exact htail.trans
    (mul_le_mul_of_nonneg_left (Q.highDegreeVariance_le_variance d) hpow_nonneg)

theorem highDegreeVariance_noise_le_pow_of_variance_le_one
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {d : ℕ}
    (hvar : Q.variance ≤ 1) :
    (Q.noise θ).highDegreeVariance d ≤ θ ^ (2 * d) := by
  have htail := Q.highDegreeVariance_noise_le_pow_mul_variance hθ0 hθ1 d
  have hpow_nonneg : 0 ≤ θ ^ (2 * d) := pow_nonneg hθ0 _
  calc
    (Q.noise θ).highDegreeVariance d
        ≤ θ ^ (2 * d) * Q.variance := htail
    _ ≤ θ ^ (2 * d) * 1 :=
        mul_le_mul_of_nonneg_left hvar hpow_nonneg
    _ = θ ^ (2 * d) := by ring

end VectorMultilinearCoefficientModel

end

end Invariance.Mossel
