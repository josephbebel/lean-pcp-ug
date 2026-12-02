import Invariance.Mossel.Hypercontractivity.Tensorization
import Invariance.Mossel.Multilinear.DegreeSupport

/-!
# Bonami hypercontractivity consequences

The coefficient-level inverse-noise part of the Bonami hypercontractive estimates used in
Mossel, *Gaussian bounds for noise correlation of functions*, Theorem 3.16 and
Proposition 3.15.

The norm-level tensorization theorem is in `Invariance.Mossel.Hypercontractivity.Tensorization`.
Here we prove the degree bookkeeping for the formal Bonami–Beckner operator on multilinear
coefficients: `T_η` has inverse `T_{η⁻¹}` coefficientwise, and on models of degree at most `d`
the inverse multiplies variance by at most `η^{-2d}` for `0 < η ≤ 1`. Both scalar and
vector-valued coefficient models are treated.
-/

namespace Invariance.Mossel

open scoped BigOperators

noncomputable section

namespace MultilinearCoefficientModel

variable {n m : ℕ} (Q : MultilinearCoefficientModel n m)

/-- Composition law for the formal Bonami-Beckner operator. -/
theorem noise_noise (ρ θ : ℝ) :
    (Q.noise ρ).noise θ = Q.noise (θ * ρ) := by
  apply ext_coeff
  intro σ
  unfold noise
  change θ ^ Q.degree σ * (ρ ^ Q.degree σ * Q.coeff σ)
    = (θ * ρ) ^ Q.degree σ * Q.coeff σ
  rw [mul_pow]
  ring

/--
Coefficient-level inverse part of Theorem 3.16 of Mossel's paper: for nonzero `η`, applying
`T_{η⁻¹}` after `T_η` returns the original multilinear coefficient model.
-/
theorem noise_inv_noise {η : ℝ} (hη : η ≠ 0) :
    (Q.noise η).noise η⁻¹ = Q := by
  apply ext_coeff
  intro σ
  unfold noise
  change η⁻¹ ^ Q.degree σ * (η ^ Q.degree σ * Q.coeff σ) = Q.coeff σ
  calc
    η⁻¹ ^ (Q.degree σ) * (η ^ (Q.degree σ) * Q.coeff σ)
        = (η⁻¹ ^ (Q.degree σ) * η ^ (Q.degree σ)) * Q.coeff σ := by
          ring
    _ = ((η⁻¹ * η) ^ (Q.degree σ)) * Q.coeff σ := by
          rw [mul_pow]
    _ = Q.coeff σ := by
          rw [inv_mul_cancel₀ hη]
          simp

theorem coeffSq_noise_inv_le_degree_bound
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    {d : ℕ} {σ : MultiIndex n m} (hdeg : Q.degree σ ≤ d) :
    (Q.noise η⁻¹).coeffSq σ
      ≤ (η⁻¹ ^ d) ^ (2 : ℕ) * Q.coeffSq σ := by
  have hinv_nonneg : 0 ≤ η⁻¹ := inv_nonneg.mpr hη0.le
  have hinv_ge_one : 1 ≤ η⁻¹ := one_le_inv_iff₀.mpr ⟨hη0, hη1⟩
  have hscale :
      η⁻¹ ^ Q.degree σ ≤ η⁻¹ ^ d :=
    pow_le_pow_right₀ hinv_ge_one hdeg
  have hscale_sq :
      (η⁻¹ ^ Q.degree σ) ^ (2 : ℕ) ≤ (η⁻¹ ^ d) ^ (2 : ℕ) :=
    pow_le_pow_left₀ (pow_nonneg hinv_nonneg _) hscale 2
  have hcoeff_nonneg : 0 ≤ Q.coeffSq σ := Q.coeffSq_nonneg σ
  unfold coeffSq noise
  calc
    (η⁻¹ ^ Q.degree σ * Q.coeff σ) ^ (2 : ℕ)
        = (η⁻¹ ^ Q.degree σ) ^ (2 : ℕ) * Q.coeff σ ^ (2 : ℕ) := by
          ring
    _ ≤ (η⁻¹ ^ d) ^ (2 : ℕ) * Q.coeff σ ^ (2 : ℕ) :=
          mul_le_mul_of_nonneg_right hscale_sq hcoeff_nonneg

/--
Coefficient variance form of the degree-`d` inverse-noise estimate of Theorem 3.16 and
Proposition 3.15 of Mossel's paper: for `0 < η ≤ 1` and `Q` of degree at most `d`,
`Var(T_{η⁻¹} Q) ≤ η^{-2d} Var(Q)`.
-/
theorem variance_noise_inv_le_degree_bound
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    {d : ℕ} (hsupp : Q.supportedDegreeLE d) :
    (Q.noise η⁻¹).variance
      ≤ (η⁻¹ ^ d) ^ (2 : ℕ) * Q.variance := by
  unfold variance
  calc
    (∑ σ : MultiIndex n m,
        if σ = zeroMultiIndex n m then 0 else (Q.noise η⁻¹).coeffSq σ)
        ≤
      ∑ σ : MultiIndex n m,
        (η⁻¹ ^ d) ^ (2 : ℕ) *
          (if σ = zeroMultiIndex n m then 0 else Q.coeffSq σ) := by
        refine Finset.sum_le_sum ?_
        intro σ _hσ
        by_cases hzero : σ = zeroMultiIndex n m
        · simp [hzero]
        · by_cases hdeg : Q.degree σ ≤ d
          · simp [hzero]
            simpa [inv_pow] using
              Q.coeffSq_noise_inv_le_degree_bound hη0 hη1 hdeg
          · have hgt : d < Q.degree σ := Nat.lt_of_not_ge hdeg
            have hcoeff_zero : Q.coeff σ = 0 := hsupp σ hgt
            have hnoise_zero : (Q.noise η⁻¹).coeff σ = 0 := by
              simp [noise, hcoeff_zero]
            simp [hzero, hcoeff_zero, hnoise_zero, coeffSq]
    _ =
      (η⁻¹ ^ d) ^ (2 : ℕ) *
        ∑ σ : MultiIndex n m,
          if σ = zeroMultiIndex n m then 0 else Q.coeffSq σ := by
        rw [Finset.mul_sum]

/--
Low-degree truncation form of Proposition 3.15 of Mossel's paper: inverse noise on `Q^{≤ d}`
costs at most `η^{-2d}` in coefficient variance.
-/
theorem lowDegreePart_variance_noise_inv_le
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) (d : ℕ) :
    ((Q.lowDegreePart d).noise η⁻¹).variance
      ≤ (η⁻¹ ^ d) ^ (2 : ℕ) * Q.lowDegreeVariance d := by
  have h :=
    (Q.lowDegreePart d).variance_noise_inv_le_degree_bound
      hη0 hη1 (Q.lowDegreePart_supportedDegreeLE d)
  simpa [Q.variance_lowDegreePart_eq d] using h

end MultilinearCoefficientModel

namespace VectorMultilinearCoefficientModel

variable {n m k : ℕ} (Q : VectorMultilinearCoefficientModel n m k)

/--
Vector-valued version of the degree-`d` inverse-noise variance estimate of Theorem 3.16 and
Proposition 3.15 of Mossel's paper.
-/
theorem variance_noise_inv_le_degree_bound
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    {d : ℕ} (hsupp : Q.supportedDegreeLE d) :
    (Q.noise η⁻¹).variance
      ≤ (η⁻¹ ^ d) ^ (2 : ℕ) * Q.variance := by
  unfold variance noise
  calc
    (∑ j : Fin k, ((Q.coord j).noise η⁻¹).variance)
        ≤
      ∑ j : Fin k, (η⁻¹ ^ d) ^ (2 : ℕ) * (Q.coord j).variance := by
        refine Finset.sum_le_sum ?_
        intro j _hj
        exact (Q.coord j).variance_noise_inv_le_degree_bound hη0 hη1 (hsupp j)
    _ = (η⁻¹ ^ d) ^ (2 : ℕ) *
        ∑ j : Fin k, (Q.coord j).variance := by
        rw [Finset.mul_sum]

/--
Vector-valued low-degree truncation form of Proposition 3.15 of Mossel's paper.
-/
theorem lowDegreePart_variance_noise_inv_le
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) (d : ℕ) :
    ((Q.lowDegreePart d).noise η⁻¹).variance
      ≤ (η⁻¹ ^ d) ^ (2 : ℕ) * Q.lowDegreeVariance d := by
  have h :=
    (Q.lowDegreePart d).variance_noise_inv_le_degree_bound
      hη0 hη1 (Q.lowDegreePart_supportedDegreeLE d)
  simpa [Q.variance_lowDegreePart_eq d] using h

end VectorMultilinearCoefficientModel

end

end Invariance.Mossel
