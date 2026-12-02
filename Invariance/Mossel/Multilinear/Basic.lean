import Mathlib.Tactic

/-!
# Multilinear polynomials through their coefficients

This file sets up multilinear polynomials in `n` coordinates, each expanded in an orthonormal
basis `1 = X₀, X₁, …, X_m`, through their coefficients: the variance, the low-degree influences
and the Bonami–Beckner noise operator `T_ρ` are defined directly in terms of the coefficients.
Its main result is the coefficient computation behind Proposition 3.8 of Mossel, "Gaussian
bounds for noise correlation of functions": the sum of the degree-`≤ d` influences is at most `d`
times the variance.
-/

namespace Invariance.Mossel

open scoped BigOperators

noncomputable section

/-- A multi-index: for each of the `n` coordinates, the index in `{0, …, m}` of a basis element,
where `0` stands for the constant function. -/
abbrev MultiIndex (n m : ℕ) := Fin n → Fin (m + 1)

/-- The multi-index of the constant monomial (index `0` in every coordinate). -/
def zeroMultiIndex (n m : ℕ) : MultiIndex n m :=
  fun _ => 0

/-- A multilinear polynomial in `n` coordinates with `m + 1` basis elements per coordinate,
given by its coefficients `coeff σ` on the monomials `∏ᵢ X_{σ i}`. -/
structure MultilinearCoefficientModel (n m : ℕ) where
  coeff : MultiIndex n m → ℝ

namespace MultilinearCoefficientModel

variable {n m : ℕ} (Q : MultilinearCoefficientModel n m)

/-- Squared coefficient of a multi-index. -/
def coeffSq (σ : MultiIndex n m) : ℝ :=
  Q.coeff σ ^ (2 : ℕ)

/-- Coordinates on which a multi-index is nonconstant. -/
def support (_Q : MultilinearCoefficientModel n m) (σ : MultiIndex n m) :
    Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => σ i ≠ 0

/-- The degree of a multi-index: the number of coordinates on which it is nonconstant. -/
def degree (Q : MultilinearCoefficientModel n m) (σ : MultiIndex n m) : ℕ :=
  (Q.support σ).card

/-- The variance: the sum of the squared coefficients of all nonconstant monomials. -/
def variance : ℝ :=
  ∑ σ : MultiIndex n m, if σ = zeroMultiIndex n m then 0 else Q.coeffSq σ

/-- The degree-`≤ d` influence of coordinate `i`: the sum of the squared coefficients of the
monomials of degree at most `d` that are nonconstant in coordinate `i`. -/
def lowDegreeInfluence (d : ℕ) (i : Fin n) : ℝ :=
  ∑ σ : MultiIndex n m,
    if Q.degree σ ≤ d ∧ σ i ≠ 0 then Q.coeffSq σ else 0

/-- The Bonami–Beckner noise operator `T_ρ`, which multiplies the coefficient of each degree-`j`
monomial by `ρ^j`. -/
def noise (ρ : ℝ) : MultilinearCoefficientModel n m where
  coeff σ := ρ ^ Q.degree σ * Q.coeff σ

theorem coeffSq_nonneg (σ : MultiIndex n m) :
    0 ≤ Q.coeffSq σ := by
  simpa [coeffSq, pow_two] using sq_nonneg (Q.coeff σ)

theorem mem_support_iff {σ : MultiIndex n m} {i : Fin n} :
    i ∈ Q.support σ ↔ σ i ≠ 0 := by
  simp [support]

theorem nonzero_of_mem_support {σ : MultiIndex n m} {i : Fin n}
    (hi : i ∈ Q.support σ) :
    σ ≠ zeroMultiIndex n m := by
  intro hσ
  have hcoord : σ i = 0 := by
    rw [hσ]
    rfl
  exact (mem_support_iff (Q := Q)).mp hi hcoord

@[simp] theorem support_noise (ρ : ℝ) (σ : MultiIndex n m) :
    (Q.noise ρ).support σ = Q.support σ := by
  rfl

@[simp] theorem degree_noise (ρ : ℝ) (σ : MultiIndex n m) :
    (Q.noise ρ).degree σ = Q.degree σ := by
  rfl

theorem coeffSq_noise_le
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (σ : MultiIndex n m) :
    (Q.noise ρ).coeffSq σ ≤ Q.coeffSq σ := by
  have hpow_nonneg : 0 ≤ ρ ^ Q.degree σ :=
    pow_nonneg hρ0 _
  have hpow_le_one : ρ ^ Q.degree σ ≤ 1 :=
    pow_le_one₀ hρ0 hρ1
  have hpow_sq_le_one : (ρ ^ Q.degree σ) ^ (2 : ℕ) ≤ 1 := by
    nlinarith
  have hcoeff_nonneg : 0 ≤ Q.coeff σ ^ (2 : ℕ) :=
    sq_nonneg (Q.coeff σ)
  unfold coeffSq noise
  calc
    (ρ ^ Q.degree σ * Q.coeff σ) ^ (2 : ℕ)
        = (ρ ^ Q.degree σ) ^ (2 : ℕ) * Q.coeff σ ^ (2 : ℕ) := by
          ring
    _ ≤ 1 * Q.coeff σ ^ (2 : ℕ) := by
          exact mul_le_mul_of_nonneg_right hpow_sq_le_one hcoeff_nonneg
    _ = Q.coeff σ ^ (2 : ℕ) := by
          ring

theorem variance_noise_le
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    (Q.noise ρ).variance ≤ Q.variance := by
  unfold variance
  exact Finset.sum_le_sum fun σ _hσ => by
    by_cases hzero : σ = zeroMultiIndex n m
    · simp [hzero]
    · simp [hzero, Q.coeffSq_noise_le hρ0 hρ1 σ]

theorem lowDegreeInfluence_noise_le
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (d : ℕ) (i : Fin n) :
    (Q.noise ρ).lowDegreeInfluence d i ≤ Q.lowDegreeInfluence d i := by
  unfold lowDegreeInfluence
  exact Finset.sum_le_sum fun σ _hσ => by
    by_cases hterm : Q.degree σ ≤ d ∧ σ i ≠ 0
    · simp [hterm, Q.coeffSq_noise_le hρ0 hρ1 σ]
    · simp [hterm]

theorem sum_lowDegreeInfluence_noise_le
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (d : ℕ) :
    (∑ i : Fin n, (Q.noise ρ).lowDegreeInfluence d i)
      ≤ ∑ i : Fin n, Q.lowDegreeInfluence d i := by
  exact Finset.sum_le_sum fun i _hi =>
    Q.lowDegreeInfluence_noise_le hρ0 hρ1 d i

theorem support_card_mul_coeffSq_le_degree_mul_varianceSummand
    (d : ℕ) (σ : MultiIndex n m) :
    ((Q.support σ).card : ℝ) * (if Q.degree σ ≤ d then Q.coeffSq σ else 0)
      ≤
    (d : ℝ) * (if σ = zeroMultiIndex n m then 0 else Q.coeffSq σ) := by
  by_cases hdeg : Q.degree σ ≤ d
  · by_cases hzero : σ = zeroMultiIndex n m
    · simp [hzero, degree, support, zeroMultiIndex]
    · have hcard : ((Q.support σ).card : ℝ) ≤ d := by
        exact_mod_cast hdeg
      have hcoeff_nonneg : 0 ≤ Q.coeffSq σ := Q.coeffSq_nonneg σ
      simp [hdeg, hzero]
      exact mul_le_mul_of_nonneg_right hcard hcoeff_nonneg
  · simp [hdeg]
    by_cases hzero : σ = zeroMultiIndex n m
    · simp [hzero]
    · simp [hzero, mul_nonneg (Nat.cast_nonneg d) (Q.coeffSq_nonneg σ)]

/--
Coefficient proof of Mossel's Proposition 3.8.

The total degree-`≤ d` influence is at most `d` times the variance.  Each
nonconstant coefficient of degree at most `d` is counted once for each
coordinate in its support, hence at most `d` times; constant coefficients are
not counted.
-/
theorem sum_lowDegreeInfluence_le_degree_mul_variance (d : ℕ) :
    (∑ i : Fin n, Q.lowDegreeInfluence d i)
      ≤ (d : ℝ) * Q.variance := by
  classical
  unfold lowDegreeInfluence variance
  calc
    (∑ i : Fin n, ∑ σ : MultiIndex n m,
        if Q.degree σ ≤ d ∧ σ i ≠ 0 then Q.coeffSq σ else 0)
        =
      ∑ σ : MultiIndex n m, ∑ i : Fin n,
        if Q.degree σ ≤ d ∧ σ i ≠ 0 then Q.coeffSq σ else 0 := by
        rw [Finset.sum_comm]
    _ =
      ∑ σ : MultiIndex n m,
        ((Q.support σ).card : ℝ) *
          (if Q.degree σ ≤ d then Q.coeffSq σ else 0) := by
        refine Finset.sum_congr rfl ?_
        intro σ _hσ
        by_cases hdeg : Q.degree σ ≤ d
        · have hsum :
            (∑ i : Fin n,
              if Q.degree σ ≤ d ∧ σ i ≠ 0 then Q.coeffSq σ else 0)
              =
            Finset.sum (Q.support σ) (fun _i : Fin n => Q.coeffSq σ) := by
              calc
                (∑ i : Fin n,
                  if Q.degree σ ≤ d ∧ σ i ≠ 0 then Q.coeffSq σ else 0)
                    =
                  ∑ i : Fin n, if σ i ≠ 0 then Q.coeffSq σ else 0 := by
                    refine Finset.sum_congr rfl ?_
                    intro i _hi
                    by_cases hi : σ i ≠ 0
                    · simp [hdeg, hi]
                    · simp [hi]
                _ = Finset.sum (Q.support σ) (fun _i : Fin n => Q.coeffSq σ) := by
                    simpa [support] using
                      (Finset.sum_filter
                        (s := (Finset.univ : Finset (Fin n)))
                        (p := fun i : Fin n => σ i ≠ 0)
                        (f := fun _i : Fin n => Q.coeffSq σ)).symm
          calc
            (∑ i : Fin n,
              if Q.degree σ ≤ d ∧ σ i ≠ 0 then Q.coeffSq σ else 0)
                = Finset.sum (Q.support σ) (fun _i : Fin n => Q.coeffSq σ) := hsum
            _ = ((Q.support σ).card : ℝ) * Q.coeffSq σ := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ = ((Q.support σ).card : ℝ) *
                  (if Q.degree σ ≤ d then Q.coeffSq σ else 0) := by
                simp [hdeg]
        · have hsum_zero :
            (∑ i : Fin n,
              if Q.degree σ ≤ d ∧ σ i ≠ 0 then Q.coeffSq σ else 0)
              = 0 := by
              refine Finset.sum_eq_zero ?_
              intro i _hi
              simp [hdeg]
          calc
            (∑ i : Fin n,
              if Q.degree σ ≤ d ∧ σ i ≠ 0 then Q.coeffSq σ else 0)
                = 0 := hsum_zero
            _ = ((Q.support σ).card : ℝ) *
                  (if Q.degree σ ≤ d then Q.coeffSq σ else 0) := by
                simp [hdeg]
    _ ≤
      ∑ σ : MultiIndex n m,
        (d : ℝ) * (if σ = zeroMultiIndex n m then 0 else Q.coeffSq σ) := by
        exact Finset.sum_le_sum fun σ _hσ =>
          Q.support_card_mul_coeffSq_le_degree_mul_varianceSummand d σ
    _ = (d : ℝ) *
        (∑ σ : MultiIndex n m,
          if σ = zeroMultiIndex n m then 0 else Q.coeffSq σ) := by
        rw [Finset.mul_sum]

end MultilinearCoefficientModel

end

end Invariance.Mossel
