import Invariance.Mossel.Multilinear.Basic

/-!
# Vector-valued multilinear polynomials

This file sets up `k`-dimensional multilinear polynomials through their coefficients, following
Section 3.3 of Mossel, "Gaussian bounds for noise correlation of functions" ("Vector valued
multi-linear polynomials"): variance, low-degree influence and the noise operator are summed or
applied over the `k` components. The main results are the vector form of Proposition 3.8,
`∑ᵢ Infᵢ^{≤ d}(Q) ≤ d Var(Q)`, and the estimate `∑ᵢ Infᵢ^{≤ d} √(Infᵢ^{≤ d}) ≤ √τ d Var(Q)` when
all low-degree influences are at most `τ`, used in the proof of the invariance principle
(Theorem 4.1).
-/

namespace Invariance.Mossel

open scoped BigOperators

noncomputable section

namespace MultilinearCoefficientModel

variable {n m : ℕ} (Q : MultilinearCoefficientModel n m)

theorem variance_nonneg :
    0 ≤ Q.variance := by
  unfold variance
  exact Finset.sum_nonneg fun σ _hσ => by
    by_cases hzero : σ = zeroMultiIndex n m
    · simp [hzero]
    · simp [hzero, Q.coeffSq_nonneg σ]

theorem lowDegreeInfluence_nonneg (d : ℕ) (i : Fin n) :
    0 ≤ Q.lowDegreeInfluence d i := by
  unfold lowDegreeInfluence
  exact Finset.sum_nonneg fun σ _hσ => by
    by_cases hterm : Q.degree σ ≤ d ∧ σ i ≠ 0
    · simp [hterm, Q.coeffSq_nonneg σ]
    · simp [hterm]

end MultilinearCoefficientModel

/-- A `k`-dimensional multilinear polynomial, represented by its coordinates. -/
structure VectorMultilinearCoefficientModel (n m k : ℕ) where
  coord : Fin k → MultilinearCoefficientModel n m

namespace VectorMultilinearCoefficientModel

variable {n m k : ℕ} (Q : VectorMultilinearCoefficientModel n m k)

/-- Vector-valued variance is the sum of coordinate variances. -/
def variance : ℝ :=
  ∑ j : Fin k, (Q.coord j).variance

/-- Vector-valued low-degree influence is the sum of coordinate influences. -/
def lowDegreeInfluence (d : ℕ) (i : Fin n) : ℝ :=
  ∑ j : Fin k, (Q.coord j).lowDegreeInfluence d i

/-- The Bonami–Beckner noise operator `T_ρ`, applied to each component. -/
def noise (ρ : ℝ) : VectorMultilinearCoefficientModel n m k where
  coord j := (Q.coord j).noise ρ

theorem variance_nonneg :
    0 ≤ Q.variance := by
  unfold variance
  exact Finset.sum_nonneg fun j _hj => (Q.coord j).variance_nonneg

theorem lowDegreeInfluence_nonneg (d : ℕ) (i : Fin n) :
    0 ≤ Q.lowDegreeInfluence d i := by
  unfold lowDegreeInfluence
  exact Finset.sum_nonneg fun j _hj =>
    (Q.coord j).lowDegreeInfluence_nonneg d i

theorem variance_noise_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    (Q.noise ρ).variance ≤ Q.variance := by
  unfold variance noise
  exact Finset.sum_le_sum fun j _hj =>
    (Q.coord j).variance_noise_le hρ0 hρ1

theorem lowDegreeInfluence_noise_le
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (d : ℕ) (i : Fin n) :
    (Q.noise ρ).lowDegreeInfluence d i ≤ Q.lowDegreeInfluence d i := by
  unfold lowDegreeInfluence noise
  exact Finset.sum_le_sum fun j _hj =>
    (Q.coord j).lowDegreeInfluence_noise_le hρ0 hρ1 d i

theorem sum_lowDegreeInfluence_noise_le
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (d : ℕ) :
    (∑ i : Fin n, (Q.noise ρ).lowDegreeInfluence d i)
      ≤ ∑ i : Fin n, Q.lowDegreeInfluence d i := by
  exact Finset.sum_le_sum fun i _hi =>
    Q.lowDegreeInfluence_noise_le hρ0 hρ1 d i

/--
Vector-valued form of Mossel's Proposition 3.8.

Summing low-degree influences over coordinates and vector components counts
each nonconstant coefficient at most `d` times.
-/
theorem sum_lowDegreeInfluence_le_degree_mul_variance (d : ℕ) :
    (∑ i : Fin n, Q.lowDegreeInfluence d i)
      ≤ (d : ℝ) * Q.variance := by
  unfold lowDegreeInfluence variance
  calc
    (∑ i : Fin n, ∑ j : Fin k, (Q.coord j).lowDegreeInfluence d i)
        =
      ∑ j : Fin k, ∑ i : Fin n, (Q.coord j).lowDegreeInfluence d i := by
        rw [Finset.sum_comm]
    _ ≤ ∑ j : Fin k, (d : ℝ) * (Q.coord j).variance := by
        exact Finset.sum_le_sum fun j _hj =>
          (Q.coord j).sum_lowDegreeInfluence_le_degree_mul_variance d
    _ = (d : ℝ) * ∑ j : Fin k, (Q.coord j).variance := by
        rw [Finset.mul_sum]

theorem sum_mul_sqrt_le_sqrt_bound_mul_sum
    {ι : Type*} [Fintype ι] {a : ι → ℝ} {τ : ℝ}
    (ha_nonneg : ∀ i : ι, 0 ≤ a i)
    (ha_le : ∀ i : ι, a i ≤ τ) :
    (∑ i : ι, a i * Real.sqrt (a i))
      ≤ Real.sqrt τ * ∑ i : ι, a i := by
  have hpoint :
      ∀ i : ι, a i * Real.sqrt (a i) ≤ a i * Real.sqrt τ := by
    intro i
    exact mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (ha_le i)) (ha_nonneg i)
  calc
    (∑ i : ι, a i * Real.sqrt (a i))
        ≤ ∑ i : ι, a i * Real.sqrt τ := by
        exact Finset.sum_le_sum fun i _hi => hpoint i
    _ = (∑ i : ι, a i) * Real.sqrt τ := by
        rw [Finset.sum_mul]
    _ = Real.sqrt τ * ∑ i : ι, a i := by
        ring

/--
The summation step after the one-coordinate Lindeberg bound in the proof of Theorem 4.1: if all
degree-`≤ d` influences are at most `τ`, then
`∑ᵢ Infᵢ^{≤ d}(Q) √(Infᵢ^{≤ d}(Q)) ≤ √τ · d · Var(Q)`.
-/
theorem sum_lowDegreeInfluence_mul_sqrt_le_sqrt_tau_mul_degree_mul_variance
    {τ : ℝ} (d : ℕ)
    (hsmall : ∀ i : Fin n, Q.lowDegreeInfluence d i ≤ τ) :
    (∑ i : Fin n,
        Q.lowDegreeInfluence d i * Real.sqrt (Q.lowDegreeInfluence d i))
      ≤ Real.sqrt τ * ((d : ℝ) * Q.variance) := by
  have hsqrt_sum :
      (∑ i : Fin n,
          Q.lowDegreeInfluence d i * Real.sqrt (Q.lowDegreeInfluence d i))
        ≤ Real.sqrt τ * ∑ i : Fin n, Q.lowDegreeInfluence d i :=
    sum_mul_sqrt_le_sqrt_bound_mul_sum
      (a := fun i : Fin n => Q.lowDegreeInfluence d i)
      (fun i => Q.lowDegreeInfluence_nonneg d i) hsmall
  have hsum :
      (∑ i : Fin n, Q.lowDegreeInfluence d i)
        ≤ (d : ℝ) * Q.variance :=
    Q.sum_lowDegreeInfluence_le_degree_mul_variance d
  exact hsqrt_sum.trans
    (mul_le_mul_of_nonneg_left hsum (Real.sqrt_nonneg τ))

/--
The case `Var(Q) ≤ 1` of
`sum_lowDegreeInfluence_mul_sqrt_le_sqrt_tau_mul_degree_mul_variance`: the sum is at most `d √τ`,
as in the final summation of the proof of Theorem 4.1.
-/
theorem sum_lowDegreeInfluence_mul_sqrt_le_degree_mul_sqrt_tau_of_variance_le_one
    {τ : ℝ} (d : ℕ)
    (hsmall : ∀ i : Fin n, Q.lowDegreeInfluence d i ≤ τ)
    (hvar : Q.variance ≤ 1) :
    (∑ i : Fin n,
        Q.lowDegreeInfluence d i * Real.sqrt (Q.lowDegreeInfluence d i))
      ≤ (d : ℝ) * Real.sqrt τ := by
  have hbase :=
    Q.sum_lowDegreeInfluence_mul_sqrt_le_sqrt_tau_mul_degree_mul_variance
      d hsmall
  have hdvar : (d : ℝ) * Q.variance ≤ (d : ℝ) * 1 := by
    exact mul_le_mul_of_nonneg_left hvar (Nat.cast_nonneg d)
  calc
    (∑ i : Fin n,
        Q.lowDegreeInfluence d i * Real.sqrt (Q.lowDegreeInfluence d i))
        ≤ Real.sqrt τ * ((d : ℝ) * Q.variance) := hbase
    _ ≤ Real.sqrt τ * ((d : ℝ) * 1) :=
        mul_le_mul_of_nonneg_left hdvar (Real.sqrt_nonneg τ)
    _ = (d : ℝ) * Real.sqrt τ := by
        ring

end VectorMultilinearCoefficientModel

end

end Invariance.Mossel
