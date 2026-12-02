import Invariance.Mossel.Multilinear.DegreeSupport

/-!
# Influences of bounded-degree polynomials

Theorem 4.1 of Mossel, "Gaussian bounds for noise correlation of functions" (the invariance
principle), is stated for a degree-`d` vector polynomial with small coordinate influences, while
the counting theorem `sum_lowDegreeInfluence_le_degree_mul_variance` concerns degree-`≤ d`
influences. This file defines the influence `Infᵢ(Q)` of a coordinate and shows that for a
polynomial with no coefficients above degree `d` it equals the degree-`≤ d` influence. The last
theorem is the estimate `∑ᵢ Infᵢ(Q) √(Infᵢ(Q)) ≤ √τ · d · Var(Q)` for a degree-`≤ d` vector
polynomial with all influences at most `τ`, used in the Lindeberg replacement argument.
-/

namespace Invariance.Mossel

open scoped BigOperators

noncomputable section

namespace MultilinearCoefficientModel

variable {n m : ℕ} (Q : MultilinearCoefficientModel n m)

/-- The influence of coordinate `i`: the sum of the squared coefficients of the monomials that
are nonconstant in coordinate `i`. -/
def influence (i : Fin n) : ℝ :=
  ∑ σ : MultiIndex n m, if σ i ≠ 0 then Q.coeffSq σ else 0

theorem influence_nonneg (i : Fin n) :
    0 ≤ Q.influence i := by
  unfold influence
  exact Finset.sum_nonneg fun σ _hσ => by
    by_cases hi : σ i ≠ 0
    · simp [hi, Q.coeffSq_nonneg σ]
    · simp [hi]

theorem lowDegreeInfluence_le_influence (d : ℕ) (i : Fin n) :
    Q.lowDegreeInfluence d i ≤ Q.influence i := by
  unfold lowDegreeInfluence influence
  exact Finset.sum_le_sum fun σ _hσ => by
    by_cases hdeg : Q.degree σ ≤ d
    · by_cases hi : σ i ≠ 0
      · simp [hdeg, hi]
      · simp [hi]
    · by_cases hi : σ i ≠ 0
      · simp [hdeg, hi, Q.coeffSq_nonneg σ]
      · simp [hdeg, hi]

theorem influence_lowDegreePart_eq (d : ℕ) (i : Fin n) :
    (Q.lowDegreePart d).influence i = Q.lowDegreeInfluence d i := by
  unfold influence lowDegreeInfluence
  refine Finset.sum_congr rfl ?_
  intro σ _hσ
  by_cases hdeg : Q.degree σ ≤ d
  · by_cases hi : σ i ≠ 0
    · simp [hdeg, hi, Q.coeffSq_lowDegreePart]
    · simp [hi]
  · by_cases hi : σ i ≠ 0
    · simp [hdeg, hi, Q.coeffSq_lowDegreePart]
    · simp [hdeg, hi]

theorem influence_eq_lowDegreeInfluence_of_supportedDegreeLE
    {d : ℕ} (hsupp : Q.supportedDegreeLE d) (i : Fin n) :
    Q.influence i = Q.lowDegreeInfluence d i := by
  unfold influence lowDegreeInfluence
  refine Finset.sum_congr rfl ?_
  intro σ _hσ
  by_cases hdeg : Q.degree σ ≤ d
  · by_cases hi : σ i ≠ 0
    · simp [hdeg, hi]
    · simp [hi]
  · have hhigh : d < Q.degree σ := Nat.lt_of_not_ge hdeg
    have hcoeff : Q.coeff σ = 0 := hsupp σ hhigh
    by_cases hi : σ i ≠ 0
    · simp [hdeg, hi, coeffSq, hcoeff]
    · simp [hdeg, hi]

end MultilinearCoefficientModel

namespace VectorMultilinearCoefficientModel

variable {n m k : ℕ} (Q : VectorMultilinearCoefficientModel n m k)

/-- The influence of coordinate `i` on a vector polynomial: the sum over its components of their
influences. -/
def influence (i : Fin n) : ℝ :=
  ∑ j : Fin k, (Q.coord j).influence i

theorem influence_nonneg (i : Fin n) :
    0 ≤ Q.influence i := by
  unfold influence
  exact Finset.sum_nonneg fun j _hj => (Q.coord j).influence_nonneg i

theorem lowDegreeInfluence_le_influence (d : ℕ) (i : Fin n) :
    Q.lowDegreeInfluence d i ≤ Q.influence i := by
  unfold lowDegreeInfluence influence
  exact Finset.sum_le_sum fun j _hj =>
    (Q.coord j).lowDegreeInfluence_le_influence d i

theorem influence_lowDegreePart_eq (d : ℕ) (i : Fin n) :
    (Q.lowDegreePart d).influence i = Q.lowDegreeInfluence d i := by
  unfold influence lowDegreeInfluence lowDegreePart
  refine Finset.sum_congr rfl ?_
  intro j _hj
  exact (Q.coord j).influence_lowDegreePart_eq d i

theorem influence_eq_lowDegreeInfluence_of_supportedDegreeLE
    {d : ℕ} (hsupp : Q.supportedDegreeLE d) (i : Fin n) :
    Q.influence i = Q.lowDegreeInfluence d i := by
  unfold influence lowDegreeInfluence
  refine Finset.sum_congr rfl ?_
  intro j _hj
  exact (Q.coord j).influence_eq_lowDegreeInfluence_of_supportedDegreeLE (hsupp j) i

/-- If `Q` has degree at most `d` and every influence of `Q` is at most `τ`, then
`∑ᵢ Infᵢ(Q) √(Infᵢ(Q)) ≤ √τ · d · Var(Q)`. -/
theorem sum_influence_mul_sqrt_le_sqrt_tau_mul_degree_mul_variance
    {τ : ℝ} {d : ℕ}
    (hsupp : Q.supportedDegreeLE d)
    (hsmall : ∀ i : Fin n, Q.influence i ≤ τ) :
    (∑ i : Fin n, Q.influence i * Real.sqrt (Q.influence i))
      ≤ Real.sqrt τ * ((d : ℝ) * Q.variance) := by
  have hsmall_low :
      ∀ i : Fin n, Q.lowDegreeInfluence d i ≤ τ := by
    intro i
    rw [← Q.influence_eq_lowDegreeInfluence_of_supportedDegreeLE hsupp i]
    exact hsmall i
  have hbase :=
    Q.sum_lowDegreeInfluence_mul_sqrt_le_sqrt_tau_mul_degree_mul_variance d hsmall_low
  have hsum :
      (∑ i : Fin n, Q.influence i * Real.sqrt (Q.influence i))
        =
      ∑ i : Fin n,
        Q.lowDegreeInfluence d i * Real.sqrt (Q.lowDegreeInfluence d i) := by
    refine Finset.sum_congr rfl ?_
    intro i _hi
    rw [Q.influence_eq_lowDegreeInfluence_of_supportedDegreeLE hsupp i]
  rw [hsum]
  exact hbase

end VectorMultilinearCoefficientModel

end

end Invariance.Mossel
