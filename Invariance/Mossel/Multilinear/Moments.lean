import Invariance.Mossel.Multilinear.Influence

/-!
# Coefficient identities for moments and influences

This file proves the coefficient identities of Proposition 3.6 of Mossel, "Gaussian bounds for
noise correlation of functions", and of its vector-valued counterpart Proposition 3.11: the mean
is the constant coefficient, `E[Q²] = E[Q]² + Var[Q]`, the variance is the sum of the squared
coefficients of positive degree, and the influence equals the degree-`≤ n` influence. In the
paper these follow from orthonormality of the ensembles; here they are identities between finite
sums over multi-indices.
-/

namespace Invariance.Mossel

open scoped BigOperators

noncomputable section

namespace MultilinearCoefficientModel

variable {n m : ℕ} (Q : MultilinearCoefficientModel n m)

/-- The coefficient of the constant monomial, corresponding to `E[Q]`. -/
def meanCoeff : ℝ :=
  Q.coeff (zeroMultiIndex n m)

/-- The sum of all squared coefficients, corresponding to `E[Q^2]`. -/
def secondMomentCoeff : ℝ :=
  ∑ σ : MultiIndex n m, Q.coeffSq σ

theorem degree_pos_iff_ne_zeroMultiIndex (σ : MultiIndex n m) :
    0 < Q.degree σ ↔ σ ≠ zeroMultiIndex n m := by
  constructor
  · intro hpos hzero
    rw [hzero, Q.degree_zeroMultiIndex] at hpos
    exact Nat.not_lt_zero 0 hpos
  · intro hne
    have hcoord : ∃ i : Fin n, σ i ≠ 0 := by
      by_contra hnone
      apply hne
      funext i
      exact not_not.mp (not_exists.mp hnone i)
    rcases hcoord with ⟨i, hi⟩
    exact Finset.card_pos.mpr ⟨i, by simpa [support] using hi⟩

/--
Variance formula from Mossel's Proposition 3.6:
the variance is the sum of squared coefficients with positive degree.
-/
theorem variance_eq_sum_degree_pos_coeffSq :
    Q.variance =
      ∑ σ : MultiIndex n m, if 0 < Q.degree σ then Q.coeffSq σ else 0 := by
  unfold variance
  refine Finset.sum_congr rfl ?_
  intro σ _hσ
  by_cases hpos : 0 < Q.degree σ
  · have hne : σ ≠ zeroMultiIndex n m :=
      (Q.degree_pos_iff_ne_zeroMultiIndex σ).mp hpos
    simp [hpos, hne]
  · have hzero : σ = zeroMultiIndex n m := by
      by_contra hne
      exact hpos ((Q.degree_pos_iff_ne_zeroMultiIndex σ).mpr hne)
    subst σ
    simp [Q.degree_zeroMultiIndex]

/--
Second-moment identity from Proposition 3.6: `E[Q²] = c₀² + Var[Q]`, where `c₀` is the constant
coefficient.
-/
theorem secondMomentCoeff_eq_meanCoeff_sq_add_variance :
    Q.secondMomentCoeff = Q.meanCoeff ^ (2 : ℕ) + Q.variance := by
  classical
  have hsplit :
      Q.secondMomentCoeff =
        (∑ σ ∈ (Finset.univ.erase (zeroMultiIndex n m)),
            Q.coeff σ ^ (2 : ℕ)) +
          Q.coeff (zeroMultiIndex n m) ^ (2 : ℕ) := by
    unfold secondMomentCoeff coeffSq
    exact
      (Finset.sum_erase_add
        (s := (Finset.univ : Finset (MultiIndex n m)))
        (a := zeroMultiIndex n m)
        (f := fun σ : MultiIndex n m => Q.coeff σ ^ (2 : ℕ))
        (Finset.mem_univ _)).symm
  have hvar :
      Q.variance =
        ∑ σ ∈ (Finset.univ.erase (zeroMultiIndex n m)),
          Q.coeff σ ^ (2 : ℕ) := by
    unfold variance coeffSq
    calc
      (∑ σ : MultiIndex n m,
          if σ = zeroMultiIndex n m then 0 else Q.coeff σ ^ (2 : ℕ))
          =
        ∑ σ : MultiIndex n m,
          if σ ≠ zeroMultiIndex n m then Q.coeff σ ^ (2 : ℕ) else 0 := by
          refine Finset.sum_congr rfl ?_
          intro σ _hσ
          by_cases hzero : σ = zeroMultiIndex n m
          · simp [hzero]
          · simp [hzero]
      _ =
        ∑ σ ∈
          (Finset.univ.filter fun σ : MultiIndex n m => σ ≠ zeroMultiIndex n m),
          Q.coeff σ ^ (2 : ℕ) := by
          exact
            (Finset.sum_filter
              (s := (Finset.univ : Finset (MultiIndex n m)))
              (p := fun σ : MultiIndex n m => σ ≠ zeroMultiIndex n m)
              (f := fun σ : MultiIndex n m => Q.coeff σ ^ (2 : ℕ))).symm
      _ =
        ∑ σ ∈ (Finset.univ.erase (zeroMultiIndex n m)),
          Q.coeff σ ^ (2 : ℕ) := by
          congr 1
          ext σ
          simp
  rw [hsplit, hvar]
  unfold meanCoeff
  ring

/--
Influence formula from Proposition 3.6: since every monomial has degree at most `n`, the
degree-`≤ n` influence equals the influence.
-/
theorem lowDegreeInfluence_top_eq_influence (i : Fin n) :
    Q.lowDegreeInfluence n i = Q.influence i := by
  unfold lowDegreeInfluence influence
  refine Finset.sum_congr rfl ?_
  intro σ _hσ
  have hdeg : Q.degree σ ≤ n := by
    unfold degree
    simpa using (Finset.card_le_univ (Q.support σ))
  by_cases hi : σ i ≠ 0
  · simp [hdeg, hi]
  · simp [hi]

end MultilinearCoefficientModel

namespace VectorMultilinearCoefficientModel

variable {n m k : ℕ} (Q : VectorMultilinearCoefficientModel n m k)

/-- Coordinatewise constant coefficients, corresponding to the vector mean. -/
def meanCoeff (j : Fin k) : ℝ :=
  (Q.coord j).meanCoeff

/-- Sum of all squared coefficients over all output coordinates. -/
def secondMomentCoeff : ℝ :=
  ∑ j : Fin k, (Q.coord j).secondMomentCoeff

/-- Squared Euclidean norm of the vector of constant coefficients. -/
def meanCoeffSq : ℝ :=
  ∑ j : Fin k, Q.meanCoeff j ^ (2 : ℕ)

/--
Vector second-moment identity from Proposition 3.11: `‖Q‖₂² = ‖E Q‖₂² + Var[Q]`.
-/
theorem secondMomentCoeff_eq_meanCoeffSq_add_variance :
    Q.secondMomentCoeff = Q.meanCoeffSq + Q.variance := by
  unfold secondMomentCoeff meanCoeffSq meanCoeff variance
  calc
    (∑ j : Fin k, (Q.coord j).secondMomentCoeff)
        =
      ∑ j : Fin k,
        ((Q.coord j).meanCoeff ^ (2 : ℕ) + (Q.coord j).variance) := by
        refine Finset.sum_congr rfl ?_
        intro j _hj
        exact (Q.coord j).secondMomentCoeff_eq_meanCoeff_sq_add_variance
    _ =
      (∑ j : Fin k, (Q.coord j).meanCoeff ^ (2 : ℕ)) +
        ∑ j : Fin k, (Q.coord j).variance := by
        rw [Finset.sum_add_distrib]

/--
Vector variance formula from Mossel's Proposition 3.11:
sum the nonconstant squared coefficients in each output coordinate.
-/
theorem variance_eq_sum_degree_pos_coeffSq :
    Q.variance =
      ∑ j : Fin k, ∑ σ : MultiIndex n m,
        if 0 < (Q.coord j).degree σ then (Q.coord j).coeffSq σ else 0 := by
  unfold variance
  refine Finset.sum_congr rfl ?_
  intro j _hj
  exact (Q.coord j).variance_eq_sum_degree_pos_coeffSq

/--
Vector influence formula from Proposition 3.11: the degree-`≤ n` influence equals the
influence.
-/
theorem lowDegreeInfluence_top_eq_influence (i : Fin n) :
    Q.lowDegreeInfluence n i = Q.influence i := by
  unfold lowDegreeInfluence influence
  refine Finset.sum_congr rfl ?_
  intro j _hj
  exact (Q.coord j).lowDegreeInfluence_top_eq_influence i

end VectorMultilinearCoefficientModel

end

end Invariance.Mossel
