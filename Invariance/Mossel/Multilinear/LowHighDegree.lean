import Invariance.Mossel.Multilinear.Tail

/-!
# Low-degree and high-degree parts of a multilinear polynomial

This file defines the parts `Q^{≤ d}` and `Q^{> d}` of a multilinear polynomial (scalar and
vector-valued) used in Mossel, "Gaussian bounds for noise correlation of functions". It proves
the coefficient decomposition `Q = Q^{≤ d} + Q^{> d}`, that the variances of the two parts are
the degree-filtered variances `lowDegreeVariance` and `highDegreeVariance` of
`Invariance.Mossel.Multilinear.Tail`, and that both parts commute with the noise operator.
-/

namespace Invariance.Mossel

open scoped BigOperators

noncomputable section

namespace MultilinearCoefficientModel

variable {n m : ℕ} (Q : MultilinearCoefficientModel n m)

/-- Field extensionality for coefficient models. -/
theorem ext_coeff {P R : MultilinearCoefficientModel n m}
    (h : ∀ σ : MultiIndex n m, P.coeff σ = R.coeff σ) :
    P = R := by
  cases P with
  | mk p =>
  cases R with
  | mk r =>
  congr
  funext σ
  exact h σ

/-- The degree-at-most-`d` truncation `Q^{≤ d}`. -/
def lowDegreePart (d : ℕ) : MultilinearCoefficientModel n m where
  coeff σ := if Q.degree σ ≤ d then Q.coeff σ else 0

/-- The degree-strictly-larger-than-`d` truncation `Q^{> d}`. -/
def highDegreePart (d : ℕ) : MultilinearCoefficientModel n m where
  coeff σ := if d < Q.degree σ then Q.coeff σ else 0

@[simp] theorem lowDegreePart_coeff (d : ℕ) (σ : MultiIndex n m) :
    (Q.lowDegreePart d).coeff σ =
      if Q.degree σ ≤ d then Q.coeff σ else 0 := rfl

@[simp] theorem highDegreePart_coeff (d : ℕ) (σ : MultiIndex n m) :
    (Q.highDegreePart d).coeff σ =
      if d < Q.degree σ then Q.coeff σ else 0 := rfl

@[simp] theorem degree_lowDegreePart (d : ℕ) (σ : MultiIndex n m) :
    (Q.lowDegreePart d).degree σ = Q.degree σ := rfl

@[simp] theorem degree_highDegreePart (d : ℕ) (σ : MultiIndex n m) :
    (Q.highDegreePart d).degree σ = Q.degree σ := rfl

/-- Coefficientwise decomposition `Q = Q^{≤d} + Q^{>d}`. -/
theorem coeff_eq_lowDegreePart_add_highDegreePart (d : ℕ) (σ : MultiIndex n m) :
    Q.coeff σ = (Q.lowDegreePart d).coeff σ + (Q.highDegreePart d).coeff σ := by
  by_cases hle : Q.degree σ ≤ d
  · have hnot_high : ¬ d < Q.degree σ := not_lt.mpr hle
    simp [lowDegreePart, highDegreePart, hle, hnot_high]
  · have hhigh : d < Q.degree σ := Nat.lt_of_not_ge hle
    simp [lowDegreePart, highDegreePart, hle, hhigh]

theorem variance_lowDegreePart_eq (d : ℕ) :
    (Q.lowDegreePart d).variance = Q.lowDegreeVariance d := by
  unfold variance lowDegreeVariance coeffSq lowDegreePart
  refine Finset.sum_congr rfl ?_
  intro σ _hσ
  by_cases hzero : σ = zeroMultiIndex n m
  · simp [hzero]
  · by_cases hdeg : Q.degree σ ≤ d
    · simp [hzero, hdeg]
    · simp [hzero, hdeg]

theorem variance_highDegreePart_eq (d : ℕ) :
    (Q.highDegreePart d).variance = Q.highDegreeVariance d := by
  unfold variance highDegreeVariance coeffSq highDegreePart
  refine Finset.sum_congr rfl ?_
  intro σ _hσ
  by_cases hzero : σ = zeroMultiIndex n m
  · subst σ
    simp [Q.degree_zeroMultiIndex]
  · by_cases hdeg : d < Q.degree σ
    · simp [hzero, hdeg]
    · simp [hzero, hdeg]

/-- Taking the degree-`≤ d` part commutes with the Bonami–Beckner noise operator. -/
@[simp] theorem lowDegreePart_noise (d : ℕ) (θ : ℝ) :
    (Q.noise θ).lowDegreePart d = (Q.lowDegreePart d).noise θ := by
  apply ext_coeff
  intro σ
  simp [lowDegreePart, noise, degree, support]

/-- Taking the degree-`> d` part commutes with the Bonami–Beckner noise operator. -/
@[simp] theorem highDegreePart_noise (d : ℕ) (θ : ℝ) :
    (Q.noise θ).highDegreePart d = (Q.highDegreePart d).noise θ := by
  apply ext_coeff
  intro σ
  simp [highDegreePart, noise, degree, support]

end MultilinearCoefficientModel

namespace VectorMultilinearCoefficientModel

variable {n m k : ℕ} (Q : VectorMultilinearCoefficientModel n m k)

/-- Field extensionality for vector coefficient models. -/
theorem ext_coord {P R : VectorMultilinearCoefficientModel n m k}
    (h : ∀ j : Fin k, P.coord j = R.coord j) :
    P = R := by
  cases P with
  | mk p =>
  cases R with
  | mk r =>
  congr
  funext j
  exact h j

/-- Coordinatewise low-degree truncation of a vector multilinear model. -/
def lowDegreePart (d : ℕ) : VectorMultilinearCoefficientModel n m k where
  coord j := (Q.coord j).lowDegreePart d

/-- Coordinatewise high-degree truncation of a vector multilinear model. -/
def highDegreePart (d : ℕ) : VectorMultilinearCoefficientModel n m k where
  coord j := (Q.coord j).highDegreePart d

@[simp] theorem lowDegreePart_coord (d : ℕ) (j : Fin k) :
    (Q.lowDegreePart d).coord j = (Q.coord j).lowDegreePart d := rfl

@[simp] theorem highDegreePart_coord (d : ℕ) (j : Fin k) :
    (Q.highDegreePart d).coord j = (Q.coord j).highDegreePart d := rfl

theorem variance_lowDegreePart_eq (d : ℕ) :
    (Q.lowDegreePart d).variance = Q.lowDegreeVariance d := by
  unfold variance lowDegreeVariance lowDegreePart
  refine Finset.sum_congr rfl ?_
  intro j _hj
  exact (Q.coord j).variance_lowDegreePart_eq d

theorem variance_highDegreePart_eq (d : ℕ) :
    (Q.highDegreePart d).variance = Q.highDegreeVariance d := by
  unfold variance highDegreeVariance highDegreePart
  refine Finset.sum_congr rfl ?_
  intro j _hj
  exact (Q.coord j).variance_highDegreePart_eq d

@[simp] theorem lowDegreePart_noise (d : ℕ) (θ : ℝ) :
    (Q.noise θ).lowDegreePart d = (Q.lowDegreePart d).noise θ := by
  apply ext_coord
  intro j
  apply MultilinearCoefficientModel.ext_coeff
  intro σ
  simp [lowDegreePart, noise]

@[simp] theorem highDegreePart_noise (d : ℕ) (θ : ℝ) :
    (Q.noise θ).highDegreePart d = (Q.highDegreePart d).noise θ := by
  apply ext_coord
  intro j
  apply MultilinearCoefficientModel.ext_coeff
  intro σ
  simp [highDegreePart, noise]

end VectorMultilinearCoefficientModel

end

end Invariance.Mossel
