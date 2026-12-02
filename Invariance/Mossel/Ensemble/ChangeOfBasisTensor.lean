import Invariance.Mossel.Ensemble.ChangeOfBasis

/-!
# Tensor products of constant-preserving orthogonal coordinate changes

The singular-value-decomposition (SVD) step in the proof of Theorem 6.3 of Mossel, "Gaussian
bounds for noise correlation of functions", changes each one-coordinate orthonormal basis by a
constant-preserving orthogonal matrix. This file proves the tensor-product coefficient algebra
of that change.

The tensor matrix is block diagonal with respect to the zero/nonzero support pattern of a
multi-index: constant coordinates stay constant, and nonconstant coordinates stay nonconstant.
It is also orthogonal, by coordinatewise column orthonormality. Together these facts show that
the variance and the low-degree influences are unchanged (`variance_orthogonalChange`,
`lowDegreeInfluence_orthogonalChange`).
-/

namespace Invariance.Mossel

open scoped BigOperators

noncomputable section

namespace MultilinearCoefficientModel

variable {n m : ℕ}

/-- Two multi-indices have the same zero/nonzero coordinate pattern. -/
def sameZeroPattern (σ τ : MultiIndex n m) : Prop :=
  ∀ i : Fin n, (σ i = 0 ↔ τ i = 0)

/-- Tensor-product coefficient of a coordinatewise orthogonal basis change. -/
def tensorChangeCoeff
    (U : Fin n → ConstantPreservingOrthogonalMatrix m)
    (σ τ : MultiIndex n m) : ℝ :=
  ∏ i : Fin n, (U i).coeff (σ i) (τ i)

theorem tensorChangeCoeff_eq_zero_of_left_zero_right_nonzero
    (U : Fin n → ConstantPreservingOrthogonalMatrix m)
    {σ τ : MultiIndex n m} {i : Fin n}
    (hσ : σ i = 0) (hτ : τ i ≠ 0) :
    tensorChangeCoeff U σ τ = 0 := by
  unfold tensorChangeCoeff
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rw [hσ]
  exact (U i).coeff_zero_ne hτ

theorem tensorChangeCoeff_eq_zero_of_left_nonzero_right_zero
    (U : Fin n → ConstantPreservingOrthogonalMatrix m)
    {σ τ : MultiIndex n m} {i : Fin n}
    (hσ : σ i ≠ 0) (hτ : τ i = 0) :
    tensorChangeCoeff U σ τ = 0 := by
  unfold tensorChangeCoeff
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rw [hτ]
  exact (U i).coeff_ne_zero_zero hσ

theorem sameZeroPattern_of_tensorChangeCoeff_ne_zero
    (U : Fin n → ConstantPreservingOrthogonalMatrix m)
    {σ τ : MultiIndex n m}
    (h : tensorChangeCoeff U σ τ ≠ 0) :
    sameZeroPattern σ τ := by
  intro i
  constructor
  · intro hσ
    by_contra hτ
    exact h (tensorChangeCoeff_eq_zero_of_left_zero_right_nonzero
      U hσ hτ)
  · intro hτ
    by_contra hσ
    exact h (tensorChangeCoeff_eq_zero_of_left_nonzero_right_zero
      U hσ hτ)

theorem support_eq_of_sameZeroPattern
    (Q : MultilinearCoefficientModel n m)
    {σ τ : MultiIndex n m}
    (h : sameZeroPattern σ τ) :
    Q.support σ = Q.support τ := by
  ext i
  simp [support, h i]

theorem degree_eq_of_sameZeroPattern
    (Q : MultilinearCoefficientModel n m)
    {σ τ : MultiIndex n m}
    (h : sameZeroPattern σ τ) :
    Q.degree σ = Q.degree τ := by
  unfold degree
  rw [Q.support_eq_of_sameZeroPattern h]

theorem degree_eq_of_tensorChangeCoeff_ne_zero
    (Q : MultilinearCoefficientModel n m)
    (U : Fin n → ConstantPreservingOrthogonalMatrix m)
    {σ τ : MultiIndex n m}
    (h : tensorChangeCoeff U σ τ ≠ 0) :
    Q.degree σ = Q.degree τ :=
  Q.degree_eq_of_sameZeroPattern
    (sameZeroPattern_of_tensorChangeCoeff_ne_zero U h)

/-- The degree-`≤ d` coefficient block where coordinate `i` is active. -/
def lowDegreeActive
    (Q : MultilinearCoefficientModel n m)
    (d : ℕ) (i : Fin n) (σ : MultiIndex n m) : Prop :=
  Q.degree σ ≤ d ∧ σ i ≠ 0

instance lowDegreeActiveDecidable
    (Q : MultilinearCoefficientModel n m)
    (d : ℕ) (i : Fin n) :
    DecidablePred (lowDegreeActive Q d i) := by
  intro σ
  unfold lowDegreeActive
  infer_instance

theorem lowDegreeActive_iff_of_sameZeroPattern
    (Q : MultilinearCoefficientModel n m)
    {d : ℕ} {i : Fin n} {σ τ : MultiIndex n m}
    (h : sameZeroPattern σ τ) :
    lowDegreeActive Q d i σ ↔ lowDegreeActive Q d i τ := by
  have hdeg : Q.degree σ = Q.degree τ :=
    Q.degree_eq_of_sameZeroPattern h
  have hcoord : σ i ≠ 0 ↔ τ i ≠ 0 := by
    constructor
    · intro hσ hτ0
      exact hσ ((h i).mpr hτ0)
    · intro hτ hσ0
      exact hτ ((h i).mp hσ0)
  unfold lowDegreeActive
  rw [hdeg, hcoord]

theorem tensorChangeCoeff_eq_zero_of_lowDegreeActive_mismatch
    (Q : MultilinearCoefficientModel n m)
    (U : Fin n → ConstantPreservingOrthogonalMatrix m)
    {d : ℕ} {i : Fin n} {σ τ : MultiIndex n m}
    (hσ : lowDegreeActive Q d i σ)
    (hτ : ¬ lowDegreeActive Q d i τ) :
    tensorChangeCoeff U σ τ = 0 := by
  by_contra hne
  have hpat := sameZeroPattern_of_tensorChangeCoeff_ne_zero U hne
  exact hτ ((Q.lowDegreeActive_iff_of_sameZeroPattern hpat).mp hσ)

theorem tensorChangeCoeff_eq_zero_of_lowDegreeActive_mismatch_left
    (Q : MultilinearCoefficientModel n m)
    (U : Fin n → ConstantPreservingOrthogonalMatrix m)
    {d : ℕ} {i : Fin n} {σ τ : MultiIndex n m}
    (hσ : ¬ lowDegreeActive Q d i σ)
    (hτ : lowDegreeActive Q d i τ) :
    tensorChangeCoeff U σ τ = 0 := by
  by_contra hne
  have hpat := sameZeroPattern_of_tensorChangeCoeff_ne_zero U hne
  exact hσ ((Q.lowDegreeActive_iff_of_sameZeroPattern hpat).mpr hτ)


/--
Column orthonormality of the tensor-product coefficient matrix.

This is the tensorized form of `ConstantPreservingOrthogonalMatrix.column_orthonormal`, from
which Parseval and the preservation of influences under coordinate basis changes follow.
-/
theorem tensorChangeCoeff_column_orthonormal
    (U : Fin n → ConstantPreservingOrthogonalMatrix m)
    (τ υ : MultiIndex n m) :
    (∑ σ : MultiIndex n m,
        tensorChangeCoeff U σ τ * tensorChangeCoeff U σ υ)
      =
    if τ = υ then 1 else 0 := by
  classical
  calc
    (∑ σ : MultiIndex n m,
        tensorChangeCoeff U σ τ * tensorChangeCoeff U σ υ)
        =
      ∑ σ : MultiIndex n m,
        ∏ i : Fin n,
          ((U i).coeff (σ i) (τ i) * (U i).coeff (σ i) (υ i)) := by
        refine Finset.sum_congr rfl ?_
        intro σ _hσ
        unfold tensorChangeCoeff
        rw [← Finset.prod_mul_distrib]
    _ =
      ∑ σ ∈ Fintype.piFinset
          (fun _i : Fin n => (Finset.univ : Finset (Fin (m + 1)))),
        ∏ i : Fin n,
          ((U i).coeff (σ i) (τ i) * (U i).coeff (σ i) (υ i)) := by
        simp
    _ =
      ∏ i : Fin n,
        ∑ a ∈ (Finset.univ : Finset (Fin (m + 1))),
          ((U i).coeff a (τ i) * (U i).coeff a (υ i)) := by
        rw [Finset.sum_prod_piFinset
          (s := (Finset.univ : Finset (Fin (m + 1))))
          (g := fun i a =>
            (U i).coeff a (τ i) * (U i).coeff a (υ i))]
    _ =
      ∏ i : Fin n, if τ i = υ i then 1 else 0 := by
        refine Finset.prod_congr rfl ?_
        intro i _hi
        simp [((U i).column_orthonormal (τ i) (υ i))]
    _ =
      if τ = υ then 1 else 0 := by
        by_cases hτυ : τ = υ
        · simp [hτυ]
        · have hdiff : ∃ i : Fin n, τ i ≠ υ i := by
            by_contra hnone
            apply hτυ
            funext i
            exact not_not.mp (not_exists.mp hnone i)
          rcases hdiff with ⟨i, hi⟩
          rw [ite_eq_right hτυ]
          exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem tensorChangeCoeff_zero_left
    (U : Fin n → ConstantPreservingOrthogonalMatrix m)
    (τ : MultiIndex n m) :
    tensorChangeCoeff U (zeroMultiIndex n m) τ =
      if τ = zeroMultiIndex n m then 1 else 0 := by
  classical
  calc
    tensorChangeCoeff U (zeroMultiIndex n m) τ
        =
      ∏ i : Fin n, if τ i = 0 then 1 else 0 := by
        unfold tensorChangeCoeff zeroMultiIndex
        refine Finset.prod_congr rfl ?_
        intro i _hi
        rw [(U i).zero_row]
    _ =
      if τ = zeroMultiIndex n m then 1 else 0 := by
        by_cases hτ : τ = zeroMultiIndex n m
        · simp [hτ, zeroMultiIndex]
        · have hdiff : ∃ i : Fin n, τ i ≠ 0 := by
            by_contra hnone
            apply hτ
            funext i
            exact not_not.mp (not_exists.mp hnone i)
          rcases hdiff with ⟨i, hi⟩
          rw [ite_eq_right hτ]
          exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/--
Column orthonormality restricted to one low-degree active block.  Since the
tensor basis change is block diagonal for the zero/nonzero support pattern,
orthogonality remains true after restricting to the block
`degree ≤ d ∧ coordinate i active`.
-/
theorem tensorChangeCoeff_lowDegreeActive_column_orthonormal
    (Q : MultilinearCoefficientModel n m)
    (U : Fin n → ConstantPreservingOrthogonalMatrix m)
    (d : ℕ) (i : Fin n) (τ υ : MultiIndex n m) :
    (∑ σ : MultiIndex n m,
        if lowDegreeActive Q d i σ then
          tensorChangeCoeff U σ τ * tensorChangeCoeff U σ υ
        else 0)
      =
    if lowDegreeActive Q d i τ ∧ τ = υ then 1 else 0 := by
  classical
  by_cases hτ : lowDegreeActive Q d i τ
  · by_cases hυ : lowDegreeActive Q d i υ
    · have hrestricted :
        (∑ σ : MultiIndex n m,
            if lowDegreeActive Q d i σ then
              tensorChangeCoeff U σ τ * tensorChangeCoeff U σ υ
            else 0)
          =
        ∑ σ : MultiIndex n m,
          tensorChangeCoeff U σ τ * tensorChangeCoeff U σ υ := by
        refine Finset.sum_congr rfl ?_
        intro σ _hσ
        by_cases hσ : lowDegreeActive Q d i σ
        · simp [hσ]
        · have hzero :
            tensorChangeCoeff U σ τ = 0 :=
              tensorChangeCoeff_eq_zero_of_lowDegreeActive_mismatch_left
                Q U hσ hτ
          simp [hσ, hzero]
      rw [hrestricted]
      rw [tensorChangeCoeff_column_orthonormal U τ υ]
      by_cases hτυ : τ = υ
      · subst υ
        simp [hτ]
      · simp [hτ, hτυ]
    · have hzero_sum :
        (∑ σ : MultiIndex n m,
            if lowDegreeActive Q d i σ then
              tensorChangeCoeff U σ τ * tensorChangeCoeff U σ υ
            else 0)
          = 0 := by
        refine Finset.sum_eq_zero ?_
        intro σ _hσ
        by_cases hσ : lowDegreeActive Q d i σ
        · have hzero :
            tensorChangeCoeff U σ υ = 0 :=
              tensorChangeCoeff_eq_zero_of_lowDegreeActive_mismatch
                Q U hσ hυ
          simp [hσ, hzero]
        · simp [hσ]
      rw [hzero_sum]
      have hne : τ ≠ υ := by
        intro hτυ
        exact hυ (by simpa [hτυ] using hτ)
      simp [hτ, hne]
  · have hzero_sum :
      (∑ σ : MultiIndex n m,
          if lowDegreeActive Q d i σ then
            tensorChangeCoeff U σ τ * tensorChangeCoeff U σ υ
          else 0)
        = 0 := by
      refine Finset.sum_eq_zero ?_
      intro σ _hσ
      by_cases hσ : lowDegreeActive Q d i σ
      · have hzero :
          tensorChangeCoeff U σ τ = 0 :=
            tensorChangeCoeff_eq_zero_of_lowDegreeActive_mismatch
              Q U hσ hτ
        simp [hσ, hzero]
      · simp [hσ]
    rw [hzero_sum]
    simp [hτ]

/--
Coefficient model obtained by applying a tensor-product orthogonal basis
change to the coefficient array.
-/
def orthogonalChange
    (Q : MultilinearCoefficientModel n m)
    (U : Fin n → ConstantPreservingOrthogonalMatrix m) :
    MultilinearCoefficientModel n m where
  coeff σ := ∑ τ : MultiIndex n m, tensorChangeCoeff U σ τ * Q.coeff τ

/--
Parseval for tensor-product orthogonal coefficient changes: the total coefficient energy is
unchanged. This is the energy identity behind the SVD change of coordinates in the proof of
Mossel's Theorem 6.3.
-/
theorem secondMomentCoeff_orthogonalChange
    (Q : MultilinearCoefficientModel n m)
    (U : Fin n → ConstantPreservingOrthogonalMatrix m) :
    (Q.orthogonalChange U).secondMomentCoeff = Q.secondMomentCoeff := by
  classical
  unfold secondMomentCoeff coeffSq orthogonalChange
  calc
    (∑ σ : MultiIndex n m,
        (∑ τ : MultiIndex n m, tensorChangeCoeff U σ τ * Q.coeff τ) ^
          (2 : ℕ))
        =
      ∑ σ : MultiIndex n m,
        (∑ τ : MultiIndex n m, tensorChangeCoeff U σ τ * Q.coeff τ) *
          (∑ υ : MultiIndex n m, tensorChangeCoeff U σ υ * Q.coeff υ) := by
        refine Finset.sum_congr rfl ?_
        intro σ _hσ
        ring
    _ =
      ∑ σ : MultiIndex n m,
        ∑ τ : MultiIndex n m, ∑ υ : MultiIndex n m,
          (tensorChangeCoeff U σ τ * Q.coeff τ) *
            (tensorChangeCoeff U σ υ * Q.coeff υ) := by
        refine Finset.sum_congr rfl ?_
        intro σ _hσ
        rw [Finset.sum_mul_sum]
    _ =
      ∑ τ : MultiIndex n m, ∑ υ : MultiIndex n m,
        Q.coeff τ * Q.coeff υ *
          (∑ σ : MultiIndex n m,
            tensorChangeCoeff U σ τ * tensorChangeCoeff U σ υ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl ?_
        intro τ _hτ
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl ?_
        intro υ _hυ
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro σ _hσ
        ring
    _ =
      ∑ τ : MultiIndex n m, ∑ υ : MultiIndex n m,
        Q.coeff τ * Q.coeff υ * (if τ = υ then 1 else 0) := by
        refine Finset.sum_congr rfl ?_
        intro τ _hτ
        refine Finset.sum_congr rfl ?_
        intro υ _hυ
        rw [tensorChangeCoeff_column_orthonormal U τ υ]
    _ =
      ∑ τ : MultiIndex n m, Q.coeff τ ^ (2 : ℕ) := by
        refine Finset.sum_congr rfl ?_
        intro τ _hτ
        rw [Finset.sum_eq_single τ]
        · rw [pow_two]
          simp
        · intro υ _hυ hυτ
          have hτυ : τ ≠ υ := fun h => hυτ h.symm
          simp [hτυ]
        · intro hnot
          exact False.elim (hnot (Finset.mem_univ τ))

theorem meanCoeff_orthogonalChange
    (Q : MultilinearCoefficientModel n m)
    (U : Fin n → ConstantPreservingOrthogonalMatrix m) :
    (Q.orthogonalChange U).meanCoeff = Q.meanCoeff := by
  unfold meanCoeff orthogonalChange
  change
    (∑ τ : MultiIndex n m,
        tensorChangeCoeff U (zeroMultiIndex n m) τ * Q.coeff τ)
      =
    Q.coeff (zeroMultiIndex n m)
  rw [Finset.sum_eq_single (zeroMultiIndex n m)]
  · rw [tensorChangeCoeff_zero_left U (zeroMultiIndex n m)]
    simp
  · intro τ _hτ hτzero
    have hne : τ ≠ zeroMultiIndex n m := hτzero
    rw [tensorChangeCoeff_zero_left U τ]
    simp [hne]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ (zeroMultiIndex n m)))

/-- The variance of a coefficient model is invariant under a tensor-product orthogonal
coefficient change. -/
theorem variance_orthogonalChange
    (Q : MultilinearCoefficientModel n m)
    (U : Fin n → ConstantPreservingOrthogonalMatrix m) :
    (Q.orthogonalChange U).variance = Q.variance := by
  have hchanged :=
    (Q.orthogonalChange U).secondMomentCoeff_eq_meanCoeff_sq_add_variance
  have hbase := Q.secondMomentCoeff_eq_meanCoeff_sq_add_variance
  rw [secondMomentCoeff_orthogonalChange Q U, meanCoeff_orthogonalChange Q U] at hchanged
  nlinarith

/-- Low-degree influences are invariant under a tensor-product orthogonal coefficient change. -/
theorem lowDegreeInfluence_orthogonalChange
    (Q : MultilinearCoefficientModel n m)
    (U : Fin n → ConstantPreservingOrthogonalMatrix m)
    (d : ℕ) (i : Fin n) :
    (Q.orthogonalChange U).lowDegreeInfluence d i =
      Q.lowDegreeInfluence d i := by
  classical
  unfold lowDegreeInfluence coeffSq orthogonalChange
  change
    (∑ σ : MultiIndex n m,
        if lowDegreeActive Q d i σ then
          (∑ τ : MultiIndex n m, tensorChangeCoeff U σ τ * Q.coeff τ) ^
            (2 : ℕ)
        else 0)
      =
    ∑ σ : MultiIndex n m,
      if lowDegreeActive Q d i σ then Q.coeff σ ^ (2 : ℕ) else 0
  calc
    (∑ σ : MultiIndex n m,
        if lowDegreeActive Q d i σ then
          (∑ τ : MultiIndex n m, tensorChangeCoeff U σ τ * Q.coeff τ) ^
            (2 : ℕ)
        else 0)
        =
      ∑ σ : MultiIndex n m, ∑ τ : MultiIndex n m, ∑ υ : MultiIndex n m,
        if lowDegreeActive Q d i σ then
          (tensorChangeCoeff U σ τ * Q.coeff τ) *
            (tensorChangeCoeff U σ υ * Q.coeff υ)
        else 0 := by
        refine Finset.sum_congr rfl ?_
        intro σ _hσ
        by_cases hσ : lowDegreeActive Q d i σ
        · simp [hσ]
          rw [pow_two, Finset.sum_mul_sum]
        · simp [hσ]
    _ =
      ∑ τ : MultiIndex n m, ∑ υ : MultiIndex n m, ∑ σ : MultiIndex n m,
        if lowDegreeActive Q d i σ then
          (tensorChangeCoeff U σ τ * Q.coeff τ) *
            (tensorChangeCoeff U σ υ * Q.coeff υ)
        else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl ?_
        intro τ _hτ
        rw [Finset.sum_comm]
    _ =
      ∑ τ : MultiIndex n m, ∑ υ : MultiIndex n m,
        Q.coeff τ * Q.coeff υ *
          (∑ σ : MultiIndex n m,
            if lowDegreeActive Q d i σ then
              tensorChangeCoeff U σ τ * tensorChangeCoeff U σ υ
            else 0) := by
        refine Finset.sum_congr rfl ?_
        intro τ _hτ
        refine Finset.sum_congr rfl ?_
        intro υ _hυ
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro σ _hσ
        by_cases hσ : lowDegreeActive Q d i σ
        · simp [hσ]
          ring
        · simp [hσ]
    _ =
      ∑ τ : MultiIndex n m, ∑ υ : MultiIndex n m,
        Q.coeff τ * Q.coeff υ *
          (if lowDegreeActive Q d i τ ∧ τ = υ then 1 else 0) := by
        refine Finset.sum_congr rfl ?_
        intro τ _hτ
        refine Finset.sum_congr rfl ?_
        intro υ _hυ
        rw [tensorChangeCoeff_lowDegreeActive_column_orthonormal Q U d i τ υ]
    _ =
      ∑ τ : MultiIndex n m,
        if lowDegreeActive Q d i τ then Q.coeff τ ^ (2 : ℕ) else 0 := by
        refine Finset.sum_congr rfl ?_
        intro τ _hτ
        by_cases hτ : lowDegreeActive Q d i τ
        · rw [Finset.sum_eq_single τ]
          · rw [pow_two]
            simp [hτ]
          · intro υ _hυ hυτ
            have hτυ : τ ≠ υ := fun h => hυτ h.symm
            simp [hτυ]
          · intro hnot
            exact False.elim (hnot (Finset.mem_univ τ))
        · have hsum_zero :
            (∑ υ : MultiIndex n m,
              Q.coeff τ * Q.coeff υ *
                (if lowDegreeActive Q d i τ ∧ τ = υ then 1 else 0))
              = 0 := by
            refine Finset.sum_eq_zero ?_
            intro υ _hυ
            simp [hτ]
          rw [hsum_zero]
          simp [hτ]

end MultilinearCoefficientModel

namespace VectorMultilinearCoefficientModel

variable {n m k : ℕ}

/-- Coordinatewise tensor-product orthogonal basis change for vector models. -/
def orthogonalChange
    (Q : VectorMultilinearCoefficientModel n m k)
    (U : Fin n → ConstantPreservingOrthogonalMatrix m) :
    VectorMultilinearCoefficientModel n m k where
  coord j := (Q.coord j).orthogonalChange U

/-- The variance of a vector model is invariant under a coordinatewise orthogonal basis change. -/
theorem variance_orthogonalChange
    (Q : VectorMultilinearCoefficientModel n m k)
    (U : Fin n → ConstantPreservingOrthogonalMatrix m) :
    (Q.orthogonalChange U).variance = Q.variance := by
  unfold orthogonalChange variance
  refine Finset.sum_congr rfl ?_
  intro j _hj
  exact (Q.coord j).variance_orthogonalChange U

/-- Low-degree influences of a vector model are invariant under a coordinatewise orthogonal
basis change. -/
theorem lowDegreeInfluence_orthogonalChange
    (Q : VectorMultilinearCoefficientModel n m k)
    (U : Fin n → ConstantPreservingOrthogonalMatrix m)
    (d : ℕ) (i : Fin n) :
    (Q.orthogonalChange U).lowDegreeInfluence d i =
      Q.lowDegreeInfluence d i := by
  unfold orthogonalChange lowDegreeInfluence
  refine Finset.sum_congr rfl ?_
  intro j _hj
  exact (Q.coord j).lowDegreeInfluence_orthogonalChange U d i

end VectorMultilinearCoefficientModel

end

end Invariance.Mossel
