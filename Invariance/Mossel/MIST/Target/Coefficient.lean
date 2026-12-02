import Invariance.Mossel.MIST.Target.TruncTransfer
import Invariance.Mossel.SmoothedTheorem.MeanMatching
import Gaussian.Linear.MultilinearParseval

/-!
# Gaussian coefficient targets of multilinear coefficient models

This file defines the Gaussian functions obtained from the finite multilinear coefficient models
used in the proof of Theorem 6.3 of Mossel, "Gaussian bounds for noise correlation of functions",
by replacing each finite orthonormal basis coordinate with an independent standard Gaussian.

For a coefficient model indexed by `MultiIndex n m`, every product coordinate has one constant
basis value and `m` nonconstant basis coordinates. The Gaussian target lives on `n * (m + 1)`
Gaussian coordinates; index `0` in each block is interpreted as the constant `1`, while the
nonzero basis indices are read from the corresponding Gaussian coordinate. This mirrors the
finite orthonormal-basis convention used by `tensorPrefixEval`.

The file proves measurability and integrability of these targets (products and squares of
targets, and their squared distance to `[0, 1]`), the regularity conditions
`GaussianTargetRegular` and `GaussianTargetPairRegular`, and that the Gaussian mean of a target
is its constant coefficient, hence equal to the finite source mean for a complete source.
-/

namespace Invariance.Mossel

open scoped BigOperators
open MeasureTheory
open Mossel.FiniteProbabilityMass

noncomputable section

/-- Ambient Gaussian dimension for coefficient targets over `MultiIndex n m`. -/
def gaussianCoeffTargetDim (n m : ℕ) : ℕ :=
  n * (m + 1)

/-- Flatten a product-coordinate/basis-coordinate pair into the Gaussian target dimension. -/
def gaussianCoeffFlatIndex {n m : ℕ} (i : Fin n) (a : Fin (m + 1)) :
    Fin (gaussianCoeffTargetDim n m) :=
  (finProdFinEquiv (m := n) (n := m + 1)) (i, a)

/--
One coordinate of the Gaussian replacement basis.

The finite basis index `0` is the constant basis vector, so the Gaussian target
uses value `1` there.  Nonzero basis indices read the corresponding flattened
Gaussian coordinate.
-/
def gaussianCoordBasisValue {n m : ℕ}
    (x : Fin (gaussianCoeffTargetDim n m) → ℝ)
    (i : Fin n) (a : Fin (m + 1)) : ℝ :=
  if a = 0 then 1 else x (gaussianCoeffFlatIndex i a)

/-- Gaussian monomial associated to a finite-basis multi-index. -/
def gaussianMonomialEval {n m : ℕ} (σ : MultiIndex n m)
    (x : Fin (gaussianCoeffTargetDim n m) → ℝ) : ℝ :=
  ∏ i : Fin n, gaussianCoordBasisValue x i (σ i)

/-- Embedding of active finite-basis coordinates into the flattened Gaussian target. -/
def gaussianMultiIndexEmbedding {n m : ℕ} (σ : MultiIndex n m) :
    Fin n ↪ Fin (gaussianCoeffTargetDim n m) where
  toFun i := gaussianCoeffFlatIndex i (σ i)
  inj' := by
    intro i j hij
    have hpair :
        (i, σ i) = (j, σ j) :=
      (finProdFinEquiv (m := n) (n := m + 1)).injective hij
    exact congrArg Prod.fst hpair

/-- Flattened support of a finite-basis multi-index in the Gaussian target coordinates. -/
def gaussianMultiIndexSupport {n m : ℕ} (σ : MultiIndex n m) :
    Finset (Fin (gaussianCoeffTargetDim n m)) :=
  ((Finset.univ : Finset (Fin n)).filter fun i : Fin n => σ i ≠ 0).map
    (gaussianMultiIndexEmbedding σ)

@[simp] theorem gaussianCoordBasisValue_zero {n m : ℕ}
    (x : Fin (gaussianCoeffTargetDim n m) → ℝ) (i : Fin n) :
    gaussianCoordBasisValue x i (0 : Fin (m + 1)) = 1 := by
  simp [gaussianCoordBasisValue]

theorem measurable_gaussianCoordBasisValue {n m : ℕ}
    (i : Fin n) (a : Fin (m + 1)) :
    Measurable fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
      gaussianCoordBasisValue x i a := by
  unfold gaussianCoordBasisValue
  by_cases ha : a = 0
  · simp [ha]
  · simpa [gaussianCoordBasisValue, ha] using
      (measurable_pi_apply (gaussianCoeffFlatIndex i a))

theorem measurable_gaussianMonomialEval {n m : ℕ} (σ : MultiIndex n m) :
    Measurable fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
      gaussianMonomialEval σ x := by
  unfold gaussianMonomialEval
  exact Finset.measurable_prod
    (s := (Finset.univ : Finset (Fin n)))
    (f := fun i x => gaussianCoordBasisValue x i (σ i))
    (by
      intro i _hi
      exact measurable_gaussianCoordBasisValue i (σ i))

theorem gaussianMonomialEval_eq_supportProd {n m : ℕ}
    (σ : MultiIndex n m) (x : Fin (gaussianCoeffTargetDim n m) → ℝ) :
    gaussianMonomialEval σ x =
      ∏ r ∈ gaussianMultiIndexSupport σ, x r := by
  classical
  unfold gaussianMonomialEval gaussianCoordBasisValue gaussianMultiIndexSupport
  rw [Finset.prod_map]
  calc
    (∏ i : Fin n, if σ i = 0 then 1 else x (gaussianCoeffFlatIndex i (σ i)))
        =
      ∏ i : Fin n, if σ i ≠ 0 then x (gaussianCoeffFlatIndex i (σ i)) else 1 := by
        refine Finset.prod_congr rfl ?_
        intro i _hi
        by_cases hi : σ i = 0
        · simp [hi]
        · simp [hi]
    _ =
      ∏ x_1 with σ x_1 ≠ 0, x ((gaussianMultiIndexEmbedding σ) x_1) := by
        rw [← Finset.prod_filter]
        refine Finset.prod_congr rfl ?_
        intro i _hi
        rfl

theorem gaussianMultiIndexSupport_eq_empty_iff {n m : ℕ} (σ : MultiIndex n m) :
    gaussianMultiIndexSupport σ = ∅ ↔ σ = zeroMultiIndex n m := by
  classical
  constructor
  · intro h
    funext i
    by_contra hi
    have hnonzero : σ i ≠ 0 := by
      simpa [zeroMultiIndex] using hi
    have hmem :
        gaussianCoeffFlatIndex i (σ i) ∈ gaussianMultiIndexSupport σ := by
      unfold gaussianMultiIndexSupport
      apply Finset.mem_map.mpr
      refine ⟨i, ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnonzero⟩
    rw [h] at hmem
    simp at hmem
  · intro h
    subst h
    simp [gaussianMultiIndexSupport, gaussianMultiIndexEmbedding, zeroMultiIndex]

theorem integrable_gaussianMonomialEval {n m : ℕ} (σ : MultiIndex n m) :
    Integrable
      (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ => gaussianMonomialEval σ x)
      (gaussianPi (gaussianCoeffTargetDim n m)) := by
  have hprod :=
    Gaussian.Multilinear.integrable_monomial
      (n := gaussianCoeffTargetDim n m) (gaussianMultiIndexSupport σ)
  exact hprod.congr (ae_of_all _ fun x => (gaussianMonomialEval_eq_supportProd σ x).symm)

theorem gaussianMean_gaussianMonomialEval {n m : ℕ} (σ : MultiIndex n m) :
    gaussianMean (gaussianCoeffTargetDim n m)
        (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ => gaussianMonomialEval σ x)
      =
    if σ = zeroMultiIndex n m then 1 else 0 := by
  classical
  let S := gaussianMultiIndexSupport σ
  have hpoint :
      (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ => gaussianMonomialEval σ x)
        =
      fun x : Fin (gaussianCoeffTargetDim n m) → ℝ => ∏ r ∈ S, x r := by
    funext x
    simpa [S] using gaussianMonomialEval_eq_supportProd σ x
  have hmeanS :
      gaussianMean (gaussianCoeffTargetDim n m)
          (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ => ∏ r ∈ S, x r)
        =
      if S = ∅ then 1 else 0 := by
    have h :=
      Gaussian.Multilinear.gaussianMean_monomial_mul_monomial
        (n := gaussianCoeffTargetDim n m) S ∅
    simpa using h
  rw [hpoint, hmeanS]
  by_cases hσ : σ = zeroMultiIndex n m
  · have hS : S = ∅ := (gaussianMultiIndexSupport_eq_empty_iff σ).2 hσ
    simp [hσ, hS]
  · have hS : S ≠ ∅ := by
      intro hEmpty
      exact hσ ((gaussianMultiIndexSupport_eq_empty_iff σ).1 hEmpty)
    simp [hσ, hS]

/-- Products of two Gaussian coefficient monomials are integrable. -/
theorem integrable_gaussianMonomialEval_mul_gaussianMonomialEval {n m : ℕ}
    (σ τ : MultiIndex n m) :
    Integrable
      (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
        gaussianMonomialEval σ x * gaussianMonomialEval τ x)
      (gaussianPi (gaussianCoeffTargetDim n m)) := by
  have hprod :=
    Gaussian.Multilinear.integrable_monomial_mul_monomial
      (n := gaussianCoeffTargetDim n m)
      (gaussianMultiIndexSupport σ) (gaussianMultiIndexSupport τ)
  exact hprod.congr (ae_of_all _ fun x => by
    change
      (∏ r ∈ gaussianMultiIndexSupport σ, x r) *
          (∏ r ∈ gaussianMultiIndexSupport τ, x r)
        =
      gaussianMonomialEval σ x * gaussianMonomialEval τ x
    rw [(gaussianMonomialEval_eq_supportProd σ x).symm,
      (gaussianMonomialEval_eq_supportProd τ x).symm])

/-- A scalar bound showing that clamp-error squares have at most quadratic growth. -/
theorem sq_sub_clamp01_le_two_sq_add_two (x : ℝ) :
    (x - clamp01 x) ^ (2 : ℕ) ≤ 2 * x ^ (2 : ℕ) + 2 := by
  let c := clamp01 x
  have hc0 : 0 ≤ c := (clamp01_mem_Icc x).1
  have hc1 : c ≤ 1 := (clamp01_mem_Icc x).2
  have hmain : (x - c) ^ (2 : ℕ) ≤ 2 * x ^ (2 : ℕ) + 2 * c ^ (2 : ℕ) := by
    have hsq : 0 ≤ (x + c) ^ (2 : ℕ) := sq_nonneg (x + c)
    nlinarith
  have hc_sq : c ^ (2 : ℕ) ≤ 1 := by
    nlinarith
  nlinarith

namespace FiniteProbabilityMass

/--
If a target has a Gaussian second moment, then its squared distance from the
unit interval is integrable.  This is the regularity input needed by the
Gaussian `ζ` truncation postprocessing.
-/
theorem integrable_sq_sub_clamp01_of_integrable_sq
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {F : α → ℝ} (hF : Measurable F)
    (hF_sq : Integrable (fun x : α => (F x) ^ (2 : ℕ)) μ) :
    Integrable (fun x : α => (F x - clamp01 (F x)) ^ (2 : ℕ)) μ := by
  have hmajor :
      Integrable (fun x : α => 2 * (F x) ^ (2 : ℕ) + 2) μ :=
    (hF_sq.const_mul 2).add (integrable_const 2)
  have hmeas :
      AEStronglyMeasurable
        (fun x : α => (F x - clamp01 (F x)) ^ (2 : ℕ)) μ :=
    ((hF.sub (measurable_clamp01_comp hF)).pow_const 2).aestronglyMeasurable
  refine hmajor.mono' hmeas ?_
  filter_upwards with x
  have hnonneg : 0 ≤ (F x - clamp01 (F x)) ^ (2 : ℕ) := sq_nonneg _
  have hbound := sq_sub_clamp01_le_two_sq_add_two (F x)
  simpa [Real.norm_eq_abs, abs_of_nonneg hnonneg] using hbound

end FiniteProbabilityMass

namespace MultilinearCoefficientModel

variable {n m : ℕ} (Q : MultilinearCoefficientModel n m)

/--
Gaussian evaluation of a scalar multilinear coefficient model.

This is the Gaussian replacement target corresponding to the same coefficient
array that is evaluated in finite orthonormal tensor bases by `tensorPrefixEval`.
-/
def gaussianTargetEval (x : Fin (gaussianCoeffTargetDim n m) → ℝ) : ℝ :=
  ∑ σ : MultiIndex n m, Q.coeff σ * gaussianMonomialEval σ x

theorem measurable_gaussianTargetEval :
    Measurable fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
      Q.gaussianTargetEval x := by
  unfold gaussianTargetEval
  exact Finset.measurable_sum
    (s := (Finset.univ : Finset (MultiIndex n m)))
    (f := fun σ x => Q.coeff σ * gaussianMonomialEval σ x)
    (by
      intro σ _hσ
      exact measurable_const.mul (measurable_gaussianMonomialEval σ))

theorem integrable_gaussianTargetEval :
    Integrable
      (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ => Q.gaussianTargetEval x)
      (gaussianPi (gaussianCoeffTargetDim n m)) := by
  unfold gaussianTargetEval
  exact integrable_finsetSum
    (s := (Finset.univ : Finset (MultiIndex n m)))
    (f := fun σ x => Q.coeff σ * gaussianMonomialEval σ x)
    (by
      intro σ _hσ
      exact (integrable_gaussianMonomialEval σ).const_mul (Q.coeff σ))

/-- Products of two scalar Gaussian coefficient targets are integrable. -/
theorem integrable_gaussianTargetEval_mul_gaussianTargetEval
    (R : MultilinearCoefficientModel n m) :
    Integrable
      (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
        Q.gaussianTargetEval x * R.gaussianTargetEval x)
      (gaussianPi (gaussianCoeffTargetDim n m)) := by
  classical
  unfold gaussianTargetEval
  set s : Finset (MultiIndex n m) := Finset.univ
  have h_expand :
      (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          (∑ σ ∈ s, Q.coeff σ * gaussianMonomialEval σ x) *
            (∑ τ ∈ s, R.coeff τ * gaussianMonomialEval τ x))
        =
      fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
        ∑ σ ∈ s, ∑ τ ∈ s,
          (Q.coeff σ * gaussianMonomialEval σ x) *
            (R.coeff τ * gaussianMonomialEval τ x) := by
    funext x
    simpa [s, mul_assoc, mul_left_comm, mul_comm] using
      (Finset.sum_mul_sum s s
        (fun σ : MultiIndex n m => Q.coeff σ * gaussianMonomialEval σ x)
        (fun τ : MultiIndex n m => R.coeff τ * gaussianMonomialEval τ x))
  have hRHS :
      Integrable
        (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          ∑ σ ∈ s, ∑ τ ∈ s,
            (Q.coeff σ * gaussianMonomialEval σ x) *
              (R.coeff τ * gaussianMonomialEval τ x))
        (gaussianPi (gaussianCoeffTargetDim n m)) := by
    refine integrable_finsetSum
      (s := s)
      (f := fun σ x =>
        ∑ τ ∈ s,
          (Q.coeff σ * gaussianMonomialEval σ x) *
            (R.coeff τ * gaussianMonomialEval τ x)) ?_
    intro σ _hσ
    refine integrable_finsetSum
      (s := s)
      (f := fun τ x =>
        (Q.coeff σ * gaussianMonomialEval σ x) *
          (R.coeff τ * gaussianMonomialEval τ x)) ?_
    intro τ _hτ
    have hmono :=
      integrable_gaussianMonomialEval_mul_gaussianMonomialEval (n := n) (m := m) σ τ
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      hmono.const_mul (Q.coeff σ * R.coeff τ)
  simpa [s, h_expand] using hRHS

/-- Scalar Gaussian coefficient targets have a finite second moment. -/
theorem integrable_gaussianTargetEval_sq :
    Integrable
      (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
        (Q.gaussianTargetEval x) ^ (2 : ℕ))
      (gaussianPi (gaussianCoeffTargetDim n m)) := by
  simpa [pow_two] using Q.integrable_gaussianTargetEval_mul_gaussianTargetEval Q

/-- The clamp-error square of a scalar Gaussian coefficient target is integrable. -/
theorem integrable_gaussianTargetEval_clampError_sq :
    Integrable
      (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
        (Q.gaussianTargetEval x - clamp01 (Q.gaussianTargetEval x)) ^ (2 : ℕ))
      (gaussianPi (gaussianCoeffTargetDim n m)) := by
  exact
    FiniteProbabilityMass.integrable_sq_sub_clamp01_of_integrable_sq
      Q.measurable_gaussianTargetEval Q.integrable_gaussianTargetEval_sq

/-- Scalar Gaussian coefficient targets satisfy the `ζ` regularity condition
`GaussianTargetRegular`. -/
theorem gaussianTargetRegular :
    GaussianTargetRegular (gaussianCoeffTargetDim n m)
      (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ => Q.gaussianTargetEval x) where
  measurable := Q.measurable_gaussianTargetEval
  integrable := Q.integrable_gaussianTargetEval
  clampErrorSquareIntegrable := Q.integrable_gaussianTargetEval_clampError_sq

theorem gaussianMean_gaussianTargetEval_eq_meanCoeff :
    gaussianMean (gaussianCoeffTargetDim n m)
        (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ => Q.gaussianTargetEval x)
      =
    Q.meanCoeff := by
  classical
  have hmono :
      ∀ σ : MultiIndex n m,
        (∫ x : Fin (gaussianCoeffTargetDim n m) → ℝ,
            gaussianMonomialEval σ x ∂gaussianPi (gaussianCoeffTargetDim n m))
          =
        if σ = zeroMultiIndex n m then 1 else 0 := by
    intro σ
    simpa [gaussianMean, gaussianPi] using gaussianMean_gaussianMonomialEval σ
  unfold gaussianTargetEval gaussianMean
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul]
    calc
      (∑ x : MultiIndex n m,
          Q.coeff x *
          ∫ (a : Fin (gaussianCoeffTargetDim n m) → ℝ),
              gaussianMonomialEval x a ∂Measure.pi fun _x => ProbabilityTheory.gaussianReal 0 1)
          =
        ∑ x : MultiIndex n m,
          Q.coeff x * if x = zeroMultiIndex n m then 1 else 0 := by
          refine Finset.sum_congr rfl ?_
          intro σ _hσ
          have hσmean :
              (∫ (a : Fin (gaussianCoeffTargetDim n m) → ℝ),
                  gaussianMonomialEval σ a ∂Measure.pi fun _x =>
                    ProbabilityTheory.gaussianReal 0 1)
                =
              if σ = zeroMultiIndex n m then 1 else 0 := by
            simpa [gaussianPi] using hmono σ
          rw [hσmean]
      _ = Q.meanCoeff := by
          rw [Fintype.sum_eq_single (zeroMultiIndex n m)]
          · simp [meanCoeff]
          · intro σ hσ
            simp [hσ]
  · intro σ _hσ
    exact (integrable_gaussianMonomialEval σ).const_mul (Q.coeff σ)

@[simp] theorem gaussianTargetEval_zeroMultiIndex_only
    {c : ℝ}
    (hcoeff : ∀ σ : MultiIndex n m, σ ≠ zeroMultiIndex n m → Q.coeff σ = 0)
    (hzero : Q.coeff (zeroMultiIndex n m) = c)
    (x : Fin (gaussianCoeffTargetDim n m) → ℝ) :
    Q.gaussianTargetEval x = c := by
  classical
  unfold gaussianTargetEval gaussianMonomialEval
  rw [Fintype.sum_eq_single (zeroMultiIndex n m)]
  · simp [hzero, zeroMultiIndex]
  · intro σ hσ
    simp [hcoeff σ hσ]

end MultilinearCoefficientModel

namespace VectorMultilinearCoefficientModel

variable {n m k : ℕ} (Q : VectorMultilinearCoefficientModel n m k)

/-- Coordinatewise Gaussian evaluation of a vector-valued coefficient model. -/
def gaussianTargetEval (x : Fin (gaussianCoeffTargetDim n m) → ℝ) (j : Fin k) : ℝ :=
  (Q.coord j).gaussianTargetEval x

theorem measurable_gaussianTargetEval_coord (j : Fin k) :
    Measurable fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
      Q.gaussianTargetEval x j :=
  (Q.coord j).measurable_gaussianTargetEval

theorem gaussianMean_gaussianTargetEval_coord_eq_meanCoeff (j : Fin k) :
    gaussianMean (gaussianCoeffTargetDim n m)
        (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          Q.gaussianTargetEval x j)
      =
    (Q.coord j).meanCoeff :=
  (Q.coord j).gaussianMean_gaussianTargetEval_eq_meanCoeff

/-- Coordinate Gaussian targets of vector coefficient models satisfy `GaussianTargetRegular`. -/
theorem gaussianTargetRegular_coord (j : Fin k) :
    GaussianTargetRegular (gaussianCoeffTargetDim n m)
      (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ => Q.gaussianTargetEval x j) := by
  simpa [gaussianTargetEval] using (Q.coord j).gaussianTargetRegular

/-- Pair regularity for two coordinates of a vector Gaussian coefficient target. -/
theorem gaussianTargetPairRegular_coord (j l : Fin k) :
    GaussianTargetPairRegular (gaussianCoeffTargetDim n m)
      (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ => Q.gaussianTargetEval x j)
      (fun x : Fin (gaussianCoeffTargetDim n m) → ℝ => Q.gaussianTargetEval x l) where
  left := Q.gaussianTargetRegular_coord j
  right := Q.gaussianTargetRegular_coord l

end VectorMultilinearCoefficientModel

namespace CompleteFiniteOrthonormalEnsemble

variable {Ω : Type*} [Fintype Ω]
variable {m n k : ℕ}

/--
The Gaussian target of a vector-valued function `F` on a complete-source tensor prefix: expand `F`
in the complete orthonormal ensembles (`vectorPrefixCoefficientModel`) and evaluate the same
coefficients on Gaussian basis coordinates.
-/
def gaussianTargetVectorPrefixEval
    {Pseq : ℕ → Probability.FiniteProbabilityMass Ω}
    (Eseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m)
    (n : ℕ) (F : NonemptyTensorPowerType Ω n → Fin k → ℝ) :
    (Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ) → Fin k → ℝ :=
  (vectorPrefixCoefficientModel Eseq n F).gaussianTargetEval

theorem measurable_gaussianTargetVectorPrefixEval_coord
    {Pseq : ℕ → Probability.FiniteProbabilityMass Ω}
    (Eseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m)
    (n : ℕ) (F : NonemptyTensorPowerType Ω n → Fin k → ℝ) (j : Fin k) :
    Measurable fun x : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ =>
      gaussianTargetVectorPrefixEval Eseq n F x j := by
  exact
    (vectorPrefixCoefficientModel Eseq n F).measurable_gaussianTargetEval_coord j

/-- Complete-source Gaussian prefix targets satisfy `GaussianTargetRegular` coordinatewise. -/
theorem gaussianTargetVectorPrefixRegular_coord
    {Pseq : ℕ → Probability.FiniteProbabilityMass Ω}
    (Eseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m)
    (n : ℕ) (F : NonemptyTensorPowerType Ω n → Fin k → ℝ) (j : Fin k) :
    GaussianTargetRegular (gaussianCoeffTargetDim (n + 1) m)
      (fun x : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ =>
        gaussianTargetVectorPrefixEval Eseq n F x j) := by
  exact
    (vectorPrefixCoefficientModel Eseq n F).gaussianTargetRegular_coord j

/--
Complete-source Gaussian prefix targets satisfy pair regularity for any two
output coordinates.
-/
theorem gaussianTargetVectorPrefixPairRegular_coord
    {Pseq : ℕ → Probability.FiniteProbabilityMass Ω}
    (Eseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m)
    (n : ℕ) (F : NonemptyTensorPowerType Ω n → Fin k → ℝ) (j l : Fin k) :
    GaussianTargetPairRegular (gaussianCoeffTargetDim (n + 1) m)
      (fun x : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ =>
        gaussianTargetVectorPrefixEval Eseq n F x j)
      (fun x : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ =>
        gaussianTargetVectorPrefixEval Eseq n F x l) := by
  exact
    (vectorPrefixCoefficientModel Eseq n F).gaussianTargetPairRegular_coord j l

/--
The Gaussian mean of coordinate `j` of `gaussianTargetVectorPrefixEval Eseq n F` equals the finite
tensor-prefix mean of `F · j`: both are the constant coefficient of the expansion.
-/
theorem gaussianMean_gaussianTargetVectorPrefixEval_coord_eq_source_avg
    {Pseq : ℕ → Probability.FiniteProbabilityMass Ω}
    (Eseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m)
    (n : ℕ) (F : NonemptyTensorPowerType Ω n → Fin k → ℝ) (j : Fin k) :
    gaussianMean (gaussianCoeffTargetDim (n + 1) m)
        (fun x : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ =>
          gaussianTargetVectorPrefixEval Eseq n F x j)
      =
    (FiniteProbabilityMass.tensorPrefixMass Pseq n).avg
        (fun x : NonemptyTensorPowerType Ω n => F x j) := by
  let Qj := (vectorPrefixCoefficientModel Eseq n F).coord j
  have hgauss :
      gaussianMean (gaussianCoeffTargetDim (n + 1) m)
          (fun x : Fin (gaussianCoeffTargetDim (n + 1) m) → ℝ =>
            gaussianTargetVectorPrefixEval Eseq n F x j)
        =
      Qj.meanCoeff := by
    simpa [gaussianTargetVectorPrefixEval, Qj] using
      (vectorPrefixCoefficientModel Eseq n F).gaussianMean_gaussianTargetEval_coord_eq_meanCoeff j
  have hsource :
      (FiniteProbabilityMass.tensorPrefixMass Pseq n).avg
          (fun x : NonemptyTensorPowerType Ω n => F x j)
        =
      Qj.meanCoeff := by
    let Esource := sequenceEnsemble Eseq
    have hcoeff :
        (FiniteProbabilityMass.tensorPrefixMass Pseq n).avg
            (Qj.tensorPrefixEval Pseq Esource)
          =
        Qj.meanCoeff :=
      MultilinearCoefficientModel.avg_tensorPrefixEval_eq_meanCoeff Qj Pseq Esource
    have heval :
        Qj.tensorPrefixEval Pseq Esource =
          fun x : NonemptyTensorPowerType Ω n => F x j := by
      change (prefixCoefficientModel Eseq n
          (fun x : NonemptyTensorPowerType Ω n => F x j)).tensorPrefixEval
            Pseq Esource =
        fun x : NonemptyTensorPowerType Ω n => F x j
      exact tensorPrefixEval_prefixCoefficientModel Eseq n
        (fun x : NonemptyTensorPowerType Ω n => F x j)
    rw [← heval]
    exact hcoeff
  exact hgauss.trans hsource.symm

end CompleteFiniteOrthonormalEnsemble

end

end Invariance.Mossel
