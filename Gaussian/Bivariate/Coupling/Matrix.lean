import Gaussian.Bivariate.Moments
import Gaussian.Bivariate.Density.PDF
import Gaussian.Linear.Multivariate

/-!
# The bivariate Gaussian in matrix form

The correlation matrix `[[1, ρ], [ρ, 1]]`, its positive (semi)definiteness, determinant and
inverse, the triangular coupling matrix, and the identification of `bivariateGaussian ρ`
(transported to `EuclideanSpace ℝ (Fin 2)`) with the multivariate Gaussian of covariance
`correlationMatrix ρ`.
-/

namespace Gaussian

open Matrix _root_.MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

/-- The linear map `(a, b) ↦ ![a, b]` from `ℝ × ℝ` to `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def bivariateToEuclideanLin :
    (ℝ × ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := WithLp.toLp 2 ![p.1, p.2]
  map_add' x y := by
    ext i
    fin_cases i <;> simp
  map_smul' c x := by
    ext i
    fin_cases i <;> simp

/-- The continuous linear equivalence `(a, b) ↦ (a, b)` between `ℝ × ℝ` and
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def bivariateToEuclideanEquiv :
    (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ({ toFun := bivariateToEuclideanLin
     invFun := fun x => (x 0, x 1)
     left_inv := by
       intro x
       ext <;> rfl
     right_inv := by
       intro x
       ext i
       fin_cases i <;> rfl
     map_add' := bivariateToEuclideanLin.map_add
     map_smul' := bivariateToEuclideanLin.map_smul } :
       (ℝ × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).toContinuousLinearEquiv

@[simp]
lemma inner_basisFun_bivariateToEuclideanEquiv (i : Fin 2) (p : ℝ × ℝ) :
    ⟪EuclideanSpace.basisFun (Fin 2) ℝ i, bivariateToEuclideanEquiv p⟫ =
      ![p.1, p.2] i := by
  fin_cases i <;>
    simp [bivariateToEuclideanEquiv, bivariateToEuclideanLin,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct]

/-- The covariance matrix of a standard bivariate Gaussian with correlation `ρ`. -/
noncomputable def correlationMatrix (ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, ρ; ρ, 1]

/-- The triangular matrix implementing the bivariate Gaussian coupling in coordinates. -/
noncomputable def gaussianCouplingMatrix (ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 0; ρ, Real.sqrt (1 - ρ^2)]

/-- The matrix `(1 - ρ²)⁻¹ [[1, -ρ], [-ρ, 1]]`, the inverse of `correlationMatrix ρ` when
`|ρ| < 1`. -/
noncomputable def inverseCorrelationMatrix (ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 - ρ^2)⁻¹ • !![1, -ρ; -ρ, 1]

/-- The correlation matrix is positive semidefinite exactly on the closed correlation range. -/
lemma correlationMatrix_posSemidef_iff (ρ : ℝ) :
    (correlationMatrix ρ).PosSemidef ↔ ρ ^ 2 ≤ 1 := by
  constructor
  · intro h
    have hnonneg := h.dotProduct_mulVec_nonneg ![1, -ρ]
    simp [dotProduct, mulVec, correlationMatrix] at hnonneg
    nlinarith
  · intro hρ
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [correlationMatrix]
    · intro x
      have hsq : 0 ≤ (x 0 + ρ * x 1) ^ 2 := sq_nonneg _
      have hrest : 0 ≤ (1 - ρ ^ 2) * (x 1) ^ 2 :=
        mul_nonneg (by linarith) (sq_nonneg _)
      rw [show star x = x by ext i; simp]
      simp [dotProduct, mulVec, correlationMatrix]
      nlinarith

/-- Equivalent absolute-value form of positive semidefiniteness. -/
lemma correlationMatrix_posSemidef_iff_abs_le_one (ρ : ℝ) :
    (correlationMatrix ρ).PosSemidef ↔ |ρ| ≤ 1 := by
  rw [correlationMatrix_posSemidef_iff, sq_le_one_iff_abs_le_one]

/-- The correlation matrix is positive definite exactly in the nonsingular correlation range. -/
lemma correlationMatrix_posDef_iff (ρ : ℝ) :
    (correlationMatrix ρ).PosDef ↔ |ρ| < 1 := by
  constructor
  · intro h
    have hne : (![1, -ρ] : Fin 2 → ℝ) ≠ 0 := by
      intro hzero
      have hzero_at_zero := congrFun hzero 0
      norm_num at hzero_at_zero
    have hpos := h.dotProduct_mulVec_pos hne
    simp [dotProduct, mulVec, correlationMatrix] at hpos
    rw [abs_lt]
    constructor <;> nlinarith
  · intro hρ
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [correlationMatrix]
    · intro x hx
      have hρ' := abs_lt.mp hρ
      have hρsq : ρ ^ 2 < 1 := by nlinarith
      have hsq : 0 ≤ (x 0 + ρ * x 1) ^ 2 := sq_nonneg _
      have hrest : 0 ≤ (1 - ρ ^ 2) * (x 1) ^ 2 :=
        mul_nonneg (by linarith) (sq_nonneg _)
      rw [show star x = x by ext i; simp]
      simp [dotProduct, mulVec, correlationMatrix]
      by_cases h1 : x 1 = 0
      · have h0 : x 0 ≠ 0 := by
          intro h0
          apply hx
          funext i
          fin_cases i <;> simp [h0, h1]
        have h0sq : 0 < (x 0) ^ 2 := sq_pos_of_ne_zero h0
        simp [h1]
        nlinarith
      · have h1sq : 0 < (x 1) ^ 2 := sq_pos_of_ne_zero h1
        have hrest_pos : 0 < (1 - ρ ^ 2) * (x 1) ^ 2 :=
          mul_pos (by linarith) h1sq
        nlinarith

/-- The triangular coupling matrix has the correlation matrix as its Gram matrix in the valid
correlation range. -/
lemma gaussianCouplingMatrix_mul_transpose {ρ : ℝ} (hρ : ρ ^ 2 ≤ 1) :
    gaussianCouplingMatrix ρ * (gaussianCouplingMatrix ρ).transpose = correlationMatrix ρ := by
  have hsqrt : Real.sqrt (1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 :=
    Real.sq_sqrt (by linarith)
  have hprod : Real.sqrt (1 - ρ ^ 2) * Real.sqrt (1 - ρ ^ 2) = 1 - ρ ^ 2 := by
    rw [← pow_two]
    exact hsqrt
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gaussianCouplingMatrix, correlationMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hprod]
  ring

/-- The determinant of the correlation matrix is `1 - ρ²`. -/
lemma correlationMatrix_det (ρ : ℝ) :
    (correlationMatrix ρ).det = 1 - ρ^2 := by
  simp [correlationMatrix, Matrix.det_fin_two]
  ring

/-- `inverseCorrelationMatrix ρ` is a right inverse of `correlationMatrix ρ` when `|ρ| < 1`. -/
lemma correlationMatrix_mul_inverseCorrelationMatrix {ρ : ℝ} (hρ : |ρ| < 1) :
    correlationMatrix ρ * inverseCorrelationMatrix ρ = 1 := by
  have hne : 1 - ρ^2 ≠ 0 := by
    have h := abs_lt.mp hρ
    nlinarith
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [correlationMatrix, inverseCorrelationMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp <;> ring

/-- `inverseCorrelationMatrix ρ` is a left inverse of `correlationMatrix ρ` when `|ρ| < 1`. -/
lemma inverseCorrelationMatrix_mul_correlationMatrix {ρ : ℝ} (hρ : |ρ| < 1) :
    inverseCorrelationMatrix ρ * correlationMatrix ρ = 1 := by
  have hne : 1 - ρ^2 ≠ 0 := by
    have h := abs_lt.mp hρ
    nlinarith
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [correlationMatrix, inverseCorrelationMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp <;> ring

/-- The scalar quadratic form in the bivariate density is the quadratic form of the explicit
inverse correlation matrix. -/
lemma inverseCorrelationMatrix_quadratic {ρ x y : ℝ} (hρ : |ρ| < 1) :
    (![x, y] : Fin 2 → ℝ) ⬝ᵥ inverseCorrelationMatrix ρ *ᵥ ![x, y] =
      (x^2 - 2 * ρ * x * y + y^2) / (1 - ρ^2) := by
  have hne : 1 - ρ^2 ≠ 0 := by
    have h := abs_lt.mp hρ
    nlinarith
  simp [dotProduct, mulVec, inverseCorrelationMatrix, Fin.sum_univ_two]
  field_simp
  ring

/-- The scalar PDF `bivariateGaussianPDF` is exactly the determinant/inverse-matrix density
expression. -/
lemma bivariateGaussianPDF_eq_correlationMatrix_form {ρ x y : ℝ} (hρ : |ρ| < 1) :
    bivariateGaussianPDF ρ x y =
      (2 * Real.pi * Real.sqrt ((correlationMatrix ρ).det))⁻¹ *
        Real.exp (-((![x, y] : Fin 2 → ℝ) ⬝ᵥ inverseCorrelationMatrix ρ *ᵥ ![x, y]) / 2) := by
  have hne : 1 - ρ^2 ≠ 0 := by
    have h := abs_lt.mp hρ
    nlinarith
  rw [correlationMatrix_det, inverseCorrelationMatrix_quadratic hρ]
  unfold bivariateGaussianPDF
  dsimp
  congr 1
  congr 1
  field_simp

/-- The bivariate Gaussian has mean zero for every real parameter `ρ`. -/
lemma bivariateGaussian_mean (ρ : ℝ) :
    ∫ p : ℝ × ℝ, p ∂bivariateGaussian ρ = 0 := by
  apply Prod.ext
  · have h := (ContinuousLinearMap.fst ℝ ℝ ℝ).integral_comp_comm
      (μ := bivariateGaussian ρ) (φ := id) IsGaussian.integrable_id
    change (∫ p : ℝ × ℝ, p ∂bivariateGaussian ρ).1 = 0
    change (ContinuousLinearMap.fst ℝ ℝ ℝ) (∫ p : ℝ × ℝ, id p ∂bivariateGaussian ρ) = 0
    rw [← h]
    simpa using bivariateGaussian_mean_fst ρ
  · have h := (ContinuousLinearMap.snd ℝ ℝ ℝ).integral_comp_comm
      (μ := bivariateGaussian ρ) (φ := id) IsGaussian.integrable_id
    change (∫ p : ℝ × ℝ, p ∂bivariateGaussian ρ).2 = 0
    change (ContinuousLinearMap.snd ℝ ℝ ℝ) (∫ p : ℝ × ℝ, id p ∂bivariateGaussian ρ) = 0
    rw [← h]
    simpa using bivariateGaussian_mean_snd ρ

lemma covariance_bivariateGaussian_fst_fst (ρ : ℝ) :
    cov[fun p : ℝ × ℝ => p.1, fun p => p.1; bivariateGaussian ρ] = 1 := by
  unfold covariance
  simp_rw [bivariateGaussian_mean_fst]
  simpa [pow_two] using bivariateGaussian_sq_fst ρ

lemma covariance_bivariateGaussian_fst_snd (ρ : ℝ) :
    cov[fun p : ℝ × ℝ => p.1, fun p => p.2; bivariateGaussian ρ] = ρ := by
  unfold covariance
  simp_rw [bivariateGaussian_mean_fst, bivariateGaussian_mean_snd]
  simpa using bivariateGaussian_cross_moment ρ

lemma covariance_bivariateGaussian_snd_fst (ρ : ℝ) :
    cov[fun p : ℝ × ℝ => p.2, fun p => p.1; bivariateGaussian ρ] = ρ := by
  rw [covariance_comm]
  exact covariance_bivariateGaussian_fst_snd ρ

lemma covariance_bivariateGaussian_snd_snd (ρ : ℝ) (hρ : |ρ| ≤ 1) :
    cov[fun p : ℝ × ℝ => p.2, fun p => p.2; bivariateGaussian ρ] = 1 := by
  unfold covariance
  simp_rw [bivariateGaussian_mean_snd]
  simpa [pow_two] using bivariateGaussian_sq_snd ρ hρ

/-- Transporting the product-space bivariate Gaussian to `Fin 2` coordinates yields the
canonical covariance-parameterized multivariate Gaussian law. -/
theorem bivariateGaussian_map_bivariateToEuclideanEquiv (ρ : ℝ) (hρ : |ρ| ≤ 1) :
    (bivariateGaussian ρ).map bivariateToEuclideanEquiv =
      multivariateGaussian 0 (correlationMatrix ρ) := by
  have hρsq : ρ ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one ρ).mpr hρ
  have hCorr : (correlationMatrix ρ).PosSemidef :=
    correlationMatrix_posSemidef_iff ρ |>.mpr hρsq
  apply IsGaussian.ext
  · simp only [id_eq, integral_id_multivariateGaussian]
    change ∫ x, x ∂Measure.map (bivariateToEuclideanEquiv.toContinuousLinearMap)
      (bivariateGaussian ρ) = 0
    rw [ContinuousLinearMap.integral_id_map IsGaussian.integrable_id, bivariateGaussian_mean]
    exact map_zero bivariateToEuclideanEquiv
  · rw [← ContinuousLinearMap.toBilinForm_inj]
    apply LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    intro i j
    rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
      covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
      covariance_map]
    · rw [covarianceBilin_multivariateGaussian hCorr]
      have hi :
          (fun u => ⟪(EuclideanSpace.basisFun (Fin 2) ℝ).toBasis i, u⟫) ∘
              bivariateToEuclideanEquiv =
            fun p => ![p.1, p.2] i := by
        funext p
        change ⟪EuclideanSpace.basisFun (Fin 2) ℝ i, bivariateToEuclideanEquiv p⟫ = _
        exact inner_basisFun_bivariateToEuclideanEquiv i p
      have hj :
          (fun u => ⟪(EuclideanSpace.basisFun (Fin 2) ℝ).toBasis j, u⟫) ∘
              bivariateToEuclideanEquiv =
            fun p => ![p.1, p.2] j := by
        funext p
        change ⟪EuclideanSpace.basisFun (Fin 2) ℝ j, bivariateToEuclideanEquiv p⟫ = _
        exact inner_basisFun_bivariateToEuclideanEquiv j p
      rw [hi, hj]
      fin_cases i <;> fin_cases j
      · simpa [correlationMatrix] using
          covariance_bivariateGaussian_fst_fst ρ
      · simpa [correlationMatrix] using
          covariance_bivariateGaussian_fst_snd ρ
      · simpa [correlationMatrix] using
          covariance_bivariateGaussian_snd_fst ρ
      · simpa [correlationMatrix] using
          covariance_bivariateGaussian_snd_snd ρ hρ
    · exact Measurable.aestronglyMeasurable (by fun_prop)
    · exact Measurable.aestronglyMeasurable (by fun_prop)
    · exact bivariateToEuclideanEquiv.toContinuousLinearMap.measurable.aemeasurable

/-- In canonical two-coordinate Euclidean coordinates, the covariance bilinear form of the
bivariate Gaussian is represented by `correlationMatrix ρ`. -/
theorem covarianceBilin_bivariateGaussian_toEuclidean (ρ : ℝ) (hρ : |ρ| ≤ 1)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    covarianceBilin ((bivariateGaussian ρ).map bivariateToEuclideanEquiv) x y =
      x.ofLp ⬝ᵥ correlationMatrix ρ *ᵥ y.ofLp := by
  have hρsq : ρ ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one ρ).mpr hρ
  rw [bivariateGaussian_map_bivariateToEuclideanEquiv ρ hρ,
    covarianceBilin_multivariateGaussian
      (correlationMatrix_posSemidef_iff ρ |>.mpr hρsq)]

end Gaussian
