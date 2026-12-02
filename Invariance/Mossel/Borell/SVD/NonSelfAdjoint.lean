import Mathlib.Analysis.InnerProductSpace.SingularValues
import Invariance.Mossel.Borell.SVD.Contract

/-!
# Singular value decomposition for Mossel's extended Borell corollary

The proof of Corollary 5.2 of Mossel, *Gaussian bounds for noise correlation of functions*, uses
the singular value decomposition (SVD) of the cross-covariance operator. The rest of the Borell
argument takes bundled `EuclideanSVDData` as input; this file constructs it for an arbitrary
(not necessarily self-adjoint) operator `C` on `EuclideanSpace ℝ (Fin n)`. The right singular
basis is an eigenbasis of `C† C`, and the left basis extends the normalized images of the right
singular vectors with nonzero singular value. The main construction is
`euclideanSVDDataOfNormBound`, from a bound `‖C x‖ ≤ ρ ‖x‖` with `0 ≤ ρ`.
-/

namespace Invariance.Mossel

noncomputable section

variable {n : ℕ}

/-- The Euclidean space `ℝⁿ`, as `EuclideanSpace ℝ (Fin n)`. -/
abbrev EuclideanFin (n : ℕ) := EuclideanSpace ℝ (Fin n)

namespace EuclideanSVD

/-- The right singular basis: an eigenbasis for `C† C`. -/
def rightBasis
    (C : EuclideanFin n →ₗ[ℝ] EuclideanFin n) :
    OrthonormalBasis (Fin n) ℝ (EuclideanFin n) :=
  C.isSymmetric_adjoint_comp_self.eigenvectorBasis
    (finrank_euclideanSpace_real_fin n)

/-- The finite singular value indexed by `Fin n`. -/
def singularValue
    (C : EuclideanFin n →ₗ[ℝ] EuclideanFin n) (i : Fin n) : ℝ :=
  C.singularValues i

/-- Singular values are nonnegative. -/
lemma singularValue_nonneg
    (C : EuclideanFin n →ₗ[ℝ] EuclideanFin n) (i : Fin n) :
    0 ≤ singularValue C i :=
  C.singularValues_nonneg i

/-- Square of the finite singular value is the corresponding eigenvalue of `C† C`. -/
lemma singularValue_sq_eq_eigenvalue
    (C : EuclideanFin n →ₗ[ℝ] EuclideanFin n) (i : Fin n) :
    singularValue C i ^ 2 =
      C.isSymmetric_adjoint_comp_self.eigenvalues
        (finrank_euclideanSpace_real_fin n) i := by
  simpa [singularValue] using
    C.sq_singularValues_fin (finrank_euclideanSpace_real_fin n) i

set_option maxRecDepth 4096 in
/-- The image inner products of the right singular basis are diagonal. -/
lemma inner_image_rightBasis
    (C : EuclideanFin n →ₗ[ℝ] EuclideanFin n) (i j : Fin n) :
    inner ℝ (C (rightBasis C i)) (C (rightBasis C j)) =
      singularValue C j ^ 2 * (if i = j then (1 : ℝ) else 0) := by
  classical
  have hAdj :
      inner ℝ (C (rightBasis C i)) (C (rightBasis C j)) =
        inner ℝ (rightBasis C i) (C.adjoint (C (rightBasis C j))) := by
    simpa using
      (LinearMap.adjoint_inner_right C (rightBasis C i) (C (rightBasis C j))).symm
  have hEig :
      C.adjoint (C (rightBasis C j)) =
        C.isSymmetric_adjoint_comp_self.eigenvalues
            (finrank_euclideanSpace_real_fin n) j • rightBasis C j := by
    exact C.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis
        (finrank_euclideanSpace_real_fin n) j
  rw [hAdj, hEig, inner_smul_right]
  have horth :=
    (orthonormal_iff_ite.mp (rightBasis C).orthonormal i j)
  rw [horth, ← singularValue_sq_eq_eigenvalue C j]

/-- The normalized left singular vector associated to a right singular vector. -/
def leftVector
    (C : EuclideanFin n →ₗ[ℝ] EuclideanFin n) (i : Fin n) :
    EuclideanFin n :=
  (singularValue C i)⁻¹ • C (rightBasis C i)

/-- The indices with nonzero singular value. -/
def nonzeroSupport
    (C : EuclideanFin n →ₗ[ℝ] EuclideanFin n) : Set (Fin n) :=
  {i | singularValue C i ≠ 0}

/-- The normalized images of the nonzero right singular vectors are orthonormal. -/
lemma orthonormal_leftVector_restrict
    (C : EuclideanFin n →ₗ[ℝ] EuclideanFin n) :
    Orthonormal ℝ ((nonzeroSupport C).domRestrict (leftVector C)) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  have hi : singularValue C i ≠ 0 := i.2
  have hj : singularValue C j ≠ 0 := j.2
  by_cases hij : i = j
  · subst hij
    simp only [Set.domRestrict_apply, ↓reduceIte]
    change
      inner ℝ ((singularValue C i)⁻¹ • C (rightBasis C i))
          ((singularValue C i)⁻¹ • C (rightBasis C i)) =
        1
    rw [inner_smul_left, inner_smul_right, inner_image_rightBasis]
    simp
    field_simp [hi]
  · have hval : (i : Fin n) ≠ (j : Fin n) := by
      intro h
      exact hij (Subtype.ext h)
    simp only [Set.domRestrict_apply]
    rw [ite_eq_right hij]
    change
      inner ℝ ((singularValue C i)⁻¹ • C (rightBasis C i))
          ((singularValue C j)⁻¹ • C (rightBasis C j)) =
        0
    rw [inner_smul_left, inner_smul_right, inner_image_rightBasis]
    simp [hval]

/-- A full left singular basis extending the normalized nonzero image vectors. -/
def leftBasis
    (C : EuclideanFin n →ₗ[ℝ] EuclideanFin n) :
    OrthonormalBasis (Fin n) ℝ (EuclideanFin n) :=
  Classical.choose
    (Orthonormal.exists_orthonormalBasis_extension_of_card_eq
      (𝕜 := ℝ) (E := EuclideanFin n) (ι := Fin n)
      (by simp)
      (orthonormal_leftVector_restrict C))

/-- On nonzero singular-value indices, the chosen left basis is the normalized image vector. -/
lemma leftBasis_eq_leftVector_of_nonzero
    (C : EuclideanFin n →ₗ[ℝ] EuclideanFin n) {i : Fin n}
    (hi : singularValue C i ≠ 0) :
    leftBasis C i = leftVector C i :=
  Classical.choose_spec
    (Orthonormal.exists_orthonormalBasis_extension_of_card_eq
      (𝕜 := ℝ) (E := EuclideanFin n) (ι := Fin n)
      (by simp)
      (orthonormal_leftVector_restrict C)) i hi

/-- If the singular value is zero, the corresponding right singular vector is killed by `C`. -/
lemma map_rightBasis_eq_zero_of_singularValue_eq_zero
    (C : EuclideanFin n →ₗ[ℝ] EuclideanFin n) {i : Fin n}
    (hi : singularValue C i = 0) :
    C (rightBasis C i) = 0 := by
  have hinner := inner_image_rightBasis C i i
  simp [hi] at hinner
  exact hinner

/--
`C` maps each right singular vector to its singular value times the matching left basis vector.
-/
lemma map_rightBasis_eq_singularValue_smul_leftBasis
    (C : EuclideanFin n →ₗ[ℝ] EuclideanFin n) (i : Fin n) :
    C (rightBasis C i) = singularValue C i • leftBasis C i := by
  by_cases hi : singularValue C i = 0
  · rw [hi, zero_smul]
    exact map_rightBasis_eq_zero_of_singularValue_eq_zero C hi
  · rw [leftBasis_eq_leftVector_of_nonzero C hi, leftVector]
    simp [hi, smul_smul]

/--
Vector form of the SVD diagonalization: in the right basis followed by `C`,
the result has left-basis coordinates `σᵢ xᵢ`.
-/
lemma map_rightBasis_repr_symm_eq_leftBasis_repr_symm
    (C : EuclideanFin n →ₗ[ℝ] EuclideanFin n) (x : EuclideanFin n) :
    C ((rightBasis C).repr.symm x) =
      (leftBasis C).repr.symm
        (WithLp.toLp 2 (fun i : Fin n => singularValue C i * x i)) := by
  calc
    C ((rightBasis C).repr.symm x)
        = C (∑ i : Fin n, x i • rightBasis C i) := by
            rw [(rightBasis C).sum_repr_symm x]
    _ = ∑ i : Fin n, x i • C (rightBasis C i) := by
            simp [map_sum]
    _ = ∑ i : Fin n, x i • (singularValue C i • leftBasis C i) := by
            simp [map_rightBasis_eq_singularValue_smul_leftBasis]
    _ = ∑ i : Fin n, (singularValue C i * x i) • leftBasis C i := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            rw [smul_smul]
            ring_nf
    _ = (leftBasis C).repr.symm
          (WithLp.toLp 2 (fun i : Fin n => singularValue C i * x i)) := by
            rw [← (leftBasis C).sum_repr_symm
              (WithLp.toLp 2 (fun i : Fin n => singularValue C i * x i))]

/-- Coordinate form of the SVD diagonalization. -/
lemma leftBasis_repr_map_rightBasis_repr_symm
    (C : EuclideanFin n →ₗ[ℝ] EuclideanFin n)
    (x : EuclideanFin n) (i : Fin n) :
    (leftBasis C).repr (C ((rightBasis C).repr.symm x)) i =
      singularValue C i * x i := by
  rw [map_rightBasis_repr_symm_eq_leftBasis_repr_symm]
  simp

/-- A pointwise operator-norm bound bounds every finite singular value. -/
lemma singularValue_sq_le_sq_of_norm_bound
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (C : EuclideanFin n →ₗ[ℝ] EuclideanFin n)
    (hC : ∀ x : EuclideanFin n, ‖C x‖ ≤ ρ * ‖x‖) :
    ∀ i : Fin n, singularValue C i ^ 2 ≤ ρ ^ 2 := by
  intro i
  have hinner := inner_image_rightBasis C i i
  have hσ :
      singularValue C i ^ 2 = ‖C (rightBasis C i)‖ ^ 2 := by
    have hinner' :
        inner ℝ (C (rightBasis C i)) (C (rightBasis C i)) =
          singularValue C i ^ 2 := by
      simpa using hinner
    simpa using hinner'.symm
  rw [hσ]
  have hnorm := hC (rightBasis C i)
  have hnorm' : ‖C (rightBasis C i)‖ ≤ ρ := by
    simpa using hnorm
  exact (sq_le_sq₀ (norm_nonneg _) hρ).2 hnorm'

end EuclideanSVD

/--
SVD data at level `ρ > 0` for an arbitrary Euclidean operator `C`, used in Mossel's
Corollary 5.2: the coefficients are `σᵢ / ρ` and the coordinate changes are the left and right
singular bases.

The hypothesis is the singular-value bound `σᵢ² ≤ ρ²`;
`nonSelfAdjointEuclideanSVDDataOfNormBound` derives it from a pointwise operator-norm bound.
-/
def nonSelfAdjointEuclideanSVDData
    (ρ : ℝ) (hρ : 0 < ρ)
    (C : EuclideanFin n →ₗ[ℝ] EuclideanFin n)
    (hbound : ∀ i : Fin n, EuclideanSVD.singularValue C i ^ 2 ≤ ρ ^ 2) :
    EuclideanSVDData n ρ C where
  s := fun i => EuclideanSVD.singularValue C i / ρ
  coeff_sq_le := fun i => sq_div_le_one_of_sq_le_sq hρ (hbound i)
  leftIso := (EuclideanSVD.leftBasis C).repr.symm
  rightIso := (EuclideanSVD.rightBasis C).repr.symm
  diagonalizes := by
    intro x i
    change
      (EuclideanSVD.leftBasis C).repr
          (C ((EuclideanSVD.rightBasis C).repr.symm x)) i =
        (ρ * (EuclideanSVD.singularValue C i / ρ)) * x i
    rw [EuclideanSVD.leftBasis_repr_map_rightBasis_repr_symm]
    field_simp [ne_of_gt hρ]

/--
Non-self-adjoint SVD data from a pointwise operator-norm bound.  This is the
linear-algebra input needed by the operator-norm formulation of
Mossel's Corollary 5.2.
-/
def nonSelfAdjointEuclideanSVDDataOfNormBound
    (ρ : ℝ) (hρ : 0 < ρ)
    (C : EuclideanFin n →ₗ[ℝ] EuclideanFin n)
    (hC : ∀ x : EuclideanFin n, ‖C x‖ ≤ ρ * ‖x‖) :
    EuclideanSVDData n ρ C :=
  nonSelfAdjointEuclideanSVDData (n := n) ρ hρ C
    (EuclideanSVD.singularValue_sq_le_sq_of_norm_bound hρ.le C hC)

/-- A zero norm-bound forces the linear map to be zero. -/
lemma linearMap_eq_zero_of_norm_bound_zero
    (C : EuclideanFin n →ₗ[ℝ] EuclideanFin n)
    (hC : ∀ x : EuclideanFin n, ‖C x‖ ≤ 0 * ‖x‖) :
    C = 0 := by
  ext x
  have hx := hC x
  simp at hx
  simp [hx]

/-- SVD data at the zero-correlation endpoint, where the covariance operator is zero. -/
def zeroEuclideanSVDData
    (C : EuclideanFin n →ₗ[ℝ] EuclideanFin n) (hC : C = 0) :
    EuclideanSVDData n 0 C where
  s := fun _ => 0
  coeff_sq_le := by
    intro i
    simp
  leftIso := LinearIsometryEquiv.refl ℝ (EuclideanFin n)
  rightIso := LinearIsometryEquiv.refl ℝ (EuclideanFin n)
  diagonalizes := by
    intro x i
    subst C
    simp

/--
Closed-interval SVD data from the pointwise operator-norm bound
`‖C x‖ ≤ ρ ‖x‖`.  This covers the `ρ = 0` endpoint separately and uses the
singular-value construction for `0 < ρ`.
-/
def euclideanSVDDataOfNormBound
    (ρ : ℝ) (hρ : 0 ≤ ρ)
    (C : EuclideanFin n →ₗ[ℝ] EuclideanFin n)
    (hC : ∀ x : EuclideanFin n, ‖C x‖ ≤ ρ * ‖x‖) :
    EuclideanSVDData n ρ C := by
  by_cases hzero : ρ = 0
  · subst ρ
    exact zeroEuclideanSVDData (n := n) C
      (linearMap_eq_zero_of_norm_bound_zero (n := n) C hC)
  · exact nonSelfAdjointEuclideanSVDDataOfNormBound (n := n) ρ
      (lt_of_le_of_ne hρ (Ne.symm hzero)) C hC

end

end Invariance.Mossel
