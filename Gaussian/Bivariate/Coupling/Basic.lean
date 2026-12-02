import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The Gaussian coupling map

The linear map `gaussianCoupling ρ : (z₁, z₂) ↦ (z₁, ρz₁ + √(1-ρ²)z₂)`, its inverse for
`|ρ| < 1` (as a continuous linear equivalence), derivatives, determinants, and its values at
`ρ ∈ {0, 1, -1}` and for `|ρ| > 1`.
-/

namespace Gaussian
/-- The Gaussian coupling `(z₁, z₂) ↦ (z₁, ρz₁ + √(1-ρ²)z₂)` as a continuous linear map.

This map is defined for every real `ρ`. If `|ρ| ≤ 1` and `Z₁, Z₂` are independent standard
Gaussians, its output has standard marginals and covariance `ρ`; at `ρ = ±1` it is the singular
diagonal or anti-diagonal coupling. For `|ρ| > 1`, `Real.sqrt (1 - ρ²) = 0`, so the second
noise term vanishes: the output is still Gaussian, but its second coordinate has variance
`ρ²`, not one. -/
noncomputable def gaussianCoupling (ρ : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (ρ • ContinuousLinearMap.fst ℝ ℝ ℝ +
      Real.sqrt (1 - ρ^2) • ContinuousLinearMap.snd ℝ ℝ ℝ)

@[simp]
lemma gaussianCoupling_apply (ρ : ℝ) (z : ℝ × ℝ) :
    gaussianCoupling ρ z = (z.1, ρ * z.1 + Real.sqrt (1 - ρ^2) * z.2) := by
  rcases z with ⟨z₁, z₂⟩
  simp [gaussianCoupling]

/-- The inverse of the coupling for `|ρ| < 1`: `(x, y) ↦ (x, (y - ρx)/√(1-ρ²))`. -/
noncomputable def gaussianCouplingInv (ρ : ℝ) (_hρ : |ρ| < 1) :
    (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (-(ρ / Real.sqrt (1 - ρ^2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (Real.sqrt (1 - ρ^2))⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- `√(1-ρ²) ≠ 0` for `|ρ| < 1`. -/
lemma sqrt_one_sub_sq_ne_zero_of_abs_lt_one {ρ : ℝ} (hρ : |ρ| < 1) :
    Real.sqrt (1 - ρ^2) ≠ 0 := by
  apply (Real.sqrt_pos_of_pos _).ne'
  have h_abs_sq : |ρ|^2 < 1 := by
    nlinarith [abs_nonneg ρ]
  have hρ_sq : ρ^2 < 1 := by
    rwa [sq_abs] at h_abs_sq
  linarith

@[simp]
lemma gaussianCouplingInv_apply (ρ : ℝ) (hρ : |ρ| < 1) (z : ℝ × ℝ) :
    gaussianCouplingInv ρ hρ z =
      (z.1, (z.2 - ρ * z.1) / Real.sqrt (1 - ρ^2)) := by
  rcases z with ⟨x, y⟩
  have hσ_ne : Real.sqrt (1 - ρ^2) ≠ 0 := sqrt_one_sub_sq_ne_zero_of_abs_lt_one hρ
  simp only [gaussianCouplingInv, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', add_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  congr 1
  field_simp
  ring

/-- For `|ρ| < 1`, `gaussianCouplingInv ρ ∘ gaussianCoupling ρ` is the identity. -/
lemma gaussianCouplingInv_comp_gaussianCoupling (ρ : ℝ) (hρ : |ρ| < 1) :
    (gaussianCouplingInv ρ hρ).comp (gaussianCoupling ρ) =
      ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
  apply ContinuousLinearMap.ext
  rintro ⟨x, y⟩
  rw [ContinuousLinearMap.comp_apply, gaussianCouplingInv_apply, gaussianCoupling_apply]
  have hσ_ne : Real.sqrt (1 - ρ^2) ≠ 0 := sqrt_one_sub_sq_ne_zero_of_abs_lt_one hρ
  simp only [ContinuousLinearMap.id_apply]
  apply Prod.ext
  · rfl
  · field_simp
    ring

/-- For `|ρ| < 1`, `gaussianCoupling ρ ∘ gaussianCouplingInv ρ` is the identity. -/
lemma gaussianCoupling_comp_gaussianCouplingInv (ρ : ℝ) (hρ : |ρ| < 1) :
    (gaussianCoupling ρ).comp (gaussianCouplingInv ρ hρ) =
      ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
  apply ContinuousLinearMap.ext
  rintro ⟨x, y⟩
  rw [ContinuousLinearMap.comp_apply, gaussianCouplingInv_apply, gaussianCoupling_apply]
  have hσ_ne : Real.sqrt (1 - ρ^2) ≠ 0 := sqrt_one_sub_sq_ne_zero_of_abs_lt_one hρ
  simp only [ContinuousLinearMap.id_apply]
  apply Prod.ext
  · rfl
  · field_simp
    ring

/-- For `|ρ| < 1`, the Gaussian coupling as a continuous linear equivalence, with inverse
`gaussianCouplingInv`. -/
noncomputable def gaussianCouplingEquiv (ρ : ℝ) (hρ : |ρ| < 1) :
    (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  ({ toFun := gaussianCoupling ρ
     invFun := gaussianCouplingInv ρ hρ
     left_inv := fun z => by
       have h := congrArg (fun L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) => L z)
         (gaussianCouplingInv_comp_gaussianCoupling ρ hρ)
       simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using h
     right_inv := fun z => by
       have h := congrArg (fun L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) => L z)
         (gaussianCoupling_comp_gaussianCouplingInv ρ hρ)
       simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using h
     map_add' := (gaussianCoupling ρ).map_add
     map_smul' := (gaussianCoupling ρ).map_smul } : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ)).toContinuousLinearEquiv

@[simp]
lemma gaussianCouplingEquiv_apply (ρ : ℝ) (hρ : |ρ| < 1) (z : ℝ × ℝ) :
    gaussianCouplingEquiv ρ hρ z = gaussianCoupling ρ z :=
  rfl

@[simp]
lemma gaussianCouplingEquiv_symm_apply (ρ : ℝ) (hρ : |ρ| < 1) (z : ℝ × ℝ) :
    (gaussianCouplingEquiv ρ hρ).symm z = gaussianCouplingInv ρ hρ z :=
  rfl

/-- The coupling is linear, so it is its own derivative at every point. -/
lemma gaussianCoupling_hasFDerivAt (ρ : ℝ) (z : ℝ × ℝ) :
    HasFDerivAt (gaussianCoupling ρ) (gaussianCoupling ρ) z :=
  (gaussianCoupling ρ).hasFDerivAt

/-- The inverse coupling is linear, so it is its own derivative at every point. -/
lemma gaussianCouplingInv_hasFDerivAt (ρ : ℝ) (hρ : |ρ| < 1) (z : ℝ × ℝ) :
    HasFDerivAt (gaussianCouplingInv ρ hρ) (gaussianCouplingInv ρ hρ) z :=
  (gaussianCouplingInv ρ hρ).hasFDerivAt

/-- The coupling is injective for `|ρ| < 1`. -/
lemma gaussianCoupling_injective (ρ : ℝ) (hρ : |ρ| < 1) :
    Function.Injective (gaussianCoupling ρ) :=
  (gaussianCouplingEquiv ρ hρ).injective

/-- The inverse coupling is injective. -/
lemma gaussianCouplingInv_injective (ρ : ℝ) (hρ : |ρ| < 1) :
    Function.Injective (gaussianCouplingInv ρ hρ) := by
  intro x y hxy
  have h_comp (z : ℝ × ℝ) : gaussianCoupling ρ (gaussianCouplingInv ρ hρ z) = z := by
    have h := congrArg (fun L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) => L z)
      (gaussianCoupling_comp_gaussianCouplingInv ρ hρ)
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using h
  calc
    x = gaussianCoupling ρ (gaussianCouplingInv ρ hρ x) := (h_comp x).symm
    _ = gaussianCoupling ρ (gaussianCouplingInv ρ hρ y) := by rw [hxy]
    _ = y := h_comp y

/-- For `|ρ| < 1`, the preimage of a set under the coupling is its image under the inverse
coupling. -/
lemma gaussianCoupling_preimage_eq_inv_image (ρ : ℝ) (hρ : |ρ| < 1)
    (s : Set (ℝ × ℝ)) :
    gaussianCoupling ρ ⁻¹' s = gaussianCouplingInv ρ hρ '' s := by
  ext x
  constructor
  · intro hx
    refine ⟨gaussianCoupling ρ x, hx, ?_⟩
    have h := congrArg (fun L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) => L x)
      (gaussianCouplingInv_comp_gaussianCoupling ρ hρ)
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using h
  · rintro ⟨y, hy, rfl⟩
    have h := congrArg (fun L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) => L y)
      (gaussianCoupling_comp_gaussianCouplingInv ρ hρ)
    have h_eq : gaussianCoupling ρ (gaussianCouplingInv ρ hρ y) = y := by
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using h
    change gaussianCoupling ρ (gaussianCouplingInv ρ hρ y) ∈ s
    rw [h_eq]
    exact hy

/-- The determinant of the coupling is `√(1-ρ²)`. -/
lemma gaussianCoupling_det (ρ : ℝ) :
    (gaussianCoupling ρ).det = Real.sqrt (1 - ρ^2) := by
  unfold gaussianCoupling
  have h_matrix_eq : (ContinuousLinearMap.prod
      (ContinuousLinearMap.fst ℝ ℝ ℝ)
      (ρ • ContinuousLinearMap.fst ℝ ℝ ℝ +
        Real.sqrt (1 - ρ ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ)) =
    (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
      !![1, 0; ρ, Real.sqrt (1 - ρ ^ 2)]).toContinuousLinearMap := by
    rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
    simp only [one_smul, zero_smul, add_zero]
  rw [h_matrix_eq]
  simp only [ContinuousLinearMap.det, LinearMap.det_toContinuousLinearMap,
    LinearMap.det_toLin, Matrix.det_fin_two_of, one_mul, zero_mul, sub_zero]

/-- For `|ρ| < 1`, the determinant of the inverse coupling is `(√(1-ρ²))⁻¹`. -/
lemma gaussianCouplingInv_det (ρ : ℝ) (hρ : |ρ| < 1) :
    (gaussianCouplingInv ρ hρ).det = (Real.sqrt (1 - ρ^2))⁻¹ := by
  unfold gaussianCouplingInv
  have h_matrix_eq : (ContinuousLinearMap.prod
      (ContinuousLinearMap.fst ℝ ℝ ℝ)
      (-(ρ / Real.sqrt (1 - ρ^2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (Real.sqrt (1 - ρ^2))⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ)) =
    (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
      !![1, 0; -(ρ / Real.sqrt (1 - ρ ^ 2)), (Real.sqrt (1 - ρ ^ 2))⁻¹]).toContinuousLinearMap := by
    rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
    simp only [one_smul, zero_smul, add_zero]
  rw [h_matrix_eq]
  simp only [ContinuousLinearMap.det, LinearMap.det_toContinuousLinearMap,
    LinearMap.det_toLin, Matrix.det_fin_two_of, one_mul, zero_mul, sub_zero]

/-- At `ρ = 0`, the coupling is the identity continuous linear map. -/
lemma gaussianCoupling_at_zero :
    gaussianCoupling 0 = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
  apply ContinuousLinearMap.ext
  rintro ⟨z₁, z₂⟩
  simp

/-- At `ρ = 1`, the coupling is the singular diagonal map `(z₁, z₂) ↦ (z₁, z₁)`. -/
lemma gaussianCoupling_at_one (z : ℝ × ℝ) : gaussianCoupling 1 z = (z.1, z.1) := by
  simp

/-- At `ρ = -1`, the coupling is the singular anti-diagonal map `(z₁, z₂) ↦ (z₁, -z₁)`. -/
lemma gaussianCoupling_at_neg_one (z : ℝ × ℝ) : gaussianCoupling (-1) z = (z.1, -z.1) := by
  simp

/-- For `|ρ| > 1`, the coupling is `(z₁, z₂) ↦ (z₁, ρz₁)`: the second noise term vanishes. -/
lemma gaussianCoupling_of_one_lt_abs {ρ : ℝ} (hρ : 1 < |ρ|) (z : ℝ × ℝ) :
    gaussianCoupling ρ z = (z.1, ρ * z.1) := by
  have hρ_sq : 1 < ρ^2 := by
    calc
      1 = 1^2 := by norm_num
      _ < |ρ|^2 := by
        apply sq_lt_sq'
        · linarith [abs_nonneg ρ]
        · exact hρ
      _ = ρ^2 := sq_abs ρ
  have h_sqrt : Real.sqrt (1 - ρ^2) = 0 :=
    Real.sqrt_eq_zero_of_nonpos (by linarith)
  simp [gaussianCoupling_apply, h_sqrt]
end Gaussian
