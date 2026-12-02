import Invariance.Mossel.MIST.Diagonal.WeightedRaw
import Invariance.Mossel.Borell.Diagonal.SVDData
import Invariance.Mossel.Borell.SVD.CrossCovariance

/-!
# Diagonal Gaussian coefficient joint law

This file proves the law-level facts about the diagonal Gaussian coefficient joint used on the
Gaussian target side of the proof of Mossel's Theorem 6.3. The raw coefficient identity is in
`Invariance.Mossel.MIST.Diagonal.WeightedRaw`; here we prove that the same product-space diagonal
joint has standard Gaussian marginals, cross-covariance operator `diagonalEuclideanLinearMap θ`,
and the operator norm bound needed by the rectangular Borell target theorem.
-/

namespace Invariance.Mossel

open scoped BigOperators
open MeasureTheory ProbabilityTheory

open Mossel.FiniteProbabilityMass

noncomputable section

namespace FiniteProbabilityMass
open ForMathlib

variable {n : ℕ}

/-- The linear map sending a vector of coordinate pairs `(x_i, y_i)_i` to the pair of vectors
`(x, y)`. -/
def diagonalGaussianProductPairLinearMap (n : ℕ) :
    (Fin n → ℝ × ℝ) →ₗ[ℝ] ((Fin n → ℝ) × (Fin n → ℝ)) where
  toFun xy := (Gaussian.projFstPi (n := n) xy, Gaussian.projSndPi (n := n) xy)
  map_add' x y := by
    ext i <;> rfl
  map_smul' c x := by
    ext i <;> rfl

/-- The product-space coordinate projection as a continuous linear map. -/
def diagonalGaussianProductPairCLM (n : ℕ) :
    (Fin n → ℝ × ℝ) →L[ℝ] ((Fin n → ℝ) × (Fin n → ℝ)) where
  toLinearMap := diagonalGaussianProductPairLinearMap n
  cont := (diagonalGaussianProductPairLinearMap n).continuous_of_finiteDimensional

@[simp]
theorem diagonalGaussianProductPairCLM_apply
    (xy : Fin n → ℝ × ℝ) :
    diagonalGaussianProductPairCLM n xy =
      (Gaussian.projFstPi (n := n) xy, Gaussian.projSndPi (n := n) xy) := by
  rfl

/-- The product-space diagonal Gaussian coefficient joint is Gaussian. -/
theorem isGaussian_diagonalGaussianProductJoint (θ : Fin n → ℝ) :
    IsGaussian (diagonalGaussianProductJoint n θ) := by
  have : IsGaussian (diagonalBivariateGaussianPi n θ) :=
    isGaussian_diagonalBivariateGaussianPi (n := n) θ
  unfold diagonalGaussianProductJoint
  change IsGaussian
    ((diagonalBivariateGaussianPi n θ).map
      (diagonalGaussianProductPairCLM n))
  infer_instance

/-- The product-space diagonal Gaussian coefficient joint is a probability measure. -/
instance instIsProbabilityMeasure_diagonalGaussianProductJoint
    (θ : Fin n → ℝ) :
    IsProbabilityMeasure (diagonalGaussianProductJoint n θ) := by
  have : IsGaussian (diagonalBivariateGaussianPi n θ) :=
    isGaussian_diagonalBivariateGaussianPi (n := n) θ
  have : IsProbabilityMeasure (diagonalBivariateGaussianPi n θ) := inferInstance
  unfold diagonalGaussianProductJoint
  infer_instance

/-- A uniform absolute-value bound by `1` gives the square contraction condition. -/
theorem sq_le_one_of_abs_le_one {θ : Fin n → ℝ}
    (hθ : ∀ i : Fin n, |θ i| ≤ 1) :
    ∀ i : Fin n, θ i ^ (2 : ℕ) ≤ 1 := by
  intro i
  have hsq : θ i ^ (2 : ℕ) ≤ (1 : ℝ) ^ (2 : ℕ) :=
    sq_le_sq.2 (by simpa using hθ i)
  simpa [sq_abs] using hsq

/-- A uniform absolute-value bound by `ρ ≤ 1` gives the square contraction condition. -/
theorem sq_le_one_of_abs_le_rho {θ : Fin n → ℝ} {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hθ : ∀ i : Fin n, |θ i| ≤ ρ) :
    ∀ i : Fin n, θ i ^ (2 : ℕ) ≤ 1 := by
  intro i
  exact sq_le_one_of_abs_le_one
    (n := n) (θ := θ)
    (fun j => (hθ j).trans hρ.2) i

/-- The left marginal of the product-space diagonal joint is standard Gaussian. -/
theorem diagonalGaussianProductJoint_map_fst (θ : Fin n → ℝ) :
    (diagonalGaussianProductJoint n θ).map Prod.fst = gaussianPi n := by
  unfold diagonalGaussianProductJoint
  let T : (Fin n → ℝ × ℝ) → (Fin n → ℝ) × (Fin n → ℝ) :=
    fun xy => (Gaussian.projFstPi (n := n) xy, Gaussian.projSndPi (n := n) xy)
  let L : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := diagonalPairLeft (n := n)
  have hT : Measurable T := measurable_diagonalGaussianProductPairMap n
  have hL : Measurable L := measurable_diagonalPairLeft (n := n)
  calc
    ((diagonalBivariateGaussianPi n θ).map T).map Prod.fst
        = (diagonalBivariateGaussianPi n θ).map (Prod.fst ∘ T) := by
          rw [Measure.map_map measurable_fst hT]
    _ = (diagonalBivariateGaussianPi n θ).map L := by
          rfl
    _ = gaussianPi n :=
          diagonalBivariateGaussianPi_map_left (n := n) θ

/-- The right marginal of the product-space diagonal joint is standard Gaussian. -/
theorem diagonalGaussianProductJoint_map_snd
    (θ : Fin n → ℝ) (hθ : ∀ i : Fin n, θ i ^ (2 : ℕ) ≤ 1) :
    (diagonalGaussianProductJoint n θ).map Prod.snd = gaussianPi n := by
  unfold diagonalGaussianProductJoint
  let T : (Fin n → ℝ × ℝ) → (Fin n → ℝ) × (Fin n → ℝ) :=
    fun xy => (Gaussian.projFstPi (n := n) xy, Gaussian.projSndPi (n := n) xy)
  let R : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := diagonalPairRight (n := n)
  have hT : Measurable T := measurable_diagonalGaussianProductPairMap n
  have hR : Measurable R := measurable_diagonalPairRight (n := n)
  calc
    ((diagonalBivariateGaussianPi n θ).map T).map Prod.snd
        = (diagonalBivariateGaussianPi n θ).map (Prod.snd ∘ T) := by
          rw [Measure.map_map measurable_snd hT]
    _ = (diagonalBivariateGaussianPi n θ).map R := by
          rfl
    _ = gaussianPi n :=
          diagonalBivariateGaussianPi_map_right (n := n) θ hθ

/-- The diagonal bilinear covariance form is the inner product against the diagonal map. -/
theorem diagonalCrossBilinear_eq_inner_diagonalEuclideanLinearMap
    (θ : Fin n → ℝ) (u v : EuclideanSpace ℝ (Fin n)) :
    diagonalCrossBilinear θ (fun i => u i) (fun i => v i) =
      inner ℝ u (diagonalEuclideanLinearMap (n := n) θ v) := by
  unfold diagonalCrossBilinear
  rw [euclidean_inner_eq_sum_mul]
  refine Finset.sum_congr rfl ?_
  intro i _hi
  simp [diagonalEuclideanLinearMap]
  ring

/--
The product-space diagonal Gaussian coefficient joint has cross-covariance
operator `diagonalEuclideanLinearMap θ`.
-/
theorem covarianceBilinDual_diagonalGaussianProductJoint_left_right
    (θ : Fin n → ℝ)
    (hθ : ∀ i : Fin n, θ i ^ (2 : ℕ) ≤ 1)
    (u v : EuclideanSpace ℝ (Fin n)) :
    covarianceBilinDual (diagonalGaussianProductJoint n θ)
        (leftProductDual (F := Fin n → ℝ) (euclideanLinearFormDual u))
        (rightProductDual (E := Fin n → ℝ) (euclideanLinearFormDual v)) =
      inner ℝ u (diagonalEuclideanLinearMap (n := n) θ v) := by
  let joint := diagonalGaussianProductJoint n θ
  have : IsGaussian joint := isGaussian_diagonalGaussianProductJoint (n := n) θ
  have hmem :
      MemLp (fun x : (Fin n → ℝ) × (Fin n → ℝ) => x) 2 joint :=
    IsGaussian.memLp_id joint 2 (by simp)
  have hleft :
      joint[leftProductDual (F := Fin n → ℝ) (euclideanLinearFormDual u)] = 0 := by
    have hmap :
        ∫ x, euclideanLinearFormDual u x ∂(joint.map Prod.fst) =
          ∫ xy : (Fin n → ℝ) × (Fin n → ℝ),
            euclideanLinearFormDual u xy.1 ∂joint :=
      integral_map (by fun_prop) (by fun_prop)
    change
      ∫ xy : (Fin n → ℝ) × (Fin n → ℝ),
        euclideanLinearFormDual u xy.1 ∂joint = 0
    rw [← hmap]
    rw [diagonalGaussianProductJoint_map_fst (n := n) θ]
    exact integral_gaussianPi_euclideanLinearFormDual u
  have hright :
      joint[rightProductDual (E := Fin n → ℝ) (euclideanLinearFormDual v)] = 0 := by
    have hmap :
        ∫ y, euclideanLinearFormDual v y ∂(joint.map Prod.snd) =
          ∫ xy : (Fin n → ℝ) × (Fin n → ℝ),
            euclideanLinearFormDual v xy.2 ∂joint :=
      integral_map (by fun_prop) (by fun_prop)
    change
      ∫ xy : (Fin n → ℝ) × (Fin n → ℝ),
        euclideanLinearFormDual v xy.2 ∂joint = 0
    rw [← hmap]
    rw [diagonalGaussianProductJoint_map_snd (n := n) θ hθ]
    exact integral_gaussianPi_euclideanLinearFormDual v
  rw [covarianceBilinDual_eq_covariance hmem]
  rw [covariance, hleft, hright]
  simp [leftProductDual, rightProductDual, euclideanLinearFormDual_apply]
  change
    rectangularGaussianRawTargetProduct
        (diagonalGaussianProductJoint n θ)
        (euclideanLinearForm u) (euclideanLinearForm v) =
      inner ℝ u (diagonalEuclideanLinearMap (n := n) θ v)
  rw [rectangularGaussianRawTargetProduct_diagonalGaussianProductJoint]
  · calc
      diagonalGaussianProductStability n θ
          (euclideanLinearForm u) (euclideanLinearForm v)
          =
        ∫ xy : Fin n → ℝ × ℝ,
          diagonalLeftLinearForm (fun i => u i) xy *
            diagonalRightLinearForm (fun i => v i) xy
          ∂diagonalBivariateGaussianPi n θ := by
          rfl
      _ =
        diagonalCrossBilinear θ (fun i => u i) (fun i => v i) := by
          exact integral_diagonalBivariateGaussianPi_linear_cross_moment
            (n := n) θ (fun i => u i) (fun i => v i)
      _ = inner ℝ u (diagonalEuclideanLinearMap (n := n) θ v) :=
          diagonalCrossBilinear_eq_inner_diagonalEuclideanLinearMap θ u v
  · exact measurable_euclideanLinearForm u
  · exact measurable_euclideanLinearForm v

/-- Coordinatewise square control for a diagonal multiplier. -/
theorem sum_sq_diagonalEuclideanLinearMap_le
    {θ : Fin n → ℝ} {ρ : ℝ}
    (hρ0 : 0 ≤ ρ)
    (hθ : ∀ i : Fin n, |θ i| ≤ ρ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (∑ i : Fin n, (diagonalEuclideanLinearMap (n := n) θ x i) ^ (2 : ℕ))
      ≤
    ρ ^ (2 : ℕ) * ∑ i : Fin n, (x i) ^ (2 : ℕ) := by
  classical
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro i _hi
  have hθsq_abs : (θ i) ^ (2 : ℕ) ≤ ρ ^ (2 : ℕ) := by
    have hsq : θ i ^ (2 : ℕ) ≤ ρ ^ (2 : ℕ) :=
      sq_le_sq.2 (by simpa [abs_of_nonneg hρ0] using hθ i)
    simpa [sq_abs] using hsq
  have hxnonneg : 0 ≤ (x i) ^ (2 : ℕ) := sq_nonneg (x i)
  calc
    (diagonalEuclideanLinearMap (n := n) θ x i) ^ (2 : ℕ)
        = (θ i) ^ (2 : ℕ) * (x i) ^ (2 : ℕ) := by
          simp [diagonalEuclideanLinearMap]
          ring
    _ ≤ ρ ^ (2 : ℕ) * (x i) ^ (2 : ℕ) :=
          mul_le_mul_of_nonneg_right hθsq_abs hxnonneg

/--
If every diagonal entry has absolute value at most `ρ`, then the corresponding
Euclidean diagonal operator has norm at most `ρ`.
-/
theorem diagonalEuclideanLinearMap_norm_le_of_abs_le
    {θ : Fin n → ℝ} {ρ : ℝ}
    (hρ0 : 0 ≤ ρ)
    (hθ : ∀ i : Fin n, |θ i| ≤ ρ) :
    ∀ x : EuclideanSpace ℝ (Fin n),
      ‖diagonalEuclideanLinearMap (n := n) θ x‖ ≤ ρ * ‖x‖ := by
  intro x
  have hsum :=
    sum_sq_diagonalEuclideanLinearMap_le
      (n := n) (θ := θ) (ρ := ρ) hρ0 hθ x
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  have hxsq_nonneg :
      0 ≤ ∑ i : Fin n, ‖x.ofLp i‖ ^ (2 : ℕ) :=
    Finset.sum_nonneg fun i _hi => sq_nonneg ‖x.ofLp i‖
  have hsum_norm :
      ∑ i : Fin n,
          ‖(diagonalEuclideanLinearMap (n := n) θ x).ofLp i‖ ^ (2 : ℕ)
        ≤
      ρ ^ (2 : ℕ) * ∑ i : Fin n, ‖x.ofLp i‖ ^ (2 : ℕ) := by
    calc
      ∑ i : Fin n,
          ‖(diagonalEuclideanLinearMap (n := n) θ x).ofLp i‖ ^ (2 : ℕ)
          =
        ∑ i : Fin n,
          (diagonalEuclideanLinearMap (n := n) θ x i) ^ (2 : ℕ) := by
          refine Finset.sum_congr rfl ?_
          intro i _hi
          rw [Real.norm_eq_abs, sq_abs]
      _ ≤ ρ ^ (2 : ℕ) * ∑ i : Fin n, (x i) ^ (2 : ℕ) := hsum
      _ =
        ρ ^ (2 : ℕ) * ∑ i : Fin n, ‖x.ofLp i‖ ^ (2 : ℕ) := by
          congr 1
          refine Finset.sum_congr rfl ?_
          intro i _hi
          rw [Real.norm_eq_abs, sq_abs]
  have hsqrt :=
    Real.sqrt_le_sqrt hsum_norm
  have hright :
      Real.sqrt
          (ρ ^ (2 : ℕ) * ∑ i : Fin n, ‖x.ofLp i‖ ^ (2 : ℕ))
        =
      ρ * Real.sqrt (∑ i : Fin n, ‖x.ofLp i‖ ^ (2 : ℕ)) := by
    rw [Real.sqrt_mul (sq_nonneg ρ)]
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hρ0]
  exact hsqrt.trans_eq hright

end FiniteProbabilityMass

end

end Invariance.Mossel
