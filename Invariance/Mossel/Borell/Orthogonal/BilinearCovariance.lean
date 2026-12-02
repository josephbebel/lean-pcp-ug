import Invariance.Mossel.Borell.SVD.Contract
import Invariance.Mossel.Borell.Diagonal.BilinearCovariance

/-!
# Bilinear covariance after orthogonal diagonalization

This file lifts the finite bilinear covariance identity for the diagonal bivariate Gaussian law
through the orthogonal coordinate changes used in the proof of Corollary 5.2 of Mossel, *Gaussian
bounds for noise correlation of functions*. It computes the cross-covariance of the Gaussian joint
law obtained after the singular value decomposition (SVD).
-/

namespace Invariance.Mossel

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section

variable {n : ℕ}

/-- Euclidean linear form on coordinate functions, written as a finite sum. -/
def euclideanLinearForm (u : EuclideanSpace ℝ (Fin n)) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, u i * x i

lemma measurable_euclideanLinearForm (u : EuclideanSpace ℝ (Fin n)) :
    Measurable (euclideanLinearForm u : (Fin n → ℝ) → ℝ) := by
  unfold euclideanLinearForm
  exact Finset.measurable_sum Finset.univ fun i _hi =>
    measurable_const.mul (measurable_pi_apply i)

/-- Coordinate-sum linear forms are the real Euclidean inner product. -/
lemma euclideanLinearForm_eq_inner
    (u : EuclideanSpace ℝ (Fin n)) (x : Fin n → ℝ) :
    euclideanLinearForm u x = inner ℝ u (WithLp.toLp 2 x) := by
  rw [euclideanLinearForm]
  simp only [PiLp.inner_apply]
  refine Finset.sum_congr rfl ?_
  intro i _hi
  change u i * x i = x i * u i
  ring

/--
Pulling a linear form back through an orthogonal coordinate change applies the
inverse isometry to its coefficient vector.
-/
lemma euclideanLinearForm_orthogonal_apply
    (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin n)) (x : Fin n → ℝ) :
    euclideanLinearForm u (gaussianPiOrthogonalMeasurableEquiv L x) =
      euclideanLinearForm (L.symm u) x := by
  rw [euclideanLinearForm_eq_inner, euclideanLinearForm_eq_inner]
  simp [gaussianPiOrthogonalMeasurableEquiv, LinearIsometryEquiv.inner_map_eq_flip]

/--
Cross-moments of the orthogonal-diagonal Gaussian joint law: for linear forms with coefficient
vectors `u`, `v`, the cross-moment is the diagonal bilinear form with correlations `ρ * s i`
evaluated at `leftIso⁻¹ u` and `rightIso⁻¹ v`.
-/
theorem integral_linearOrthogonalDiagonalGaussianJoint_linear_cross_moment
    (ρ : ℝ) (s : Fin n → ℝ)
    (leftIso rightIso :
      EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (u v : EuclideanSpace ℝ (Fin n)) :
    ∫ xy : (Fin n → ℝ) × (Fin n → ℝ),
        euclideanLinearForm u xy.1 * euclideanLinearForm v xy.2
        ∂(linearOrthogonalDiagonalGaussianJoint n ρ s leftIso rightIso) =
      diagonalCrossBilinear (fun i => ρ * s i)
        (fun i => (leftIso.symm u) i) (fun i => (rightIso.symm v) i) := by
  let θ : Fin n → ℝ := fun i => ρ * s i
  let D : Measure (Fin n → ℝ × ℝ) := diagonalBivariateGaussianPi n θ
  let leftMap := gaussianPiOrthogonalMeasurableEquiv leftIso
  let rightMap := gaussianPiOrthogonalMeasurableEquiv rightIso
  let T := orthogonalDiagonalPairMap (n := n) leftMap rightMap
  let H : (Fin n → ℝ) × (Fin n → ℝ) → ℝ :=
    fun xy => euclideanLinearForm u xy.1 * euclideanLinearForm v xy.2
  have hT : Measurable T :=
    measurable_orthogonalDiagonalPairMap (n := n) leftMap rightMap
  have hH : Measurable H :=
    (measurable_euclideanLinearForm (n := n) u).comp measurable_fst |>.mul
      ((measurable_euclideanLinearForm (n := n) v).comp measurable_snd)
  calc
    ∫ xy : (Fin n → ℝ) × (Fin n → ℝ),
        euclideanLinearForm u xy.1 * euclideanLinearForm v xy.2
        ∂(linearOrthogonalDiagonalGaussianJoint n ρ s leftIso rightIso)
        = ∫ xy : (Fin n → ℝ) × (Fin n → ℝ), H xy
            ∂(D.map T) := by
              rfl
    _ = ∫ xy : Fin n → ℝ × ℝ, H (T xy) ∂D := by
          exact integral_map hT.aemeasurable hH.aestronglyMeasurable
    _ = ∫ xy : Fin n → ℝ × ℝ,
          diagonalLeftLinearForm (fun i => (leftIso.symm u) i) xy *
            diagonalRightLinearForm (fun i => (rightIso.symm v) i) xy ∂D := by
          refine integral_congr_ae ?_
          filter_upwards with xy
          change euclideanLinearForm u
              (gaussianPiOrthogonalMeasurableEquiv leftIso (fun i => (xy i).1)) *
              euclideanLinearForm v
                (gaussianPiOrthogonalMeasurableEquiv rightIso (fun i => (xy i).2)) =
            diagonalLeftLinearForm (fun i => (leftIso.symm u) i) xy *
              diagonalRightLinearForm (fun i => (rightIso.symm v) i) xy
          rw [euclideanLinearForm_orthogonal_apply, euclideanLinearForm_orthogonal_apply]
          rfl
    _ = diagonalCrossBilinear (fun i => ρ * s i)
        (fun i => (leftIso.symm u) i) (fun i => (rightIso.symm v) i) := by
          exact integral_diagonalBivariateGaussianPi_linear_cross_moment
            (n := n) (θ := θ) (u := fun i => (leftIso.symm u) i)
            (v := fun i => (rightIso.symm v) i)

end

end Invariance.Mossel
