import Invariance.Mossel.Borell.Gaussianity

/-!
# Diagonal SVD data for the Borell extension

This file constructs singular value decomposition data `EuclideanSVDData` for an
already-diagonal cross-covariance operator, with identity coordinate changes. It is the base case
of the SVD argument in the proof of Corollary 5.2 of Mossel, *Gaussian bounds for noise
correlation of functions*.
-/

namespace Invariance.Mossel

open MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

/-- Diagonal Euclidean linear map with coordinate multipliers `a i`. -/
def diagonalEuclideanLinearMap (a : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := WithLp.toLp 2 (fun i => a i * x i)
  map_add' x y := by
    ext i
    simp [mul_add]
  map_smul' c x := by
    ext i
    change a i * (c * x i) = c * (a i * x i)
    ring

@[simp]
lemma diagonalEuclideanLinearMap_apply (a : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    diagonalEuclideanLinearMap a x i = a i * x i := rfl

/--
The identity coordinate changes supply SVD data for a diagonal operator with
entries `ρ * s i`.
-/
def diagonalEuclideanSVDData (ρ : ℝ) (s : Fin n → ℝ)
    (hcoeff : ∀ i, s i ^ 2 ≤ 1) :
    EuclideanSVDData n ρ (diagonalEuclideanLinearMap (n := n) (fun i => ρ * s i)) where
  s := s
  coeff_sq_le := hcoeff
  leftIso := LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))
  rightIso := LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))
  diagonalizes := by
    intro x i
    change diagonalEuclideanLinearMap (n := n) (fun i => ρ * s i) x i = (ρ * s i) * x i
    rfl

/--
The diagonal SVD joint law has cross-covariance given by the diagonal operator.
-/
theorem diagonalEuclideanSVDData_joint_linear_cross_moment
    (ρ : ℝ) (s : Fin n → ℝ) (hcoeff : ∀ i, s i ^ 2 ≤ 1)
    (u v : EuclideanSpace ℝ (Fin n)) :
    let D := diagonalEuclideanSVDData (n := n) ρ s hcoeff
    ∫ xy : (Fin n → ℝ) × (Fin n → ℝ),
        euclideanLinearForm u xy.1 * euclideanLinearForm v xy.2 ∂D.joint =
      inner ℝ u (diagonalEuclideanLinearMap (n := n) (fun i => ρ * s i) v) := by
  intro D
  exact D.integral_joint_linear_cross_moment u v

end

end Invariance.Mossel
