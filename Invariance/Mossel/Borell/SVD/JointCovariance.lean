import Invariance.Mossel.Borell.Orthogonal.BilinearCovariance

/-!
# Cross-covariance of the SVD Gaussian joint law

This file relates the singular value decomposition (SVD) data in the proof of Corollary 5.2 of
Mossel, *Gaussian bounds for noise correlation of functions*, to the covariance operator it
diagonalizes. The orthogonal-diagonal joint law built from `EuclideanSVDData` has cross-moments
`E[⟨u,X⟩⟨v,Y⟩] = ⟨u,Cv⟩` for all finite-dimensional coefficient vectors.
-/

namespace Invariance.Mossel

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section

variable {n : ℕ}

/-- Real Euclidean inner product as a finite coordinate sum. -/
lemma euclidean_inner_eq_sum_mul
    (u v : EuclideanSpace ℝ (Fin n)) :
    inner ℝ u v = ∑ i : Fin n, u i * v i := by
  simp only [PiLp.inner_apply]
  refine Finset.sum_congr rfl ?_
  intro i _hi
  change inner ℝ (u i) (v i) = u i * v i
  change v i * u i = u i * v i
  ring

/--
The diagonal bilinear form supplied by SVD coordinates is the original
cross-covariance bilinear form.
-/
lemma diagonalCrossBilinear_svd_eq_inner
    {ρ : ℝ} {C : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)}
    (D : EuclideanSVDData n ρ C)
    (u v : EuclideanSpace ℝ (Fin n)) :
    diagonalCrossBilinear (fun i => ρ * D.s i)
        (fun i => (D.leftIso.symm u) i) (fun i => (D.rightIso.symm v) i) =
      inner ℝ u (C v) := by
  calc
    diagonalCrossBilinear (fun i => ρ * D.s i)
        (fun i => (D.leftIso.symm u) i) (fun i => (D.rightIso.symm v) i)
        = ∑ i : Fin n,
            (D.leftIso.symm u) i * (D.leftIso.symm (C v)) i := by
          unfold diagonalCrossBilinear
          refine Finset.sum_congr rfl ?_
          intro i _hi
          have h := D.diagonalizes (D.rightIso.symm v) i
          rw [D.rightIso.apply_symm_apply] at h
          calc
            (D.leftIso.symm u) i * (D.rightIso.symm v) i * (ρ * D.s i)
                =
              (D.leftIso.symm u) i * ((ρ * D.s i) * (D.rightIso.symm v) i) := by
                  ring
            _ = (D.leftIso.symm u) i * (D.leftIso.symm (C v)) i := by
                  rw [← h]
    _ = inner ℝ (D.leftIso.symm u) (D.leftIso.symm (C v)) := by
          rw [euclidean_inner_eq_sum_mul]
    _ = inner ℝ u (C v) := by
          exact D.leftIso.symm.inner_map_map u (C v)

namespace EuclideanSVDData

/--
The Gaussian joint law produced by SVD data has cross-covariance operator `C`:
`E[⟨u,X⟩⟨v,Y⟩] = ⟨u, C v⟩`. This is the covariance identity underlying Mossel's Corollary 5.2.
-/
theorem integral_joint_linear_cross_moment
    {ρ : ℝ} {C : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)}
    (D : EuclideanSVDData n ρ C)
    (u v : EuclideanSpace ℝ (Fin n)) :
    ∫ xy : (Fin n → ℝ) × (Fin n → ℝ),
        euclideanLinearForm u xy.1 * euclideanLinearForm v xy.2 ∂D.joint =
      inner ℝ u (C v) := by
  calc
    ∫ xy : (Fin n → ℝ) × (Fin n → ℝ),
        euclideanLinearForm u xy.1 * euclideanLinearForm v xy.2 ∂D.joint
        =
      diagonalCrossBilinear (fun i => ρ * D.s i)
        (fun i => (D.leftIso.symm u) i) (fun i => (D.rightIso.symm v) i) := by
          exact integral_linearOrthogonalDiagonalGaussianJoint_linear_cross_moment
            (n := n) ρ D.s D.leftIso D.rightIso u v
    _ = inner ℝ u (C v) :=
          diagonalCrossBilinear_svd_eq_inner D u v

end EuclideanSVDData

end

end Invariance.Mossel
