import Invariance.Mossel.MIST.Diagonal.Monomial

/-!
# Raw diagonal Gaussian products of coefficient targets

This file sums the diagonal monomial mixed-moment formula over coefficient
arrays.  It is the coefficient-level raw-product identity needed to instantiate
the Gaussian target side of Mossel's Theorem 6.3.
-/

namespace Invariance.Mossel

open scoped BigOperators
open MeasureTheory ProbabilityTheory

noncomputable section

namespace CompleteFiniteOrthonormalEnsemble
open Gaussian

variable {N m : ℕ}

theorem integrable_bivariateGaussian_diagonalSupportFactor
    (θ : ℝ) (S T : Finset (Fin N)) (r : Fin N) :
    Integrable (diagonalSupportFactor S T r) (bivariateGaussian θ) := by
  unfold diagonalSupportFactor
  by_cases hS : r ∈ S <;> by_cases hT : r ∈ T
  · simpa [hS, hT] using integrable_bivariateGaussian_fst_mul_snd θ
  · simpa [hS, hT] using integrable_bivariateGaussian_fst θ
  · simpa [hS, hT] using integrable_bivariateGaussian_snd θ
  · simp [hS, hT]

theorem integrable_diagonalBivariateGaussianPi_support_monomial_cross
    (θ : Fin N → ℝ) (S T : Finset (Fin N)) :
    Integrable
      (fun xy : Fin N → ℝ × ℝ =>
        (∏ r ∈ S, (xy r).1) * (∏ r ∈ T, (xy r).2))
      (diagonalBivariateGaussianPi N θ) := by
  have hprod :
      Integrable
        (fun xy : Fin N → ℝ × ℝ =>
          ∏ r : Fin N, diagonalSupportFactor S T r (xy r))
        (diagonalBivariateGaussianPi N θ) := by
    simpa [diagonalBivariateGaussianPi] using
      MeasureTheory.Integrable.fintype_prod
        (μ := fun r : Fin N => bivariateGaussian (θ r))
        (f := fun r : Fin N => diagonalSupportFactor S T r)
        (fun r => integrable_bivariateGaussian_diagonalSupportFactor (θ r) S T r)
  refine hprod.congr ?_
  filter_upwards with xy
  exact prod_diagonalSupportFactor_eq_support_products S T xy

theorem integrable_diagonalBivariateGaussianPi_gaussianMonomialEval_cross
    (θ : Fin (gaussianCoeffTargetDim N m) → ℝ)
    (σ τ : MultiIndex N m) :
    Integrable
      (fun xy : Fin (gaussianCoeffTargetDim N m) → ℝ × ℝ =>
        gaussianMonomialEval σ (Gaussian.projFstPi xy) *
          gaussianMonomialEval τ (Gaussian.projSndPi xy))
      (diagonalBivariateGaussianPi (gaussianCoeffTargetDim N m) θ) := by
  let S := gaussianMultiIndexSupport σ
  let T := gaussianMultiIndexSupport τ
  have hbase :=
    integrable_diagonalBivariateGaussianPi_support_monomial_cross
      (N := gaussianCoeffTargetDim N m) θ S T
  refine hbase.congr ?_
  filter_upwards with xy
  have hleft :=
    gaussianMonomialEval_eq_supportProd σ (Gaussian.projFstPi xy)
  have hright :=
    gaussianMonomialEval_eq_supportProd τ (Gaussian.projSndPi xy)
  simpa [S, T, Gaussian.projFstPi, Gaussian.projSndPi] using
    (congrArg₂ (· * ·) hleft hright).symm

/--
Raw product of two coefficient Gaussian targets under a diagonal bivariate
Gaussian product law, expanded as the corresponding finite coefficient sum.
-/
theorem integral_diagonalBivariateGaussianPi_gaussianTargetEval_mul_gaussianTargetEval
    (θ : Fin (gaussianCoeffTargetDim N m) → ℝ)
    (Q R : MultilinearCoefficientModel N m) :
    (∫ xy : Fin (gaussianCoeffTargetDim N m) → ℝ × ℝ,
        Q.gaussianTargetEval (Gaussian.projFstPi xy) *
          R.gaussianTargetEval (Gaussian.projSndPi xy)
        ∂diagonalBivariateGaussianPi (gaussianCoeffTargetDim N m) θ)
      =
    ∑ σ : MultiIndex N m, ∑ τ : MultiIndex N m,
      Q.coeff σ * R.coeff τ *
        (if gaussianMultiIndexSupport σ = gaussianMultiIndexSupport τ then
          ∏ r ∈ gaussianMultiIndexSupport σ, θ r
        else
          0) := by
  classical
  let s : Finset (MultiIndex N m) := Finset.univ
  have h_expand :
      (fun xy : Fin (gaussianCoeffTargetDim N m) → ℝ × ℝ =>
          Q.gaussianTargetEval (Gaussian.projFstPi xy) *
            R.gaussianTargetEval (Gaussian.projSndPi xy))
        =
      fun xy : Fin (gaussianCoeffTargetDim N m) → ℝ × ℝ =>
        ∑ σ ∈ s, ∑ τ ∈ s,
          (Q.coeff σ * R.coeff τ) *
            (gaussianMonomialEval σ (Gaussian.projFstPi xy) *
              gaussianMonomialEval τ (Gaussian.projSndPi xy)) := by
    funext xy
    unfold MultilinearCoefficientModel.gaussianTargetEval
    simp [s]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl ?_
    intro σ _hσ
    refine Finset.sum_congr rfl ?_
    intro τ _hτ
    ring
  calc
    (∫ xy : Fin (gaussianCoeffTargetDim N m) → ℝ × ℝ,
        Q.gaussianTargetEval (Gaussian.projFstPi xy) *
          R.gaussianTargetEval (Gaussian.projSndPi xy)
        ∂diagonalBivariateGaussianPi (gaussianCoeffTargetDim N m) θ)
        =
      ∫ xy : Fin (gaussianCoeffTargetDim N m) → ℝ × ℝ,
        ∑ σ ∈ s, ∑ τ ∈ s,
          (Q.coeff σ * R.coeff τ) *
            (gaussianMonomialEval σ (Gaussian.projFstPi xy) *
              gaussianMonomialEval τ (Gaussian.projSndPi xy))
        ∂diagonalBivariateGaussianPi (gaussianCoeffTargetDim N m) θ := by
        rw [h_expand]
    _ =
      ∑ σ ∈ s, ∑ τ ∈ s,
        ∫ xy : Fin (gaussianCoeffTargetDim N m) → ℝ × ℝ,
          (Q.coeff σ * R.coeff τ) *
            (gaussianMonomialEval σ (Gaussian.projFstPi xy) *
              gaussianMonomialEval τ (Gaussian.projSndPi xy))
        ∂diagonalBivariateGaussianPi (gaussianCoeffTargetDim N m) θ := by
        rw [integral_finsetSum]
        · refine Finset.sum_congr rfl ?_
          intro σ _hσ
          rw [integral_finsetSum]
          intro τ _hτ
          exact
            (integrable_diagonalBivariateGaussianPi_gaussianMonomialEval_cross
              θ σ τ).const_mul (Q.coeff σ * R.coeff τ)
        · intro σ _hσ
          refine integrable_finsetSum (s := s) ?_
          intro τ _hτ
          exact
            (integrable_diagonalBivariateGaussianPi_gaussianMonomialEval_cross
              θ σ τ).const_mul (Q.coeff σ * R.coeff τ)
    _ =
      ∑ σ ∈ s, ∑ τ ∈ s,
        (Q.coeff σ * R.coeff τ) *
          (if gaussianMultiIndexSupport σ = gaussianMultiIndexSupport τ then
            ∏ r ∈ gaussianMultiIndexSupport σ, θ r
          else
            0) := by
        refine Finset.sum_congr rfl ?_
        intro σ _hσ
        refine Finset.sum_congr rfl ?_
        intro τ _hτ
        rw [integral_const_mul]
        rw [integral_diagonalBivariateGaussianPi_gaussianMonomialEval_cross]
    _ =
      ∑ σ : MultiIndex N m, ∑ τ : MultiIndex N m,
        Q.coeff σ * R.coeff τ *
          (if gaussianMultiIndexSupport σ = gaussianMultiIndexSupport τ then
            ∏ r ∈ gaussianMultiIndexSupport σ, θ r
          else
            0) := by
        simp [s]

/--
Diagonal form of the raw Gaussian coefficient product: only matching
multi-indices survive, and each surviving coefficient product is multiplied by
the product of the coordinate correlations on its active Gaussian support.
-/
theorem integral_diagonalBivariateGaussianPi_gaussianTargetEval_mul_gaussianTargetEval_diagonal
    (θ : Fin (gaussianCoeffTargetDim N m) → ℝ)
    (Q R : MultilinearCoefficientModel N m) :
    (∫ xy : Fin (gaussianCoeffTargetDim N m) → ℝ × ℝ,
        Q.gaussianTargetEval (Gaussian.projFstPi xy) *
          R.gaussianTargetEval (Gaussian.projSndPi xy)
        ∂diagonalBivariateGaussianPi (gaussianCoeffTargetDim N m) θ)
      =
    ∑ σ : MultiIndex N m,
      Q.coeff σ * R.coeff σ *
        (∏ r ∈ gaussianMultiIndexSupport σ, θ r) := by
  classical
  rw [integral_diagonalBivariateGaussianPi_gaussianTargetEval_mul_gaussianTargetEval]
  refine Finset.sum_congr rfl ?_
  intro σ _hσ
  rw [Finset.sum_eq_single σ]
  · simp
  · intro τ _hτ hτσ
    have hsupport_ne :
        gaussianMultiIndexSupport σ ≠ gaussianMultiIndexSupport τ := by
      intro hsupport
      have hστ : σ = τ := (gaussianMultiIndexSupport_eq_iff σ τ).mp hsupport
      exact hτσ hστ.symm
    simp [hsupport_ne]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ σ))

end CompleteFiniteOrthonormalEnsemble

end

end Invariance.Mossel
