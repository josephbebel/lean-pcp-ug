import Invariance.Mossel.Borell.Orthogonal.JointLawMarginals
import Gaussian.Bivariate.Moments
import Mathlib.Probability.Independence.Integration

/-!
# Covariances of the diagonal bivariate Gaussian law

This file computes the coordinate covariance matrix of the diagonal Gaussian pair used in
the proof of Corollary 5.2 of Mossel, *Gaussian bounds for noise correlation of functions*. The
diagonal entries are the prescribed correlations, and distinct coordinates are uncorrelated by
independence of the product law.
-/

namespace Invariance.Mossel
open Gaussian

open MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

/--
A single coordinate projection of the diagonal product law is the corresponding bivariate law.
-/
lemma diagonalBivariateGaussianPi_map_eval
    (θ : Fin n → ℝ) (i : Fin n) :
    (diagonalBivariateGaussianPi n θ).map
        (fun xy : Fin n → ℝ × ℝ => xy i) =
      bivariateGaussian (θ i) := by
  classical
  unfold diagonalBivariateGaussianPi
  rw [Measure.pi_map_eval]
  simp

/-- The left coordinate of every diagonal bivariate Gaussian coordinate has mean zero. -/
lemma diagonalBivariateGaussianPi_eval_fst_mean
    (θ : Fin n → ℝ) (i : Fin n) :
    ∫ xy : Fin n → ℝ × ℝ, (xy i).1 ∂(diagonalBivariateGaussianPi n θ) = 0 := by
  let F : ℝ × ℝ → ℝ := fun p => p.1
  calc
    ∫ xy : Fin n → ℝ × ℝ, (xy i).1 ∂(diagonalBivariateGaussianPi n θ)
        = ∫ p : ℝ × ℝ, F p
            ∂((diagonalBivariateGaussianPi n θ).map
              (fun xy : Fin n → ℝ × ℝ => xy i)) := by
          exact (integral_map
            (μ := diagonalBivariateGaussianPi n θ)
            (φ := fun xy : Fin n → ℝ × ℝ => xy i)
            (f := F)
            (measurable_pi_apply i).aemeasurable
            (by simpa [F] using measurable_fst.aestronglyMeasurable)).symm
    _ = ∫ p : ℝ × ℝ, p.1 ∂(bivariateGaussian (θ i)) := by
          rw [diagonalBivariateGaussianPi_map_eval (n := n) θ i]
    _ = 0 := Gaussian.bivariateGaussian_mean_fst (θ i)

/-- The right coordinate of every diagonal bivariate Gaussian coordinate has mean zero. -/
lemma diagonalBivariateGaussianPi_eval_snd_mean
    (θ : Fin n → ℝ) (i : Fin n) :
    ∫ xy : Fin n → ℝ × ℝ, (xy i).2 ∂(diagonalBivariateGaussianPi n θ) = 0 := by
  let F : ℝ × ℝ → ℝ := fun p => p.2
  calc
    ∫ xy : Fin n → ℝ × ℝ, (xy i).2 ∂(diagonalBivariateGaussianPi n θ)
        = ∫ p : ℝ × ℝ, F p
            ∂((diagonalBivariateGaussianPi n θ).map
              (fun xy : Fin n → ℝ × ℝ => xy i)) := by
          exact (integral_map
            (μ := diagonalBivariateGaussianPi n θ)
            (φ := fun xy : Fin n → ℝ × ℝ => xy i)
            (f := F)
            (measurable_pi_apply i).aemeasurable
            (by simpa [F] using measurable_snd.aestronglyMeasurable)).symm
    _ = ∫ p : ℝ × ℝ, p.2 ∂(bivariateGaussian (θ i)) := by
          rw [diagonalBivariateGaussianPi_map_eval (n := n) θ i]
    _ = 0 := Gaussian.bivariateGaussian_mean_snd (θ i)

/-- The left coordinate of every diagonal bivariate Gaussian coordinate has unit second moment. -/
lemma diagonalBivariateGaussianPi_eval_fst_sq
    (θ : Fin n → ℝ) (i : Fin n) :
    ∫ xy : Fin n → ℝ × ℝ, (xy i).1 ^ (2 : ℕ)
        ∂(diagonalBivariateGaussianPi n θ) =
      1 := by
  let F : ℝ × ℝ → ℝ := fun p => p.1 ^ (2 : ℕ)
  calc
    ∫ xy : Fin n → ℝ × ℝ, (xy i).1 ^ (2 : ℕ)
        ∂(diagonalBivariateGaussianPi n θ)
        = ∫ p : ℝ × ℝ, F p
            ∂((diagonalBivariateGaussianPi n θ).map
              (fun xy : Fin n → ℝ × ℝ => xy i)) := by
          exact (integral_map
            (μ := diagonalBivariateGaussianPi n θ)
            (φ := fun xy : Fin n → ℝ × ℝ => xy i)
            (f := F)
            (measurable_pi_apply i).aemeasurable
            (by
              simpa [F] using
                (measurable_fst.pow_const (2 : ℕ)).aestronglyMeasurable)).symm
    _ = ∫ p : ℝ × ℝ, p.1 ^ (2 : ℕ) ∂(bivariateGaussian (θ i)) := by
          rw [diagonalBivariateGaussianPi_map_eval (n := n) θ i]
    _ = 1 := Gaussian.bivariateGaussian_sq_fst (θ i)

/-- The right coordinate has unit second moment when the coordinate correlation is valid. -/
lemma diagonalBivariateGaussianPi_eval_snd_sq
    (θ : Fin n → ℝ) (i : Fin n) (hθ : |θ i| ≤ 1) :
    ∫ xy : Fin n → ℝ × ℝ, (xy i).2 ^ (2 : ℕ)
        ∂(diagonalBivariateGaussianPi n θ) =
      1 := by
  let F : ℝ × ℝ → ℝ := fun p => p.2 ^ (2 : ℕ)
  calc
    ∫ xy : Fin n → ℝ × ℝ, (xy i).2 ^ (2 : ℕ)
        ∂(diagonalBivariateGaussianPi n θ)
        = ∫ p : ℝ × ℝ, F p
            ∂((diagonalBivariateGaussianPi n θ).map
              (fun xy : Fin n → ℝ × ℝ => xy i)) := by
          exact (integral_map
            (μ := diagonalBivariateGaussianPi n θ)
            (φ := fun xy : Fin n → ℝ × ℝ => xy i)
            (f := F)
            (measurable_pi_apply i).aemeasurable
            (by
              simpa [F] using
                (measurable_snd.pow_const (2 : ℕ)).aestronglyMeasurable)).symm
    _ = ∫ p : ℝ × ℝ, p.2 ^ (2 : ℕ) ∂(bivariateGaussian (θ i)) := by
          rw [diagonalBivariateGaussianPi_map_eval (n := n) θ i]
    _ = 1 := Gaussian.bivariateGaussian_sq_snd (θ i) hθ

/-- The diagonal cross-moment equals the prescribed coordinate correlation. -/
lemma diagonalBivariateGaussianPi_eval_same_cross_moment
    (θ : Fin n → ℝ) (i : Fin n) :
    ∫ xy : Fin n → ℝ × ℝ, (xy i).1 * (xy i).2
        ∂(diagonalBivariateGaussianPi n θ) =
      θ i := by
  let F : ℝ × ℝ → ℝ := fun p => p.1 * p.2
  calc
    ∫ xy : Fin n → ℝ × ℝ, (xy i).1 * (xy i).2
        ∂(diagonalBivariateGaussianPi n θ)
        = ∫ p : ℝ × ℝ, F p
            ∂((diagonalBivariateGaussianPi n θ).map
              (fun xy : Fin n → ℝ × ℝ => xy i)) := by
          exact (integral_map
            (μ := diagonalBivariateGaussianPi n θ)
            (φ := fun xy : Fin n → ℝ × ℝ => xy i)
            (f := F)
            (measurable_pi_apply i).aemeasurable
            (by
              exact
                (measurable_fst.mul measurable_snd).aestronglyMeasurable)).symm
    _ = ∫ p : ℝ × ℝ, p.1 * p.2 ∂(bivariateGaussian (θ i)) := by
          rw [diagonalBivariateGaussianPi_map_eval (n := n) θ i]
    _ = θ i := Gaussian.bivariateGaussian_cross_moment (θ i)

/-- Distinct coordinates of the diagonal bivariate Gaussian product have zero cross-moment. -/
lemma diagonalBivariateGaussianPi_eval_ne_cross_moment
    (θ : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) :
    ∫ xy : Fin n → ℝ × ℝ, (xy i).1 * (xy j).2
        ∂(diagonalBivariateGaussianPi n θ) =
      0 := by
  let μ : Measure (Fin n → ℝ × ℝ) := diagonalBivariateGaussianPi n θ
  let X : (Fin n → ℝ × ℝ) → ℝ := fun xy => (xy i).1
  let Y : (Fin n → ℝ × ℝ) → ℝ := fun xy => (xy j).2
  have hcoord :
      iIndepFun (fun l : Fin n => fun xy : Fin n → ℝ × ℝ => xy l) μ := by
    dsimp [μ, diagonalBivariateGaussianPi]
    exact iIndepFun_pi
      (μ := fun l : Fin n => bivariateGaussian (θ l))
      (X := fun _ p => p)
      (fun _ => aemeasurable_id)
  have hpairs :
      (fun xy : Fin n → ℝ × ℝ => xy i) ⟂ᵢ[μ]
        (fun xy : Fin n → ℝ × ℝ => xy j) :=
    hcoord.indepFun hij
  have hXY : X ⟂ᵢ[μ] Y := by
    have hcomp := hpairs.comp measurable_fst measurable_snd
    simpa [X, Y, Function.comp_def] using hcomp
  have hXmeas : AEStronglyMeasurable X μ :=
    (measurable_fst.comp (measurable_pi_apply i)).aestronglyMeasurable
  have hYmeas : AEStronglyMeasurable Y μ :=
    (measurable_snd.comp (measurable_pi_apply j)).aestronglyMeasurable
  have hfactor :=
    IndepFun.integral_fun_mul_eq_mul_integral
      (μ := μ) hXY hXmeas hYmeas
  calc
    ∫ xy : Fin n → ℝ × ℝ, (xy i).1 * (xy j).2
        ∂(diagonalBivariateGaussianPi n θ)
        = ∫ xy : Fin n → ℝ × ℝ, X xy * Y xy ∂μ := by
          rfl
    _ = (∫ xy : Fin n → ℝ × ℝ, X xy ∂μ) *
          (∫ xy : Fin n → ℝ × ℝ, Y xy ∂μ) := hfactor
    _ = 0 := by
          simp [X, Y, μ, diagonalBivariateGaussianPi_eval_fst_mean,
            diagonalBivariateGaussianPi_eval_snd_mean]

/--
Coordinate cross-moments of the diagonal bivariate Gaussian law: `E[X_i Y_j] = θ_i` if `i = j`
and `0` otherwise.
-/
theorem diagonalBivariateGaussianPi_eval_cross_moment
    (θ : Fin n → ℝ) (i j : Fin n) :
    ∫ xy : Fin n → ℝ × ℝ, (xy i).1 * (xy j).2
        ∂(diagonalBivariateGaussianPi n θ) =
      if i = j then θ i else 0 := by
  by_cases hij : i = j
  · subst hij
    simp [diagonalBivariateGaussianPi_eval_same_cross_moment]
  · simp [hij, diagonalBivariateGaussianPi_eval_ne_cross_moment (n := n) θ hij]

/--
Coordinate covariance matrix of the diagonal bivariate Gaussian law, written
with the means subtracted.
-/
theorem diagonalBivariateGaussianPi_eval_cross_covariance
    (θ : Fin n → ℝ) (i j : Fin n) :
    (∫ xy : Fin n → ℝ × ℝ, (xy i).1 * (xy j).2
        ∂(diagonalBivariateGaussianPi n θ)) -
      (∫ xy : Fin n → ℝ × ℝ, (xy i).1
        ∂(diagonalBivariateGaussianPi n θ)) *
      (∫ xy : Fin n → ℝ × ℝ, (xy j).2
        ∂(diagonalBivariateGaussianPi n θ)) =
      if i = j then θ i else 0 := by
  rw [diagonalBivariateGaussianPi_eval_fst_mean,
    diagonalBivariateGaussianPi_eval_snd_mean, mul_zero, sub_zero]
  exact diagonalBivariateGaussianPi_eval_cross_moment θ i j

end

end Invariance.Mossel
