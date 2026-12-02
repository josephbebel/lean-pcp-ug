import Invariance.Mossel.Borell.SVD.CoordinateDual
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Covariance of finite product Gaussian coordinate linear forms

This file proves the standard covariance identity for Euclidean linear forms under
`gaussianPi n`: they are centered, and the covariance of `⟪u, ·⟫` and `⟪v, ·⟫` is `⟪u, v⟫`.
It is an ingredient for the coordinate covariance data `GaussianCoordinateCovariance` used in
Corollary 5.2 of Mossel, *Gaussian bounds for noise correlation of functions*.
-/

namespace Invariance.Mossel

open MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

/-- Under the standard product Gaussian, every Euclidean linear form has mean zero. -/
theorem integral_gaussianPi_euclideanLinearFormDual
    (u : EuclideanSpace ℝ (Fin n)) :
    ∫ x : Fin n → ℝ, euclideanLinearFormDual u x ∂gaussianPi n = 0 := by
  let X : EuclideanSpace ℝ (Fin n) → ℝ := fun z => inner ℝ u z
  have hmap :
      ∫ z, X z ∂((gaussianPi n).map
          (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n))) =
        ∫ x, X (WithLp.toLp 2 x) ∂gaussianPi n :=
    integral_map (by fun_prop) (by fun_prop)
  have hpush :
      (gaussianPi n).map (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) =
        ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)) :=
    ProbabilityTheory.map_pi_eq_stdGaussian (ι := Fin n)
  rw [hpush] at hmap
  calc
    ∫ x : Fin n → ℝ, euclideanLinearFormDual u x ∂gaussianPi n
        = ∫ x : Fin n → ℝ, X (WithLp.toLp 2 x) ∂gaussianPi n := by
          simp [X, euclideanLinearForm_eq_inner]
    _ = ∫ z, X z ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)) := by
          rw [← hmap]
    _ = 0 := by
          simpa [X, innerSL_apply_apply] using
            (ProbabilityTheory.integral_strongDual_stdGaussian
              (E := EuclideanSpace ℝ (Fin n)) (innerSL ℝ u))

/-- Under the standard product Gaussian, the covariance of two coordinate linear forms is the
inner product of their coefficient vectors. -/
theorem covarianceBilinDual_gaussianPi_euclideanLinearFormDual
    (u v : EuclideanSpace ℝ (Fin n)) :
    ProbabilityTheory.covarianceBilinDual (gaussianPi n)
        (euclideanLinearFormDual u) (euclideanLinearFormDual v) =
      inner ℝ u v := by
  have : ProbabilityTheory.IsGaussian (gaussianPi n) := by
    unfold gaussianPi
    infer_instance
  have hmem :
      MemLp (fun x : Fin n → ℝ => x) 2 (gaussianPi n) :=
    ProbabilityTheory.IsGaussian.memLp_id (gaussianPi n) 2 (by simp)
  rw [ProbabilityTheory.covarianceBilinDual_eq_covariance hmem]
  let X : EuclideanSpace ℝ (Fin n) → ℝ := fun z => inner ℝ u z
  let Y : EuclideanSpace ℝ (Fin n) → ℝ := fun z => inner ℝ v z
  have hX : AEStronglyMeasurable X
      ((gaussianPi n).map (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n))) := by
    exact (continuous_const.inner continuous_id).aestronglyMeasurable
  have hY : AEStronglyMeasurable Y
      ((gaussianPi n).map (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n))) := by
    exact (continuous_const.inner continuous_id).aestronglyMeasurable
  have hmap :=
    ProbabilityTheory.covariance_map_fun
      (μ := gaussianPi n)
      (Z := (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)))
      (X := X) (Y := Y) hX hY (by fun_prop)
  have hpush :
      (gaussianPi n).map (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) =
        ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)) :=
    ProbabilityTheory.map_pi_eq_stdGaussian (ι := Fin n)
  rw [hpush] at hmap
  rw [show euclideanLinearFormDual u = X ∘ (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) by
      ext x
      simp [X, euclideanLinearForm_eq_inner],
    show euclideanLinearFormDual v = Y ∘ (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) by
      ext x
      simp [Y, euclideanLinearForm_eq_inner]]
  change cov[fun ω : Fin n → ℝ => X (WithLp.toLp 2 ω),
      fun ω : Fin n → ℝ => Y (WithLp.toLp 2 ω); gaussianPi n] = inner ℝ u v
  rw [← hmap]
  have hstdmem :
      MemLp (fun z : EuclideanSpace ℝ (Fin n) => z) 2
        (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    ProbabilityTheory.IsGaussian.memLp_id
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))) 2 (by simp)
  rw [← ProbabilityTheory.covarianceBilin_apply_eq_cov hstdmem u v]
  rw [ProbabilityTheory.covarianceBilin_stdGaussian]
  rfl

end

end Invariance.Mossel
