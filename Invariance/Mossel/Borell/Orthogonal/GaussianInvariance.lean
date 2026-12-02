import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Gaussian.Measure.Basic

/-!
# Orthogonal invariance of the product Gaussian

This file proves the orthogonal change of variables used in the proof of Corollary 5.2 of Mossel,
*Gaussian bounds for noise correlation of functions*. Mathlib proves invariance of `stdGaussian`
under linear isometry equivalences on Euclidean spaces; here we transfer that result to the
coordinate product Gaussian `gaussianPi n` on `Fin n -> ℝ`.
-/

namespace Invariance.Mossel

open MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

/-- The canonical `Fin n -> ℝ` measurable equivalence induced by a Euclidean linear isometry. -/
def gaussianPiOrthogonalMeasurableEquiv
    (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
  ((MeasurableEquiv.toLp 2 (Fin n → ℝ)).trans L.toMeasurableEquiv).trans
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm

/-- The canonical `toLp` equivalence sends `gaussianPi n` to mathlib's `stdGaussian`. -/
lemma measurePreserving_toLp_gaussianPi (n : ℕ) :
    MeasurePreserving (MeasurableEquiv.toLp 2 (Fin n → ℝ))
      (gaussianPi n) (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  refine ⟨(MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable, ?_⟩
  change Measure.map (WithLp.toLp 2) (gaussianPi n) =
    stdGaussian (EuclideanSpace ℝ (Fin n))
  simpa [gaussianPi] using
    (ProbabilityTheory.map_pi_eq_stdGaussian (ι := Fin n))

/-- Mathlib's standard Gaussian is invariant under linear isometry equivalences. -/
lemma measurePreserving_stdGaussian_linearIsometryEquiv
    (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    MeasurePreserving L.toMeasurableEquiv
      (stdGaussian (EuclideanSpace ℝ (Fin n)))
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  refine ⟨L.toMeasurableEquiv.measurable, ?_⟩
  simpa using
    (ProbabilityTheory.stdGaussian_map L)

/--
Orthogonal invariance of the coordinate product Gaussian `gaussianPi n`: the measurable
equivalence induced by a Euclidean linear isometry preserves it.

This is the Gaussian-measure-preserving change of coordinates in the SVD reduction in the proof of
Mossel's Corollary 5.2.
-/
theorem measurePreserving_gaussianPiOrthogonalMeasurableEquiv
    (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    MeasurePreserving (gaussianPiOrthogonalMeasurableEquiv L)
      (gaussianPi n) (gaussianPi n) := by
  have htoLp := measurePreserving_toLp_gaussianPi n
  have hL := measurePreserving_stdGaussian_linearIsometryEquiv (n := n) L
  have hofLp :
      MeasurePreserving (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm
        (stdGaussian (EuclideanSpace ℝ (Fin n))) (gaussianPi n) :=
    MeasurePreserving.symm (MeasurableEquiv.toLp 2 (Fin n → ℝ)) htoLp
  have hmid :
      MeasurePreserving
        (L.toMeasurableEquiv ∘ MeasurableEquiv.toLp 2 (Fin n → ℝ))
        (gaussianPi n) (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    MeasurePreserving.comp hL htoLp
  have hcomp :
      MeasurePreserving
        ((MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm ∘
          (L.toMeasurableEquiv ∘ MeasurableEquiv.toLp 2 (Fin n → ℝ)))
        (gaussianPi n) (gaussianPi n) :=
    MeasurePreserving.comp hofLp hmid
  change MeasurePreserving
    ((MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm ∘
      (L.toMeasurableEquiv ∘ MeasurableEquiv.toLp 2 (Fin n → ℝ)))
    (gaussianPi n) (gaussianPi n)
  exact hcomp

end

end Invariance.Mossel
