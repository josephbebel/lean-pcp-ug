import Invariance.Mossel.MIST.Block.Law
import Invariance.Mossel.MIST.Block.Step
import Invariance.Mossel.MIST.Zeta.Integrability

/-!
# Gaussian-block zeta target law

In the coefficient-block replacement proof of the Majority is Stablest theorem (Theorem 6.3 of
Mossel, *Gaussian bounds for noise correlation of functions*), the target side of one block
replacement is obtained by assembling an independent Gaussian block with an independent Gaussian
outside tail. `Invariance.Mossel.MIST.Block.Law` proves that this assembled vector has the
original product Gaussian law. This file applies that law to the smoothed truncation functional
`ζ_λ = truncSmoothApprox λ`.
-/

namespace Invariance.Mossel

open scoped BigOperators
open MeasureTheory

noncomputable section

namespace VectorMultilinearCoefficientModel

variable {n m k : ℕ}

/--
The Gaussian-active block target fiber is integrable as a function of the
outside Gaussian tail.

This is a Fubini consequence of the block-replacement law and the quadratic
growth integrability of `truncSmoothApprox` on Gaussian coefficient targets.
-/
theorem integrable_gaussianBlockGaussianActiveZetaTargetFiber
    (Q : VectorMultilinearCoefficientModel n m k)
    (i : Fin n) {lam : ℝ} (hlam : 0 < lam) :
    Integrable
      (Q.gaussianBlockGaussianActiveZetaTargetFiber i lam)
      (gaussianPi (gaussianCoeffTargetDim n m)) := by
  let D := gaussianCoeffTargetDim n m
  let μ := gaussianPi D
  let F : (Fin D → ℝ) → ℝ :=
    fun z => truncSmoothApprox lam (Q.gaussianTargetEval z)
  let φ : (Fin D → ℝ) × (Fin D → ℝ) → Fin D → ℝ :=
    fun xz => GaussianCoordinateReplacement.gaussianCoordBlockReplace i xz.1 xz.2
  have hφ_meas : Measurable φ := by
    simpa [φ, D] using
      (GaussianCoordinateReplacement.measurable_gaussianCoordBlockReplace
        (n := n) (m := m) i)
  have hmap : Measure.map φ (μ.prod μ) = μ := by
    simpa [φ, μ, D] using
      (GaussianCoordinateReplacement.gaussianPi_prod_map_gaussianCoordBlockReplace
        (n := n) (m := m) i)
  have hF_int : Integrable F μ := by
    simpa [F, μ, D] using Q.integrable_truncSmoothApprox_gaussianTargetEval hlam
  have hF_map_int : Integrable F (Measure.map φ (μ.prod μ)) := by
    simpa [hmap, μ, D] using hF_int
  have hcomp_int :
      Integrable (fun xz : (Fin D → ℝ) × (Fin D → ℝ) => F (φ xz))
        (μ.prod μ) :=
    hF_map_int.comp_measurable hφ_meas
  have hinter :
      Integrable
        (fun tail : Fin D → ℝ =>
          ∫ active : Fin D → ℝ, F (φ (tail, active)) ∂μ)
        μ :=
    hcomp_int.integral_prod_left
  refine hinter.congr ?_
  filter_upwards with tail
  simp [gaussianBlockGaussianActiveZetaTargetFiber, gaussianMean, F, φ, μ, D]

/--
The Gaussian-active target of any one coefficient block is exactly the full Gaussian target
expectation.

So the target side of a block replacement does not depend on the block index once both the
outside Gaussian coefficients and the active Gaussian replacement block are averaged; the block
hybrid uses this identification.
-/
theorem gaussianBlockGaussianActiveZetaTarget_eq_gaussianTargetZeta
    (Q : VectorMultilinearCoefficientModel n m k)
    (i : Fin n) {lam : ℝ} (hlam : 0 < lam) :
    Q.gaussianBlockGaussianActiveZetaTarget i lam =
      gaussianMean (gaussianCoeffTargetDim n m)
        (fun z : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          truncSmoothApprox lam (Q.gaussianTargetEval z)) := by
  unfold gaussianBlockGaussianActiveZetaTarget
  change
    gaussianMean (gaussianCoeffTargetDim n m)
        (fun tail : Fin (gaussianCoeffTargetDim n m) → ℝ =>
          gaussianMean (gaussianCoeffTargetDim n m)
            (fun active : Fin (gaussianCoeffTargetDim n m) → ℝ =>
              truncSmoothApprox lam
                (Q.gaussianTargetEval
                  (GaussianCoordinateReplacement.gaussianCoordBlockReplace i tail active))))
      =
    gaussianMean (gaussianCoeffTargetDim n m)
      (fun z : Fin (gaussianCoeffTargetDim n m) → ℝ =>
        truncSmoothApprox lam (Q.gaussianTargetEval z))
  exact
    Invariance.Mossel.GaussianCoordinateReplacement.gaussianMean_gaussianMean_gaussianCoordBlockReplace_eq
      (n := n) (m := m) i
      (fun z : Fin (gaussianCoeffTargetDim n m) → ℝ =>
        truncSmoothApprox lam (Q.gaussianTargetEval z))
      (Q.integrable_truncSmoothApprox_gaussianTargetEval hlam)

end VectorMultilinearCoefficientModel

end

end Invariance.Mossel
