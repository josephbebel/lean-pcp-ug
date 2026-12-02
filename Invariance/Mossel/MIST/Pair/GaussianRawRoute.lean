import Invariance.Mossel.MIST.Pair.GaussianRoute
import Invariance.Mossel.MIST.Rectangular.CoefficientProductTruncation

/-!
# Pair MIST transfer through raw rectangular Gaussian coefficient products

The smoothed invariance theorem gives estimates for raw Gaussian coefficient products. This file
combines those estimates with the rectangular raw-to-clamped postprocessing and applies the
result to the post-SVD coefficient-target transfer for Mossel's Theorem 6.3 (Majority Is
Stablest, MIST) in `Invariance.Mossel.MIST.Pair.GaussianRoute`.
-/

namespace Invariance.Mossel

open MeasureTheory ProbabilityTheory

open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace CompleteFiniteOrthonormalEnsemble
open ForMathlib

variable {X Y : Type*} [Fintype X] [Fintype Y]
variable {m N : ℕ}

/--
The finite-SVD left/right MIST transfer from raw rectangular Gaussian coefficient product
estimates.

In this version of the transfer for Mossel's Theorem 6.3, the product estimates compare with the
raw rectangular Gaussian coefficient product, which is what the invariance step gives; the
rectangular `ζ` estimates convert those raw products to the clamped Borell targets.
-/
theorem exists_gamma_pairTwoFunctionTwoSided_of_finiteSVD_and_rectangularGaussianCoefficientRawTargets
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble (marginalLeft (PXY i)) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble (marginalRight (PXY i)) m)
    {ρ ε : ℝ}
    (hρ : 0 < ρ ∧ ρ < 1)
    (hmax : ∀ i : ℕ, FiniteProbabilityMass.maxCorrelationAtMost (PXY i) ρ)
    (hε : 0 < ε)
    (f : NonemptyTensorPowerType X N → ℝ)
    (g : NonemptyTensorPowerType Y N → ℝ)
    (hfg : PairFunctionsMemIccLeftRight f g) :
    ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧
      ∀ (ηχUpper ζUpper ηχLower ζLower : ℝ)
        (C : EuclideanFin (gaussianCoeffTargetDim (N + 1) m) →ₗ[ℝ]
            EuclideanFin (gaussianCoeffTargetDim (N + 1) m)),
        (∀ x : EuclideanFin (gaussianCoeffTargetDim (N + 1) m),
          ‖C x‖ ≤ ρ * ‖x‖) →
        (joint :
          Measure
            ((Fin (gaussianCoeffTargetDim (N + 1) m) → ℝ) ×
              (Fin (gaussianCoeffTargetDim (N + 1) m) → ℝ))) →
        IsGaussian joint →
        IsProbabilityMeasure joint →
        joint.map Prod.fst =
          gaussianPi (gaussianCoeffTargetDim (N + 1) m) →
        joint.map Prod.snd =
          gaussianPi (gaussianCoeffTargetDim (N + 1) m) →
        (∀ u v : EuclideanFin (gaussianCoeffTargetDim (N + 1) m),
          covarianceBilinDual joint
              (leftProductDual
                (F := Fin (gaussianCoeffTargetDim (N + 1) m) → ℝ)
                (euclideanLinearFormDual u))
              (rightProductDual
                (E := Fin (gaussianCoeffTargetDim (N + 1) m) → ℝ)
                (euclideanLinearFormDual v)) =
            inner ℝ u (C v)) →
        truncReplacementTransferError
            (ηχUpper + (ζUpper + 2 * Real.sqrt ζUpper)) 0 0 ζUpper
          ≤ ε / 2 →
        truncReplacementTransferError
            (ηχLower + (ζLower + 2 * Real.sqrt ζLower)) 0 0 ζLower
          ≤ ε / 2 →
        |pairAvg (pairTensorPrefixMass PXY N)
            (pairBonamiSmoothedLeft
              (fun i : ℕ => marginalLeft (PXY i)) N γ f)
            (pairBonamiSmoothedRight
              (fun i : ℕ => marginalRight (PXY i)) N γ g) -
            rectangularGaussianCoefficientTargetRawProduct PXY EX EY joint
              (pairBonamiSmoothedLeft
                (fun i : ℕ => marginalLeft (PXY i)) N γ f)
              (pairBonamiSmoothedRight
                (fun i : ℕ => marginalRight (PXY i)) N γ g)|
          ≤ ηχUpper →
        rectangularGaussianPairTargetTruncMean
            (gaussianCoefficientScalarTarget
              EX N
              (pairBonamiSmoothedLeft
                (fun i : ℕ => marginalLeft (PXY i)) N γ f))
            (gaussianCoefficientScalarTarget
              EY N
              (pairBonamiSmoothedRight
                (fun i : ℕ => marginalRight (PXY i)) N γ g))
          ≤ ζUpper →
        |(pairTensorPrefixMass PXY N).avg
            (fun z =>
              pairBonamiSmoothedLeft
                  (fun i : ℕ => marginalLeft (PXY i)) N γ f z.1 *
                (1 -
                  pairBonamiSmoothedRight
                    (fun i : ℕ => marginalRight (PXY i)) N γ g z.2)) -
            rectangularGaussianCoefficientTargetRawProduct PXY EX EY joint
              (pairBonamiSmoothedLeft
                (fun i : ℕ => marginalLeft (PXY i)) N γ f)
              (fun y : NonemptyTensorPowerType Y N =>
                1 -
                  pairBonamiSmoothedRight
                    (fun i : ℕ => marginalRight (PXY i)) N γ g y)|
          ≤ ηχLower →
        rectangularGaussianPairTargetTruncMean
            (gaussianCoefficientScalarTarget
              EX N
              (pairBonamiSmoothedLeft
                (fun i : ℕ => marginalLeft (PXY i)) N γ f))
            (gaussianCoefficientScalarTarget
              EY N
              (fun y : NonemptyTensorPowerType Y N =>
                1 -
                  pairBonamiSmoothedRight
                    (fun i : ℕ => marginalRight (PXY i)) N γ g y))
          ≤ ζLower →
        stabThrMin₂ ρ
            ((marginalLeft (pairTensorPrefixMass PXY N)).avg f)
            ((marginalRight (pairTensorPrefixMass PXY N)).avg g) - ε
          ≤ pairAvg (pairTensorPrefixMass PXY N) f g ∧
        pairAvg (pairTensorPrefixMass PXY N) f g
          ≤
            stabThrMax₂ ρ
              ((marginalLeft (pairTensorPrefixMass PXY N)).avg f)
              ((marginalRight (pairTensorPrefixMass PXY N)).avg g) + ε := by
  rcases
      exists_gamma_pairTwoFunctionTwoSided_of_finiteSVD_and_rectangularGaussianCoefficientTargets
        PXY EX EY hρ hmax hε f g hfg with
    ⟨γ, hγ0, hγ1, hcore⟩
  refine ⟨γ, hγ0, hγ1, ?_⟩
  intro ηχUpper ζUpper ηχLower ζLower C hC joint hGaussian hprob
    hfst hsnd hLR hbudgetUpper hbudgetLower
    hupperRawProduct hupperTrunc hlowerRawProduct hlowerTrunc
  have : IsProbabilityMeasure joint := hprob
  let smoothedF : NonemptyTensorPowerType X N → ℝ :=
    pairBonamiSmoothedLeft (fun i : ℕ => marginalLeft (PXY i)) N γ f
  let smoothedG : NonemptyTensorPowerType Y N → ℝ :=
    pairBonamiSmoothedRight (fun i : ℕ => marginalRight (PXY i)) N γ g
  have hupperProduct :
      |pairAvg (pairTensorPrefixMass PXY N) smoothedF smoothedG -
          rectangularGaussianClampedTargetProduct joint
            (gaussianCoefficientScalarTarget EX N smoothedF)
            (gaussianCoefficientScalarTarget EY N smoothedG)|
        ≤ ηχUpper + (ζUpper + 2 * Real.sqrt ζUpper) := by
    exact
      abs_sub_rectangularGaussianCoefficientClampedTarget_le_of_rawProduct_and_pairTruncMean
        PXY EX EY joint hfst hsnd smoothedF smoothedG
        (by simpa [smoothedF, smoothedG] using hupperRawProduct)
        (by simpa [smoothedF, smoothedG] using hupperTrunc)
  have hlowerProduct :
      |(pairTensorPrefixMass PXY N).avg
          (fun z => smoothedF z.1 * (1 - smoothedG z.2)) -
          rectangularGaussianClampedTargetProduct joint
            (gaussianCoefficientScalarTarget EX N smoothedF)
            (gaussianCoefficientScalarTarget
              EY N (fun y : NonemptyTensorPowerType Y N => 1 - smoothedG y))|
        ≤ ηχLower + (ζLower + 2 * Real.sqrt ζLower) := by
    exact
      abs_sub_rectangularGaussianCoefficientClampedTarget_le_of_rawProduct_and_pairTruncMean
        PXY EX EY joint hfst hsnd smoothedF
        (fun y : NonemptyTensorPowerType Y N => 1 - smoothedG y)
        (by simpa [smoothedF, smoothedG] using hlowerRawProduct)
        (by simpa [smoothedF, smoothedG] using hlowerTrunc)
  exact
    hcore
      (ηχUpper + (ζUpper + 2 * Real.sqrt ζUpper))
      ζUpper
      (ηχLower + (ζLower + 2 * Real.sqrt ζLower))
      ζLower
      C hC joint hGaussian hfst hsnd hLR
      hbudgetUpper hbudgetLower
      hupperProduct
      (by simpa [smoothedF, smoothedG] using hupperTrunc)
      hlowerProduct
      (by simpa [smoothedF, smoothedG] using hlowerTrunc)

end CompleteFiniteOrthonormalEnsemble

end

end Invariance.Mossel
