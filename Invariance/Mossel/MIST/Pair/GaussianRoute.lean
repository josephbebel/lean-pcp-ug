import Invariance.Mossel.MIST.Rectangular.CoefficientTarget
import Invariance.Mossel.MIST.Pair.SVDAssembly

/-!
# Pair MIST transfer through rectangular Gaussian coefficient targets

This file connects the finite-SVD Bonami smoothing step of the proof of Mossel's Theorem 6.3
(Majority Is Stablest, MIST) to the rectangular Gaussian coefficient-target transfer. The theorem
below chooses the Bonami parameter from the finite SVD and maximal-correlation data, proves the
range and mean-preservation facts for the smoothed functions, and leaves as hypotheses only the
Gaussian coefficient `χ`/`ζ` estimates for the upper pair `(f, g)` and the lower pair
`(f, 1 - g)`.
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
The finite-SVD left/right MIST transfer through the rectangular Gaussian coefficient targets.

The finite SVD and maximal-correlation hypotheses choose the Bonami smoothing parameter `γ` and
bound the product-smoothing loss. For that `γ`, rectangular Gaussian coefficient product
estimates and Gaussian truncation estimates imply the two-sided conclusion of Mossel's
Theorem 6.3.
-/
theorem exists_gamma_pairTwoFunctionTwoSided_of_finiteSVD_and_rectangularGaussianCoefficientTargets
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
        truncReplacementTransferError ηχUpper 0 0 ζUpper ≤ ε / 2 →
        truncReplacementTransferError ηχLower 0 0 ζLower ≤ ε / 2 →
        |pairAvg (pairTensorPrefixMass PXY N)
            (pairBonamiSmoothedLeft
              (fun i : ℕ => marginalLeft (PXY i)) N γ f)
            (pairBonamiSmoothedRight
              (fun i : ℕ => marginalRight (PXY i)) N γ g) -
            rectangularGaussianClampedTargetProduct joint
              (gaussianCoefficientScalarTarget
                EX N
                (pairBonamiSmoothedLeft
                  (fun i : ℕ => marginalLeft (PXY i)) N γ f))
              (gaussianCoefficientScalarTarget
                EY N
                (pairBonamiSmoothedRight
                  (fun i : ℕ => marginalRight (PXY i)) N γ g))|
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
            rectangularGaussianClampedTargetProduct joint
              (gaussianCoefficientScalarTarget
                EX N
                (pairBonamiSmoothedLeft
                  (fun i : ℕ => marginalLeft (PXY i)) N γ f))
              (gaussianCoefficientScalarTarget
                EY N
                (fun y : NonemptyTensorPowerType Y N =>
                  1 -
                    pairBonamiSmoothedRight
                      (fun i : ℕ => marginalRight (PXY i)) N γ g y))|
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
      exists_gamma_pairBonamiProductSmoothingError_of_finiteSVD
        PXY EX EY hρ.1.le hρ.2 hmax hε f g hfg with
    ⟨γ, hγ0, hγ1, hsmooth⟩
  refine ⟨γ, hγ0, hγ1, ?_⟩
  intro ηχUpper ζUpper ηχLower ζLower C hC joint hGaussian
    hfst hsnd hLR hbudgetUpper hbudgetLower
    hupperProduct hupperTrunc hlowerProduct hlowerTrunc
  have : IsGaussian joint := hGaussian
  let smoothedF : NonemptyTensorPowerType X N → ℝ :=
    pairBonamiSmoothedLeft (fun i : ℕ => marginalLeft (PXY i)) N γ f
  let smoothedG : NonemptyTensorPowerType Y N → ℝ :=
    pairBonamiSmoothedRight (fun i : ℕ => marginalRight (PXY i)) N γ g
  have hη0 : 0 ≤ 1 - γ := by linarith
  have hη1 : 1 - γ ≤ 1 := by linarith
  have hsmoothedF :
      ∀ x : NonemptyTensorPowerType X N,
        0 ≤ smoothedF x ∧ smoothedF x ≤ 1 := by
    simpa [smoothedF, pairBonamiSmoothedLeft]
      using
        FiniteProbabilityMass.tensorPrefixOp_bonamiNoiseOperator_mem_Icc
          (η := 1 - γ) hη0 hη1 N
          (fun i : ℕ => marginalLeft (PXY i))
          (fun x : NonemptyTensorPowerType X N => f x) hfg.1
  have hsmoothedG :
      ∀ y : NonemptyTensorPowerType Y N,
        0 ≤ smoothedG y ∧ smoothedG y ≤ 1 := by
    simpa [smoothedG, pairBonamiSmoothedRight]
      using
        FiniteProbabilityMass.tensorPrefixOp_bonamiNoiseOperator_mem_Icc
          (η := 1 - γ) hη0 hη1 N
          (fun i : ℕ => marginalRight (PXY i))
          (fun y : NonemptyTensorPowerType Y N => g y) hfg.2
  have hmeanF :
      (marginalLeft (pairTensorPrefixMass PXY N)).avg smoothedF =
        (marginalLeft (pairTensorPrefixMass PXY N)).avg f := by
    simpa [smoothedF] using
      FiniteProbabilityMass.avg_pairBonamiSmoothedLeft_eq_marginalLeft_avg
        PXY N γ f
  have hmeanG :
      (marginalRight (pairTensorPrefixMass PXY N)).avg smoothedG =
        (marginalRight (pairTensorPrefixMass PXY N)).avg g := by
    simpa [smoothedG] using
      FiniteProbabilityMass.avg_pairBonamiSmoothedRight_eq_marginalRight_avg
        PXY N γ g
  have hsmoothProduct :
      |pairAvg (pairTensorPrefixMass PXY N) f g -
          pairAvg (pairTensorPrefixMass PXY N) smoothedF smoothedG|
        ≤ ε / 2 := by
    simpa [smoothedF, smoothedG, PairBonamiProductSmoothingError,
      pairBonamiRawProductAvg, pairBonamiSmoothedProductAvg]
      using hsmooth
  exact
    Invariance.Mossel.FiniteProbabilityMass.pairTwoFunctionTwoSided_of_smoothing_and_rectangularGaussianCoefficientTargetTruncBounds
      PXY EX EY hρ hC joint hfst hsnd hLR
      f smoothedF g smoothedG hsmoothedF hsmoothedG hmeanF hmeanG
      hsmoothProduct hbudgetUpper hbudgetLower
      (by simpa [smoothedF, smoothedG] using hupperProduct)
      (by simpa [smoothedF, smoothedG] using hupperTrunc)
      (by simpa [smoothedF, smoothedG] using hlowerProduct)
      (by simpa [smoothedF, smoothedG] using hlowerTrunc)

end CompleteFiniteOrthonormalEnsemble

end

end Invariance.Mossel
