import Invariance.Mossel.MIST.Pair.GaussianRawRoute
import Invariance.Mossel.MIST.Rectangular.Complement

/-!
# Pair MIST transfer from one raw Gaussian coefficient estimate

The lower bound in Mossel's Theorem 6.3 (Majority Is Stablest, MIST) applies the upper argument to
`(f, 1 - g)`. For rectangular coefficient-polynomial targets, the lower raw-product and `ζ`
estimates follow from the upper ones by complement algebra. This file proves the resulting form of
the transfer: the two-sided conclusion requires only the upper raw product estimate and the
corresponding target truncation budget.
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
The finite-SVD left/right MIST transfer from a single upper raw rectangular Gaussian coefficient
product estimate.

The estimates for the lower pair `(f, 1 - g)` are derived in the proof from the complement
identities for finite products and Gaussian coefficient targets.
-/
theorem exists_gamma_pairTwoFunctionTwoSided_of_finiteSVD_and_rectangularGaussianCoefficientUpperRawTarget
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
      ∀ (ηχ ζ : ℝ)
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
        truncReplacementTransferError (ηχ + (ζ + 2 * Real.sqrt ζ)) 0 0 ζ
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
          ≤ ηχ →
        rectangularGaussianPairTargetTruncMean
            (gaussianCoefficientScalarTarget
              EX N
              (pairBonamiSmoothedLeft
                (fun i : ℕ => marginalLeft (PXY i)) N γ f))
            (gaussianCoefficientScalarTarget
              EY N
              (pairBonamiSmoothedRight
                (fun i : ℕ => marginalRight (PXY i)) N γ g))
          ≤ ζ →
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
      exists_gamma_pairTwoFunctionTwoSided_of_finiteSVD_and_rectangularGaussianCoefficientRawTargets
        PXY EX EY hρ hmax hε f g hfg with
    ⟨γ, hγ0, hγ1, hcore⟩
  refine ⟨γ, hγ0, hγ1, ?_⟩
  intro ηχ ζ C hC joint hGaussian hprob hfst hsnd hLR hbudget
    hupperRawProduct hupperTrunc
  have : IsProbabilityMeasure joint := hprob
  let smoothedF : NonemptyTensorPowerType X N → ℝ :=
    pairBonamiSmoothedLeft (fun i : ℕ => marginalLeft (PXY i)) N γ f
  let smoothedG : NonemptyTensorPowerType Y N → ℝ :=
    pairBonamiSmoothedRight (fun i : ℕ => marginalRight (PXY i)) N γ g
  have hlowerRawProduct :
      |(pairTensorPrefixMass PXY N).avg
          (fun z =>
            smoothedF z.1 * (1 - smoothedG z.2)) -
          rectangularGaussianCoefficientTargetRawProduct PXY EX EY joint
            smoothedF
            (fun y : NonemptyTensorPowerType Y N => 1 - smoothedG y)|
        ≤ ηχ := by
    exact
      abs_lowerComplementRawProduct_sub_of_upperRawProduct
        PXY EX EY joint hfst hsnd smoothedF smoothedG
        (by simpa [smoothedF, smoothedG] using hupperRawProduct)
  have hlowerTrunc :
      rectangularGaussianPairTargetTruncMean
          (gaussianCoefficientScalarTarget EX N smoothedF)
          (gaussianCoefficientScalarTarget
            EY N (fun y : NonemptyTensorPowerType Y N => 1 - smoothedG y))
        ≤ ζ := by
    rw [rectangularGaussianPairTargetTruncMean_coefficient_one_sub_right]
    simpa [smoothedF, smoothedG] using hupperTrunc
  exact
    hcore ηχ ζ ηχ ζ C hC joint hGaussian hprob hfst hsnd hLR
      hbudget hbudget
      (by simpa [smoothedF, smoothedG] using hupperRawProduct)
      (by simpa [smoothedF, smoothedG] using hupperTrunc)
      hlowerRawProduct
      hlowerTrunc

end CompleteFiniteOrthonormalEnsemble

end

end Invariance.Mossel
