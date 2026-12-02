import Invariance.Mossel.MIST.Pair.DiagonalFinal
import Invariance.Mossel.MIST.Pair.FiniteSVD

/-!
# Pair MIST transfer from the finite SVD

`Invariance.Mossel.MIST.Pair.DiagonalFinal` takes a diagonal one-coordinate pair basis as a
hypothesis. This file obtains that basis from the finite SVD construction in
`Invariance.Mossel.MIST.Pair.FiniteSVD`, so the pair transfer for Mossel's Theorem 6.3 (Majority
Is Stablest, MIST) proved here does not assume diagonalizing coefficient changes.
-/

namespace Invariance.Mossel


open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace CompleteFiniteOrthonormalEnsemble

variable {X Y Γ : Type*} [Fintype X] [Fintype Y] [Fintype Γ]

/--
The finite SVD construction supplies the weighted diagonal product law used by
the Bonami smoothing step in Mossel's Theorem 6.3.
-/
theorem pairBonamiWeightedDiagonalProductLaw_of_finiteSVD
    {m N : ℕ}
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble (marginalLeft (PXY i)) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble (marginalRight (PXY i)) m)
    {ρ : ℝ}
    (hρ0 : 0 ≤ ρ)
    (hmax : ∀ i : ℕ, FiniteProbabilityMass.maxCorrelationAtMost (PXY i) ρ)
    (f : NonemptyTensorPowerType X N → ℝ)
    (g : NonemptyTensorPowerType Y N → ℝ) :
    PairBonamiWeightedDiagonalProductLaw PXY
      (fun i : ℕ => marginalLeft (PXY i))
      (fun i : ℕ => marginalRight (PXY i))
      (fun i : ℕ =>
        (EX i).changeBasis (centeredPairSVDLeftMatrix (PXY i) (EX i) (EY i)))
      (fun i : ℕ =>
        (EY i).changeBasis (centeredPairSVDRightMatrix (PXY i) (EX i) (EY i)))
      N ρ
      (pairTensorPrefixMultiIndexWeight
        (fun i : ℕ => centeredPairSVDWeight (PXY i) (EX i) (EY i)) N)
      f g := by
  exact pairBonamiWeightedDiagonalProductLaw_of_coordinateDiagonalBasis_maxCorrelationAtMost
    PXY
    (fun i : ℕ =>
      (EX i).changeBasis (centeredPairSVDLeftMatrix (PXY i) (EX i) (EY i)))
    (fun i : ℕ =>
      (EY i).changeBasis (centeredPairSVDRightMatrix (PXY i) (EX i) (EY i)))
    (fun i : ℕ => centeredPairSVDWeight (PXY i) (EX i) (EY i))
    hρ0 hmax
    (pairCoordinateDiagonalBasis_finiteSVD PXY EX EY) N f g

/--
The finite SVD and maximal-correlation hypotheses give a Bonami parameter `γ` with the
product-smoothing error bound of Mossel's Lemma 6.1, for the left/right pair source.
-/
theorem exists_gamma_pairBonamiProductSmoothingError_of_finiteSVD
    {m N : ℕ}
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble (marginalLeft (PXY i)) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble (marginalRight (PXY i)) m)
    {ρ ε : ℝ}
    (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1)
    (hmax : ∀ i : ℕ, FiniteProbabilityMass.maxCorrelationAtMost (PXY i) ρ)
    (hε : 0 < ε)
    (f : NonemptyTensorPowerType X N → ℝ)
    (g : NonemptyTensorPowerType Y N → ℝ)
    (hfg : PairFunctionsMemIccLeftRight f g) :
    ∃ γ : ℝ,
      0 < γ ∧ γ < 1 ∧
        PairBonamiProductSmoothingError PXY
          (fun i : ℕ => marginalLeft (PXY i))
          (fun i : ℕ => marginalRight (PXY i))
          N γ ε f g := by
  exact exists_gamma_pairBonamiProductSmoothingError_of_weightedDiagonalProductLaw
    PXY
    (fun i : ℕ => marginalLeft (PXY i))
    (fun i : ℕ => marginalRight (PXY i))
    (fun i : ℕ =>
      (EX i).changeBasis (centeredPairSVDLeftMatrix (PXY i) (EX i) (EY i)))
    (fun i : ℕ =>
      (EY i).changeBasis (centeredPairSVDRightMatrix (PXY i) (EX i) (EY i)))
    (pairTensorPrefixMultiIndexWeight
      (fun i : ℕ => centeredPairSVDWeight (PXY i) (EX i) (EY i)) N)
    hρ0 hρ1 hε f g hfg
    (pairBonamiWeightedDiagonalProductLaw_of_finiteSVD
      PXY EX EY hρ0 hmax f g)

/--
The pair MIST transfer with the diagonalizing one-coordinate bases constructed by finite SVD.

This is the transfer of `Invariance.Mossel.MIST.Pair.DiagonalFinal` without the
`PairCoordinateDiagonalBasis` hypothesis. The remaining hypotheses are the smoothed `χ`/`ζ`
estimates and the clamped Borell target bounds of the final deterministic transfer.
-/
theorem exists_gamma_pairTwoFunctionTwoSided_of_finiteSVD_and_smoothedTruncProduct
    {m N : ℕ}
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
      ∀ (rUpper rLower : FiniteProbabilityMass Γ)
        {τ K : ℝ}
        {cχUpper CχUpper cζUpper CζUpper : ℝ}
        {cχLower CχLower cζLower CζLower : ℝ},
          0 ≤ τ →
          0 < cχUpper → 0 < CχUpper →
          0 < cζUpper → 0 < CζUpper →
          0 < cχLower → 0 < CχLower →
          0 < cζLower → 0 < CζLower →
          0 < K →
          τ ≤ (((ε / 2) / 2) / CχUpper) ^ (K / (cχUpper * γ)) →
          τ ≤ ((((ε / 2) / 8) ^ (2 : ℕ)) / CζUpper) ^
            (K / (cζUpper * γ)) →
          τ ≤ (((ε / 2) / 2) / CχLower) ^ (K / (cχLower * γ)) →
          τ ≤ ((((ε / 2) / 8) ^ (2 : ℕ)) / CζLower) ^
            (K / (cζLower * γ)) →
          ∀ replUpper replLower : Γ → Fin 2 → ℝ,
            |(pairTensorPrefixMass PXY N).avg
                (fun z =>
                  truncProd
                    (FiniteProbabilityMass.pairLiftVector
                      (pairBonamiSmoothedLeft
                        (fun i : ℕ => marginalLeft (PXY i)) N γ f)
                      (pairBonamiSmoothedRight
                        (fun i : ℕ => marginalRight (PXY i)) N γ g) z)) -
                rUpper.avg (fun ξ : Γ => truncProd (replUpper ξ))|
              ≤ CχUpper * τ ^ (cχUpper * γ / K) →
            |(pairTensorPrefixMass PXY N).avg
                (fun z =>
                  trunc
                    (FiniteProbabilityMass.pairLiftVector
                      (pairBonamiSmoothedLeft
                        (fun i : ℕ => marginalLeft (PXY i)) N γ f)
                      (pairBonamiSmoothedRight
                        (fun i : ℕ => marginalRight (PXY i)) N γ g) z)) -
                rUpper.avg (fun ξ : Γ => trunc (replUpper ξ))|
              ≤ CζUpper * τ ^ (cζUpper * γ / K) →
            |(marginalLeft (pairTensorPrefixMass PXY N)).avg
                (pairBonamiSmoothedLeft
                  (fun i : ℕ => marginalLeft (PXY i)) N γ f) -
                rUpper.avg (fun ξ : Γ => replUpper ξ 0)| ≤ (ε / 2) / 8 →
            |(marginalRight (pairTensorPrefixMass PXY N)).avg
                (pairBonamiSmoothedRight
                  (fun i : ℕ => marginalRight (PXY i)) N γ g) -
                rUpper.avg (fun ξ : Γ => replUpper ξ 1)| ≤ (ε / 2) / 8 →
            rUpper.avg
                (fun ξ : Γ => clamp01 (replUpper ξ 0) * clamp01 (replUpper ξ 1))
              ≤
            stabThrMax₂ ρ
              (rUpper.avg (fun ξ : Γ => clamp01 (replUpper ξ 0)))
              (rUpper.avg (fun ξ : Γ => clamp01 (replUpper ξ 1))) →
            |(pairTensorPrefixMass PXY N).avg
                (fun z =>
                  truncProd
                    (FiniteProbabilityMass.pairLiftComplementVector
                      (pairBonamiSmoothedLeft
                        (fun i : ℕ => marginalLeft (PXY i)) N γ f)
                      (pairBonamiSmoothedRight
                        (fun i : ℕ => marginalRight (PXY i)) N γ g) z)) -
                rLower.avg (fun ξ : Γ => truncProd (replLower ξ))|
              ≤ CχLower * τ ^ (cχLower * γ / K) →
            |(pairTensorPrefixMass PXY N).avg
                (fun z =>
                  trunc
                    (FiniteProbabilityMass.pairLiftComplementVector
                      (pairBonamiSmoothedLeft
                        (fun i : ℕ => marginalLeft (PXY i)) N γ f)
                      (pairBonamiSmoothedRight
                        (fun i : ℕ => marginalRight (PXY i)) N γ g) z)) -
                rLower.avg (fun ξ : Γ => trunc (replLower ξ))|
              ≤ CζLower * τ ^ (cζLower * γ / K) →
            |(marginalLeft (pairTensorPrefixMass PXY N)).avg
                (pairBonamiSmoothedLeft
                  (fun i : ℕ => marginalLeft (PXY i)) N γ f) -
                rLower.avg (fun ξ : Γ => replLower ξ 0)| ≤ (ε / 2) / 8 →
            |(pairTensorPrefixMass PXY N).avg
                (fun z =>
                  1 -
                    FiniteProbabilityMass.pairLiftRight
                      (pairBonamiSmoothedRight
                        (fun i : ℕ => marginalRight (PXY i)) N γ g) z) -
                rLower.avg (fun ξ : Γ => replLower ξ 1)| ≤ (ε / 2) / 8 →
            rLower.avg
                (fun ξ : Γ => clamp01 (replLower ξ 0) * clamp01 (replLower ξ 1))
              ≤
            stabThrMax₂ ρ
              (rLower.avg (fun ξ : Γ => clamp01 (replLower ξ 0)))
              (rLower.avg (fun ξ : Γ => clamp01 (replLower ξ 1))) →
            stabThrMin₂ ρ
                ((marginalLeft (pairTensorPrefixMass PXY N)).avg f)
                ((marginalRight (pairTensorPrefixMass PXY N)).avg g) - ε
              ≤ pairAvg (pairTensorPrefixMass PXY N) f g ∧
            pairAvg (pairTensorPrefixMass PXY N) f g
              ≤
                stabThrMax₂ ρ
                  ((marginalLeft (pairTensorPrefixMass PXY N)).avg f)
                  ((marginalRight (pairTensorPrefixMass PXY N)).avg g) + ε := by
  exact
    exists_gamma_pairTwoFunctionTwoSided_of_coordinateDiagonalBasis_and_smoothedTruncProduct
      (X := X) (Y := Y) (Γ := Γ) (m := m) (N := N)
      PXY
      (fun i : ℕ =>
        (EX i).changeBasis (centeredPairSVDLeftMatrix (PXY i) (EX i) (EY i)))
      (fun i : ℕ =>
        (EY i).changeBasis (centeredPairSVDRightMatrix (PXY i) (EX i) (EY i)))
      (fun i : ℕ => centeredPairSVDWeight (PXY i) (EX i) (EY i))
      hρ hmax (pairCoordinateDiagonalBasis_finiteSVD PXY EX EY)
      hε f g hfg

end CompleteFiniteOrthonormalEnsemble

end

end Invariance.Mossel
