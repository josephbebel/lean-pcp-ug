import Invariance.Mossel.MIST.Pair.DiagonalTensorization

/-!
# Pair MIST transfer from coordinate diagonal basis data

This file combines the finite diagonal tensorization step with the left/right transfer in the
proof of Mossel's Theorem 6.3 (Majority Is Stablest, MIST). The main theorem assumes the
one-coordinate diagonal basis identity of the paper together with the one-coordinate
maximal-correlation bound; the weighted diagonal product law used by the Bonami smoothing step is
constructed in the proof.
-/

namespace Invariance.Mossel


open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace CompleteFiniteOrthonormalEnsemble

variable {X Y Γ : Type*} [Fintype X] [Fintype Y] [Fintype Γ]

/--
The pair MIST transfer from coordinate diagonal basis data.

This is the finite argument of Mossel's Theorem 6.3 after the SVD step: once every one-coordinate
correlated source has diagonal left/right complete bases and maximal correlation at most `ρ`, the
Bonami smoothing parameter `γ` can be chosen from those data. The remaining hypotheses are the
smoothed `χ`/`ζ` estimates and the clamped Borell target bounds of the pair transfer in
`Invariance.Mossel.MIST.Pair.FinalAssembly`.
-/
theorem exists_gamma_pairTwoFunctionTwoSided_of_coordinateDiagonalBasis_and_smoothedTruncProduct
    {m N : ℕ}
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble (marginalLeft (PXY i)) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble (marginalRight (PXY i)) m)
    (w : ℕ → Fin (m + 1) → ℝ)
    {ρ ε : ℝ}
    (hρ : 0 < ρ ∧ ρ < 1)
    (hmax : ∀ i : ℕ, FiniteProbabilityMass.maxCorrelationAtMost (PXY i) ρ)
    (Hdiag : PairCoordinateDiagonalBasis PXY EX EY w)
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
  let W : MultiIndex (N + 1) m → ℝ := pairTensorPrefixMultiIndexWeight w N
  have Hlaw :
      PairBonamiWeightedDiagonalProductLaw PXY
        (fun i : ℕ => marginalLeft (PXY i))
        (fun i : ℕ => marginalRight (PXY i))
        EX EY N ρ W f g :=
    pairBonamiWeightedDiagonalProductLaw_of_coordinateDiagonalBasis_maxCorrelationAtMost
      PXY EX EY w hρ.1.le hmax Hdiag N f g
  exact
    FiniteProbabilityMass.exists_gamma_pairTwoFunctionTwoSided_of_marginalWeightedDiagonalProductLaw_and_smoothedTruncProduct
      (X := X) (Y := Y) (Γ := Γ) (m := m) (N := N)
      PXY EX EY W hρ hε f g hfg Hlaw

end CompleteFiniteOrthonormalEnsemble

end

end Invariance.Mossel
