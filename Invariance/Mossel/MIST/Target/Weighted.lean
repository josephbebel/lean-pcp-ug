import Invariance.Mossel.MIST.Target.Bonami
import Invariance.Mossel.MIST.Bonami.WeightedSmoothing

/-!
# Weighted diagonal smoothing with Gaussian coefficient targets

Part of the proof of Theorem 6.3 of Mossel, "Gaussian bounds for noise correlation of
functions" (MIST, Majority Is Stablest, in Lean names). This file combines the finite smoothing
step, in the weighted diagonal form `BonamiWeightedDiagonalProductLaw` coming from the singular
value decomposition and the maximal correlation bound, with the Gaussian coefficient-target
argument. The product law chooses the Bonami smoothing parameter `γ` and bounds the smoothing
loss; the remaining hypotheses are the Gaussian coefficient `χ` (product) and `ζ` (clamp error)
estimates for the smoothed functions.
-/

namespace Invariance.Mossel


open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace CompleteFiniteOrthonormalEnsemble

variable {Ω : Type*} [Fintype Ω]
variable {m n : ℕ}

/--
For `[0, 1]`-valued `f, g` with a weighted diagonal product law and `0 < ρ < 1`, `ε > 0`, there is
`0 < γ < 1` such that the following holds: whenever `τ ≤ completeSourceMistTauThreshold ...` (all
constants positive) and the clamped correlated Gaussian products and the clamp errors of the
Bonami-smoothed upper and lower coefficient targets satisfy the power-law bounds
`Cχ τ^{cχ γ / K}` and `Cζ τ^{cζ γ / K}`, the two-sided two-function conclusion
`CompleteSourceMISTTwoFunctionConclusion PR ρ ε f g` holds.
-/
theorem exists_gamma_twoFunctionTwoSided_of_weightedDiagonalProductLaw_gaussianCoefficientTargets
    (PR : ℕ → FiniteProbabilityMass Ω)
    (ER : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (PR i) m)
    {ρ ε : ℝ} (w : MultiIndex ((n + 1) + 1) m → ℝ)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hε : 0 < ε)
    (f g : NonemptyTensorPowerType Ω (n + 1) → ℝ)
    (hfg : PairFunctionsMemIcc f g)
    (Hdiag : BonamiWeightedDiagonalProductLaw PR ER n ρ w f g) :
    ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧
      ∀ {τ K : ℝ}
        {cχUpper CχUpper cζUpper CζUpper cχLower CχLower cζLower CζLower : ℝ},
        0 < τ →
        0 < K →
        0 < cχUpper →
        0 < CχUpper →
        0 < cζUpper →
        0 < CζUpper →
        0 < cχLower →
        0 < CχLower →
        0 < cζLower →
        0 < CζLower →
        τ ≤
          completeSourceMistTauThreshold ε γ K
            cχUpper CχUpper cζUpper CζUpper
            cχLower CχLower cζLower CζLower →
        |(tensorPrefixMass PR (n + 1)).avg
            (fun x : NonemptyTensorPowerType Ω (n + 1) =>
              bonamiSmoothedFirst PR γ f g x *
                bonamiSmoothedSecond PR γ f g x) -
            gaussianCoefficientTargetProduct
              ER (n + 1) (bonamiGaussianUpperTargetVector PR γ f g) ρ 0 1|
          ≤ CχUpper * τ ^ (cχUpper * γ / K) →
        gaussianCoefficientTargetPairTruncMean
          ER (n + 1) (bonamiGaussianUpperTargetVector PR γ f g) 0 1
          ≤ CζUpper * τ ^ (cζUpper * γ / K) →
        |(tensorPrefixMass PR (n + 1)).avg
            (fun x : NonemptyTensorPowerType Ω (n + 1) =>
              bonamiSmoothedFirst PR γ f g x *
                (1 - bonamiSmoothedSecond PR γ f g x)) -
            gaussianCoefficientTargetProduct
              ER (n + 1) (bonamiGaussianLowerTargetVector PR γ f g) ρ 0 1|
          ≤ CχLower * τ ^ (cχLower * γ / K) →
        gaussianCoefficientTargetPairTruncMean
          ER (n + 1) (bonamiGaussianLowerTargetVector PR γ f g) 0 1
          ≤ CζLower * τ ^ (cζLower * γ / K) →
        CompleteSourceMISTTwoFunctionConclusion PR ρ ε f g := by
  rcases
      exists_gamma_bonamiProductSmoothingError_of_weightedDiagonalProductLaw
        PR ER w hρ.1.le hρ.2 hε f g hfg Hdiag with
    ⟨γ, hγ0, hγ1, hsmooth⟩
  refine ⟨γ, hγ0, hγ1, ?_⟩
  intro τ K cχUpper CχUpper cζUpper CζUpper
    cχLower CχLower cζLower CζLower
    hτ hK hcχUpper hCχUpper hcζUpper hCζUpper
    hcχLower hCχLower hcζLower hCζLower hτle
    hupperProduct hupperTrunc hlowerProduct hlowerTrunc
  exact
    Invariance.Mossel.FiniteProbabilityMass.twoFunctionTwoSided_of_bonamiSmoothing_and_gaussianCoefficientTargets_powerLaw
      PR ER hρ hε hτ hγ0 hγ1 hK
        hcχUpper hCχUpper hcζUpper hCζUpper
        hcχLower hCχLower hcζLower hCζLower hτle
        f g hfg hsmooth
        hupperProduct hupperTrunc hlowerProduct hlowerTrunc

end CompleteFiniteOrthonormalEnsemble

end

end Invariance.Mossel
