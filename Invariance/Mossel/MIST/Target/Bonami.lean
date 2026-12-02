import Invariance.Mossel.MIST.Target.Assembly
import Invariance.Mossel.MIST.Bonami.ComplementCoefficients

/-!
# Gaussian coefficient targets of the Bonami-smoothed pair

Part of the proof of Theorem 6.3 of Mossel, "Gaussian bounds for noise correlation of
functions" (MIST, Majority Is Stablest, in Lean names). This file applies
`twoFunctionTwoSided_of_smoothing_and_gaussianCoefficientTargets_powerLaw` to the Bonami-smoothed
functions `bonamiSmoothedFirst`, `bonamiSmoothedSecond` used in that proof. Their range in
`[0, 1]` and the preservation of means are proved here, so the remaining hypotheses are the
product-smoothing estimate and the power-law bounds on the Gaussian coefficient product (`χ`) and
clamp (`ζ`) errors.
-/

namespace Invariance.Mossel


open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace CompleteFiniteOrthonormalEnsemble

variable {Ω : Type*} [Fintype Ω]
variable {m n : ℕ}

/-- The upper pair `(T f, T g)` of Bonami-smoothed functions, as a `Fin 2`-valued function
(`bonamiPairSmoothVector`). -/
def bonamiGaussianUpperTargetVector
    (PR : ℕ → FiniteProbabilityMass Ω) (γ : ℝ)
    (f g : NonemptyTensorPowerType Ω (n + 1) → ℝ) :
    NonemptyTensorPowerType Ω (n + 1) → Fin 2 → ℝ :=
  bonamiPairSmoothVector PR γ f g

/-- The lower pair `(T f, 1 - T g)` of Bonami-smoothed functions, as a `Fin 2`-valued function. -/
def bonamiGaussianLowerTargetVector
    (PR : ℕ → FiniteProbabilityMass Ω) (γ : ℝ)
    (f g : NonemptyTensorPowerType Ω (n + 1) → ℝ) :
    NonemptyTensorPowerType Ω (n + 1) → Fin 2 → ℝ :=
  complementPairVector (bonamiSmoothedFirst PR γ f g)
    (bonamiSmoothedSecond PR γ f g)

end CompleteFiniteOrthonormalEnsemble

namespace FiniteProbabilityMass

variable {Ω : Type*} [Fintype Ω]
variable {m n : ℕ}

/--
The two-sided two-function conclusion `CompleteSourceMISTTwoFunctionConclusion PR ρ ε f g` for
`[0, 1]`-valued `f, g`, given `0 < γ < 1`, the product-smoothing estimate
`BonamiProductSmoothingError PR n γ ε f g`, power-law bounds `Cχ τ^{cχ γ / K}` on the correlated
Gaussian product errors and `Cζ τ^{cζ γ / K}` on the clamp errors of the Gaussian coefficient
targets of the upper and lower Bonami-smoothed pairs, and
`τ ≤ completeSourceMistTauThreshold ε γ K ...`.
-/
theorem twoFunctionTwoSided_of_bonamiSmoothing_and_gaussianCoefficientTargets_powerLaw
    (PR : ℕ → FiniteProbabilityMass Ω)
    (ER : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (PR i) m)
    {ρ ε τ γ K : ℝ}
    {cχUpper CχUpper cζUpper CζUpper cχLower CχLower cζLower CζLower : ℝ}
    (hρ : 0 < ρ ∧ ρ < 1)
    (hε : 0 < ε)
    (hτ : 0 < τ)
    (hγ0 : 0 < γ)
    (hγ1 : γ < 1)
    (hK : 0 < K)
    (hcχUpper : 0 < cχUpper)
    (hCχUpper : 0 < CχUpper)
    (hcζUpper : 0 < cζUpper)
    (hCζUpper : 0 < CζUpper)
    (hcχLower : 0 < cχLower)
    (hCχLower : 0 < CχLower)
    (hcζLower : 0 < cζLower)
    (hCζLower : 0 < CζLower)
    (hτle :
      τ ≤
        completeSourceMistTauThreshold ε γ K
          cχUpper CχUpper cζUpper CζUpper
          cχLower CχLower cζLower CζLower)
    (f g : NonemptyTensorPowerType Ω (n + 1) → ℝ)
    (hfg : CompleteFiniteOrthonormalEnsemble.PairFunctionsMemIcc f g)
    (hsmoothProduct :
      CompleteFiniteOrthonormalEnsemble.BonamiProductSmoothingError
        PR n γ ε f g)
    (hupperProduct :
      |(tensorPrefixMass PR (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            CompleteFiniteOrthonormalEnsemble.bonamiSmoothedFirst PR γ f g x *
              CompleteFiniteOrthonormalEnsemble.bonamiSmoothedSecond PR γ f g x) -
          CompleteFiniteOrthonormalEnsemble.gaussianCoefficientTargetProduct
            ER (n + 1)
            (CompleteFiniteOrthonormalEnsemble.bonamiGaussianUpperTargetVector
              PR γ f g) ρ 0 1|
        ≤ CχUpper * τ ^ (cχUpper * γ / K))
    (hupperTrunc :
      CompleteFiniteOrthonormalEnsemble.gaussianCoefficientTargetPairTruncMean
        ER (n + 1)
          (CompleteFiniteOrthonormalEnsemble.bonamiGaussianUpperTargetVector
            PR γ f g) 0 1
        ≤ CζUpper * τ ^ (cζUpper * γ / K))
    (hlowerProduct :
      |(tensorPrefixMass PR (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            CompleteFiniteOrthonormalEnsemble.bonamiSmoothedFirst PR γ f g x *
              (1 - CompleteFiniteOrthonormalEnsemble.bonamiSmoothedSecond
                PR γ f g x)) -
          CompleteFiniteOrthonormalEnsemble.gaussianCoefficientTargetProduct
            ER (n + 1)
            (CompleteFiniteOrthonormalEnsemble.bonamiGaussianLowerTargetVector
              PR γ f g) ρ 0 1|
        ≤ CχLower * τ ^ (cχLower * γ / K))
    (hlowerTrunc :
      CompleteFiniteOrthonormalEnsemble.gaussianCoefficientTargetPairTruncMean
        ER (n + 1)
          (CompleteFiniteOrthonormalEnsemble.bonamiGaussianLowerTargetVector
            PR γ f g) 0 1
        ≤ CζLower * τ ^ (cζLower * γ / K)) :
    CompleteSourceMISTTwoFunctionConclusion PR ρ ε f g := by
  let smoothedF :
      NonemptyTensorPowerType Ω (n + 1) → ℝ :=
    CompleteFiniteOrthonormalEnsemble.bonamiSmoothedFirst PR γ f g
  let smoothedG :
      NonemptyTensorPowerType Ω (n + 1) → ℝ :=
    CompleteFiniteOrthonormalEnsemble.bonamiSmoothedSecond PR γ f g
  let upperVector :
      NonemptyTensorPowerType Ω (n + 1) → Fin 2 → ℝ :=
    CompleteFiniteOrthonormalEnsemble.bonamiGaussianUpperTargetVector PR γ f g
  let lowerVector :
      NonemptyTensorPowerType Ω (n + 1) → Fin 2 → ℝ :=
    CompleteFiniteOrthonormalEnsemble.bonamiGaussianLowerTargetVector PR γ f g
  have hη0 : 0 ≤ 1 - γ := by linarith
  have hη1 : 1 - γ ≤ 1 := by linarith
  have hpairRange :
      ∀ x : NonemptyTensorPowerType Ω (n + 1), ∀ j : Fin 2,
        0 ≤ upperVector x j ∧ upperVector x j ≤ 1 := by
    have h :=
      CompleteFiniteOrthonormalEnsemble.sourceBonamiSmoothVector_mem_Icc
        PR (n + 1) hη0 hη1
        (F := pairVector f g)
        (by simpa using pairVector_mem_Icc hfg.1 hfg.2)
    simpa [upperVector,
      CompleteFiniteOrthonormalEnsemble.bonamiGaussianUpperTargetVector,
      CompleteFiniteOrthonormalEnsemble.bonamiPairSmoothVector] using h
  have hsmoothedF :
      ∀ x : NonemptyTensorPowerType Ω (n + 1),
        0 ≤ smoothedF x ∧ smoothedF x ≤ 1 := by
    intro x
    simpa [smoothedF, upperVector,
      CompleteFiniteOrthonormalEnsemble.bonamiGaussianUpperTargetVector,
      CompleteFiniteOrthonormalEnsemble.bonamiSmoothedFirst] using
      hpairRange x (0 : Fin 2)
  have hsmoothedG :
      ∀ x : NonemptyTensorPowerType Ω (n + 1),
        0 ≤ smoothedG x ∧ smoothedG x ≤ 1 := by
    intro x
    simpa [smoothedG, upperVector,
      CompleteFiniteOrthonormalEnsemble.bonamiGaussianUpperTargetVector,
      CompleteFiniteOrthonormalEnsemble.bonamiSmoothedSecond] using
      hpairRange x (1 : Fin 2)
  have hmeanF :
      (tensorPrefixMass PR (n + 1)).avg smoothedF =
        (tensorPrefixMass PR (n + 1)).avg f := by
    simpa [smoothedF] using
      CompleteFiniteOrthonormalEnsemble.avg_bonamiSmoothedFirst_eq_avg PR ER γ f g
  have hmeanG :
      (tensorPrefixMass PR (n + 1)).avg smoothedG =
        (tensorPrefixMass PR (n + 1)).avg g := by
    simpa [smoothedG] using
      CompleteFiniteOrthonormalEnsemble.avg_bonamiSmoothedSecond_eq_avg PR ER γ f g
  have hsmoothProduct' :
      |(tensorPrefixMass PR (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) => f x * g x) -
        (tensorPrefixMass PR (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            smoothedF x * smoothedG x)| ≤ ε / 2 := by
    simpa [CompleteFiniteOrthonormalEnsemble.BonamiProductSmoothingError,
      smoothedF, smoothedG] using hsmoothProduct
  have hupperProduct' :
      |(tensorPrefixMass PR (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            smoothedF x * smoothedG x) -
          CompleteFiniteOrthonormalEnsemble.gaussianCoefficientTargetProduct
            ER (n + 1) (pairVector smoothedF smoothedG) ρ 0 1|
        ≤ CχUpper * τ ^ (cχUpper * γ / K) := by
    have hpair :=
      CompleteFiniteOrthonormalEnsemble.pairVector_bonamiSmoothed_eq_bonamiPairSmoothVector
        PR γ f g
    simpa [smoothedF, smoothedG, upperVector,
      CompleteFiniteOrthonormalEnsemble.bonamiGaussianUpperTargetVector,
      hpair] using hupperProduct
  have hupperTrunc' :
      CompleteFiniteOrthonormalEnsemble.gaussianCoefficientTargetPairTruncMean
        ER (n + 1) (pairVector smoothedF smoothedG) 0 1
          ≤ CζUpper * τ ^ (cζUpper * γ / K) := by
    have hpair :=
      CompleteFiniteOrthonormalEnsemble.pairVector_bonamiSmoothed_eq_bonamiPairSmoothVector
        PR γ f g
    simpa [smoothedF, smoothedG, upperVector,
      CompleteFiniteOrthonormalEnsemble.bonamiGaussianUpperTargetVector,
      hpair] using hupperTrunc
  have hlowerProduct' :
      |(tensorPrefixMass PR (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            smoothedF x * (1 - smoothedG x)) -
          CompleteFiniteOrthonormalEnsemble.gaussianCoefficientTargetProduct
            ER (n + 1) (complementPairVector smoothedF smoothedG) ρ 0 1|
        ≤ CχLower * τ ^ (cχLower * γ / K) := by
    simpa [smoothedF, smoothedG, lowerVector,
      CompleteFiniteOrthonormalEnsemble.bonamiGaussianLowerTargetVector] using
      hlowerProduct
  have hlowerTrunc' :
      CompleteFiniteOrthonormalEnsemble.gaussianCoefficientTargetPairTruncMean
        ER (n + 1) (complementPairVector smoothedF smoothedG) 0 1
          ≤ CζLower * τ ^ (cζLower * γ / K) := by
    simpa [smoothedF, smoothedG, lowerVector,
      CompleteFiniteOrthonormalEnsemble.bonamiGaussianLowerTargetVector] using
      hlowerTrunc
  exact
    twoFunctionTwoSided_of_smoothing_and_gaussianCoefficientTargets_powerLaw
      PR ER hρ hε hτ hγ0 hK
      hcχUpper hCχUpper hcζUpper hCζUpper
      hcχLower hCχLower hcζLower hCζLower hτle
      f g smoothedF smoothedG hsmoothedF hsmoothedG
      hmeanF hmeanG hsmoothProduct'
      hupperProduct' hupperTrunc' hlowerProduct' hlowerTrunc'

end FiniteProbabilityMass

end

end Invariance.Mossel
