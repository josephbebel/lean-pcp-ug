import Invariance.Mossel.CJ.OrderedHybridStepData

/-!
# Theorem 4.2 bounds from explicit ordered hybrids

This file proves the coefficient-level power-law bounds of Theorem 4.2 of Mossel, *Gaussian
bounds for noise correlation of functions*, for `ζ = trunc` and `χ = truncProd`, when source and
target coordinates share the alphabet `Ω`. The hypotheses are a lower bound `α` on every nonzero
atom mass and degree-two moment matching of the source and target bases; the ordered-hybrid
replacement chain required by the bounds of `Invariance.Mossel.SmoothedTheorem.CJAssembly` is
constructed in the proofs (`exists_orderedHybridZetaStepData_chain`,
`exists_orderedHybridTransitionClampStepData_chain`).
-/

namespace Invariance.Mossel

open scoped BigOperators

open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace VectorMultilinearCoefficientModel
open ForMathlib

variable {Ω : Type*} [Fintype Ω]
variable {m n k : ℕ}

/--
Power-law bound for `ζ = trunc` under atom lower bounds and degree-two moment matching. For
`α > 0` and `K ≥ log (explicitZetaCjAbsorbBase α k) + 1` there are `c, C > 0` such that, with
`d = smoothedTruncationPowerDegree c K τ`, the averages of `ζ(Q)` under the source and target
laws differ by at most `C τ^{cγ/K}` whenever `0 < γ < 1`, `0 < τ < 1/2`, both evaluations take
values in `[0,1]^k`, the low-degree parts have componentwise second moment at most `1`, every
low-degree influence is at most `τ`, the low-degree variance is at most `1`, and the
high-degree variance is at most `e^{-2γd}`.
-/
theorem abs_avg_trunc_tensorPrefixEval_twoMass_le_powerLaw_of_orderedHybrid
    (Q : VectorMultilinearCoefficientModel ((n + 1) + 1) m k)
    (PR PS : ℕ → FiniteProbabilityMass Ω)
    (ER : ∀ i : ℕ, FiniteOrthonormalEnsemble (PR i) m)
    (ES : ∀ i : ℕ, FiniteOrthonormalEnsemble (PS i) m)
    {α K : ℝ}
    (hatomR : ∀ i : ℕ,
      Invariance.MOO.nonzeroAtomMassAtLeast (PR i) α)
    (hatomS : ∀ i : ℕ,
      Invariance.MOO.nonzeroAtomMassAtLeast (PS i) α)
    (hmatch : ∀ i : Fin ((n + 1) + 1),
      DegreeTwoMomentMatch (PR i) (PS i) (ER i).basis (ES i).basis)
    (hα0 : 0 < α)
    (hK : Real.log (explicitZetaCjAbsorbBase α k) + 1 ≤ K) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ γ τ : ℝ,
        0 < γ →
        γ < 1 →
        0 < τ →
        τ < 1 / 2 →
        let d := smoothedTruncationPowerDegree c K τ
        (∀ x : NonemptyTensorPowerType Ω (n + 1), ∀ j : Fin k,
          0 ≤ Q.tensorPrefixEval PR ER x j ∧ Q.tensorPrefixEval PR ER x j ≤ 1) →
        (∀ x : NonemptyTensorPowerType Ω (n + 1), ∀ j : Fin k,
          0 ≤ Q.tensorPrefixEval PS ES x j ∧ Q.tensorPrefixEval PS ES x j ≤ 1) →
        (∀ j : Fin k,
          (FiniteProbabilityMass.tensorPrefixMass PR (n + 1)).secondMoment
              (fun x : NonemptyTensorPowerType Ω (n + 1) =>
                Q.lowDegreeTensorPrefixEval PR ER d x j)
            ≤ 1) →
        (∀ j : Fin k,
          (FiniteProbabilityMass.tensorPrefixMass PS (n + 1)).secondMoment
              (fun x : NonemptyTensorPowerType Ω (n + 1) =>
                Q.lowDegreeTensorPrefixEval PS ES d x j)
            ≤ 1) →
        (∀ i : Fin ((n + 1) + 1), Q.lowDegreeInfluence d i ≤ τ) →
        Q.lowDegreeVariance d ≤ 1 →
        Q.highDegreeVariance d ≤ (Real.exp (-γ * d)) ^ (2 : ℕ) →
        |(FiniteProbabilityMass.tensorPrefixMass PR (n + 1)).avg
            (fun x : NonemptyTensorPowerType Ω (n + 1) =>
              trunc (Q.tensorPrefixEval PR ER x)) -
          (FiniteProbabilityMass.tensorPrefixMass PS (n + 1)).avg
            (fun x : NonemptyTensorPowerType Ω (n + 1) =>
              trunc (Q.tensorPrefixEval PS ES x))|
          ≤ C * τ ^ (c * γ / K) := by
  rcases Q.abs_avg_trunc_tensorPrefixEval_twoMass_le_powerLaw_of_explicitZeta_hybridSteps
      (ΩR := Ω) (ΩS := Ω) (Ω := Ω) PR PS ER ES hα0 hK with
    ⟨c, C, hc, hC, hend⟩
  refine ⟨c, C, hc, hC, ?_⟩
  intro γ τ hγ0 hγ1 hτ0 hτhalf d hRmem hSmem hlowR hlowS hsmall hvar htail
  exact hend γ τ hγ0 hγ1 hτ0 hτhalf hRmem hSmem hlowR hlowS
    hsmall hvar
    (fun lam _hlam =>
      exists_orderedHybridZetaStepData_chain Q PR PS ER ES d α lam
        hatomR hatomS hmatch)
    htail

/--
Power-law bound for `χ = truncProd` under atom lower bounds and degree-two moment matching, for
a smooth transition profile with derivative bounds `M₀, …, M₃`. For `α > 0` and `K` at least
`log (transitionClampProductCjAbsorbBase α _ k) + 1` there are `c, C > 0` such that, with
`d = smoothedTruncationPowerDegree c K τ`, the averages of `χ(Q)` under the source and target
laws differ by at most `C τ^{cγ/K}` whenever `0 < γ < 1`, `0 < τ < 1/2`, every low-degree
influence is at most `τ`, the low-degree variance is at most `1`, and the high-degree variance
is at most `e^{-2γd}`.
-/
theorem abs_avg_truncProd_tensorPrefixEval_twoMass_le_powerLaw_of_orderedHybrid
    (Q : VectorMultilinearCoefficientModel ((n + 1) + 1) m k)
    (PR PS : ℕ → FiniteProbabilityMass Ω)
    (ER : ∀ i : ℕ, FiniteOrthonormalEnsemble (PR i) m)
    (ES : ∀ i : ℕ, FiniteOrthonormalEnsemble (PS i) m)
    {α K M₀ M₁ M₂ M₃ : ℝ}
    (Hprofile : SmoothTransitionC3DerivativeBounds M₀ M₁ M₂ M₃)
    (hatomR : ∀ i : ℕ,
      Invariance.MOO.nonzeroAtomMassAtLeast (PR i) α)
    (hatomS : ∀ i : ℕ,
      Invariance.MOO.nonzeroAtomMassAtLeast (PS i) α)
    (hmatch : ∀ i : Fin ((n + 1) + 1),
      DegreeTwoMomentMatch (PR i) (PS i) (ER i).basis (ES i).basis)
    (hα0 : 0 < α)
    (hK :
      Real.log
          (transitionClampProductCjAbsorbBase α
            (transitionClampProductLineConstant M₀ M₁ M₂ M₃) k) + 1
        ≤ K) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ γ τ : ℝ,
        0 < γ →
        γ < 1 →
        0 < τ →
        τ < 1 / 2 →
        let d := smoothedTruncationPowerDegree c K τ
        (∀ i : Fin ((n + 1) + 1), Q.lowDegreeInfluence d i ≤ τ) →
        Q.lowDegreeVariance d ≤ 1 →
        Q.highDegreeVariance d ≤ (Real.exp (-γ * d)) ^ (2 : ℕ) →
        |(FiniteProbabilityMass.tensorPrefixMass PR (n + 1)).avg
            (fun x : NonemptyTensorPowerType Ω (n + 1) =>
              truncProd (Q.tensorPrefixEval PR ER x)) -
          (FiniteProbabilityMass.tensorPrefixMass PS (n + 1)).avg
            (fun x : NonemptyTensorPowerType Ω (n + 1) =>
              truncProd (Q.tensorPrefixEval PS ES x))|
          ≤ C * τ ^ (c * γ / K) := by
  rcases Q.abs_avg_truncProd_tensorPrefixEval_twoMass_le_powerLaw_of_transitionClamp_hybridSteps
      (ΩR := Ω) (ΩS := Ω) (Ω := Ω) PR PS ER ES Hprofile hα0 hK with
    ⟨c, C, hc, hC, hend⟩
  refine ⟨c, C, hc, hC, ?_⟩
  intro γ τ hγ0 hγ1 hτ0 hτhalf d hsmall hvar htail
  exact hend γ τ hγ0 hγ1 hτ0 hτhalf hsmall hvar
    (fun lam _hlam0 _hlam1 =>
      exists_orderedHybridTransitionClampStepData_chain Q PR PS ER ES d α lam
        hatomR hatomS hmatch)
    htail

end VectorMultilinearCoefficientModel

end

end Invariance.Mossel
