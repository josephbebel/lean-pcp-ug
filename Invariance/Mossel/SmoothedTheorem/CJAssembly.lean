import Invariance.Mossel.CJ.Product.TransitionClamp
import Invariance.Mossel.CJ.ZetaConcrete
import Invariance.Mossel.SmoothedTruncation.StrictScale

/-!
# Theorem 4.2 bounds from ordered-hybrid replacement steps

This file combines the invariance-principle estimates for the smooth approximations of
`ζ = trunc` and `χ = truncProd` (Theorem 4.1 of Mossel, *Gaussian bounds for noise correlation
of functions*, called CJ in Lean names) with the coefficient-level power-law bounds for smoothed
truncations. The result bounds the difference of the averages of `ζ` (resp. `χ`) of a
vector-valued multilinear polynomial under the source and target product laws by
`C τ^{cγ/K}`. The only hypotheses left are the ordered-hybrid replacement step data
(`CJHybridProductStepData`, `CJHybridProductSmoothStepData`) for the low-degree truncation at
every smoothing scale `λ`; the derivative growth of the smoothing, the product-line constant
and the absorption of the hypercontractive prefactor into an exponential `A^d` are handled in
the proofs.
-/

namespace Invariance.Mossel

open scoped BigOperators

open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace VectorMultilinearCoefficientModel
open ForMathlib

variable {ΩR ΩS Ω : Type*} [Fintype ΩR] [Fintype ΩS] [Fintype Ω]
variable {m n k : ℕ}

/--
Power-law bound for `ζ = trunc` from ordered-hybrid replacement steps. Let `α > 0` and
`K ≥ log A + 1` with `A = explicitZetaCjAbsorbBase α k`. There are `c, C > 0` such that for
`0 < γ < 1`, `0 < τ < 1/2` and `d = smoothedTruncationPowerDegree c K τ` the following holds.
Suppose both evaluations of `Q` take values in `[0,1]^k`, the degree-`≤ d` parts have second
moment at most `1` in each component under both laws, every low-degree influence is at most
`τ`, the low-degree variance is at most `1`, for every `λ > 0` some sequence `E` runs from the
source average to the target average of `truncSmoothApprox λ` of the low-degree part with
ordered-hybrid step data `CJHybridProductStepData` at each coordinate, and the high-degree
variance is at most `e^{-2γd}`. Then the averages of `ζ(Q)` under the two laws differ by at
most `C τ^{cγ/K}`.
-/
theorem abs_avg_trunc_tensorPrefixEval_twoMass_le_powerLaw_of_explicitZeta_hybridSteps
    (Q : VectorMultilinearCoefficientModel ((n + 1) + 1) m k)
    (PR : ℕ → FiniteProbabilityMass ΩR)
    (PS : ℕ → FiniteProbabilityMass ΩS)
    (ER : ∀ i : ℕ, FiniteOrthonormalEnsemble (PR i) m)
    (ES : ∀ i : ℕ, FiniteOrthonormalEnsemble (PS i) m)
    {α K : ℝ} (hα0 : 0 < α)
    (hK : Real.log (explicitZetaCjAbsorbBase α k) + 1 ≤ K) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ γ τ : ℝ,
        0 < γ →
        γ < 1 →
        0 < τ →
        τ < 1 / 2 →
        let d := smoothedTruncationPowerDegree c K τ
        (∀ x : NonemptyTensorPowerType ΩR (n + 1), ∀ j : Fin k,
          0 ≤ Q.tensorPrefixEval PR ER x j ∧ Q.tensorPrefixEval PR ER x j ≤ 1) →
        (∀ x : NonemptyTensorPowerType ΩS (n + 1), ∀ j : Fin k,
          0 ≤ Q.tensorPrefixEval PS ES x j ∧ Q.tensorPrefixEval PS ES x j ≤ 1) →
        (∀ j : Fin k,
          (FiniteProbabilityMass.tensorPrefixMass PR (n + 1)).secondMoment
              (fun x : NonemptyTensorPowerType ΩR (n + 1) =>
                Q.lowDegreeTensorPrefixEval PR ER d x j)
            ≤ 1) →
        (∀ j : Fin k,
          (FiniteProbabilityMass.tensorPrefixMass PS (n + 1)).secondMoment
              (fun x : NonemptyTensorPowerType ΩS (n + 1) =>
                Q.lowDegreeTensorPrefixEval PS ES d x j)
            ≤ 1) →
        (∀ i : Fin ((n + 1) + 1), Q.lowDegreeInfluence d i ≤ τ) →
        Q.lowDegreeVariance d ≤ 1 →
        (∀ lam : ℝ, 0 < lam →
          ∃ E : ℕ → ℝ,
            E 0 =
              (FiniteProbabilityMass.tensorPrefixMass PR (n + 1)).avg
                (fun x : NonemptyTensorPowerType ΩR (n + 1) =>
                  truncSmoothApprox lam (Q.lowDegreeTensorPrefixEval PR ER d x)) ∧
            E ((n + 1) + 1) =
              (FiniteProbabilityMass.tensorPrefixMass PS (n + 1)).avg
                (fun x : NonemptyTensorPowerType ΩS (n + 1) =>
                  truncSmoothApprox lam (Q.lowDegreeTensorPrefixEval PS ES d x)) ∧
            ∀ i : Fin ((n + 1) + 1),
              Nonempty (CJHybridProductStepData (Ω := Ω) Q d α lam
                (E (i : ℕ)) (E ((i : ℕ) + 1)) i)) →
        Q.highDegreeVariance d ≤ (Real.exp (-γ * d)) ^ (2 : ℕ) →
        |(FiniteProbabilityMass.tensorPrefixMass PR (n + 1)).avg
            (fun x : NonemptyTensorPowerType ΩR (n + 1) =>
              trunc (Q.tensorPrefixEval PR ER x)) -
          (FiniteProbabilityMass.tensorPrefixMass PS (n + 1)).avg
            (fun x : NonemptyTensorPowerType ΩS (n + 1) =>
              trunc (Q.tensorPrefixEval PS ES x))|
          ≤ C * τ ^ (c * γ / K) := by
  let A := explicitZetaCjAbsorbBase α k
  have hA : 1 < A := by
    dsimp [A]
    exact one_lt_explicitZetaCjAbsorbBase α k
  rcases Q.abs_avg_trunc_tensorPrefixEval_twoMass_le_powerLaw_of_explicitZeta_cj
      PR PS ER ES (A := A) (K := K) (C₁ := 1)
      hA hK (by norm_num) with
    ⟨c, C, hc, hC, hend⟩
  refine ⟨c, C, hc, hC, ?_⟩
  intro γ τ hγ0 hγ1 hτ0 hτhalf d hRmem hSmem hlowR hlowS hsmall hvar Hsteps htail
  refine hend γ τ hγ0 hγ1 hτ0 hτhalf ?_ hRmem hSmem hlowR hlowS htail
  intro lam hlam
  rcases Hsteps lam hlam with ⟨E, hE0, hEend, Hstep⟩
  let Hstep' : ∀ i : Fin ((n + 1) + 1),
      CJHybridProductStepData (Ω := Ω) Q d
        α lam (E (i : ℕ)) (E ((i : ℕ) + 1)) i :=
    fun i => Classical.choice (Hstep i)
  have h :=
    Q.cjZetaEndpointError_le_absorbed_of_hybridProductStepData
      (Ω := Ω) E hα0 hlam hsmall hvar Hstep'
  calc
    |(FiniteProbabilityMass.tensorPrefixMass PR (n + 1)).avg
          (fun x : NonemptyTensorPowerType ΩR (n + 1) =>
            truncSmoothApprox lam (Q.lowDegreeTensorPrefixEval PR ER d x)) -
        (FiniteProbabilityMass.tensorPrefixMass PS (n + 1)).avg
          (fun x : NonemptyTensorPowerType ΩS (n + 1) =>
            truncSmoothApprox lam (Q.lowDegreeTensorPrefixEval PS ES d x))|
        = |E 0 - E ((n + 1) + 1)| := by
          rw [← hE0, ← hEend]
    _ ≤ A ^ d * ((1 / lam) * Real.sqrt τ) := h
    _ = 1 * A ^ d * ((1 / lam) * Real.sqrt τ) := by ring

/--
Power-law bound for `χ = truncProd` from ordered-hybrid replacement steps for the smooth
transition clamp. Let `α > 0`, let the smooth transition profile satisfy the third-order
derivative bounds `SmoothTransitionC3DerivativeBounds M₀ M₁ M₂ M₃`, and let `K ≥ log A + 1`
for the corresponding base `A = transitionClampProductCjAbsorbBase α _ k`. There are
`c, C > 0` such that for `0 < γ < 1`, `0 < τ < 1/2` and
`d = smoothedTruncationPowerDegree c K τ`: if every low-degree influence is at most `τ`, the
low-degree variance is at most `1`, for every `λ ∈ (0, 1)` some sequence `E` runs from the
source average to the target average of `truncProdSmoothApprox transitionSmoothClamp λ` of the
low-degree part with step data `CJHybridProductSmoothStepData` at each coordinate, and the
high-degree variance is at most `e^{-2γd}`, then the averages of `χ(Q)` under the two laws
differ by at most `C τ^{cγ/K}`.
-/
theorem abs_avg_truncProd_tensorPrefixEval_twoMass_le_powerLaw_of_transitionClamp_hybridSteps
    (Q : VectorMultilinearCoefficientModel ((n + 1) + 1) m k)
    (PR : ℕ → FiniteProbabilityMass ΩR)
    (PS : ℕ → FiniteProbabilityMass ΩS)
    (ER : ∀ i : ℕ, FiniteOrthonormalEnsemble (PR i) m)
    (ES : ∀ i : ℕ, FiniteOrthonormalEnsemble (PS i) m)
    {α K M₀ M₁ M₂ M₃ : ℝ}
    (Hprofile : SmoothTransitionC3DerivativeBounds M₀ M₁ M₂ M₃)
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
        (∀ lam : ℝ, 0 < lam → lam < 1 →
          ∃ E : ℕ → ℝ,
            E 0 =
              (FiniteProbabilityMass.tensorPrefixMass PR (n + 1)).avg
                (fun x : NonemptyTensorPowerType ΩR (n + 1) =>
                  truncProdSmoothApprox transitionSmoothClamp lam
                    (Q.lowDegreeTensorPrefixEval PR ER d x)) ∧
            E ((n + 1) + 1) =
              (FiniteProbabilityMass.tensorPrefixMass PS (n + 1)).avg
                (fun x : NonemptyTensorPowerType ΩS (n + 1) =>
                  truncProdSmoothApprox transitionSmoothClamp lam
                    (Q.lowDegreeTensorPrefixEval PS ES d x)) ∧
            ∀ i : Fin ((n + 1) + 1),
              Nonempty (CJHybridProductSmoothStepData (Ω := Ω) Q d α
                (transitionSmoothClamp lam)
                (E (i : ℕ)) (E ((i : ℕ) + 1)) i)) →
        Q.highDegreeVariance d ≤ (Real.exp (-γ * d)) ^ (2 : ℕ) →
        |(FiniteProbabilityMass.tensorPrefixMass PR (n + 1)).avg
            (fun x : NonemptyTensorPowerType ΩR (n + 1) =>
              truncProd (Q.tensorPrefixEval PR ER x)) -
          (FiniteProbabilityMass.tensorPrefixMass PS (n + 1)).avg
            (fun x : NonemptyTensorPowerType ΩS (n + 1) =>
              truncProd (Q.tensorPrefixEval PS ES x))|
          ≤ C * τ ^ (c * γ / K) := by
  let A :=
    transitionClampProductCjAbsorbBase α
      (transitionClampProductLineConstant M₀ M₁ M₂ M₃) k
  have hA : 1 < A := by
    dsimp [A]
    exact one_lt_transitionClampProductCjAbsorbBase α
      (transitionClampProductLineConstant M₀ M₁ M₂ M₃) k
  rcases Q.abs_avg_truncProd_tensorPrefixEval_twoMass_le_powerLaw_of_transitionSmoothClamp_cj_strictScale
      PR PS ER ES (A := A) (K := K) (C₁ := 1)
      hA hK (by norm_num) with
    ⟨c, C, hc, hC, hend⟩
  refine ⟨c, C, hc, hC, ?_⟩
  intro γ τ hγ0 hγ1 hτ0 hτhalf d hsmall hvar Hsteps htail
  refine hend γ τ hγ0 hγ1 hτ0 hτhalf ?_ htail
  intro lam hlam0 hlam1
  rcases Hsteps lam hlam0 hlam1 with ⟨E, hE0, hEend, Hstep⟩
  let Hstep' : ∀ i : Fin ((n + 1) + 1),
      CJHybridProductSmoothStepData (Ω := Ω) Q d
        α (transitionSmoothClamp lam) (E (i : ℕ)) (E ((i : ℕ) + 1)) i :=
    fun i => Classical.choice (Hstep i)
  have h :=
    Q.cjProductTransitionClampEndpointError_le_absorbed_of_profileBounds_hybridStepData
      (Ω := Ω) Hprofile E hα0 hlam0 hlam1 hsmall hvar Hstep'
  calc
    |(FiniteProbabilityMass.tensorPrefixMass PR (n + 1)).avg
          (fun x : NonemptyTensorPowerType ΩR (n + 1) =>
            truncProdSmoothApprox transitionSmoothClamp lam
              (Q.lowDegreeTensorPrefixEval PR ER d x)) -
        (FiniteProbabilityMass.tensorPrefixMass PS (n + 1)).avg
          (fun x : NonemptyTensorPowerType ΩS (n + 1) =>
            truncProdSmoothApprox transitionSmoothClamp lam
              (Q.lowDegreeTensorPrefixEval PS ES d x))|
        = |E 0 - E ((n + 1) + 1)| := by
          rw [← hE0, ← hEend]
    _ ≤ A ^ d * ((1 / lam ^ (2 : ℕ)) * Real.sqrt τ) := h
    _ = 1 * A ^ d * ((1 / lam ^ (2 : ℕ)) * Real.sqrt τ) := by ring

end VectorMultilinearCoefficientModel

end

end Invariance.Mossel
