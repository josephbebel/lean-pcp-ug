import Invariance.Mossel.SmoothedTruncation.ExplicitZeta
import Invariance.Mossel.SmoothedTruncation.ProductApproximation

/-!
# Power-law bounds for smoothed truncations from invariance estimates

This file combines the low-degree smooth-approximation estimates with the coefficient-level
power-law bounds for Theorem 4.2 of Mossel, *Gaussian bounds for noise correlation of
functions*. The hypothesis is an invariance estimate (Theorem 4.1, called CJ in Lean names) for
a smooth test applied to the low-degree part:

* for `ζ = trunc`, the explicit coordinatewise smoothing `truncSmoothApprox` from
  `Invariance.Mossel.SmoothedTruncation.ExplicitZeta`;
* for `χ = truncProd`, the coordinatewise product `truncProdSmoothApprox` of a scalar smooth
  clamp approximation with values in `[0,1]` and within `C₀ λ` of `clamp01`, as in
  `Invariance.Mossel.SmoothedTruncation.ProductApproximation`.
-/

namespace Invariance.Mossel

open scoped BigOperators

open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace VectorMultilinearCoefficientModel

variable {ΩR ΩS : Type*} [Fintype ΩR] [Fintype ΩS]
variable {m n k : ℕ}

/--
Power-law bound for `ζ = trunc` from an invariance estimate for `truncSmoothApprox`. For
`A > 1`, `K ≥ log A + 1` and `C₁ ≥ 0` there are `c, C > 0` such that, for `0 < γ < 1`,
`0 < τ < 1/2` and `d = smoothedTruncationPowerDegree c K τ`: if for every `λ > 0` the averages of
`truncSmoothApprox λ` of the degree-`≤ d` part under the two laws differ by at most
`C₁ A^d λ^{-1} √τ`, both evaluations of `Q` take values in `[0,1]^k`, the low-degree parts have
componentwise second moment at most `1`, and the high-degree variance is at most `e^{-2γd}`,
then the averages of `ζ(Q)` differ by at most `C τ^{cγ/K}`.
-/
theorem abs_avg_trunc_tensorPrefixEval_twoMass_le_powerLaw_of_explicitZeta_cj
    (Q : VectorMultilinearCoefficientModel (n + 1) m k)
    (PR : ℕ → FiniteProbabilityMass ΩR)
    (PS : ℕ → FiniteProbabilityMass ΩS)
    (ER : ∀ i : ℕ, FiniteOrthonormalEnsemble (PR i) m)
    (ES : ∀ i : ℕ, FiniteOrthonormalEnsemble (PS i) m)
    {A K C₁ : ℝ} (hA : 1 < A) (hK : Real.log A + 1 ≤ K)
    (hC₁ : 0 ≤ C₁) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ γ τ : ℝ,
        0 < γ →
        γ < 1 →
        0 < τ →
        τ < 1 / 2 →
        let d := smoothedTruncationPowerDegree c K τ
        (∀ lam : ℝ, 0 < lam →
          |(FiniteProbabilityMass.tensorPrefixMass PR n).avg
              (fun x : NonemptyTensorPowerType ΩR n =>
                truncSmoothApprox lam (Q.lowDegreeTensorPrefixEval PR ER d x)) -
            (FiniteProbabilityMass.tensorPrefixMass PS n).avg
              (fun x : NonemptyTensorPowerType ΩS n =>
                truncSmoothApprox lam (Q.lowDegreeTensorPrefixEval PS ES d x))|
            ≤ C₁ * A ^ d * ((1 / lam) * Real.sqrt τ)) →
        (∀ x : NonemptyTensorPowerType ΩR n, ∀ j : Fin k,
          0 ≤ Q.tensorPrefixEval PR ER x j ∧ Q.tensorPrefixEval PR ER x j ≤ 1) →
        (∀ x : NonemptyTensorPowerType ΩS n, ∀ j : Fin k,
          0 ≤ Q.tensorPrefixEval PS ES x j ∧ Q.tensorPrefixEval PS ES x j ≤ 1) →
        (∀ j : Fin k,
          (FiniteProbabilityMass.tensorPrefixMass PR n).secondMoment
              (fun x : NonemptyTensorPowerType ΩR n =>
                Q.lowDegreeTensorPrefixEval PR ER d x j)
            ≤ 1) →
        (∀ j : Fin k,
          (FiniteProbabilityMass.tensorPrefixMass PS n).secondMoment
              (fun x : NonemptyTensorPowerType ΩS n =>
                Q.lowDegreeTensorPrefixEval PS ES d x j)
            ≤ 1) →
        Q.highDegreeVariance d ≤ (Real.exp (-γ * d)) ^ (2 : ℕ) →
        |(FiniteProbabilityMass.tensorPrefixMass PR n).avg
            (fun x : NonemptyTensorPowerType ΩR n =>
              trunc (Q.tensorPrefixEval PR ER x)) -
          (FiniteProbabilityMass.tensorPrefixMass PS n).avg
            (fun x : NonemptyTensorPowerType ΩS n =>
              trunc (Q.tensorPrefixEval PS ES x))|
          ≤ C * τ ^ (c * γ / K) := by
  have hL : 0 ≤ 2 * (6 * (k : ℝ)) + C₁ := by positivity
  rcases Q.abs_avg_trunc_tensorPrefixEval_twoMass_le_powerLaw_of_lowCoeff
      PR PS ER ES (A := A) (K := K) (L := 2 * (6 * (k : ℝ)) + C₁)
      (β := 1 / 3) hA hK hL (by norm_num) with
    ⟨c, C, hc, hC, hend⟩
  refine ⟨c, C, hc, hC, ?_⟩
  intro γ τ hγ0 hγ1 hτ0 hτ1 d hcj hRmem hSmem hlowR hlowS htail
  have hlow :
      |(FiniteProbabilityMass.tensorPrefixMass PR n).avg
          (fun x : NonemptyTensorPowerType ΩR n =>
            trunc (Q.lowDegreeTensorPrefixEval PR ER d x)) -
        (FiniteProbabilityMass.tensorPrefixMass PS n).avg
          (fun x : NonemptyTensorPowerType ΩS n =>
            trunc (Q.lowDegreeTensorPrefixEval PS ES d x))|
        ≤ (2 * (6 * (k : ℝ)) + C₁) *
          (A ^ d * τ ^ (1 / 3 : ℝ)) := by
    have h :=
      FiniteProbabilityMass.abs_avg_trunc_twoMass_le_of_explicitZeta_cj
        (FiniteProbabilityMass.tensorPrefixMass PR n)
        (FiniteProbabilityMass.tensorPrefixMass PS n)
        (fun x : NonemptyTensorPowerType ΩR n =>
          Q.lowDegreeTensorPrefixEval PR ER d x)
        (fun x : NonemptyTensorPowerType ΩS n =>
          Q.lowDegreeTensorPrefixEval PS ES d x)
        (le_of_lt hA) hτ0 hcj
    simpa [mul_assoc] using h
  exact hend γ τ hγ0 hγ1 hτ0 hτ1 hRmem hSmem hlow hlowR hlowS htail

/--
Power-law bound for `χ = truncProd` from an invariance estimate for a smoothed product. Let
`clipSmooth λ` take values in `[0,1]` and be within `C₀ λ` of `clamp01` for every `λ > 0`. For
`A > 1`, `K ≥ log A + 1` and `C₀, C₁ ≥ 0` there are `c, C > 0` such that, for `0 < γ < 1`,
`0 < τ < 1/2` and `d = smoothedTruncationPowerDegree c K τ`: if for every `λ > 0` the averages of
`truncProdSmoothApprox clipSmooth λ` of the degree-`≤ d` part differ by at most
`C₁ A^d λ^{-2} √τ` and the high-degree variance is at most `e^{-2γd}`, then the averages of
`χ(Q)` differ by at most `C τ^{cγ/K}`.
-/
theorem abs_avg_truncProd_tensorPrefixEval_twoMass_le_powerLaw_of_scalarSmooth_cj
    (Q : VectorMultilinearCoefficientModel (n + 1) m k)
    (PR : ℕ → FiniteProbabilityMass ΩR)
    (PS : ℕ → FiniteProbabilityMass ΩS)
    (ER : ∀ i : ℕ, FiniteOrthonormalEnsemble (PR i) m)
    (ES : ∀ i : ℕ, FiniteOrthonormalEnsemble (PS i) m)
    (clipSmooth : ℝ → ℝ → ℝ)
    {A K C₀ C₁ : ℝ} (hA : 1 < A) (hK : Real.log A + 1 ≤ K)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hclip_range : ∀ lam : ℝ, 0 < lam →
      ∀ t : ℝ, 0 ≤ clipSmooth lam t ∧ clipSmooth lam t ≤ 1)
    (hclip_approx : ∀ lam : ℝ, 0 < lam →
      ∀ t : ℝ, |clamp01 t - clipSmooth lam t| ≤ C₀ * lam) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ γ τ : ℝ,
        0 < γ →
        γ < 1 →
        0 < τ →
        τ < 1 / 2 →
        let d := smoothedTruncationPowerDegree c K τ
        (∀ lam : ℝ, 0 < lam →
          |(FiniteProbabilityMass.tensorPrefixMass PR n).avg
              (fun x : NonemptyTensorPowerType ΩR n =>
                truncProdSmoothApprox clipSmooth lam
                  (Q.lowDegreeTensorPrefixEval PR ER d x)) -
            (FiniteProbabilityMass.tensorPrefixMass PS n).avg
              (fun x : NonemptyTensorPowerType ΩS n =>
                truncProdSmoothApprox clipSmooth lam
                  (Q.lowDegreeTensorPrefixEval PS ES d x))|
            ≤ C₁ * A ^ d * ((1 / lam ^ (2 : ℕ)) * Real.sqrt τ)) →
        Q.highDegreeVariance d ≤ (Real.exp (-γ * d)) ^ (2 : ℕ) →
        |(FiniteProbabilityMass.tensorPrefixMass PR n).avg
            (fun x : NonemptyTensorPowerType ΩR n =>
              truncProd (Q.tensorPrefixEval PR ER x)) -
          (FiniteProbabilityMass.tensorPrefixMass PS n).avg
            (fun x : NonemptyTensorPowerType ΩS n =>
              truncProd (Q.tensorPrefixEval PS ES x))|
          ≤ C * τ ^ (c * γ / K) := by
  have hL : 0 ≤ 2 * (C₀ * (k : ℝ)) + C₁ := by positivity
  rcases Q.abs_avg_truncProd_tensorPrefixEval_twoMass_le_powerLaw_of_lowCoeff
      PR PS ER ES (A := A) (K := K) (L := 2 * (C₀ * (k : ℝ)) + C₁)
      (β := 1 / 6) hA hK hL (by norm_num) with
    ⟨c, C, hc, hC, hend⟩
  refine ⟨c, C, hc, hC, ?_⟩
  intro γ τ hγ0 hγ1 hτ0 hτ1 d hcj htail
  have hlow :
      |(FiniteProbabilityMass.tensorPrefixMass PR n).avg
          (fun x : NonemptyTensorPowerType ΩR n =>
            truncProd (Q.lowDegreeTensorPrefixEval PR ER d x)) -
        (FiniteProbabilityMass.tensorPrefixMass PS n).avg
          (fun x : NonemptyTensorPowerType ΩS n =>
            truncProd (Q.lowDegreeTensorPrefixEval PS ES d x))|
        ≤ (2 * (C₀ * (k : ℝ)) + C₁) *
          (A ^ d * τ ^ (1 / 6 : ℝ)) := by
    have h :=
      FiniteProbabilityMass.abs_avg_truncProd_twoMass_le_of_scalarSmoothApproximation_cj
        (FiniteProbabilityMass.tensorPrefixMass PR n)
        (FiniteProbabilityMass.tensorPrefixMass PS n)
        (fun x : NonemptyTensorPowerType ΩR n =>
          Q.lowDegreeTensorPrefixEval PR ER d x)
        (fun x : NonemptyTensorPowerType ΩS n =>
          Q.lowDegreeTensorPrefixEval PS ES d x)
        clipSmooth hC₀ (le_of_lt hA) hτ0 hclip_range hclip_approx hcj
    simpa [mul_assoc] using h
  exact hend γ τ hγ0 hγ1 hτ0 hτ1 hlow htail

end VectorMultilinearCoefficientModel

end

end Invariance.Mossel
