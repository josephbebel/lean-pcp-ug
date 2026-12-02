import Invariance.Mossel.SmoothedTheorem.MeanMatching
import Invariance.Mossel.MIST.Transfer.FinalAssembly

/-!
# Two-sided bound for Theorem 6.3 with complete source bases

This file assembles the two-sided bound behind Theorem 6.3 of Mossel, *Gaussian bounds for noise
correlation of functions* (the "Majority is Stablest" type bound, MIST), in the case where the
source spaces carry complete orthonormal ensembles. The replacement functions are the target
evaluations of the coefficient expansions of the smoothed pair `(smoothedF, smoothedG)` and of
`(smoothedF, 1 - smoothedG)` in the complete source basis. Their coordinate means equal the
source means, so the mean-matching hypotheses of
`Invariance.Mossel.MIST.Transfer.FinalAssembly` hold automatically and only the smoothing
estimate, the invariance estimates of Theorem 4.2 and the Gaussian bound on the target side
remain as hypotheses.
-/

namespace Invariance.Mossel

open Probability

noncomputable section

namespace FiniteProbabilityMass

variable {Ω : Type*} [Fintype Ω]
variable {m n : ℕ}

/--
Two-sided bound of Theorem 6.3 from the smoothed invariance estimates with complete source
bases: `StabThrMin₂ ρ (E f) (E g) - ε ≤ E[f g] ≤ StabThrMax₂ ρ (E f) (E g) + ε`.

The hypotheses are: `f, g` are approximated in product by `[0,1]`-valued `smoothedF,
smoothedG` with the same means (error `ε / 2`); the `truncProd` and `trunc` invariance estimates
of Theorem 4.2 hold for the pairs `(smoothedF, smoothedG)` and `(smoothedF, 1 - smoothedG)`
with errors `Cχ τ^(cχ γ / K)` and `Cζ τ^(cζ γ / K)`, and `τ` is small enough to make these errors
at most `ε / 4` and `(ε / 16)²`; and the clamped replacement functions on the target side
satisfy the `stabThrMax₂` bound. The replacement functions are the target evaluations of the
coefficient expansions in the complete source basis, so their coordinate means equal the
corresponding source means.
-/
theorem twoFunctionTwoSided_of_smoothing_and_completeSourceBounds
    (PR PS : ℕ → FiniteProbabilityMass Ω)
    (ER : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (PR i) m)
    (ES : ∀ i : ℕ, FiniteOrthonormalEnsemble (PS i) m)
    {ρ ε τ γ K cχ Cχ cζ Cζ : ℝ}
    (hρ : 0 < ρ ∧ ρ < 1)
    (hε : 0 < ε) (hτ0 : 0 ≤ τ)
    (hcχ : 0 < cχ) (hCχ : 0 < Cχ)
    (hcζ : 0 < cζ) (hCζ : 0 < Cζ)
    (hγ : 0 < γ) (hK : 0 < K)
    (hτχ : τ ≤ (((ε / 2) / 2) / Cχ) ^ (K / (cχ * γ)))
    (hτζ : τ ≤ ((((ε / 2) / 8) ^ (2 : ℕ)) / Cζ) ^ (K / (cζ * γ)))
    (f g smoothedF smoothedG : NonemptyTensorPowerType Ω (n + 1) → ℝ)
    (hsmoothedF :
      ∀ x : NonemptyTensorPowerType Ω (n + 1),
        0 ≤ smoothedF x ∧ smoothedF x ≤ 1)
    (hsmoothedG :
      ∀ x : NonemptyTensorPowerType Ω (n + 1),
        0 ≤ smoothedG x ∧ smoothedG x ≤ 1)
    (hsmoothProduct :
      |(FiniteProbabilityMass.tensorPrefixMass PR (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) => f x * g x) -
        (FiniteProbabilityMass.tensorPrefixMass PR (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            smoothedF x * smoothedG x)| ≤ ε / 2)
    (hmeanF :
      (FiniteProbabilityMass.tensorPrefixMass PR (n + 1)).avg smoothedF =
        (FiniteProbabilityMass.tensorPrefixMass PR (n + 1)).avg f)
    (hmeanG :
      (FiniteProbabilityMass.tensorPrefixMass PR (n + 1)).avg smoothedG =
        (FiniteProbabilityMass.tensorPrefixMass PR (n + 1)).avg g)
    (hχUpper :
      |(FiniteProbabilityMass.tensorPrefixMass PR (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            truncProd (pairVector smoothedF smoothedG x)) -
        (FiniteProbabilityMass.tensorPrefixMass PS (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            truncProd
              (CompleteFiniteOrthonormalEnsemble.targetVectorPrefixEval
                ER ES (n + 1) (pairVector smoothedF smoothedG) x))|
        ≤ Cχ * τ ^ (cχ * γ / K))
    (hζUpperDiff :
      |(FiniteProbabilityMass.tensorPrefixMass PR (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            trunc (pairVector smoothedF smoothedG x)) -
        (FiniteProbabilityMass.tensorPrefixMass PS (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            trunc
              (CompleteFiniteOrthonormalEnsemble.targetVectorPrefixEval
                ER ES (n + 1) (pairVector smoothedF smoothedG) x))|
        ≤ Cζ * τ ^ (cζ * γ / K))
    (hclampedUpper :
      (FiniteProbabilityMass.tensorPrefixMass PS (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            clamp01
                (CompleteFiniteOrthonormalEnsemble.targetVectorPrefixEval
                  ER ES (n + 1) (pairVector smoothedF smoothedG) x 0) *
              clamp01
                (CompleteFiniteOrthonormalEnsemble.targetVectorPrefixEval
                  ER ES (n + 1) (pairVector smoothedF smoothedG) x 1))
        ≤
      stabThrMax₂ ρ
        ((FiniteProbabilityMass.tensorPrefixMass PS (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            clamp01
              (CompleteFiniteOrthonormalEnsemble.targetVectorPrefixEval
                ER ES (n + 1) (pairVector smoothedF smoothedG) x 0)))
        ((FiniteProbabilityMass.tensorPrefixMass PS (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            clamp01
              (CompleteFiniteOrthonormalEnsemble.targetVectorPrefixEval
                ER ES (n + 1) (pairVector smoothedF smoothedG) x 1))))
    (hχLower :
      |(FiniteProbabilityMass.tensorPrefixMass PR (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            truncProd (complementPairVector smoothedF smoothedG x)) -
        (FiniteProbabilityMass.tensorPrefixMass PS (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            truncProd
              (CompleteFiniteOrthonormalEnsemble.targetVectorPrefixEval
                ER ES (n + 1) (complementPairVector smoothedF smoothedG) x))|
        ≤ Cχ * τ ^ (cχ * γ / K))
    (hζLowerDiff :
      |(FiniteProbabilityMass.tensorPrefixMass PR (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            trunc (complementPairVector smoothedF smoothedG x)) -
        (FiniteProbabilityMass.tensorPrefixMass PS (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            trunc
              (CompleteFiniteOrthonormalEnsemble.targetVectorPrefixEval
                ER ES (n + 1) (complementPairVector smoothedF smoothedG) x))|
        ≤ Cζ * τ ^ (cζ * γ / K))
    (hclampedLower :
      (FiniteProbabilityMass.tensorPrefixMass PS (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            clamp01
                (CompleteFiniteOrthonormalEnsemble.targetVectorPrefixEval
                  ER ES (n + 1) (complementPairVector smoothedF smoothedG) x 0) *
              clamp01
                (CompleteFiniteOrthonormalEnsemble.targetVectorPrefixEval
                  ER ES (n + 1) (complementPairVector smoothedF smoothedG) x 1))
        ≤
      stabThrMax₂ ρ
        ((FiniteProbabilityMass.tensorPrefixMass PS (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            clamp01
              (CompleteFiniteOrthonormalEnsemble.targetVectorPrefixEval
                ER ES (n + 1) (complementPairVector smoothedF smoothedG) x 0)))
        ((FiniteProbabilityMass.tensorPrefixMass PS (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            clamp01
              (CompleteFiniteOrthonormalEnsemble.targetVectorPrefixEval
                ER ES (n + 1) (complementPairVector smoothedF smoothedG) x 1)))) :
    stabThrMin₂ ρ
        ((FiniteProbabilityMass.tensorPrefixMass PR (n + 1)).avg f)
        ((FiniteProbabilityMass.tensorPrefixMass PR (n + 1)).avg g) - ε
      ≤
        (FiniteProbabilityMass.tensorPrefixMass PR (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) => f x * g x) ∧
    (FiniteProbabilityMass.tensorPrefixMass PR (n + 1)).avg
        (fun x : NonemptyTensorPowerType Ω (n + 1) => f x * g x)
      ≤
        stabThrMax₂ ρ
          ((FiniteProbabilityMass.tensorPrefixMass PR (n + 1)).avg f)
          ((FiniteProbabilityMass.tensorPrefixMass PR (n + 1)).avg g) + ε := by
  let p := FiniteProbabilityMass.tensorPrefixMass PR (n + 1)
  let r := FiniteProbabilityMass.tensorPrefixMass PS (n + 1)
  let FUpper :
      NonemptyTensorPowerType Ω (n + 1) → Fin 2 → ℝ :=
    pairVector smoothedF smoothedG
  let FLower :
      NonemptyTensorPowerType Ω (n + 1) → Fin 2 → ℝ :=
    complementPairVector smoothedF smoothedG
  let replUpper :
      NonemptyTensorPowerType Ω (n + 1) → Fin 2 → ℝ :=
    CompleteFiniteOrthonormalEnsemble.targetVectorPrefixEval
      ER ES (n + 1) FUpper
  let replLower :
      NonemptyTensorPowerType Ω (n + 1) → Fin 2 → ℝ :=
    CompleteFiniteOrthonormalEnsemble.targetVectorPrefixEval
      ER ES (n + 1) FLower
  have hmeanUpper₀ :
      |p.avg smoothedF - r.avg (fun x => replUpper x 0)| ≤ (ε / 2) / 8 := by
    have h :=
      CompleteFiniteOrthonormalEnsemble.abs_source_avg_sub_targetVectorPrefixEval_coord_le
        ER ES (n + 1) FUpper (0 : Fin 2) (by positivity : 0 ≤ (ε / 2) / 8)
    simpa [p, r, FUpper, replUpper, pairVector] using h
  have hmeanUpper₁ :
      |p.avg smoothedG - r.avg (fun x => replUpper x 1)| ≤ (ε / 2) / 8 := by
    have h :=
      CompleteFiniteOrthonormalEnsemble.abs_source_avg_sub_targetVectorPrefixEval_coord_le
        ER ES (n + 1) FUpper (1 : Fin 2) (by positivity : 0 ≤ (ε / 2) / 8)
    simpa [p, r, FUpper, replUpper, pairVector] using h
  have hmeanLower₀ :
      |p.avg smoothedF - r.avg (fun x => replLower x 0)| ≤ (ε / 2) / 8 := by
    have h :=
      CompleteFiniteOrthonormalEnsemble.abs_source_avg_sub_targetVectorPrefixEval_coord_le
        ER ES (n + 1) FLower (0 : Fin 2) (by positivity : 0 ≤ (ε / 2) / 8)
    simpa [p, r, FLower, replLower, complementPairVector, pairVector] using h
  have hmeanLower₁ :
      |p.avg (fun x => 1 - smoothedG x) -
          r.avg (fun x => replLower x 1)| ≤ (ε / 2) / 8 := by
    have h :=
      CompleteFiniteOrthonormalEnsemble.abs_source_avg_sub_targetVectorPrefixEval_coord_le
        ER ES (n + 1) FLower (1 : Fin 2) (by positivity : 0 ≤ (ε / 2) / 8)
    simpa [p, r, FLower, replLower, complementPairVector, pairVector] using h
  exact
    twoFunctionTwoSided_of_smoothing_and_smoothedTruncProduct_powerLawBounds
      p r r hρ hε hτ0 hcχ hCχ hcζ hCζ hγ hK hτχ hτζ
      f g smoothedF smoothedG replUpper replLower
      hsmoothedF hsmoothedG
      (by simpa [p] using hsmoothProduct)
      (by simpa [p] using hmeanF)
      (by simpa [p] using hmeanG)
      (by simpa [p, r, FUpper, replUpper] using hχUpper)
      (by simpa [p, r, FUpper, replUpper] using hζUpperDiff)
      hmeanUpper₀ hmeanUpper₁
      (by simpa [r, FUpper, replUpper] using hclampedUpper)
      (by simpa [p, r, FLower, replLower] using hχLower)
      (by simpa [p, r, FLower, replLower] using hζLowerDiff)
      hmeanLower₀ hmeanLower₁
      (by simpa [r, FLower, replLower] using hclampedLower)

/--
Variant of `twoFunctionTwoSided_of_smoothing_and_completeSourceBounds` in which the invariance
estimates for the pair `(smoothedF, smoothedG)` (upper bound) and for `(smoothedF, 1 - smoothedG)`
(lower bound) may come with different power-law constants. The conclusion is the same two-sided
bound `StabThrMin₂ ρ (E f) (E g) - ε ≤ E[f g] ≤ StabThrMax₂ ρ (E f) (E g) + ε`.
-/
theorem twoFunctionTwoSided_of_smoothing_and_completeSourceSeparateBounds
    (PR PS : ℕ → FiniteProbabilityMass Ω)
    (ER : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (PR i) m)
    (ES : ∀ i : ℕ, FiniteOrthonormalEnsemble (PS i) m)
    {ρ ε τ γ K : ℝ}
    {cχUpper CχUpper cζUpper CζUpper : ℝ}
    {cχLower CχLower cζLower CζLower : ℝ}
    (hρ : 0 < ρ ∧ ρ < 1)
    (hε : 0 < ε) (hτ0 : 0 ≤ τ)
    (hcχUpper : 0 < cχUpper) (hCχUpper : 0 < CχUpper)
    (hcζUpper : 0 < cζUpper) (hCζUpper : 0 < CζUpper)
    (hcχLower : 0 < cχLower) (hCχLower : 0 < CχLower)
    (hcζLower : 0 < cζLower) (hCζLower : 0 < CζLower)
    (hγ : 0 < γ) (hK : 0 < K)
    (hτχUpper : τ ≤ (((ε / 2) / 2) / CχUpper) ^ (K / (cχUpper * γ)))
    (hτζUpper :
      τ ≤ ((((ε / 2) / 8) ^ (2 : ℕ)) / CζUpper) ^
        (K / (cζUpper * γ)))
    (hτχLower : τ ≤ (((ε / 2) / 2) / CχLower) ^ (K / (cχLower * γ)))
    (hτζLower :
      τ ≤ ((((ε / 2) / 8) ^ (2 : ℕ)) / CζLower) ^
        (K / (cζLower * γ)))
    (f g smoothedF smoothedG : NonemptyTensorPowerType Ω (n + 1) → ℝ)
    (hsmoothedF :
      ∀ x : NonemptyTensorPowerType Ω (n + 1),
        0 ≤ smoothedF x ∧ smoothedF x ≤ 1)
    (hsmoothedG :
      ∀ x : NonemptyTensorPowerType Ω (n + 1),
        0 ≤ smoothedG x ∧ smoothedG x ≤ 1)
    (hsmoothProduct :
      |(FiniteProbabilityMass.tensorPrefixMass PR (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) => f x * g x) -
        (FiniteProbabilityMass.tensorPrefixMass PR (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            smoothedF x * smoothedG x)| ≤ ε / 2)
    (hmeanF :
      (FiniteProbabilityMass.tensorPrefixMass PR (n + 1)).avg smoothedF =
        (FiniteProbabilityMass.tensorPrefixMass PR (n + 1)).avg f)
    (hmeanG :
      (FiniteProbabilityMass.tensorPrefixMass PR (n + 1)).avg smoothedG =
        (FiniteProbabilityMass.tensorPrefixMass PR (n + 1)).avg g)
    (hχUpper :
      |(FiniteProbabilityMass.tensorPrefixMass PR (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            truncProd (pairVector smoothedF smoothedG x)) -
        (FiniteProbabilityMass.tensorPrefixMass PS (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            truncProd
              (CompleteFiniteOrthonormalEnsemble.targetVectorPrefixEval
                ER ES (n + 1) (pairVector smoothedF smoothedG) x))|
        ≤ CχUpper * τ ^ (cχUpper * γ / K))
    (hζUpperDiff :
      |(FiniteProbabilityMass.tensorPrefixMass PR (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            trunc (pairVector smoothedF smoothedG x)) -
        (FiniteProbabilityMass.tensorPrefixMass PS (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            trunc
              (CompleteFiniteOrthonormalEnsemble.targetVectorPrefixEval
                ER ES (n + 1) (pairVector smoothedF smoothedG) x))|
        ≤ CζUpper * τ ^ (cζUpper * γ / K))
    (hclampedUpper :
      (FiniteProbabilityMass.tensorPrefixMass PS (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            clamp01
                (CompleteFiniteOrthonormalEnsemble.targetVectorPrefixEval
                  ER ES (n + 1) (pairVector smoothedF smoothedG) x 0) *
              clamp01
                (CompleteFiniteOrthonormalEnsemble.targetVectorPrefixEval
                  ER ES (n + 1) (pairVector smoothedF smoothedG) x 1))
        ≤
      stabThrMax₂ ρ
        ((FiniteProbabilityMass.tensorPrefixMass PS (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            clamp01
              (CompleteFiniteOrthonormalEnsemble.targetVectorPrefixEval
                ER ES (n + 1) (pairVector smoothedF smoothedG) x 0)))
        ((FiniteProbabilityMass.tensorPrefixMass PS (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            clamp01
              (CompleteFiniteOrthonormalEnsemble.targetVectorPrefixEval
                ER ES (n + 1) (pairVector smoothedF smoothedG) x 1))))
    (hχLower :
      |(FiniteProbabilityMass.tensorPrefixMass PR (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            truncProd (complementPairVector smoothedF smoothedG x)) -
        (FiniteProbabilityMass.tensorPrefixMass PS (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            truncProd
              (CompleteFiniteOrthonormalEnsemble.targetVectorPrefixEval
                ER ES (n + 1) (complementPairVector smoothedF smoothedG) x))|
        ≤ CχLower * τ ^ (cχLower * γ / K))
    (hζLowerDiff :
      |(FiniteProbabilityMass.tensorPrefixMass PR (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            trunc (complementPairVector smoothedF smoothedG x)) -
        (FiniteProbabilityMass.tensorPrefixMass PS (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            trunc
              (CompleteFiniteOrthonormalEnsemble.targetVectorPrefixEval
                ER ES (n + 1) (complementPairVector smoothedF smoothedG) x))|
        ≤ CζLower * τ ^ (cζLower * γ / K))
    (hclampedLower :
      (FiniteProbabilityMass.tensorPrefixMass PS (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            clamp01
                (CompleteFiniteOrthonormalEnsemble.targetVectorPrefixEval
                  ER ES (n + 1) (complementPairVector smoothedF smoothedG) x 0) *
              clamp01
                (CompleteFiniteOrthonormalEnsemble.targetVectorPrefixEval
                  ER ES (n + 1) (complementPairVector smoothedF smoothedG) x 1))
        ≤
      stabThrMax₂ ρ
        ((FiniteProbabilityMass.tensorPrefixMass PS (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            clamp01
              (CompleteFiniteOrthonormalEnsemble.targetVectorPrefixEval
                ER ES (n + 1) (complementPairVector smoothedF smoothedG) x 0)))
        ((FiniteProbabilityMass.tensorPrefixMass PS (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            clamp01
              (CompleteFiniteOrthonormalEnsemble.targetVectorPrefixEval
                ER ES (n + 1) (complementPairVector smoothedF smoothedG) x 1)))) :
    stabThrMin₂ ρ
        ((FiniteProbabilityMass.tensorPrefixMass PR (n + 1)).avg f)
        ((FiniteProbabilityMass.tensorPrefixMass PR (n + 1)).avg g) - ε
      ≤
        (FiniteProbabilityMass.tensorPrefixMass PR (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) => f x * g x) ∧
    (FiniteProbabilityMass.tensorPrefixMass PR (n + 1)).avg
        (fun x : NonemptyTensorPowerType Ω (n + 1) => f x * g x)
      ≤
        stabThrMax₂ ρ
          ((FiniteProbabilityMass.tensorPrefixMass PR (n + 1)).avg f)
          ((FiniteProbabilityMass.tensorPrefixMass PR (n + 1)).avg g) + ε := by
  let p := FiniteProbabilityMass.tensorPrefixMass PR (n + 1)
  let r := FiniteProbabilityMass.tensorPrefixMass PS (n + 1)
  let FUpper :
      NonemptyTensorPowerType Ω (n + 1) → Fin 2 → ℝ :=
    pairVector smoothedF smoothedG
  let FLower :
      NonemptyTensorPowerType Ω (n + 1) → Fin 2 → ℝ :=
    complementPairVector smoothedF smoothedG
  let replUpper :
      NonemptyTensorPowerType Ω (n + 1) → Fin 2 → ℝ :=
    CompleteFiniteOrthonormalEnsemble.targetVectorPrefixEval
      ER ES (n + 1) FUpper
  let replLower :
      NonemptyTensorPowerType Ω (n + 1) → Fin 2 → ℝ :=
    CompleteFiniteOrthonormalEnsemble.targetVectorPrefixEval
      ER ES (n + 1) FLower
  have hmeanUpper₀ :
      |p.avg smoothedF - r.avg (fun x => replUpper x 0)| ≤ (ε / 2) / 8 := by
    have h :=
      CompleteFiniteOrthonormalEnsemble.abs_source_avg_sub_targetVectorPrefixEval_coord_le
        ER ES (n + 1) FUpper (0 : Fin 2) (by positivity : 0 ≤ (ε / 2) / 8)
    simpa [p, r, FUpper, replUpper, pairVector] using h
  have hmeanUpper₁ :
      |p.avg smoothedG - r.avg (fun x => replUpper x 1)| ≤ (ε / 2) / 8 := by
    have h :=
      CompleteFiniteOrthonormalEnsemble.abs_source_avg_sub_targetVectorPrefixEval_coord_le
        ER ES (n + 1) FUpper (1 : Fin 2) (by positivity : 0 ≤ (ε / 2) / 8)
    simpa [p, r, FUpper, replUpper, pairVector] using h
  have hmeanLower₀ :
      |p.avg smoothedF - r.avg (fun x => replLower x 0)| ≤ (ε / 2) / 8 := by
    have h :=
      CompleteFiniteOrthonormalEnsemble.abs_source_avg_sub_targetVectorPrefixEval_coord_le
        ER ES (n + 1) FLower (0 : Fin 2) (by positivity : 0 ≤ (ε / 2) / 8)
    simpa [p, r, FLower, replLower, complementPairVector, pairVector] using h
  have hmeanLower₁ :
      |p.avg (fun x => 1 - smoothedG x) -
          r.avg (fun x => replLower x 1)| ≤ (ε / 2) / 8 := by
    have h :=
      CompleteFiniteOrthonormalEnsemble.abs_source_avg_sub_targetVectorPrefixEval_coord_le
        ER ES (n + 1) FLower (1 : Fin 2) (by positivity : 0 ≤ (ε / 2) / 8)
    simpa [p, r, FLower, replLower, complementPairVector, pairVector] using h
  exact
    twoFunctionTwoSided_of_smoothing_and_smoothedTruncProduct_separatePowerLawBounds
      p r r hρ hε hτ0
      hcχUpper hCχUpper hcζUpper hCζUpper
      hcχLower hCχLower hcζLower hCζLower
      hγ hK hτχUpper hτζUpper hτχLower hτζLower
      f g smoothedF smoothedG replUpper replLower
      hsmoothedF hsmoothedG
      (by simpa [p] using hsmoothProduct)
      (by simpa [p] using hmeanF)
      (by simpa [p] using hmeanG)
      (by simpa [p, r, FUpper, replUpper] using hχUpper)
      (by simpa [p, r, FUpper, replUpper] using hζUpperDiff)
      hmeanUpper₀ hmeanUpper₁
      (by simpa [r, FUpper, replUpper] using hclampedUpper)
      (by simpa [p, r, FLower, replLower] using hχLower)
      (by simpa [p, r, FLower, replLower] using hζLowerDiff)
      hmeanLower₀ hmeanLower₁
      (by simpa [r, FLower, replLower] using hclampedLower)

end FiniteProbabilityMass

end

end Invariance.Mossel
