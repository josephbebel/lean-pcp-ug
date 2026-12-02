import Invariance.Mossel.MIST.CompleteSource.Assembly
import Invariance.Mossel.SmoothedTheorem.CompleteSource

/-!
# Theorem 6.3 from the complete-source smoothed invariance theorem

This file derives the two-sided bound behind Theorem 6.3 of Mossel, *Gaussian bounds for noise
correlation of functions* (the "Majority is Stablest" type bound, MIST), from the `χ = truncProd`
and `ζ = trunc` conclusions of Theorem 4.2 (the smoothed invariance theorem) applied to the
two-coordinate vector functions `(smoothedF, smoothedG)` and `(smoothedF, 1 - smoothedG)`. The
four invariance estimates assumed in `Invariance.Mossel.MIST.CompleteSource.Assembly` are thus
replaced by the coefficient conditions of Theorem 4.2 (`SmoothedEndpointInputs`): low-degree
influences at most `τ`, low-degree variance at most `1`, an exponentially small high-degree tail,
and `[0,1]`-valued replacement functions.

## Main results

* `twoFunctionTwoSided_of_smoothing_and_completeSourceSmoothedEndpoints`: the bound, assuming the
  conclusions of Theorem 4.2 with common constants.
* `twoFunctionTwoSided_of_smoothing_and_completeSourceSeparateSmoothedEndpoints`: the same with
  separate constants for the two pairs.
* `exists_constants_twoFunctionTwoSided_of_completeSourceSmoothedTheorem`: the bound with Theorem
  4.2 applied internally (`smoothedTheorem_completeSource_exists_constants`).
-/

namespace Invariance.Mossel


open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace CompleteFiniteOrthonormalEnsemble

variable {Ω : Type*} [Fintype Ω]
variable {m n k : ℕ}

/--
The vector multilinear coefficient model of a vector-valued function `F` on the source tensor
power, obtained by expanding each coordinate of `F` in the complete source basis `ER`.
-/
def sourceVectorModel
    {PR : ℕ → FiniteProbabilityMass Ω}
    (ER : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (PR i) m)
    (N : ℕ) (F : NonemptyTensorPowerType Ω N → Fin k → ℝ) :
    VectorMultilinearCoefficientModel (N + 1) m k :=
  vectorPrefixCoefficientModel ER N F

theorem targetVectorPrefixEval_eq_sourceVectorModel_tensorPrefixEval
    {PR PS : ℕ → FiniteProbabilityMass Ω}
    (ER : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (PR i) m)
    (ES : ∀ i : ℕ, FiniteOrthonormalEnsemble (PS i) m)
    (N : ℕ) (F : NonemptyTensorPowerType Ω N → Fin k → ℝ) :
    targetVectorPrefixEval ER ES N F =
      (sourceVectorModel ER N F).tensorPrefixEval PS ES := by
  funext x j
  rfl

/--
The coefficient conditions under which Theorem 4.2 (`χ` or `ζ` form, power-law constant `c`)
applies to the source vector function `F`, at the truncation degree
`d = smoothedTruncationPowerDegree c K τ`. Writing `Q = sourceVectorModel ER (n + 1) F`:
`targetRange` says the target evaluation of `Q` takes values in `[0,1]^k`; `lowInfluence` says
every degree-`d` influence of `Q` is at most `τ`; `lowVariance` says the degree-`d` variance is
at most `1`; and `highVariance` says the variance above degree `d` is at most
`exp(-γ d)²`.
-/
structure SmoothedEndpointInputs
    (PR PS : ℕ → FiniteProbabilityMass Ω)
    (ER : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (PR i) m)
    (ES : ∀ i : ℕ, FiniteOrthonormalEnsemble (PS i) m)
    (F : NonemptyTensorPowerType Ω (n + 1) → Fin k → ℝ)
    (K c τ γ : ℝ) : Prop where
  targetRange :
    ∀ x : NonemptyTensorPowerType Ω (n + 1), ∀ j : Fin k,
      0 ≤ (sourceVectorModel ER (n + 1) F).tensorPrefixEval PS ES x j ∧
        (sourceVectorModel ER (n + 1) F).tensorPrefixEval PS ES x j ≤ 1
  lowInfluence :
    ∀ i : Fin ((n + 1) + 1),
      (sourceVectorModel ER (n + 1) F).lowDegreeInfluence
          (smoothedTruncationPowerDegree c K τ) i
        ≤ τ
  lowVariance :
    (sourceVectorModel ER (n + 1) F).lowDegreeVariance
        (smoothedTruncationPowerDegree c K τ)
      ≤ 1
  highVariance :
    (sourceVectorModel ER (n + 1) F).highDegreeVariance
        (smoothedTruncationPowerDegree c K τ)
      ≤
    (Real.exp (-γ * smoothedTruncationPowerDegree c K τ)) ^ (2 : ℕ)

end CompleteFiniteOrthonormalEnsemble

namespace FiniteProbabilityMass

variable {Ω : Type*} [Fintype Ω]
variable {m n : ℕ}

/--
Two-sided bound of Theorem 6.3 from the conclusions of Theorem 4.2:
`StabThrMin₂ ρ (E f) (E g) - ε ≤ E[f g] ≤ StabThrMax₂ ρ (E f) (E g) + ε`.

The hypotheses are the smoothing step (`[0,1]`-valued `smoothedF, smoothedG` with the means of
`f, g` and product error at most `ε / 2`), the `χ` and `ζ` conclusions of Theorem 4.2
(`CompleteSourceProductSmoothedEndpoint`, `CompleteSourceTruncSmoothedEndpoint`) for the pairs
`(smoothedF, smoothedG)` and `(smoothedF, 1 - smoothedG)` with common constants, the coefficient
conditions `SmoothedEndpointInputs` for both pairs, the smallness of `τ` relative to `ε`, and
the `stabThrMax₂` bound for the two clamped target replacements.
-/
theorem twoFunctionTwoSided_of_smoothing_and_completeSourceSmoothedEndpoints
    (PR PS : ℕ → FiniteProbabilityMass Ω)
    (ER : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (PR i) m)
    (ES : ∀ i : ℕ, FiniteOrthonormalEnsemble (PS i) m)
    {ρ ε τ γ K cχ Cχ cζ Cζ : ℝ}
    (hρ : 0 < ρ ∧ ρ < 1)
    (hε : 0 < ε) (hτ : 0 < τ) (hτhalf : τ < 1 / 2)
    (hγ : 0 < γ) (hγ1 : γ < 1) (hK : 0 < K)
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
    (hχUpperEndpoint :
      CompleteSourceProductSmoothedEndpoint
        (pairVector smoothedF smoothedG) PR PS ER ES K cχ Cχ)
    (hζUpperEndpoint :
      CompleteSourceTruncSmoothedEndpoint
        (pairVector smoothedF smoothedG) PR PS ER ES K cζ Cζ)
    (hχLowerEndpoint :
      CompleteSourceProductSmoothedEndpoint
        (complementPairVector smoothedF smoothedG) PR PS ER ES K cχ Cχ)
    (hζLowerEndpoint :
      CompleteSourceTruncSmoothedEndpoint
        (complementPairVector smoothedF smoothedG) PR PS ER ES K cζ Cζ)
    (hχUpperInputs :
      CompleteFiniteOrthonormalEnsemble.SmoothedEndpointInputs
        PR PS ER ES (pairVector smoothedF smoothedG) K cχ τ γ)
    (hζUpperInputs :
      CompleteFiniteOrthonormalEnsemble.SmoothedEndpointInputs
        PR PS ER ES (pairVector smoothedF smoothedG) K cζ τ γ)
    (hχLowerInputs :
      CompleteFiniteOrthonormalEnsemble.SmoothedEndpointInputs
        PR PS ER ES (complementPairVector smoothedF smoothedG) K cχ τ γ)
    (hζLowerInputs :
      CompleteFiniteOrthonormalEnsemble.SmoothedEndpointInputs
        PR PS ER ES (complementPairVector smoothedF smoothedG) K cζ τ γ)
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
  let FUpper :
      NonemptyTensorPowerType Ω (n + 1) → Fin 2 → ℝ :=
    pairVector smoothedF smoothedG
  let FLower :
      NonemptyTensorPowerType Ω (n + 1) → Fin 2 → ℝ :=
    complementPairVector smoothedF smoothedG
  have hcχ : 0 < cχ := hχUpperEndpoint.1
  have hCχ : 0 < Cχ := hχUpperEndpoint.2.1
  have hcζ : 0 < cζ := hζUpperEndpoint.1
  have hCζ : 0 < Cζ := hζUpperEndpoint.2.1
  have hsourceUpper :
      ∀ x : NonemptyTensorPowerType Ω (n + 1), ∀ j : Fin 2,
        0 ≤ FUpper x j ∧ FUpper x j ≤ 1 := by
    simpa [FUpper] using pairVector_mem_Icc hsmoothedF hsmoothedG
  have hsourceLower :
      ∀ x : NonemptyTensorPowerType Ω (n + 1), ∀ j : Fin 2,
        0 ≤ FLower x j ∧ FLower x j ≤ 1 := by
    simpa [FLower] using complementPairVector_mem_Icc hsmoothedF hsmoothedG
  have hχUpper :
      |(FiniteProbabilityMass.tensorPrefixMass PR (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            truncProd (pairVector smoothedF smoothedG x)) -
        (FiniteProbabilityMass.tensorPrefixMass PS (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            truncProd
              (CompleteFiniteOrthonormalEnsemble.targetVectorPrefixEval
                ER ES (n + 1) (pairVector smoothedF smoothedG) x))|
        ≤ Cχ * τ ^ (cχ * γ / K) := by
    have hend := hχUpperEndpoint.2.2
    have h :=
      hend γ τ hγ hγ1 hτ hτhalf
        hχUpperInputs.lowInfluence hχUpperInputs.lowVariance
        hχUpperInputs.highVariance
    rw [CompleteFiniteOrthonormalEnsemble.targetVectorPrefixEval_eq_sourceVectorModel_tensorPrefixEval
      (PR := PR) (PS := PS) (ER := ER) (ES := ES) (N := n + 1)
      (F := pairVector smoothedF smoothedG)]
    simpa [FUpper, CompleteFiniteOrthonormalEnsemble.sourceVectorModel] using h
  have hζUpperDiff :
      |(FiniteProbabilityMass.tensorPrefixMass PR (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            trunc (pairVector smoothedF smoothedG x)) -
        (FiniteProbabilityMass.tensorPrefixMass PS (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            trunc
              (CompleteFiniteOrthonormalEnsemble.targetVectorPrefixEval
                ER ES (n + 1) (pairVector smoothedF smoothedG) x))|
        ≤ Cζ * τ ^ (cζ * γ / K) := by
    have hend := hζUpperEndpoint.2.2
    have h :=
      hend γ τ hγ hγ1 hτ hτhalf hsourceUpper
        hζUpperInputs.targetRange hζUpperInputs.lowInfluence
        hζUpperInputs.lowVariance hζUpperInputs.highVariance
    rw [CompleteFiniteOrthonormalEnsemble.targetVectorPrefixEval_eq_sourceVectorModel_tensorPrefixEval
      (PR := PR) (PS := PS) (ER := ER) (ES := ES) (N := n + 1)
      (F := pairVector smoothedF smoothedG)]
    simpa [FUpper, CompleteFiniteOrthonormalEnsemble.sourceVectorModel] using h
  have hχLower :
      |(FiniteProbabilityMass.tensorPrefixMass PR (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            truncProd (complementPairVector smoothedF smoothedG x)) -
        (FiniteProbabilityMass.tensorPrefixMass PS (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            truncProd
              (CompleteFiniteOrthonormalEnsemble.targetVectorPrefixEval
                ER ES (n + 1) (complementPairVector smoothedF smoothedG) x))|
        ≤ Cχ * τ ^ (cχ * γ / K) := by
    have hend := hχLowerEndpoint.2.2
    have h :=
      hend γ τ hγ hγ1 hτ hτhalf
        hχLowerInputs.lowInfluence hχLowerInputs.lowVariance
        hχLowerInputs.highVariance
    rw [CompleteFiniteOrthonormalEnsemble.targetVectorPrefixEval_eq_sourceVectorModel_tensorPrefixEval
      (PR := PR) (PS := PS) (ER := ER) (ES := ES) (N := n + 1)
      (F := complementPairVector smoothedF smoothedG)]
    simpa [FLower, CompleteFiniteOrthonormalEnsemble.sourceVectorModel] using h
  have hζLowerDiff :
      |(FiniteProbabilityMass.tensorPrefixMass PR (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            trunc (complementPairVector smoothedF smoothedG x)) -
        (FiniteProbabilityMass.tensorPrefixMass PS (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            trunc
              (CompleteFiniteOrthonormalEnsemble.targetVectorPrefixEval
                ER ES (n + 1) (complementPairVector smoothedF smoothedG) x))|
        ≤ Cζ * τ ^ (cζ * γ / K) := by
    have hend := hζLowerEndpoint.2.2
    have h :=
      hend γ τ hγ hγ1 hτ hτhalf hsourceLower
        hζLowerInputs.targetRange hζLowerInputs.lowInfluence
        hζLowerInputs.lowVariance hζLowerInputs.highVariance
    rw [CompleteFiniteOrthonormalEnsemble.targetVectorPrefixEval_eq_sourceVectorModel_tensorPrefixEval
      (PR := PR) (PS := PS) (ER := ER) (ES := ES) (N := n + 1)
      (F := complementPairVector smoothedF smoothedG)]
    simpa [FLower, CompleteFiniteOrthonormalEnsemble.sourceVectorModel] using h
  exact
    twoFunctionTwoSided_of_smoothing_and_completeSourceBounds
      PR PS ER ES hρ hε hτ.le hcχ hCχ hcζ hCζ hγ hK hτχ hτζ
      f g smoothedF smoothedG hsmoothedF hsmoothedG hsmoothProduct
      hmeanF hmeanG hχUpper hζUpperDiff hclampedUpper
      hχLower hζLowerDiff hclampedLower

/--
Variant of `twoFunctionTwoSided_of_smoothing_and_completeSourceSmoothedEndpoints` in which the
upper pair `(smoothedF, smoothedG)` and the lower pair `(smoothedF, 1 - smoothedG)` use separate
power-law constants in Theorem 4.2. This matches the paper, where the two pairs are separate
applications of Theorem 4.2.
-/
theorem twoFunctionTwoSided_of_smoothing_and_completeSourceSeparateSmoothedEndpoints
    (PR PS : ℕ → FiniteProbabilityMass Ω)
    (ER : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (PR i) m)
    (ES : ∀ i : ℕ, FiniteOrthonormalEnsemble (PS i) m)
    {ρ ε τ γ K : ℝ}
    {cχUpper CχUpper cζUpper CζUpper : ℝ}
    {cχLower CχLower cζLower CζLower : ℝ}
    (hρ : 0 < ρ ∧ ρ < 1)
    (hε : 0 < ε) (hτ : 0 < τ) (hτhalf : τ < 1 / 2)
    (hγ : 0 < γ) (hγ1 : γ < 1) (hK : 0 < K)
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
    (hχUpperEndpoint :
      CompleteSourceProductSmoothedEndpoint
        (pairVector smoothedF smoothedG) PR PS ER ES K cχUpper CχUpper)
    (hζUpperEndpoint :
      CompleteSourceTruncSmoothedEndpoint
        (pairVector smoothedF smoothedG) PR PS ER ES K cζUpper CζUpper)
    (hχLowerEndpoint :
      CompleteSourceProductSmoothedEndpoint
        (complementPairVector smoothedF smoothedG) PR PS ER ES K cχLower CχLower)
    (hζLowerEndpoint :
      CompleteSourceTruncSmoothedEndpoint
        (complementPairVector smoothedF smoothedG) PR PS ER ES K cζLower CζLower)
    (hχUpperInputs :
      CompleteFiniteOrthonormalEnsemble.SmoothedEndpointInputs
        PR PS ER ES (pairVector smoothedF smoothedG) K cχUpper τ γ)
    (hζUpperInputs :
      CompleteFiniteOrthonormalEnsemble.SmoothedEndpointInputs
        PR PS ER ES (pairVector smoothedF smoothedG) K cζUpper τ γ)
    (hχLowerInputs :
      CompleteFiniteOrthonormalEnsemble.SmoothedEndpointInputs
        PR PS ER ES (complementPairVector smoothedF smoothedG) K cχLower τ γ)
    (hζLowerInputs :
      CompleteFiniteOrthonormalEnsemble.SmoothedEndpointInputs
        PR PS ER ES (complementPairVector smoothedF smoothedG) K cζLower τ γ)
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
  let FUpper :
      NonemptyTensorPowerType Ω (n + 1) → Fin 2 → ℝ :=
    pairVector smoothedF smoothedG
  let FLower :
      NonemptyTensorPowerType Ω (n + 1) → Fin 2 → ℝ :=
    complementPairVector smoothedF smoothedG
  have hsourceUpper :
      ∀ x : NonemptyTensorPowerType Ω (n + 1), ∀ j : Fin 2,
        0 ≤ FUpper x j ∧ FUpper x j ≤ 1 := by
    simpa [FUpper] using pairVector_mem_Icc hsmoothedF hsmoothedG
  have hsourceLower :
      ∀ x : NonemptyTensorPowerType Ω (n + 1), ∀ j : Fin 2,
        0 ≤ FLower x j ∧ FLower x j ≤ 1 := by
    simpa [FLower] using complementPairVector_mem_Icc hsmoothedF hsmoothedG
  have hcχUpper : 0 < cχUpper := hχUpperEndpoint.1
  have hCχUpper : 0 < CχUpper := hχUpperEndpoint.2.1
  have hcζUpper : 0 < cζUpper := hζUpperEndpoint.1
  have hCζUpper : 0 < CζUpper := hζUpperEndpoint.2.1
  have hcχLower : 0 < cχLower := hχLowerEndpoint.1
  have hCχLower : 0 < CχLower := hχLowerEndpoint.2.1
  have hcζLower : 0 < cζLower := hζLowerEndpoint.1
  have hCζLower : 0 < CζLower := hζLowerEndpoint.2.1
  have hχUpper :
      |(FiniteProbabilityMass.tensorPrefixMass PR (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            truncProd (pairVector smoothedF smoothedG x)) -
        (FiniteProbabilityMass.tensorPrefixMass PS (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            truncProd
              (CompleteFiniteOrthonormalEnsemble.targetVectorPrefixEval
                ER ES (n + 1) (pairVector smoothedF smoothedG) x))|
        ≤ CχUpper * τ ^ (cχUpper * γ / K) := by
    have hend := hχUpperEndpoint.2.2
    have h :=
      hend γ τ hγ hγ1 hτ hτhalf
        hχUpperInputs.lowInfluence hχUpperInputs.lowVariance
        hχUpperInputs.highVariance
    exact h
  have hζUpperDiff :
      |(FiniteProbabilityMass.tensorPrefixMass PR (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            trunc (pairVector smoothedF smoothedG x)) -
        (FiniteProbabilityMass.tensorPrefixMass PS (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            trunc
              (CompleteFiniteOrthonormalEnsemble.targetVectorPrefixEval
                ER ES (n + 1) (pairVector smoothedF smoothedG) x))|
        ≤ CζUpper * τ ^ (cζUpper * γ / K) := by
    have hend := hζUpperEndpoint.2.2
    have h :=
      hend γ τ hγ hγ1 hτ hτhalf hsourceUpper
        hζUpperInputs.targetRange hζUpperInputs.lowInfluence
        hζUpperInputs.lowVariance hζUpperInputs.highVariance
    exact h
  have hχLower :
      |(FiniteProbabilityMass.tensorPrefixMass PR (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            truncProd (complementPairVector smoothedF smoothedG x)) -
        (FiniteProbabilityMass.tensorPrefixMass PS (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            truncProd
              (CompleteFiniteOrthonormalEnsemble.targetVectorPrefixEval
                ER ES (n + 1) (complementPairVector smoothedF smoothedG) x))|
        ≤ CχLower * τ ^ (cχLower * γ / K) := by
    have hend := hχLowerEndpoint.2.2
    have h :=
      hend γ τ hγ hγ1 hτ hτhalf
        hχLowerInputs.lowInfluence hχLowerInputs.lowVariance
        hχLowerInputs.highVariance
    exact h
  have hζLowerDiff :
      |(FiniteProbabilityMass.tensorPrefixMass PR (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            trunc (complementPairVector smoothedF smoothedG x)) -
        (FiniteProbabilityMass.tensorPrefixMass PS (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            trunc
              (CompleteFiniteOrthonormalEnsemble.targetVectorPrefixEval
                ER ES (n + 1) (complementPairVector smoothedF smoothedG) x))|
        ≤ CζLower * τ ^ (cζLower * γ / K) := by
    have hend := hζLowerEndpoint.2.2
    have h :=
      hend γ τ hγ hγ1 hτ hτhalf hsourceLower
        hζLowerInputs.targetRange hζLowerInputs.lowInfluence
        hζLowerInputs.lowVariance hζLowerInputs.highVariance
    exact h
  exact
    twoFunctionTwoSided_of_smoothing_and_completeSourceSeparateBounds
      PR PS ER ES hρ hε hτ.le
      hcχUpper hCχUpper hcζUpper hCζUpper
      hcχLower hCχLower hcζLower hCζLower
      hγ hK hτχUpper hτζUpper hτχLower hτζLower
      f g smoothedF smoothedG hsmoothedF hsmoothedG hsmoothProduct
      hmeanF hmeanG hχUpper hζUpperDiff hclampedUpper
      hχLower hζLowerDiff hclampedLower

/--
Two-sided bound of Theorem 6.3 with Theorem 4.2 applied inside the proof. Assume the source and
target spaces have minimum nonzero atom mass at least `α > 0` and their bases match up to degree
two moments. Then for fixed `f, g, smoothedF, smoothedG` there is `K₀` such that for every
`K ≥ K₀` there are positive constants `cχ, Cχ, cζ, Cζ` for each of the two pairs with the
following property: for all `ρ ∈ (0,1)`, `ε > 0`, `τ ∈ (0, 1/2)`, `γ ∈ (0,1)` with `τ` small
relative to `ε`, the smoothing hypotheses, the coefficient conditions `SmoothedEndpointInputs`
and the two clamped target `stabThrMax₂` bounds imply
`StabThrMin₂ ρ (E f) (E g) - ε ≤ E[f g] ≤ StabThrMax₂ ρ (E f) (E g) + ε`.
-/
theorem exists_constants_twoFunctionTwoSided_of_completeSourceSmoothedTheorem
    (PR PS : ℕ → FiniteProbabilityMass Ω)
    (ER : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (PR i) m)
    (ES : ∀ i : ℕ, FiniteOrthonormalEnsemble (PS i) m)
    {α : ℝ}
    (hatomR : ∀ i : ℕ,
      Invariance.MOO.nonzeroAtomMassAtLeast (PR i) α)
    (hatomS : ∀ i : ℕ,
      Invariance.MOO.nonzeroAtomMassAtLeast (PS i) α)
    (hmatch : ∀ i : Fin ((n + 1) + 1),
      DegreeTwoMomentMatch (PR i) (PS i)
        ((CompleteFiniteOrthonormalEnsemble.sequenceEnsemble ER i).basis)
        (ES i).basis)
    (hα0 : 0 < α)
    (f g smoothedF smoothedG : NonemptyTensorPowerType Ω (n + 1) → ℝ) :
    ∃ K₀ : ℝ, ∀ K : ℝ, K₀ ≤ K →
      ∃ cχUpper CχUpper cζUpper CζUpper : ℝ,
      ∃ cχLower CχLower cζLower CζLower : ℝ,
        0 < cχUpper ∧ 0 < CχUpper ∧
        0 < cζUpper ∧ 0 < CζUpper ∧
        0 < cχLower ∧ 0 < CχLower ∧
        0 < cζLower ∧ 0 < CζLower ∧
        ∀ ρ ε τ γ : ℝ,
          0 < ρ ∧ ρ < 1 →
          0 < ε →
          0 < τ →
          τ < 1 / 2 →
          0 < γ →
          γ < 1 →
          0 < K →
          τ ≤ (((ε / 2) / 2) / CχUpper) ^ (K / (cχUpper * γ)) →
          τ ≤ ((((ε / 2) / 8) ^ (2 : ℕ)) / CζUpper) ^
            (K / (cζUpper * γ)) →
          τ ≤ (((ε / 2) / 2) / CχLower) ^ (K / (cχLower * γ)) →
          τ ≤ ((((ε / 2) / 8) ^ (2 : ℕ)) / CζLower) ^
            (K / (cζLower * γ)) →
          (∀ x : NonemptyTensorPowerType Ω (n + 1),
            0 ≤ smoothedF x ∧ smoothedF x ≤ 1) →
          (∀ x : NonemptyTensorPowerType Ω (n + 1),
            0 ≤ smoothedG x ∧ smoothedG x ≤ 1) →
          |(FiniteProbabilityMass.tensorPrefixMass PR (n + 1)).avg
              (fun x : NonemptyTensorPowerType Ω (n + 1) => f x * g x) -
            (FiniteProbabilityMass.tensorPrefixMass PR (n + 1)).avg
              (fun x : NonemptyTensorPowerType Ω (n + 1) =>
                smoothedF x * smoothedG x)| ≤ ε / 2 →
          (FiniteProbabilityMass.tensorPrefixMass PR (n + 1)).avg smoothedF =
            (FiniteProbabilityMass.tensorPrefixMass PR (n + 1)).avg f →
          (FiniteProbabilityMass.tensorPrefixMass PR (n + 1)).avg smoothedG =
            (FiniteProbabilityMass.tensorPrefixMass PR (n + 1)).avg g →
          CompleteFiniteOrthonormalEnsemble.SmoothedEndpointInputs
            PR PS ER ES (pairVector smoothedF smoothedG) K cχUpper τ γ →
          CompleteFiniteOrthonormalEnsemble.SmoothedEndpointInputs
            PR PS ER ES (pairVector smoothedF smoothedG) K cζUpper τ γ →
          CompleteFiniteOrthonormalEnsemble.SmoothedEndpointInputs
            PR PS ER ES (complementPairVector smoothedF smoothedG) K cχLower τ γ →
          CompleteFiniteOrthonormalEnsemble.SmoothedEndpointInputs
            PR PS ER ES (complementPairVector smoothedF smoothedG) K cζLower τ γ →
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
                    ER ES (n + 1) (pairVector smoothedF smoothedG) x 1))) →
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
                    ER ES (n + 1) (complementPairVector smoothedF smoothedG) x 1))) →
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
  let FUpper :
      NonemptyTensorPowerType Ω (n + 1) → Fin 2 → ℝ :=
    pairVector smoothedF smoothedG
  let FLower :
      NonemptyTensorPowerType Ω (n + 1) → Fin 2 → ℝ :=
    complementPairVector smoothedF smoothedG
  rcases smoothedTheorem_completeSource_exists_constants
      FUpper PR PS ER ES hatomR hatomS hmatch hα0 with
    ⟨KUpper, hKUpper⟩
  rcases smoothedTheorem_completeSource_exists_constants
      FLower PR PS ER ES hatomR hatomS hmatch hα0 with
    ⟨KLower, hKLower⟩
  refine ⟨max KUpper KLower, ?_⟩
  intro K hK
  have hKUpper' : KUpper ≤ K := (le_max_left KUpper KLower).trans hK
  have hKLower' : KLower ≤ K := (le_max_right KUpper KLower).trans hK
  rcases hKUpper K hKUpper' with ⟨hζUpper, hχUpper⟩
  rcases hKLower K hKLower' with ⟨hζLower, hχLower⟩
  rcases hχUpper with ⟨cχUpper, CχUpper, hχUpperEndpoint⟩
  rcases hζUpper with ⟨cζUpper, CζUpper, hζUpperEndpoint⟩
  rcases hχLower with ⟨cχLower, CχLower, hχLowerEndpoint⟩
  rcases hζLower with ⟨cζLower, CζLower, hζLowerEndpoint⟩
  refine
    ⟨cχUpper, CχUpper, cζUpper, CζUpper,
      cχLower, CχLower, cζLower, CζLower, ?_⟩
  refine
    ⟨hχUpperEndpoint.1, hχUpperEndpoint.2.1,
      hζUpperEndpoint.1, hζUpperEndpoint.2.1,
      hχLowerEndpoint.1, hχLowerEndpoint.2.1,
      hζLowerEndpoint.1, hζLowerEndpoint.2.1, ?_⟩
  intro ρ ε τ γ hρ hε hτ hτhalf hγ hγ1 hKpos
    hτχUpper hτζUpper hτχLower hτζLower
    hsmoothedF hsmoothedG hsmoothProduct hmeanF hmeanG
    hχUpperInputs hζUpperInputs hχLowerInputs hζLowerInputs
    hclampedUpper hclampedLower
  exact
    twoFunctionTwoSided_of_smoothing_and_completeSourceSeparateSmoothedEndpoints
      PR PS ER ES hρ hε hτ hτhalf hγ hγ1 hKpos
      hτχUpper hτζUpper hτχLower hτζLower
      f g smoothedF smoothedG hsmoothedF hsmoothedG
      hsmoothProduct hmeanF hmeanG
      hχUpperEndpoint hζUpperEndpoint hχLowerEndpoint hζLowerEndpoint
      hχUpperInputs hζUpperInputs hχLowerInputs hζLowerInputs
      hclampedUpper hclampedLower

end FiniteProbabilityMass

end

end Invariance.Mossel
