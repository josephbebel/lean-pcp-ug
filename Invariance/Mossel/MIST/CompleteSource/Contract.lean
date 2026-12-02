import Invariance.Mossel.MIST.CompleteSource.Parameter

/-!
# Bundled hypotheses for the complete-source MIST theorem

This file collects the finite hypotheses that remain in the complete-source proof of Theorem 6.3
(Majority Is Stablest, MIST) of Mossel, *Gaussian bounds for noise correlation of functions*, into
one structure. Here "complete source" means that the source ensembles `ER i` are complete
orthonormal ensembles. The theorem
`exists_tauThreshold_twoFunctionTwoSided_of_completeSourceSmoothedTheorem` in
`Invariance.Mossel.MIST.CompleteSource.Parameter` takes the smoothing comparison, four
smoothed-theorem input bundles and two Borell target inequalities as separate hypotheses;
`CompleteSourceMISTTwoFunctionInputs` bundles the same hypotheses, and
`exists_tauThreshold_twoFunctionTwoSided_of_completeSourceMISTInputs` restates the theorem with
the bundle.
-/

namespace Invariance.Mossel


open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace CompleteFiniteOrthonormalEnsemble

variable {Ω : Type*} [Fintype Ω]
variable {m n : ℕ}

/--
The finite hypotheses of the complete-source proof of Mossel's Theorem 6.3, for fixed parameters
`ρ, ε, τ, γ, K` and smoothed functions `smoothedF`, `smoothedG`.

These are the hypotheses that remain once the complete-source smoothed theorem and the scalar `τ`
parameter choice are applied: the smoothed functions take values in `[0, 1]`, the smoothing changes
`E[f g]` by at most `ε / 2` and preserves the means of `f` and `g`, the four coefficient-side
`χ`/`ζ` input bundles `SmoothedEndpointInputs` hold for `(f, g)` and `(f, 1 - g)`, and the two
clamped Gaussian targets satisfy the Borell bound `E[clamp f̃ · clamp g̃] ≤ stabThrMax₂ ρ ...`.
-/
structure CompleteSourceMISTTwoFunctionInputs
    (PR PS : ℕ → FiniteProbabilityMass Ω)
    (ER : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (PR i) m)
    (ES : ∀ i : ℕ, FiniteOrthonormalEnsemble (PS i) m)
    {ρ ε τ γ K : ℝ}
    {cχUpper cζUpper cχLower cζLower : ℝ}
    (f g smoothedF smoothedG :
      NonemptyTensorPowerType Ω (n + 1) → ℝ) : Prop where
  smoothedF_mem_Icc :
    ∀ x : NonemptyTensorPowerType Ω (n + 1),
      0 ≤ smoothedF x ∧ smoothedF x ≤ 1
  smoothedG_mem_Icc :
    ∀ x : NonemptyTensorPowerType Ω (n + 1),
      0 ≤ smoothedG x ∧ smoothedG x ≤ 1
  smoothing_product :
    |(FiniteProbabilityMass.tensorPrefixMass PR (n + 1)).avg
        (fun x : NonemptyTensorPowerType Ω (n + 1) => f x * g x) -
      (FiniteProbabilityMass.tensorPrefixMass PR (n + 1)).avg
        (fun x : NonemptyTensorPowerType Ω (n + 1) =>
          smoothedF x * smoothedG x)| ≤ ε / 2
  mean_smoothedF :
    (FiniteProbabilityMass.tensorPrefixMass PR (n + 1)).avg smoothedF =
      (FiniteProbabilityMass.tensorPrefixMass PR (n + 1)).avg f
  mean_smoothedG :
    (FiniteProbabilityMass.tensorPrefixMass PR (n + 1)).avg smoothedG =
      (FiniteProbabilityMass.tensorPrefixMass PR (n + 1)).avg g
  chi_upper_inputs :
    SmoothedEndpointInputs
      PR PS ER ES (pairVector smoothedF smoothedG) K cχUpper τ γ
  zeta_upper_inputs :
    SmoothedEndpointInputs
      PR PS ER ES (pairVector smoothedF smoothedG) K cζUpper τ γ
  chi_lower_inputs :
    SmoothedEndpointInputs
      PR PS ER ES (complementPairVector smoothedF smoothedG) K cχLower τ γ
  zeta_lower_inputs :
    SmoothedEndpointInputs
      PR PS ER ES (complementPairVector smoothedF smoothedG) K cζLower τ γ
  clamped_upper :
    (FiniteProbabilityMass.tensorPrefixMass PS (n + 1)).avg
        (fun x : NonemptyTensorPowerType Ω (n + 1) =>
          clamp01
              (targetVectorPrefixEval
                ER ES (n + 1) (pairVector smoothedF smoothedG) x 0) *
            clamp01
              (targetVectorPrefixEval
                ER ES (n + 1) (pairVector smoothedF smoothedG) x 1))
      ≤
    stabThrMax₂ ρ
      ((FiniteProbabilityMass.tensorPrefixMass PS (n + 1)).avg
        (fun x : NonemptyTensorPowerType Ω (n + 1) =>
          clamp01
            (targetVectorPrefixEval
              ER ES (n + 1) (pairVector smoothedF smoothedG) x 0)))
      ((FiniteProbabilityMass.tensorPrefixMass PS (n + 1)).avg
        (fun x : NonemptyTensorPowerType Ω (n + 1) =>
          clamp01
            (targetVectorPrefixEval
              ER ES (n + 1) (pairVector smoothedF smoothedG) x 1)))
  clamped_lower :
    (FiniteProbabilityMass.tensorPrefixMass PS (n + 1)).avg
        (fun x : NonemptyTensorPowerType Ω (n + 1) =>
          clamp01
              (targetVectorPrefixEval
                ER ES (n + 1) (complementPairVector smoothedF smoothedG) x 0) *
            clamp01
              (targetVectorPrefixEval
                ER ES (n + 1) (complementPairVector smoothedF smoothedG) x 1))
      ≤
    stabThrMax₂ ρ
      ((FiniteProbabilityMass.tensorPrefixMass PS (n + 1)).avg
        (fun x : NonemptyTensorPowerType Ω (n + 1) =>
          clamp01
            (targetVectorPrefixEval
              ER ES (n + 1) (complementPairVector smoothedF smoothedG) x 0)))
      ((FiniteProbabilityMass.tensorPrefixMass PS (n + 1)).avg
        (fun x : NonemptyTensorPowerType Ω (n + 1) =>
          clamp01
            (targetVectorPrefixEval
              ER ES (n + 1) (complementPairVector smoothedF smoothedG) x 1)))

end CompleteFiniteOrthonormalEnsemble

namespace FiniteProbabilityMass

variable {Ω : Type*} [Fintype Ω]
variable {m n : ℕ}

/--
The two-sided two-function conclusion of Mossel's Theorem 6.3 for the tensor-prefix law of
`PR` on `n + 1` coordinates:
`stabThrMin₂ ρ E[f] E[g] - ε ≤ E[f g] ≤ stabThrMax₂ ρ E[f] E[g] + ε`.
-/
def CompleteSourceMISTTwoFunctionConclusion
    (PR : ℕ → FiniteProbabilityMass Ω) (ρ ε : ℝ)
    (f g : NonemptyTensorPowerType Ω (n + 1) → ℝ) : Prop :=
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
        ((FiniteProbabilityMass.tensorPrefixMass PR (n + 1)).avg g) + ε

/--
The complete-source form of Mossel's Theorem 6.3 with the remaining finite hypotheses bundled.

There is `K₀` such that for every `K ≥ K₀` the complete-source smoothed theorem supplies the four
positive `χ`/`ζ` constants, and for all `0 < ρ < 1`, `ε > 0`, `0 < γ < 1` there is a threshold
`0 < τ₀ < 1/2` such that every `0 < τ ≤ τ₀` for which `CompleteSourceMISTTwoFunctionInputs`
holds gives `CompleteSourceMISTTwoFunctionConclusion PR ρ ε f g`.
-/
theorem exists_tauThreshold_twoFunctionTwoSided_of_completeSourceMISTInputs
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
    (f g smoothedF smoothedG :
      NonemptyTensorPowerType Ω (n + 1) → ℝ) :
    ∃ K₀ : ℝ, ∀ K : ℝ, K₀ ≤ K →
      ∃ cχUpper CχUpper cζUpper CζUpper : ℝ,
      ∃ cχLower CχLower cζLower CζLower : ℝ,
        0 < cχUpper ∧ 0 < CχUpper ∧
        0 < cζUpper ∧ 0 < CζUpper ∧
        0 < cχLower ∧ 0 < CχLower ∧
        0 < cζLower ∧ 0 < CζLower ∧
        ∀ ρ ε γ : ℝ,
          0 < ρ ∧ ρ < 1 →
          0 < ε →
          0 < γ →
          γ < 1 →
          0 < K →
          ∃ τ₀ : ℝ, 0 < τ₀ ∧ τ₀ < 1 / 2 ∧
            ∀ τ : ℝ,
              0 < τ →
              τ ≤ τ₀ →
              CompleteFiniteOrthonormalEnsemble.CompleteSourceMISTTwoFunctionInputs
                PR PS ER ES
                (ρ := ρ) (ε := ε) (τ := τ) (γ := γ) (K := K)
                (cχUpper := cχUpper) (cζUpper := cζUpper)
                (cχLower := cχLower) (cζLower := cζLower)
                f g smoothedF smoothedG →
              CompleteSourceMISTTwoFunctionConclusion PR ρ ε f g := by
  rcases exists_tauThreshold_twoFunctionTwoSided_of_completeSourceSmoothedTheorem
      PR PS ER ES hatomR hatomS hmatch hα0 f g smoothedF smoothedG with
    ⟨K₀, hK₀⟩
  refine ⟨K₀, ?_⟩
  intro K hK
  rcases hK₀ K hK with
    ⟨cχUpper, CχUpper, cζUpper, CζUpper,
      cχLower, CχLower, cζLower, CζLower,
      hcχUpper, hCχUpper, hcζUpper, hCζUpper,
      hcχLower, hCχLower, hcζLower, hCζLower, hcore⟩
  refine
    ⟨cχUpper, CχUpper, cζUpper, CζUpper,
      cχLower, CχLower, cζLower, CζLower,
      hcχUpper, hCχUpper, hcζUpper, hCζUpper,
      hcχLower, hCχLower, hcζLower, hCζLower, ?_⟩
  intro ρ ε γ hρ hε hγ hγ1 hKpos
  rcases hcore ρ ε γ hρ hε hγ hγ1 hKpos with
    ⟨τ₀, hτ₀, hτ₀half, hτcore⟩
  refine ⟨τ₀, hτ₀, hτ₀half, ?_⟩
  intro τ hτ hτle H
  exact hτcore τ hτ hτle
    H.smoothedF_mem_Icc H.smoothedG_mem_Icc
    H.smoothing_product H.mean_smoothedF H.mean_smoothedG
    H.chi_upper_inputs H.zeta_upper_inputs
    H.chi_lower_inputs H.zeta_lower_inputs
    H.clamped_upper H.clamped_lower

end FiniteProbabilityMass

end

end Invariance.Mossel
