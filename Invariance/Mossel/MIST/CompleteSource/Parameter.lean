import Invariance.Mossel.MIST.CompleteSource.Smoothed

/-!
# Final parameter choice for the complete-source MIST theorem

This file carries out the scalar parameter step in the proof of Theorem 6.3 (Majority Is Stablest,
MIST) of Mossel, *Gaussian bounds for noise correlation of functions*. Once the complete-source
smoothed theorem has given the four `χ`/`ζ` power-law constants for `(f, g)` and `(f, 1 - g)`, a
single small influence threshold `τ₀` is chosen so that all four error budgets hold
simultaneously.
-/

namespace Invariance.Mossel


open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

/--
The influence threshold of the final complete-source MIST parameter choice: the minimum of `1/4`
and the four smoothed-theorem budget thresholds `((ε/2)/2 / Cχ)^(K / (cχ γ))` and
`(((ε/2)/8)^2 / Cζ)^(K / (cζ γ))` for `(f, g)` and `(f, 1 - g)`. The `1/4` cap gives `τ < 1/2`
for every `0 < τ ≤ completeSourceMistTauThreshold ...`.
-/
def completeSourceMistTauThreshold
    (ε γ K cχUpper CχUpper cζUpper CζUpper
      cχLower CχLower cζLower CζLower : ℝ) : ℝ :=
  min (1 / 4)
    (min ((((ε / 2) / 2) / CχUpper) ^ (K / (cχUpper * γ)))
      (min (((((ε / 2) / 8) ^ (2 : ℕ)) / CζUpper) ^ (K / (cζUpper * γ)))
        (min ((((ε / 2) / 2) / CχLower) ^ (K / (cχLower * γ)))
          (((((ε / 2) / 8) ^ (2 : ℕ)) / CζLower) ^
            (K / (cζLower * γ))))))

/--
For `ε > 0` and positive constants `Cχ`, `Cζ`, `completeSourceMistTauThreshold` is positive,
less than `1/2`, and at most each of the four budget thresholds it is the minimum of.
-/
theorem completeSourceMistTauThreshold_spec
    {ε γ K cχUpper CχUpper cζUpper CζUpper
      cχLower CχLower cζLower CζLower : ℝ}
    (hε : 0 < ε)
    (hCχUpper : 0 < CχUpper)
    (hCζUpper : 0 < CζUpper)
    (hCχLower : 0 < CχLower)
    (hCζLower : 0 < CζLower) :
    0 <
        completeSourceMistTauThreshold ε γ K cχUpper CχUpper cζUpper CζUpper
          cχLower CχLower cζLower CζLower ∧
      completeSourceMistTauThreshold ε γ K cχUpper CχUpper cζUpper CζUpper
          cχLower CχLower cζLower CζLower < 1 / 2 ∧
      completeSourceMistTauThreshold ε γ K cχUpper CχUpper cζUpper CζUpper
          cχLower CχLower cζLower CζLower
        ≤ ((((ε / 2) / 2) / CχUpper) ^ (K / (cχUpper * γ))) ∧
      completeSourceMistTauThreshold ε γ K cχUpper CχUpper cζUpper CζUpper
          cχLower CχLower cζLower CζLower
        ≤ (((((ε / 2) / 8) ^ (2 : ℕ)) / CζUpper) ^
          (K / (cζUpper * γ))) ∧
      completeSourceMistTauThreshold ε γ K cχUpper CχUpper cζUpper CζUpper
          cχLower CχLower cζLower CζLower
        ≤ ((((ε / 2) / 2) / CχLower) ^ (K / (cχLower * γ))) ∧
      completeSourceMistTauThreshold ε γ K cχUpper CχUpper cζUpper CζUpper
          cχLower CχLower cζLower CζLower
        ≤ (((((ε / 2) / 8) ^ (2 : ℕ)) / CζLower) ^
          (K / (cζLower * γ))) := by
  let tχUpper : ℝ := ((((ε / 2) / 2) / CχUpper) ^ (K / (cχUpper * γ)))
  let tζUpper : ℝ := (((((ε / 2) / 8) ^ (2 : ℕ)) / CζUpper) ^
    (K / (cζUpper * γ)))
  let tχLower : ℝ := ((((ε / 2) / 2) / CχLower) ^ (K / (cχLower * γ)))
  let tζLower : ℝ := (((((ε / 2) / 8) ^ (2 : ℕ)) / CζLower) ^
    (K / (cζLower * γ)))
  have htχUpper_pos : 0 < tχUpper := by
    dsimp [tχUpper]
    positivity
  have htζUpper_pos : 0 < tζUpper := by
    dsimp [tζUpper]
    positivity
  have htχLower_pos : 0 < tχLower := by
    dsimp [tχLower]
    positivity
  have htζLower_pos : 0 < tζLower := by
    dsimp [tζLower]
    positivity
  have hthreshold_eq :
      completeSourceMistTauThreshold ε γ K cχUpper CχUpper cζUpper CζUpper
          cχLower CχLower cζLower CζLower =
        min (1 / 4) (min tχUpper (min tζUpper (min tχLower tζLower))) := by
    rfl
  have hpos :
      0 <
        completeSourceMistTauThreshold ε γ K cχUpper CχUpper cζUpper CζUpper
          cχLower CχLower cζLower CζLower := by
    rw [hthreshold_eq]
    exact lt_min (by norm_num)
      (lt_min htχUpper_pos (lt_min htζUpper_pos
        (lt_min htχLower_pos htζLower_pos)))
  have hlt_half :
      completeSourceMistTauThreshold ε γ K cχUpper CχUpper cζUpper CζUpper
          cχLower CχLower cζLower CζLower < 1 / 2 := by
    have hle_quarter :
        completeSourceMistTauThreshold ε γ K cχUpper CχUpper cζUpper CζUpper
            cχLower CχLower cζLower CζLower ≤ 1 / 4 := by
      rw [hthreshold_eq]
      exact min_le_left _ _
    linarith
  have hleχUpper :
      completeSourceMistTauThreshold ε γ K cχUpper CχUpper cζUpper CζUpper
          cχLower CχLower cζLower CζLower
        ≤ tχUpper := by
    rw [hthreshold_eq]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hleζUpper :
      completeSourceMistTauThreshold ε γ K cχUpper CχUpper cζUpper CζUpper
          cχLower CχLower cζLower CζLower
        ≤ tζUpper := by
    rw [hthreshold_eq]
    exact (min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))
  have hleχLower :
      completeSourceMistTauThreshold ε γ K cχUpper CχUpper cζUpper CζUpper
          cχLower CχLower cζLower CζLower
        ≤ tχLower := by
    rw [hthreshold_eq]
    exact (min_le_right _ _).trans
      ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))
  have hleζLower :
      completeSourceMistTauThreshold ε γ K cχUpper CχUpper cζUpper CζUpper
          cχLower CχLower cζLower CζLower
        ≤ tζLower := by
    rw [hthreshold_eq]
    exact (min_le_right _ _).trans
      ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _)))
  exact ⟨hpos, hlt_half, hleχUpper, hleζUpper, hleχLower, hleζLower⟩

namespace FiniteProbabilityMass

variable {Ω : Type*} [Fintype Ω]
variable {m n : ℕ}

/--
The complete-source form of Mossel's Theorem 6.3, with the hypotheses that the smoothed theorem
does not discharge stated separately.

There is `K₀` such that for every `K ≥ K₀` the complete-source smoothed theorem supplies four
positive pairs of endpoint constants. For all `0 < ρ < 1`, `ε > 0` and `0 < γ < 1`, a single
`0 < τ₀ < 1/2` is chosen so that every `0 < τ ≤ τ₀` satisfies all four smoothed-theorem budgets.
The remaining hypotheses are the smoothing comparison and mean preservation, the coefficient
low-influence and tail inputs `SmoothedEndpointInputs`, and the two clamped Borell target bounds;
under them, `stabThrMin₂ ρ E[f] E[g] - ε ≤ E[f g] ≤ stabThrMax₂ ρ E[f] E[g] + ε`.
-/
theorem exists_tauThreshold_twoFunctionTwoSided_of_completeSourceSmoothedTheorem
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
  rcases exists_constants_twoFunctionTwoSided_of_completeSourceSmoothedTheorem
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
  let τ₀ :=
    completeSourceMistTauThreshold ε γ K
      cχUpper CχUpper cζUpper CζUpper
      cχLower CχLower cζLower CζLower
  have hτ₀spec :=
    completeSourceMistTauThreshold_spec
      (ε := ε) (γ := γ) (K := K)
      (cχUpper := cχUpper) (CχUpper := CχUpper)
      (cζUpper := cζUpper) (CζUpper := CζUpper)
      (cχLower := cχLower) (CχLower := CχLower)
      (cζLower := cζLower) (CζLower := CζLower)
      hε hCχUpper hCζUpper hCχLower hCζLower
  refine ⟨τ₀, hτ₀spec.1, hτ₀spec.2.1, ?_⟩
  intro τ hτ hτle hsmoothedF hsmoothedG hsmoothProduct hmeanF hmeanG
    hχUpperInputs hζUpperInputs hχLowerInputs hζLowerInputs
    hclampedUpper hclampedLower
  exact
    hcore ρ ε τ γ hρ hε hτ (lt_of_le_of_lt hτle hτ₀spec.2.1)
      hγ hγ1 hKpos
      (hτle.trans hτ₀spec.2.2.1)
      (hτle.trans hτ₀spec.2.2.2.1)
      (hτle.trans hτ₀spec.2.2.2.2.1)
      (hτle.trans hτ₀spec.2.2.2.2.2)
      hsmoothedF hsmoothedG hsmoothProduct hmeanF hmeanG
      hχUpperInputs hζUpperInputs hχLowerInputs hζLowerInputs
      hclampedUpper hclampedLower

end FiniteProbabilityMass

end

end Invariance.Mossel
