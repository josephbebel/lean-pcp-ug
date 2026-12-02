import Invariance.Mossel.MIST.Bonami.Contract

/-!
# Bonami-smoothed complete-source MIST statement

This file specializes the bundled complete-source form of the Majority is Stablest theorem
(MIST, Theorem 6.3 of Mossel, *Gaussian bounds for noise correlation of functions*) to the
Bonami-smoothed pair `(T_{1-γ} f, T_{1-γ} g)`. The coefficient-side smoothed endpoint inputs are
constructed from Bonami smoothing; the remaining analytic inputs are hypotheses of the main
theorem `exists_tauThreshold_twoFunctionTwoSided_of_bonamiSmoothing`.
-/

namespace Invariance.Mossel

open Probability

noncomputable section

namespace FiniteProbabilityMass

variable {Ω : Type*} [Fintype Ω]
variable {m n : ℕ}

/--
Bonami-smoothed complete-source version of Theorem 6.3 of Mossel's paper.

Unlike `exists_tauThreshold_twoFunctionTwoSided_of_completeSourceMISTInputs`, this theorem does
not assume the four smoothed endpoint input bundles. They are constructed for the
Bonami-smoothed pair `(T_{1-γ} f, T_{1-γ} g)` and its complement pair. The theorem is stated for
a fixed smoothing parameter `γ`, as in the complete-source statement, whose constants are chosen
after the smoothed functions are fixed.
-/
theorem exists_tauThreshold_twoFunctionTwoSided_of_bonamiSmoothing
    (PR PS : ℕ → FiniteProbabilityMass Ω)
    (ER : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (PR i) m)
    (ES : ∀ i : ℕ, FiniteOrthonormalEnsemble (PS i) m)
    {α γ : ℝ}
    (hatomR : ∀ i : ℕ,
      Invariance.MOO.nonzeroAtomMassAtLeast (PR i) α)
    (hatomS : ∀ i : ℕ,
      Invariance.MOO.nonzeroAtomMassAtLeast (PS i) α)
    (hmatch : ∀ i : Fin ((n + 1) + 1),
      DegreeTwoMomentMatch (PR i) (PS i)
        ((CompleteFiniteOrthonormalEnsemble.sequenceEnsemble ER i).basis)
        (ES i).basis)
    (hα0 : 0 < α)
    (hγ0 : 0 < γ)
    (hγ1 : γ < 1)
    (f g : NonemptyTensorPowerType Ω (n + 1) → ℝ)
    (hf : ∀ x : NonemptyTensorPowerType Ω (n + 1), 0 ≤ f x ∧ f x ≤ 1)
    (hg : ∀ x : NonemptyTensorPowerType Ω (n + 1), 0 ≤ g x ∧ g x ≤ 1) :
    ∃ K₀ : ℝ, ∀ K : ℝ, K₀ ≤ K →
      ∃ cχUpper CχUpper cζUpper CζUpper : ℝ,
      ∃ cχLower CχLower cζLower CζLower : ℝ,
        0 < cχUpper ∧ 0 < CχUpper ∧
        0 < cζUpper ∧ 0 < CζUpper ∧
        0 < cχLower ∧ 0 < CχLower ∧
        0 < cζLower ∧ 0 < CζLower ∧
        ∀ ρ ε : ℝ,
          0 < ρ ∧ ρ < 1 →
          0 < ε →
          0 < K →
          ∃ τ₀ : ℝ, 0 < τ₀ ∧ τ₀ < 1 / 2 ∧
            ∀ τ : ℝ,
              0 < τ →
              τ ≤ τ₀ →
              |(FiniteProbabilityMass.tensorPrefixMass PR (n + 1)).avg
                  (fun x : NonemptyTensorPowerType Ω (n + 1) => f x * g x) -
                (FiniteProbabilityMass.tensorPrefixMass PR (n + 1)).avg
                  (fun x : NonemptyTensorPowerType Ω (n + 1) =>
                    CompleteFiniteOrthonormalEnsemble.bonamiSmoothedFirst
                        PR γ f g x *
                      CompleteFiniteOrthonormalEnsemble.bonamiSmoothedSecond
                        PR γ f g x)| ≤ ε / 2 →
              (∀ x : NonemptyTensorPowerType Ω (n + 1), ∀ j : Fin 2,
                0 ≤
                    (CompleteFiniteOrthonormalEnsemble.sourceVectorModel ER
                        (n + 1)
                        (CompleteFiniteOrthonormalEnsemble.bonamiPairSmoothVector
                          PR γ f g)).tensorPrefixEval
                      PS ES x j ∧
                  (CompleteFiniteOrthonormalEnsemble.sourceVectorModel ER
                      (n + 1)
                      (CompleteFiniteOrthonormalEnsemble.bonamiPairSmoothVector
                        PR γ f g)).tensorPrefixEval
                    PS ES x j ≤ 1) →
              (∀ x : NonemptyTensorPowerType Ω (n + 1), ∀ j : Fin 2,
                0 ≤
                    (CompleteFiniteOrthonormalEnsemble.sourceVectorModel ER
                        (n + 1)
                        (CompleteFiniteOrthonormalEnsemble.sourceBonamiSmoothVector
                          PR (n + 1) (1 - γ)
                          (complementPairVector f g))).tensorPrefixEval
                      PS ES x j ∧
                  (CompleteFiniteOrthonormalEnsemble.sourceVectorModel ER
                      (n + 1)
                      (CompleteFiniteOrthonormalEnsemble.sourceBonamiSmoothVector
                        PR (n + 1) (1 - γ)
                        (complementPairVector f g))).tensorPrefixEval
                    PS ES x j ≤ 1) →
              (∀ i : Fin ((n + 1) + 1),
                (CompleteFiniteOrthonormalEnsemble.sourceVectorModel ER
                    (n + 1)
                    (pairVector f g)).lowDegreeInfluence
                    (smoothedTruncationPowerDegree cχUpper K τ) i
                  ≤ τ) →
              (∀ i : Fin ((n + 1) + 1),
                (CompleteFiniteOrthonormalEnsemble.sourceVectorModel ER
                    (n + 1)
                    (pairVector f g)).lowDegreeInfluence
                    (smoothedTruncationPowerDegree cζUpper K τ) i
                  ≤ τ) →
              (∀ i : Fin ((n + 1) + 1),
                (CompleteFiniteOrthonormalEnsemble.sourceVectorModel ER
                    (n + 1)
                    (complementPairVector f g)).lowDegreeInfluence
                    (smoothedTruncationPowerDegree cχLower K τ) i
                  ≤ τ) →
              (∀ i : Fin ((n + 1) + 1),
                (CompleteFiniteOrthonormalEnsemble.sourceVectorModel ER
                    (n + 1)
                    (complementPairVector f g)).lowDegreeInfluence
                    (smoothedTruncationPowerDegree cζLower K τ) i
                  ≤ τ) →
              (CompleteFiniteOrthonormalEnsemble.sourceVectorModel ER
                  (n + 1)
                  (pairVector f g)).variance ≤ 1 →
              (CompleteFiniteOrthonormalEnsemble.sourceVectorModel ER
                  (n + 1)
                  (complementPairVector f g)).variance ≤ 1 →
              (FiniteProbabilityMass.tensorPrefixMass PS (n + 1)).avg
                  (fun x : NonemptyTensorPowerType Ω (n + 1) =>
                    clamp01
                        (CompleteFiniteOrthonormalEnsemble.targetVectorPrefixEval
                          ER ES (n + 1)
                          (pairVector
                            (CompleteFiniteOrthonormalEnsemble.bonamiSmoothedFirst
                              PR γ f g)
                            (CompleteFiniteOrthonormalEnsemble.bonamiSmoothedSecond
                              PR γ f g)) x 0) *
                      clamp01
                        (CompleteFiniteOrthonormalEnsemble.targetVectorPrefixEval
                          ER ES (n + 1)
                          (pairVector
                            (CompleteFiniteOrthonormalEnsemble.bonamiSmoothedFirst
                              PR γ f g)
                            (CompleteFiniteOrthonormalEnsemble.bonamiSmoothedSecond
                              PR γ f g)) x 1))
                ≤
              stabThrMax₂ ρ
                ((FiniteProbabilityMass.tensorPrefixMass PS (n + 1)).avg
                  (fun x : NonemptyTensorPowerType Ω (n + 1) =>
                    clamp01
                      (CompleteFiniteOrthonormalEnsemble.targetVectorPrefixEval
                        ER ES (n + 1)
                        (pairVector
                          (CompleteFiniteOrthonormalEnsemble.bonamiSmoothedFirst
                            PR γ f g)
                          (CompleteFiniteOrthonormalEnsemble.bonamiSmoothedSecond
                            PR γ f g)) x 0)))
                ((FiniteProbabilityMass.tensorPrefixMass PS (n + 1)).avg
                  (fun x : NonemptyTensorPowerType Ω (n + 1) =>
                    clamp01
                      (CompleteFiniteOrthonormalEnsemble.targetVectorPrefixEval
                        ER ES (n + 1)
                        (pairVector
                          (CompleteFiniteOrthonormalEnsemble.bonamiSmoothedFirst
                            PR γ f g)
                          (CompleteFiniteOrthonormalEnsemble.bonamiSmoothedSecond
                            PR γ f g)) x 1))) →
              (FiniteProbabilityMass.tensorPrefixMass PS (n + 1)).avg
                  (fun x : NonemptyTensorPowerType Ω (n + 1) =>
                    clamp01
                        (CompleteFiniteOrthonormalEnsemble.targetVectorPrefixEval
                          ER ES (n + 1)
                          (complementPairVector
                            (CompleteFiniteOrthonormalEnsemble.bonamiSmoothedFirst
                              PR γ f g)
                            (CompleteFiniteOrthonormalEnsemble.bonamiSmoothedSecond
                              PR γ f g)) x 0) *
                      clamp01
                        (CompleteFiniteOrthonormalEnsemble.targetVectorPrefixEval
                          ER ES (n + 1)
                          (complementPairVector
                            (CompleteFiniteOrthonormalEnsemble.bonamiSmoothedFirst
                              PR γ f g)
                            (CompleteFiniteOrthonormalEnsemble.bonamiSmoothedSecond
                              PR γ f g)) x 1))
                ≤
              stabThrMax₂ ρ
                ((FiniteProbabilityMass.tensorPrefixMass PS (n + 1)).avg
                  (fun x : NonemptyTensorPowerType Ω (n + 1) =>
                    clamp01
                      (CompleteFiniteOrthonormalEnsemble.targetVectorPrefixEval
                        ER ES (n + 1)
                        (complementPairVector
                          (CompleteFiniteOrthonormalEnsemble.bonamiSmoothedFirst
                            PR γ f g)
                          (CompleteFiniteOrthonormalEnsemble.bonamiSmoothedSecond
                            PR γ f g)) x 0)))
                ((FiniteProbabilityMass.tensorPrefixMass PS (n + 1)).avg
                  (fun x : NonemptyTensorPowerType Ω (n + 1) =>
                    clamp01
                      (CompleteFiniteOrthonormalEnsemble.targetVectorPrefixEval
                        ER ES (n + 1)
                        (complementPairVector
                          (CompleteFiniteOrthonormalEnsemble.bonamiSmoothedFirst
                            PR γ f g)
                          (CompleteFiniteOrthonormalEnsemble.bonamiSmoothedSecond
                            PR γ f g)) x 1))) →
              CompleteSourceMISTTwoFunctionConclusion PR ρ ε f g := by
  rcases exists_tauThreshold_twoFunctionTwoSided_of_completeSourceMISTInputs
      PR PS ER ES hatomR hatomS hmatch hα0 f g
      (CompleteFiniteOrthonormalEnsemble.bonamiSmoothedFirst PR γ f g)
      (CompleteFiniteOrthonormalEnsemble.bonamiSmoothedSecond PR γ f g) with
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
  intro ρ ε hρ hε hKpos
  rcases hcore ρ ε γ hρ hε hγ0 hγ1 hKpos with
    ⟨τ₀, hτ₀, hτ₀half, hτcore⟩
  refine ⟨τ₀, hτ₀, hτ₀half, ?_⟩
  intro τ hτ hτle hsmoothProduct htargetUpper htargetLower
    hsmallUpperχ hsmallUpperζ hsmallLowerχ hsmallLowerζ hvarUpper hvarLower
    hclampedUpper hclampedLower
  have Hinputs :=
    CompleteFiniteOrthonormalEnsemble.completeSourceMISTTwoFunctionInputs_of_bonamiSmoothing
      PR PS ER ES hγ0.le hγ1.le f g hf hg hsmoothProduct htargetUpper
      htargetLower hsmallUpperχ hsmallUpperζ hsmallLowerχ hsmallLowerζ
      hvarUpper hvarLower hclampedUpper hclampedLower
  exact hτcore τ hτ hτle Hinputs

end FiniteProbabilityMass

end

end Invariance.Mossel
