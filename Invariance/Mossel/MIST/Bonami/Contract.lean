import Invariance.Mossel.MIST.Bonami.Inputs
import Invariance.Mossel.MIST.CompleteSource.Contract

/-!
# Complete-source MIST inputs from Bonami smoothing

This file works with the Bonami-smoothed functions `T_{1-γ} f`, `T_{1-γ} g` used in the proof of
the Majority is Stablest theorem (MIST, Theorem 6.3 of Mossel, *Gaussian bounds for noise
correlation of functions*) and constructs the hypothesis bundle
`CompleteSourceMISTTwoFunctionInputs` for them from the remaining hypotheses of the theorem. The
four coefficient-side `SmoothedEndpointInputs` are not assumed: they are proved in
`Invariance.Mossel.MIST.Bonami.Inputs`.
-/

namespace Invariance.Mossel


open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace CompleteFiniteOrthonormalEnsemble

variable {Ω : Type*} [Fintype Ω]
variable {m n : ℕ}

/--
The Bonami-smoothed pair vector: the source Bonami operator with parameter `1 - γ` applied to the
two-coordinate vector `(f, g)`.
-/
def bonamiPairSmoothVector
    (PR : ℕ → FiniteProbabilityMass Ω) (γ : ℝ)
    (f g : NonemptyTensorPowerType Ω (n + 1) → ℝ) :
    NonemptyTensorPowerType Ω (n + 1) → Fin 2 → ℝ :=
  sourceBonamiSmoothVector PR (n + 1) (1 - γ) (pairVector f g)

/-- First coordinate of the Bonami-smoothed pair. -/
def bonamiSmoothedFirst
    (PR : ℕ → FiniteProbabilityMass Ω) (γ : ℝ)
    (f g : NonemptyTensorPowerType Ω (n + 1) → ℝ) :
    NonemptyTensorPowerType Ω (n + 1) → ℝ :=
  fun x => bonamiPairSmoothVector PR γ f g x 0

/-- Second coordinate of the Bonami-smoothed pair. -/
def bonamiSmoothedSecond
    (PR : ℕ → FiniteProbabilityMass Ω) (γ : ℝ)
    (f g : NonemptyTensorPowerType Ω (n + 1) → ℝ) :
    NonemptyTensorPowerType Ω (n + 1) → ℝ :=
  fun x => bonamiPairSmoothVector PR γ f g x 1

theorem avg_bonamiSmoothedFirst_eq_avg
    (PR : ℕ → FiniteProbabilityMass Ω)
    (ER : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (PR i) m)
    (γ : ℝ) (f g : NonemptyTensorPowerType Ω (n + 1) → ℝ) :
    (tensorPrefixMass PR (n + 1)).avg (bonamiSmoothedFirst PR γ f g) =
      (tensorPrefixMass PR (n + 1)).avg f := by
  have h :=
    avg_sourceBonamiSmoothVector_coord_eq_source_avg
      PR ER (n + 1) (1 - γ) (pairVector f g) (0 : Fin 2)
  change
    (tensorPrefixMass PR (n + 1)).avg
        (fun x : NonemptyTensorPowerType Ω (n + 1) =>
          sourceBonamiSmoothVector PR (n + 1) (1 - γ) (pairVector f g) x 0)
      =
    (tensorPrefixMass PR (n + 1)).avg
        (fun x : NonemptyTensorPowerType Ω (n + 1) => f x)
  exact h

theorem avg_bonamiSmoothedSecond_eq_avg
    (PR : ℕ → FiniteProbabilityMass Ω)
    (ER : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (PR i) m)
    (γ : ℝ) (f g : NonemptyTensorPowerType Ω (n + 1) → ℝ) :
    (tensorPrefixMass PR (n + 1)).avg (bonamiSmoothedSecond PR γ f g) =
      (tensorPrefixMass PR (n + 1)).avg g := by
  have h :=
    avg_sourceBonamiSmoothVector_coord_eq_source_avg
      PR ER (n + 1) (1 - γ) (pairVector f g) (1 : Fin 2)
  change
    (tensorPrefixMass PR (n + 1)).avg
        (fun x : NonemptyTensorPowerType Ω (n + 1) =>
          sourceBonamiSmoothVector PR (n + 1) (1 - γ) (pairVector f g) x 1)
      =
    (tensorPrefixMass PR (n + 1)).avg
        (fun x : NonemptyTensorPowerType Ω (n + 1) => g x)
  exact h

theorem pairVector_bonamiSmoothed_eq_bonamiPairSmoothVector
    (PR : ℕ → FiniteProbabilityMass Ω) (γ : ℝ)
    (f g : NonemptyTensorPowerType Ω (n + 1) → ℝ) :
    pairVector (bonamiSmoothedFirst PR γ f g)
        (bonamiSmoothedSecond PR γ f g)
      =
    bonamiPairSmoothVector PR γ f g := by
  funext x j
  fin_cases j <;>
    simp [pairVector, bonamiSmoothedFirst, bonamiSmoothedSecond,
      bonamiPairSmoothVector]

theorem complementPairVector_bonamiSmoothed_eq_bonamiSmoothComplementPair
    (PR : ℕ → FiniteProbabilityMass Ω) (γ : ℝ)
    (f g : NonemptyTensorPowerType Ω (n + 1) → ℝ) :
    complementPairVector (bonamiSmoothedFirst PR γ f g)
        (bonamiSmoothedSecond PR γ f g)
      =
    sourceBonamiSmoothVector PR (n + 1) (1 - γ) (complementPairVector f g) := by
  have h :=
    sourceBonamiSmoothVector_complementPairVector PR (n + 1) (1 - γ) f g
  rw [h]
  rfl

/--
The bundle `CompleteSourceMISTTwoFunctionInputs` for the Bonami-smoothed pair in the proof of
Theorem 6.3 of Mossel's paper.

The theorem proves the range and mean-preservation fields and all four coefficient-side smoothed
endpoint inputs. The remaining hypotheses are the analytic inputs of the proof at this point:
product smoothing error, target replacement range, low-influence and variance bounds for the
original pair (used for both the upper and the lower pair), and the two clamped Borell target
inequalities.
-/
theorem completeSourceMISTTwoFunctionInputs_of_bonamiSmoothing
    (PR PS : ℕ → FiniteProbabilityMass Ω)
    (ER : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (PR i) m)
    (ES : ∀ i : ℕ, FiniteOrthonormalEnsemble (PS i) m)
    {ρ ε τ γ K : ℝ}
    {cχUpper cζUpper cχLower cζLower : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (f g : NonemptyTensorPowerType Ω (n + 1) → ℝ)
    (hf : ∀ x : NonemptyTensorPowerType Ω (n + 1), 0 ≤ f x ∧ f x ≤ 1)
    (hg : ∀ x : NonemptyTensorPowerType Ω (n + 1), 0 ≤ g x ∧ g x ≤ 1)
    (hsmoothProduct :
      |(FiniteProbabilityMass.tensorPrefixMass PR (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) => f x * g x) -
        (FiniteProbabilityMass.tensorPrefixMass PR (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            bonamiSmoothedFirst PR γ f g x *
              bonamiSmoothedSecond PR γ f g x)| ≤ ε / 2)
    (htargetUpper :
      ∀ x : NonemptyTensorPowerType Ω (n + 1), ∀ j : Fin 2,
        0 ≤
            (sourceVectorModel ER (n + 1)
                (bonamiPairSmoothVector PR γ f g)).tensorPrefixEval
              PS ES x j ∧
          (sourceVectorModel ER (n + 1)
              (bonamiPairSmoothVector PR γ f g)).tensorPrefixEval
            PS ES x j ≤ 1)
    (htargetLower :
      ∀ x : NonemptyTensorPowerType Ω (n + 1), ∀ j : Fin 2,
        0 ≤
            (sourceVectorModel ER (n + 1)
                (sourceBonamiSmoothVector PR (n + 1) (1 - γ)
                  (complementPairVector f g))).tensorPrefixEval
              PS ES x j ∧
          (sourceVectorModel ER (n + 1)
              (sourceBonamiSmoothVector PR (n + 1) (1 - γ)
                (complementPairVector f g))).tensorPrefixEval
            PS ES x j ≤ 1)
    (hsmallUpperχ :
      ∀ i : Fin ((n + 1) + 1),
        (sourceVectorModel ER (n + 1) (pairVector f g)).lowDegreeInfluence
            (smoothedTruncationPowerDegree cχUpper K τ) i
          ≤ τ)
    (hsmallUpperζ :
      ∀ i : Fin ((n + 1) + 1),
        (sourceVectorModel ER (n + 1) (pairVector f g)).lowDegreeInfluence
            (smoothedTruncationPowerDegree cζUpper K τ) i
          ≤ τ)
    (hsmallLowerχ :
      ∀ i : Fin ((n + 1) + 1),
        (sourceVectorModel ER (n + 1) (complementPairVector f g)).lowDegreeInfluence
            (smoothedTruncationPowerDegree cχLower K τ) i
          ≤ τ)
    (hsmallLowerζ :
      ∀ i : Fin ((n + 1) + 1),
        (sourceVectorModel ER (n + 1) (complementPairVector f g)).lowDegreeInfluence
            (smoothedTruncationPowerDegree cζLower K τ) i
          ≤ τ)
    (hvarUpper :
      (sourceVectorModel ER (n + 1) (pairVector f g)).variance ≤ 1)
    (hvarLower :
      (sourceVectorModel ER (n + 1) (complementPairVector f g)).variance ≤ 1)
    (hclampedUpper :
      (FiniteProbabilityMass.tensorPrefixMass PS (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            clamp01
                (targetVectorPrefixEval
                  ER ES (n + 1)
                  (pairVector (bonamiSmoothedFirst PR γ f g)
                    (bonamiSmoothedSecond PR γ f g)) x 0) *
              clamp01
                (targetVectorPrefixEval
                  ER ES (n + 1)
                  (pairVector (bonamiSmoothedFirst PR γ f g)
                    (bonamiSmoothedSecond PR γ f g)) x 1))
        ≤
      stabThrMax₂ ρ
        ((FiniteProbabilityMass.tensorPrefixMass PS (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            clamp01
              (targetVectorPrefixEval
                ER ES (n + 1)
                (pairVector (bonamiSmoothedFirst PR γ f g)
                  (bonamiSmoothedSecond PR γ f g)) x 0)))
        ((FiniteProbabilityMass.tensorPrefixMass PS (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            clamp01
              (targetVectorPrefixEval
                ER ES (n + 1)
                (pairVector (bonamiSmoothedFirst PR γ f g)
                  (bonamiSmoothedSecond PR γ f g)) x 1))))
    (hclampedLower :
      (FiniteProbabilityMass.tensorPrefixMass PS (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            clamp01
                (targetVectorPrefixEval
                  ER ES (n + 1)
                  (complementPairVector (bonamiSmoothedFirst PR γ f g)
                    (bonamiSmoothedSecond PR γ f g)) x 0) *
              clamp01
                (targetVectorPrefixEval
                  ER ES (n + 1)
                  (complementPairVector (bonamiSmoothedFirst PR γ f g)
                    (bonamiSmoothedSecond PR γ f g)) x 1))
        ≤
      stabThrMax₂ ρ
        ((FiniteProbabilityMass.tensorPrefixMass PS (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            clamp01
              (targetVectorPrefixEval
                ER ES (n + 1)
                (complementPairVector (bonamiSmoothedFirst PR γ f g)
                  (bonamiSmoothedSecond PR γ f g)) x 0)))
        ((FiniteProbabilityMass.tensorPrefixMass PS (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            clamp01
              (targetVectorPrefixEval
                ER ES (n + 1)
                (complementPairVector (bonamiSmoothedFirst PR γ f g)
                  (bonamiSmoothedSecond PR γ f g)) x 1)))) :
    CompleteSourceMISTTwoFunctionInputs PR PS ER ES
      (ρ := ρ) (ε := ε) (τ := τ) (γ := γ) (K := K)
      (cχUpper := cχUpper) (cζUpper := cζUpper)
      (cχLower := cχLower) (cζLower := cζLower)
      f g (bonamiSmoothedFirst PR γ f g) (bonamiSmoothedSecond PR γ f g) := by
  let FUpper : NonemptyTensorPowerType Ω (n + 1) → Fin 2 → ℝ := pairVector f g
  let FLower : NonemptyTensorPowerType Ω (n + 1) → Fin 2 → ℝ :=
    complementPairVector f g
  have hupperRange :=
    sourceBonamiSmoothVector_mem_Icc PR (n + 1)
      (by linarith : 0 ≤ 1 - γ) (by linarith : 1 - γ ≤ 1)
      (F := FUpper) (by simpa [FUpper] using pairVector_mem_Icc hf hg)
  have hmeanFirst :=
    avg_bonamiSmoothedFirst_eq_avg PR ER γ f g
  have hmeanSecond :=
    avg_bonamiSmoothedSecond_eq_avg PR ER γ f g
  have hpair_eq :=
    pairVector_bonamiSmoothed_eq_bonamiPairSmoothVector PR γ f g
  have hcomp_eq :=
    complementPairVector_bonamiSmoothed_eq_bonamiSmoothComplementPair PR γ f g
  refine
    ⟨?_, ?_, hsmoothProduct, ?_, ?_, ?_, ?_, ?_, ?_, hclampedUpper,
      hclampedLower⟩
  · intro x
    simpa [bonamiSmoothedFirst, bonamiPairSmoothVector, FUpper] using
      hupperRange x (0 : Fin 2)
  · intro x
    simpa [bonamiSmoothedSecond, bonamiPairSmoothVector, FUpper] using
      hupperRange x (1 : Fin 2)
  · exact hmeanFirst
  · exact hmeanSecond
  · have h :=
      smoothedEndpointInputs_sourceBonamiSmoothVector_oneSub
        PR PS ER ES FUpper (K := K) (c := cχUpper) (τ := τ) (γ := γ)
        hγ0 hγ1
        (by simpa [bonamiPairSmoothVector, FUpper] using htargetUpper)
        (by simpa [FUpper] using hsmallUpperχ)
        (by simpa [FUpper] using hvarUpper)
    change SmoothedEndpointInputs PR PS ER ES (bonamiPairSmoothVector PR γ f g)
      K cχUpper τ γ at h
    rw [hpair_eq]
    exact h
  · have h :=
      smoothedEndpointInputs_sourceBonamiSmoothVector_oneSub
        PR PS ER ES FUpper (K := K) (c := cζUpper) (τ := τ) (γ := γ)
        hγ0 hγ1
        (by simpa [bonamiPairSmoothVector, FUpper] using htargetUpper)
        (by simpa [FUpper] using hsmallUpperζ)
        (by simpa [FUpper] using hvarUpper)
    change SmoothedEndpointInputs PR PS ER ES (bonamiPairSmoothVector PR γ f g)
      K cζUpper τ γ at h
    rw [hpair_eq]
    exact h
  · have h :=
      smoothedEndpointInputs_sourceBonamiSmoothVector_oneSub
        PR PS ER ES FLower (K := K) (c := cχLower) (τ := τ) (γ := γ)
        hγ0 hγ1
        (by simpa [FLower] using htargetLower)
        (by simpa [FLower] using hsmallLowerχ)
        (by simpa [FLower] using hvarLower)
    simpa [hcomp_eq, FLower] using h
  · have h :=
      smoothedEndpointInputs_sourceBonamiSmoothVector_oneSub
        PR PS ER ES FLower (K := K) (c := cζLower) (τ := τ) (γ := γ)
        hγ0 hγ1
        (by simpa [FLower] using htargetLower)
        (by simpa [FLower] using hsmallLowerζ)
        (by simpa [FLower] using hvarLower)
    simpa [hcomp_eq, FLower] using h

end CompleteFiniteOrthonormalEnsemble

end

end Invariance.Mossel
