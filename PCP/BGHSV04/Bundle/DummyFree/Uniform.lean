import PCP.BGHSV04.Bundle.PCPP.Uniform
import PCP.BGHSV04.Bundle.DummyFree.Completeness

/-!
# The circuit-uniform bundled PCPP verifier without dummy padding

This file builds the bundled §8.2–8.3 PCP of proximity (PCPP) verifier for Circuit Value of
Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan, *Robust PCPs of Proximity, Shorter PCPs and
Applications to Coding*, uniformly in the circuit, in the version without `inputRepeat`/
`proofRepeat` blocks. It is the counterpart of the two theorems of
`PCP.BGHSV04.Bundle.PCPP.UniformRep`: the verifier is built directly from the bundled symbol
verifier, so its robustness threshold is `bundledPhysicalShortBaseRobustThreshold`, whose input and
proof shares are complementary, instead of `bundledPhysicalShortWeightedRobustThresholdValidRep`,
whose two shares are a product and therefore cannot reach `(1 - γ/3)² · δ`
(`bundledPhysicalShortWeightedRobustThresholdValidRep_forces_quadratic_delta`).

The threshold does not depend on the circuit `X` (the shares are computed from `rep`, `K`, `h` and
`|F|` alone), so `hthreshold` is a single hypothesis rather than one per instance.
-/

namespace PCP.BGHSV04
section

open PCP
open PCP.MRLowDegree
open PCP.RobustLTC
open PCP.BGHSV04.TwoIndex
open PCP.BGHSV04.TwoIndex.FanoutCircuit
open PCP.BGHSV04.TwoIndex.FanoutRoute
open PCP.BGHSV04.TwoIndex.StraightLineBridge

noncomputable section

set_option maxHeartbeats 4000000 in
/-- `exists_bundledPhysicalShort_baseBinaryPCPPVerifier` with every occurrence of the
instance's route dimension replaced by a parameter `B` equal to it (`hBeq`). In this form the
verifier's proof length, query count and randomness type do not mention the circuit `X`. -/
theorem exists_bundledPhysicalShort_baseBinaryPCPPVerifier_of_routeDimension_eq
    (rep : ℕ) (hrep : 0 < rep)
    {n B f bundleBits assignmentDegree constraintDegree repairDegree : ℕ}
    {ε samplingDelta inputFarDelta lambda rho : ℝ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Nonempty Y] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (hGateCardCommon : 10 * (3 * n + 19) + 5 ≤ Fintype.card F)
    (X : CircuitValueInput n)
    (hBeq : RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2) = B)
    (hn : 0 < n)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (hdir : ∀ line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot,
      direction line.1 (pivot line.1) ≠ 0)
    (hsmall : finiteFieldSmallBias direction lambda)
    (hlambda : 0 < lambda)
    (hsamplingDelta : 0 < samplingDelta)
    (hε : 8 * ε ≤ (1 / 4 : ℝ))
    (hinput_lt : samplingDelta < inputFarDelta)
    (hinput_le_one : inputFarDelta ≤ 1)
    (hdegree_param : ((repairDegree + 1 : ℕ) : ℝ) /
      (Fintype.card F : ℝ) ≤ 1 / 6)
    (hcardRepair : repairDegree + 1 ≤ Fintype.card F)
    (hassignRepair : assignmentDegree ≤ repairDegree)
    (hparam : 419904 * (1 / (Fintype.card F : ℝ) + lambda) /
        (samplingDelta ^ 2 * Probability.eventProb (inputLocationEvent
          (commonTwoIndexInputPoint basis hBf hB X))) ≤ samplingDelta / 12)
    (hproof_param : (1 / (Fintype.card F : ℝ) + lambda) * (1 / 4 : ℝ) /
        (1 / 12 : ℝ) ^ (2 : ℕ) ≤ samplingDelta / 12)
    (hresDegree₀ :
      max constraintDegree (Fintype.card (Fin 4 → ZMod 2) * assignmentDegree) ≤
        constraintDegree)
    (hresDegree₁ :
      max constraintDegree
          (((Fintype.card ConstantGateType - 1) +
            3 * (Fintype.card (Fin 4 → ZMod 2) - 1)) *
              max (Fintype.card (Fin B → ZMod 2))
                (max assignmentDegree (max assignmentDegree assignmentDegree))) ≤
        constraintDegree)
    (assignment : Fin (5 * B) → (Fin 1 → F) → F)
    (constraint : Fin (5 * B) → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (hcard : Fintype.card (bundledProofAlphabet F (5 * B) 1) ≤ 2 ^ bundleBits)
    (hcardEq : Fintype.card (bundledProofAlphabet F (5 * B) 1) = 2 ^ bundleBits)
    (hA : 0 < bundleBits)
    (hroot : (constraintDegree : ℝ) / (Fintype.card F : ℝ) ≤ ε)
    (hassignmentDegree : 1 * Fintype.card (Fin B → ZMod 2) ≤ assignmentDegree)
    (hrepairDegree : 1 * Fintype.card (Fin B → ZMod 2) ≤ repairDegree)
    (hconstraintDegree : ∀ (_i : Fin (5 * B)) (j : Fin 2) (b : Fin 2),
      (if b = 0 then
          Fintype.card (Fin 4 → ZMod 2) * (1 * Fintype.card (Fin B → ZMod 2))
        else
          ((Fintype.card ConstantGateType - 1) +
            3 * (Fintype.card (Fin 4 → ZMod 2) - 1)) *
            (1 * Fintype.card (Fin B → ZMod 2))) +
        (j : ℕ) * (Fintype.card (Fin B → ZMod 2) - 1) ≤ constraintDegree)
    (hthreshold : rho ≤ bundledPhysicalShortBaseRobustThreshold rep n
      (Fintype.card (Fin B → ZMod 2)) bundleBits F ε samplingDelta inputFarDelta) :
    ∃ V : PCPPVerifier Unit n
        (binaryProofLength bundleBits (bundledProofLength F 1)) 1
        (binaryQueryCount bundleBits
          (factorialQueryCount (bundledPhysicalShortQueryCountRep rep F
            (Fintype.card (Fin B → ZMod 2)))))
        (AlgebraicTestRandom F Y (5 * B) 0 (Fintype.card (Fin B → ZMod 2)) pivot)
        (fun _ W => circuitValueLanguage n X W) inputFarDelta (1 - rho),
      V.RobustSoundness rho ∧
        ∀ R : AlgebraicTestRandom F Y (5 * B) 0 (Fintype.card (Fin B → ZMod 2)) pivot,
          Set.Nonempty {w | V.toQueryVerifier.acceptLocal () R w} := by
  subst hBeq
  exact exists_bundledPhysicalShort_baseBinaryPCPPVerifier rep hrep basis hh4 hBf hB
    hGateCardCommon X hn direction pivot hdir hsmall hlambda hsamplingDelta hε hinput_lt
    hinput_le_one hdegree_param hcardRepair hassignRepair hparam hproof_param hresDegree₀
    hresDegree₁ assignment constraint hcard hcardEq hA hroot hassignmentDegree
    hrepairDegree hconstraintDegree hthreshold


set_option maxHeartbeats 4000000 in
/-- **The bundled §8.2–8.3 verifier, uniform in the circuit, with `rep`-fold repeated input
queries.**

There is a single PCP of proximity verifier for the Circuit Value pair language
`circuitValueLanguage n`, with proximity parameter `inputFarDelta`, soundness error `1 - rho` and
robust soundness `rho`, every local test of which has an accepting view. Its proof length, query
count and randomness type depend on the size parameter `n` alone (through
`B = uniformRouteDimension n`).

The only hypothesis that ranges over the circuit `X` is `hparam`, and it depends on `X` only through
the input-location density
`Probability.eventProb (inputLocationEvent (commonTwoIndexInputPoint …))`; all other side
conditions, including `hthreshold`, are circuit-independent. -/
theorem exists_uniformBundledPhysicalShort_baseBinaryPCPPVerifier
    (rep : ℕ) (hrep : 0 < rep)
    {n f bundleBits assignmentDegree constraintDegree repairDegree : ℕ}
    {ε samplingDelta inputFarDelta lambda rho : ℝ}
    {F : Type} {Y : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Nonempty Y] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hBf : uniformRouteDimension n ≤ f)
    (hGateCardCommon : 10 * (3 * n + 19) + 5 ≤ Fintype.card F)
    (hn : 0 < n)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (hdir : ∀ line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot,
      direction line.1 (pivot line.1) ≠ 0)
    (hsmall : finiteFieldSmallBias direction lambda)
    (hlambda : 0 < lambda)
    (hsamplingDelta : 0 < samplingDelta)
    (hε : 8 * ε ≤ (1 / 4 : ℝ))
    (hinput_lt : samplingDelta < inputFarDelta)
    (hinput_le_one : inputFarDelta ≤ 1)
    (hdegree_param : ((repairDegree + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ) ≤ 1 / 6)
    (hcardRepair : repairDegree + 1 ≤ Fintype.card F)
    (hassignRepair : assignmentDegree ≤ repairDegree)
    (hparam : ∀ X : CircuitValueInput n,
      419904 * (1 / (Fintype.card F : ℝ) + lambda) /
        (samplingDelta ^ 2 * Probability.eventProb (inputLocationEvent
          (commonTwoIndexInputPoint basis hBf (uniformRouteDimension_le_self n) X))) ≤
        samplingDelta / 12)
    (hproof_param : (1 / (Fintype.card F : ℝ) + lambda) * (1 / 4 : ℝ) /
        (1 / 12 : ℝ) ^ (2 : ℕ) ≤ samplingDelta / 12)
    (hresDegree₀ :
      max constraintDegree (Fintype.card (Fin 4 → ZMod 2) * assignmentDegree) ≤
        constraintDegree)
    (hresDegree₁ :
      max constraintDegree
          (((Fintype.card ConstantGateType - 1) +
            3 * (Fintype.card (Fin 4 → ZMod 2) - 1)) *
              max (Fintype.card (Fin (uniformRouteDimension n) → ZMod 2))
                (max assignmentDegree (max assignmentDegree assignmentDegree))) ≤
        constraintDegree)
    (assignment : Fin (5 * uniformRouteDimension n) → (Fin 1 → F) → F)
    (constraint : Fin (5 * uniformRouteDimension n) → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (hcard : Fintype.card (bundledProofAlphabet F (5 * uniformRouteDimension n) 1) ≤
      2 ^ bundleBits)
    (hcardEq : Fintype.card (bundledProofAlphabet F (5 * uniformRouteDimension n) 1) =
      2 ^ bundleBits)
    (hA : 0 < bundleBits)
    (hroot : (constraintDegree : ℝ) / (Fintype.card F : ℝ) ≤ ε)
    (hassignmentDegree :
      1 * Fintype.card (Fin (uniformRouteDimension n) → ZMod 2) ≤ assignmentDegree)
    (hrepairDegree :
      1 * Fintype.card (Fin (uniformRouteDimension n) → ZMod 2) ≤ repairDegree)
    (hconstraintDegree : ∀ (_i : Fin (5 * uniformRouteDimension n)) (j : Fin 2) (b : Fin 2),
      (if b = 0 then
          Fintype.card (Fin 4 → ZMod 2) *
            (1 * Fintype.card (Fin (uniformRouteDimension n) → ZMod 2))
        else
          ((Fintype.card ConstantGateType - 1) +
            3 * (Fintype.card (Fin 4 → ZMod 2) - 1)) *
            (1 * Fintype.card (Fin (uniformRouteDimension n) → ZMod 2))) +
        (j : ℕ) * (Fintype.card (Fin (uniformRouteDimension n) → ZMod 2) - 1) ≤
        constraintDegree)
    (hthreshold : rho ≤ bundledPhysicalShortBaseRobustThreshold rep n
      (Fintype.card (Fin (uniformRouteDimension n) → ZMod 2)) bundleBits F
      ε samplingDelta inputFarDelta) :
    ∃ V : PCPPVerifier (CircuitValueInput n) n
        (binaryProofLength bundleBits (bundledProofLength F 1)) 1
        (binaryQueryCount bundleBits
          (factorialQueryCount (bundledPhysicalShortQueryCountRep rep F

            (Fintype.card (Fin (uniformRouteDimension n) → ZMod 2)))))
        (AlgebraicTestRandom F Y (5 * uniformRouteDimension n) 0
          (Fintype.card (Fin (uniformRouteDimension n) → ZMod 2)) pivot)
        (circuitValueLanguage n) inputFarDelta (1 - rho),
      V.RobustSoundness rho ∧
        ∀ (x : CircuitValueInput n)
          (R : AlgebraicTestRandom F Y (5 * uniformRouteDimension n) 0
            (Fintype.card (Fin (uniformRouteDimension n) → ZMod 2)) pivot),
          Set.Nonempty {w | V.toQueryVerifier.acceptLocal x R w} := by
  classical
  have hall : ∀ X : CircuitValueInput n,
      ∃ V : PCPPVerifier Unit n
          (binaryProofLength bundleBits (bundledProofLength F 1)) 1
          (binaryQueryCount bundleBits
            (factorialQueryCount (bundledPhysicalShortQueryCountRep rep F

              (Fintype.card (Fin (uniformRouteDimension n) → ZMod 2)))))
          (AlgebraicTestRandom F Y (5 * uniformRouteDimension n) 0
            (Fintype.card (Fin (uniformRouteDimension n) → ZMod 2)) pivot)
          (fun _ W => circuitValueLanguage n X W) inputFarDelta (1 - rho),
        V.RobustSoundness rho ∧
          ∀ R : AlgebraicTestRandom F Y (5 * uniformRouteDimension n) 0
            (Fintype.card (Fin (uniformRouteDimension n) → ZMod 2)) pivot,
            Set.Nonempty {w | V.toQueryVerifier.acceptLocal () R w} := by
    intro X
    exact exists_bundledPhysicalShort_baseBinaryPCPPVerifier_of_routeDimension_eq rep hrep
      basis hh4 hBf (uniformRouteDimension_le_self n) hGateCardCommon X
      (inputPaddedTranslatedCircuit_routeDimension_eq X) hn direction pivot hdir hsmall
      hlambda hsamplingDelta hε hinput_lt hinput_le_one hdegree_param hcardRepair hassignRepair
      (hparam X) hproof_param hresDegree₀ hresDegree₁ assignment constraint hcard hcardEq hA
      hroot hassignmentDegree hrepairDegree hconstraintDegree hthreshold
  choose V hV hne using hall
  exact ⟨PCPPVerifier.ofPointwise V, PCPPVerifier.ofPointwise_robustSoundness V hV,
    fun x R => hne x R⟩

end

end
end PCP.BGHSV04
