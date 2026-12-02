import PCP.BGHSV04.Bundle.PCPP.Uniform
import PCP.BGHSV04.Bundle.PCPP.CompletenessRep
import PCP.BGHSV04.Bundle.PCPP.RepInputShare
import PCP.BGHSV04.Bundle.PCPP.BalancedRobustness

/-!
# The circuit-uniform bundled §8.2/§8.3 PCPP verifier with repeated input queries

This file builds, for each size `n`, a single robust PCP of proximity (PCPP) verifier for the
Circuit Value pair language `circuitValueLanguage n`, from the bundled construction of §8.2/§8.3
of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan, *Robust PCPs of Proximity, Shorter PCPs and
Applications to Coding* (the proof symbols of Equation (5), whose Lean names carry the prefix
`bundledPhysical`). It differs from `PCP.BGHSV04.Bundle.PCPP.Uniform` in that the verifier queries
`rep` independent input locations (`hrep : 0 < rep`) in its input test, as in
`PCP.BGHSV04.Bundle.PCPP.CompletenessRep`. The gluing construction `PCPPVerifier.ofPointwise`,
`uniformRouteDimension_le_self` and `bundledPhysicalAlgebraicQuerySlot_card` come from
`PCP.BGHSV04.Bundle.PCPP.Uniform`.

## Main results

* `exists_uniformBundledPhysicalShort_weightedBinaryPCPPVerifierRep`: the circuit-uniform verifier,
  with the factorial query count.
* `exists_uniformBundledPhysicalShort_balancedWeightedBinaryPCPPVerifierRep`: the same at the
  polynomial query count `M * L`, with the robustness threshold lowered by `1 / L`.
* `exists_rep_bundledPhysicalShortWeightedRobustThresholdValidRep_inputArm_ge`: the second
  argument of the `min` in the input-test term of the robustness threshold comes within a factor
  `1 - ε` of `(inputRepeat/(inputRepeat+proofRepeat)) · (inputFarDelta - samplingDelta/324)` once
  `rep` is large enough.

Without repetition the input-test term is below `(1 - γ/3)² · δ`, the target robustness of
Theorem 3.1, for every choice of parameters
(`bundledPhysicalShortWeightedRobustThresholdValid_lt_expectedRobustness`); with repetition the
term above has the form
`(inputRepeat/(inputRepeat+proofRepeat)) · (rep·K / (Aalg + |F| + rep·K)) ·
(inputFarDelta - samplingDelta/324)`, and its middle factor tends to `1` as `rep → ∞`.

This does not by itself reach the target of Theorem 3.1: the other four terms of the threshold
(`lowThreshold`, `terminalThreshold`, `zeroThreshold`, `edgeThreshold`) and the first argument of
the input `min`, which shrinks like `1/rep`, must clear `(1 - γ/3)² · δ` at the same time. For this
dummy-padded weighting that forces `δ = O(γ²)`
(`bundledPhysicalShortWeightedRobustThresholdValidRep_forces_quadratic_delta`); the dummy-free
weighting of `PCP.BGHSV04.Bundle.DummyFree.Uniform` avoids this.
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
/-- The fixed-circuit verifier of `exists_bundledPhysicalShort_weightedBinaryPCPPVerifierRep`,
restated with the route dimension of the instance `X` replaced by a parameter `B` and a hypothesis
`hBeq` that the two are equal. In this form the verifier's proof length, query count and
randomness space do not mention `X`. -/
theorem exists_bundledPhysicalShort_weightedBinaryPCPPVerifier_of_routeDimension_eqRep
    (rep : ℕ) (hrep : 0 < rep)
    {n B f bundleBits assignmentDegree constraintDegree repairDegree inputRepeat proofRepeat : ℕ}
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
    (hInput : 0 < inputRepeat)
    (hProof : 0 < proofRepeat)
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
    (hthreshold : rho ≤ bundledPhysicalShortWeightedRobustThresholdValidRep rep (F := F) (K := n)
      (ε := ε) (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
      (h := Fintype.card (Fin B → ZMod 2))
      (bundleBits := bundleBits) (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)) :
    ∃ V : PCPPVerifier Unit n
        (binaryProofLength bundleBits (bundledProofLength F 1)) 1
        (binaryQueryCount bundleBits
          (weightedQueryCount
            (factorialQueryCount (bundledPhysicalShortQueryCountRep rep F
              (Fintype.card (Fin B → ZMod 2))))
            inputRepeat proofRepeat))
        (AlgebraicTestRandom F Y (5 * B) 0 (Fintype.card (Fin B → ZMod 2)) pivot)
        (fun _ W => circuitValueLanguage n X W) inputFarDelta (1 - rho),
      V.RobustSoundness rho := by
  subst hBeq
  exact exists_bundledPhysicalShort_weightedBinaryPCPPVerifierRep rep hrep basis hh4 hBf hB
    hGateCardCommon X hn direction pivot hdir hsmall hlambda hsamplingDelta hε hinput_lt
    hinput_le_one hdegree_param hcardRepair hassignRepair hparam hproof_param hresDegree₀
    hresDegree₁ assignment constraint hcard hcardEq hA hInput hProof hroot hassignmentDegree
    hrepairDegree hconstraintDegree hthreshold

/-! ### The circuit-uniform verifier -/

set_option maxHeartbeats 4000000 in
/-- **The bundled §8.2/§8.3 verifier, uniform in the circuit, with repeated input queries.**

Under the stated parameter conditions there is one PCPP verifier for `circuitValueLanguage n`, with
proximity parameter `inputFarDelta`, soundness error `1 - rho` and robust soundness `rho`, whose
proof length, query count and randomness space depend on `n` only (through
`uniformRouteDimension n`).

The hypotheses `hparam` and `hthreshold` quantify over all circuits `X`, and depend on `X` only
through the input-location density
`Probability.eventProb (inputLocationEvent (commonTwoIndexInputPoint …))`; the other hypotheses do
not involve `X`. -/
theorem exists_uniformBundledPhysicalShort_weightedBinaryPCPPVerifierRep
    (rep : ℕ) (hrep : 0 < rep)
    {n f bundleBits assignmentDegree constraintDegree repairDegree inputRepeat proofRepeat : ℕ}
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
    (hInput : 0 < inputRepeat)
    (hProof : 0 < proofRepeat)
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
    (hthreshold :
      rho ≤ bundledPhysicalShortWeightedRobustThresholdValidRep rep (F := F) (K := n)
        (ε := ε) (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
        (h := Fintype.card (Fin (uniformRouteDimension n) → ZMod 2))
        (bundleBits := bundleBits) (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)) :
    ∃ V : PCPPVerifier (CircuitValueInput n) n
        (binaryProofLength bundleBits (bundledProofLength F 1)) 1
        (binaryQueryCount bundleBits
          (weightedQueryCount
            (factorialQueryCount (bundledPhysicalShortQueryCountRep rep F

              (Fintype.card (Fin (uniformRouteDimension n) → ZMod 2))))
            inputRepeat proofRepeat))
        (AlgebraicTestRandom F Y (5 * uniformRouteDimension n) 0
          (Fintype.card (Fin (uniformRouteDimension n) → ZMod 2)) pivot)
        (circuitValueLanguage n) inputFarDelta (1 - rho),
      V.RobustSoundness rho := by
  classical
  have hall : ∀ X : CircuitValueInput n,
      ∃ V : PCPPVerifier Unit n
          (binaryProofLength bundleBits (bundledProofLength F 1)) 1
          (binaryQueryCount bundleBits
            (weightedQueryCount
              (factorialQueryCount (bundledPhysicalShortQueryCountRep rep F

                (Fintype.card (Fin (uniformRouteDimension n) → ZMod 2))))
              inputRepeat proofRepeat))
          (AlgebraicTestRandom F Y (5 * uniformRouteDimension n) 0
            (Fintype.card (Fin (uniformRouteDimension n) → ZMod 2)) pivot)
          (fun _ W => circuitValueLanguage n X W) inputFarDelta (1 - rho),
        V.RobustSoundness rho := by
    intro X
    exact exists_bundledPhysicalShort_weightedBinaryPCPPVerifier_of_routeDimension_eqRep rep hrep
      basis hh4 hBf (uniformRouteDimension_le_self n) hGateCardCommon X
      (inputPaddedTranslatedCircuit_routeDimension_eq X) hn direction pivot hdir hsmall
      hlambda hsamplingDelta hε hinput_lt hinput_le_one hdegree_param hcardRepair hassignRepair
      (hparam X) hproof_param hresDegree₀ hresDegree₁ assignment constraint hcard hcardEq hA
      hInput hProof hroot hassignmentDegree hrepairDegree hconstraintDegree hthreshold
  choose V hV using hall
  exact ⟨PCPPVerifier.ofPointwise V, PCPPVerifier.ofPointwise_robustSoundness V hV⟩

/-! ### The balanced versions

The theorems above have query count `factorialQueryCount (bundledPhysicalShortQueryCountRep rep F
…)`, which the composition theorem `PCP.BGHSV05.Theorem26.Composition` cannot iterate. The two
theorems below have query count `balancedQueryCount M L = M * L` instead, and their robustness
target is `bundledPhysicalShortBalancedWeightedRobustThresholdValidRep`, the factorial threshold
minus `1 / L`. -/

set_option maxHeartbeats 4000000 in
/-- The version of
`exists_bundledPhysicalShort_weightedBinaryPCPPVerifier_of_routeDimension_eqRep` with query count
`balancedQueryCount M L` and robustness threshold lowered by `1 / L`. -/
theorem exists_bundledPhysicalShort_balancedWeightedBinaryPCPPVerifier_of_routeDimension_eqRep
    (rep : ℕ) (hrep : 0 < rep) (L : ℕ) (hL : 0 < L)
    {n B f bundleBits assignmentDegree constraintDegree repairDegree inputRepeat proofRepeat : ℕ}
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
    (hInput : 0 < inputRepeat)
    (hProof : 0 < proofRepeat)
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
    (hthreshold : rho ≤
      bundledPhysicalShortBalancedWeightedRobustThresholdValidRep rep (F := F) (K := n) L
        (ε := ε) (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
        (h := Fintype.card (Fin B → ZMod 2))
        (bundleBits := bundleBits) (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)) :
    ∃ V : PCPPVerifier Unit n
        (binaryProofLength bundleBits (bundledProofLength F 1)) 1
        (binaryQueryCount bundleBits
          (weightedQueryCount
            (balancedQueryCount (bundledPhysicalShortQueryCountRep rep F
              (Fintype.card (Fin B → ZMod 2))) L)
            inputRepeat proofRepeat))
        (AlgebraicTestRandom F Y (5 * B) 0 (Fintype.card (Fin B → ZMod 2)) pivot)
        (fun _ W => circuitValueLanguage n X W) inputFarDelta (1 - rho),
      V.RobustSoundness rho := by
  subst hBeq
  exact exists_bundledPhysicalShort_balancedWeightedBinaryPCPPVerifierRep rep hrep L hL basis hh4
    hBf hB hGateCardCommon X hn direction pivot hdir hsmall hlambda hsamplingDelta hε hinput_lt
    hinput_le_one hdegree_param hcardRepair hassignRepair hparam hproof_param hresDegree₀
    hresDegree₁ assignment constraint hcard hcardEq hA hInput hProof hroot hassignmentDegree
    hrepairDegree hconstraintDegree hthreshold

set_option maxHeartbeats 4000000 in
/-- **The circuit-uniform bundled §8.2/§8.3 verifier with query count `M * L`.**

The statement of `exists_uniformBundledPhysicalShort_weightedBinaryPCPPVerifierRep` with
`factorialQueryCount M` replaced by `balancedQueryCount M L = M * L` and the robustness threshold
lowered by `1/L`. `balancedGeneralWindowBinaryQueryCount_pow_lt_of_blockHeight` bounds query
counts of this form by `O_m(n^{1/m})`. -/
theorem exists_uniformBundledPhysicalShort_balancedWeightedBinaryPCPPVerifierRep
    (rep : ℕ) (hrep : 0 < rep) (L : ℕ) (hL : 0 < L)
    {n f bundleBits assignmentDegree constraintDegree repairDegree inputRepeat proofRepeat : ℕ}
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
    (hInput : 0 < inputRepeat)
    (hProof : 0 < proofRepeat)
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
    (hthreshold :
      rho ≤ bundledPhysicalShortBalancedWeightedRobustThresholdValidRep rep (F := F) (K := n) L
        (ε := ε) (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
        (h := Fintype.card (Fin (uniformRouteDimension n) → ZMod 2))
        (bundleBits := bundleBits) (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)) :
    ∃ V : PCPPVerifier (CircuitValueInput n) n
        (binaryProofLength bundleBits (bundledProofLength F 1)) 1
        (binaryQueryCount bundleBits
          (weightedQueryCount
            (balancedQueryCount (bundledPhysicalShortQueryCountRep rep F

              (Fintype.card (Fin (uniformRouteDimension n) → ZMod 2))) L)
            inputRepeat proofRepeat))
        (AlgebraicTestRandom F Y (5 * uniformRouteDimension n) 0
          (Fintype.card (Fin (uniformRouteDimension n) → ZMod 2)) pivot)
        (circuitValueLanguage n) inputFarDelta (1 - rho),
      V.RobustSoundness rho := by
  classical
  have hall : ∀ X : CircuitValueInput n,
      ∃ V : PCPPVerifier Unit n
          (binaryProofLength bundleBits (bundledProofLength F 1)) 1
          (binaryQueryCount bundleBits
            (weightedQueryCount
              (balancedQueryCount (bundledPhysicalShortQueryCountRep rep F

                (Fintype.card (Fin (uniformRouteDimension n) → ZMod 2))) L)
              inputRepeat proofRepeat))
          (AlgebraicTestRandom F Y (5 * uniformRouteDimension n) 0
            (Fintype.card (Fin (uniformRouteDimension n) → ZMod 2)) pivot)
          (fun _ W => circuitValueLanguage n X W) inputFarDelta (1 - rho),
        V.RobustSoundness rho := by
    intro X
    exact exists_bundledPhysicalShort_balancedWeightedBinaryPCPPVerifier_of_routeDimension_eqRep
      rep hrep L hL basis hh4 hBf (uniformRouteDimension_le_self n) hGateCardCommon X
      (inputPaddedTranslatedCircuit_routeDimension_eq X) hn direction pivot hdir hsmall
      hlambda hsamplingDelta hε hinput_lt hinput_le_one hdegree_param hcardRepair hassignRepair
      (hparam X) hproof_param hresDegree₀ hresDegree₁ assignment constraint hcard hcardEq hA
      hInput hProof hroot hassignmentDegree hrepairDegree hconstraintDegree hthreshold
  choose V hV using hall
  exact ⟨PCPPVerifier.ofPointwise V, PCPPVerifier.ofPointwise_robustSoundness V hV⟩

/-! ### The repeated input-test term has no fixed cap

When `15 * K ≤ Fintype.card F`, which the construction forces, the input-test term of the
robustness threshold without repetition is `< (1 - γ/3)² · inputFarDelta`
(`bundledPhysicalShortWeightedRobustThresholdValid_lt_expectedRobustness`), so that verifier never
reaches the target robustness of Theorem 3.1.

With repetition, the input-test term of `bundledPhysicalShortWeightedRobustThresholdValidRep` is
`min (…) (arm) * (1 - samplingDelta / 3)` with
`arm = (inputRepeat/(inputRepeat+proofRepeat)) · (rep·K / (Aalg + |F| + rep·K)) ·
(inputFarDelta - samplingDelta/324)`, where
`Aalg := Fintype.card (bundledPhysicalAlgebraicQuerySlot F h)`. As `rep → ∞`, `arm` tends to
`(inputRepeat/(inputRepeat+proofRepeat)) · (inputFarDelta - samplingDelta/324)`; this is the
weighting of input queries by repetition of Remark 7.3, with `inputRepeat/proofRepeat` controlling
the first factor. -/

/-- The second argument of the `min` in the input-test term `inputThreshold` of
`bundledPhysicalShortWeightedRobustThresholdValidRep`, as a function of the repetition count
`rep`. -/
def bundledPhysicalShortInputThresholdArmRep (rep : ℕ)
    (F : Type*) [Fintype F] [Nonempty F] (h K inputRepeat proofRepeat : ℕ)
    (inputFarDelta samplingDelta : ℝ) : ℝ :=
  (Fintype.card F : ℝ) /
      ((Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) + Fintype.card F + rep * K : ℕ) : ℝ) /
      (inputRepeat + proofRepeat : ℝ) *
    ((inputRepeat : ℝ) * (((rep : ℝ) * (K : ℝ)) / (Fintype.card F : ℝ)) *
      (inputFarDelta - samplingDelta / 324))

/-- For every `0 < ε < 1` there is `rep > 0` with
`(1 - ε) · (inputRepeat/(inputRepeat+proofRepeat)) · (inputFarDelta - samplingDelta/324) ≤
bundledPhysicalShortInputThresholdArmRep rep F h K inputRepeat proofRepeat
inputFarDelta samplingDelta`, assuming `K`, `inputRepeat`, `proofRepeat` positive and
`inputFarDelta - samplingDelta/324 ≥ 0`. So, unlike the unrepeated term bounded in
`bundledPhysicalShortWeightedRobustThresholdValid_lt_expectedRobustness`, this term is not bounded
away from its limit by any constant depending on `K`, `|F|` or `Aalg`. The proof chooses `rep`
by `exists_rep_repeatedShare_ge`. -/
theorem exists_rep_bundledPhysicalShortWeightedRobustThresholdValidRep_inputArm_ge
    (F : Type*) [Fintype F] [Nonempty F] (h K inputRepeat proofRepeat : ℕ)
    (hK : 0 < K) (hInput : 0 < inputRepeat) (hProof : 0 < proofRepeat)
    (inputFarDelta samplingDelta : ℝ) (hinputLower : 0 ≤ inputFarDelta - samplingDelta / 324)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ rep : ℕ, 0 < rep ∧
      (1 - ε) * ((inputRepeat : ℝ) / (inputRepeat + proofRepeat)) *
          (inputFarDelta - samplingDelta / 324) ≤
        bundledPhysicalShortInputThresholdArmRep rep F h K inputRepeat proofRepeat
          inputFarDelta samplingDelta := by
  set Aalg := Fintype.card (bundledPhysicalAlgebraicQuerySlot F h)
  have hFpos : (0 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card F)
  have hKreal : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  obtain ⟨rep, hshare⟩ := exists_rep_repeatedShare_ge
    ((Aalg : ℝ) + (Fintype.card F : ℝ)) (K : ℝ) (by positivity) hKreal (1 - ε)
    (by linarith) (by linarith)
  have hrepPos : 0 < rep := by
    by_contra hrep0
    push Not at hrep0
    have hrep0' : rep = 0 := by omega
    rw [hrep0'] at hshare
    simp only [Nat.cast_zero, zero_mul, zero_div] at hshare
    linarith
  have hsumPos : (0 : ℝ) < (inputRepeat : ℝ) + proofRepeat := by
    have h1 : (0 : ℝ) < (inputRepeat : ℝ) := by exact_mod_cast hInput
    have h2 : (0 : ℝ) ≤ (proofRepeat : ℝ) := by positivity
    linarith
  have hratioNonneg : 0 ≤ (inputRepeat : ℝ) / (inputRepeat + proofRepeat) := by positivity
  refine ⟨rep, hrepPos, ?_⟩
  have hcarrierPos : (0 : ℝ) < (Aalg : ℝ) + (Fintype.card F : ℝ) + (rep : ℝ) * (K : ℝ) := by
    positivity
  unfold bundledPhysicalShortInputThresholdArmRep
  rw [show ((Aalg + Fintype.card F + rep * K : ℕ) : ℝ) =
      (Aalg : ℝ) + (Fintype.card F : ℝ) + (rep : ℝ) * (K : ℝ) by push_cast; ring]
  have hcancel :
      (Fintype.card F : ℝ) / ((Aalg : ℝ) + (Fintype.card F : ℝ) + (rep : ℝ) * (K : ℝ)) /
          (inputRepeat + proofRepeat : ℝ) *
        ((inputRepeat : ℝ) * (((rep : ℝ) * (K : ℝ)) / (Fintype.card F : ℝ)) *
          (inputFarDelta - samplingDelta / 324)) =
      ((inputRepeat : ℝ) / (inputRepeat + proofRepeat)) *
        ((rep : ℝ) * (K : ℝ) / ((Aalg : ℝ) + (Fintype.card F : ℝ) + (rep : ℝ) * (K : ℝ))) *
        (inputFarDelta - samplingDelta / 324) := by
    field_simp
  rw [hcancel]
  have hmono := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hshare hratioNonneg) hinputLower
  calc
    (1 - ε) * ((inputRepeat : ℝ) / (inputRepeat + proofRepeat)) *
        (inputFarDelta - samplingDelta / 324) =
        ((inputRepeat : ℝ) / (inputRepeat + proofRepeat)) * (1 - ε) *
          (inputFarDelta - samplingDelta / 324) := by ring
    _ ≤ ((inputRepeat : ℝ) / (inputRepeat + proofRepeat)) *
        ((rep : ℝ) * (K : ℝ) / ((Aalg : ℝ) + (Fintype.card F : ℝ) + (rep : ℝ) * (K : ℝ))) *
        (inputFarDelta - samplingDelta / 324) := hmono

end

end
end PCP.BGHSV04
