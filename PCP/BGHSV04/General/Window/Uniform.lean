import PCP.BGHSV04.General.Window.Degrees
import PCP.BGHSV04.Bundle.PCPP.Uniform

/-!
# The general-`m` window verifier, uniform in the circuit

In the formalization of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan, *Robust PCPs of
Proximity*, `exists_generalWindowVerifier_atDegrees` is stated for one Circuit Value instance `X`
at a time: its explicit input type is `Unit` and its language is
`fun _ W => circuitValueLanguage inputN X W`.  Theorem 3.1 needs one verifier for all circuits of a
given size, a `PCPPVerifier (CircuitValueInput inputN) …` for the pair language
`circuitValueLanguage inputN`.  This file is the general-`m` analogue of
`exists_uniformBundledPhysicalShort_weightedBinaryPCPPVerifier` and uses the same two ingredients:

* `inputPaddedTranslatedCircuit_routeDimension_eq`: every instance of size `inputN` is padded to
  the route dimension `uniformRouteDimension inputN`, so the only `X`-dependent number in the
  verifier's data (`l = 5 · RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)`) is in fact
  constant;
* `PCPPVerifier.ofPointwise`: the pointwise gluing of a family of `Unit`-indexed verifiers.

`ofPointwise` needs the numeric parameters (`proofLen`, `answerBits`, `queryCount`) and the `Rand`
type to be the same for every index.  §1 restates the window verifier with the route dimension
replaced by a parameter `B` equal to it, which removes `X` from `proofLen`, `queryCount` and
`Rand`; §2 glues.

All hypotheses are independent of the circuit: `hparam` measures the input-location density by
`inputN / |F|^m`, and `hthreshold` is about `bundledPhysicalGeneralWindowWeightedRobustThreshold`,
whose arguments are all size parameters.  In the case `m = 1` these two hypotheses still range over
`X`.

The divisibility condition `hmh : (n + 1) · h = uniformRouteDimension inputN` remains a
hypothesis, in the `X`-free form the padding provides.  It is not satisfiable for general
`(m, inputN)`: `not_dvd_uniformRouteDimension` proves this, and
`exists_uniformBlockPaddedGeneralWindowVerifier` uses a different padding that removes the
condition.
-/

namespace PCP.BGHSV04
section

open PCP.MRLowDegree
open PCP.RobustLTC
open PCP.BGHSV04.TwoIndex
open PCP.BGHSV04.TwoIndex.StraightLineBridge
open PCP.BGHSV04.TwoIndex.FanoutCircuit
open PCP.BGHSV04.TwoIndex.FanoutPadding
open PCP.BGHSV04.TwoIndex.FanoutRoute

noncomputable section

/-! ### 1. The window verifier at a parametrized route dimension -/

set_option linter.unusedVariables.analyzeTactics true in
set_option maxHeartbeats 4000000 in
/-- `exists_generalWindowVerifier_atDegrees` with every occurrence of the instance's route dimension
replaced by a parameter `B` equal to it, and with the verifier's `proofLen`, `queryCount` and
randomness type written out rather than existentially quantified.  In this form none of
`proofLen`, `queryCount`, `Rand` mentions `X`, as `PCPPVerifier.ofPointwise` requires. -/
theorem exists_generalWindowNamedVerifier_of_routeDimension_eq (rep : ℕ) (hrep : 0 < rep) :
    ∃ α : ℝ, 0 < α ∧
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
        (Y : Type) [Fintype Y] [Nonempty Y]
        (inputN f n h B bundleBits inputRepeat proofRepeat : ℕ)
        (lambda ε samplingDelta inputFarDelta rho : ℝ)
        (basis : Module.Basis (Fin f) (ZMod 2) F)
        (hh4 : 4 ≤ f) (hhf : h ≤ f) (hhh : 0 < h)
        (X : CircuitValueInput inputN)
        (_hBeq : RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2) = B)
        (_hmh : (n + 1) * h = B)
        (hGateCard : Fintype.card ConstantGateType ≤ Fintype.card F)
        (direction : Y → (Fin (n + 1) → F))
        (hdirY : ∀ y : Y, direction y ≠ 0)
        (_hcard : Fintype.card (bundledProofAlphabet F (5 * B) (n + 1)) ≤ 2 ^ bundleBits)
        (_hcardEq : Fintype.card (bundledProofAlphabet F (5 * B) (n + 1)) = 2 ^ bundleBits)
        (_hn : 0 < inputN)
        (_hdim : ((n : ℝ) + 1) ≤ α * (Fintype.card F : ℝ) / fieldBitSize F)
        (_hlambda : 0 ≤ lambda)
        (_hsmall : finiteFieldSmallBias (F := F) direction lambda)
        (_hlambdaBound : lambda ≤ α / (((n : ℝ) + 1) * fieldBitSize F))
        (_hcardY : (Fintype.card Y : ℝ) ≤ (Fintype.card F : ℝ) ^ (n + 1))
        (_hεpos : 0 < ε) (_hε100 : ε ≤ 1 / 100) (_hεα : ε / 2 ^ 28 ≤ α)
        (_hFsize : ((generalWindowRootNumerator (n + 1) h : ℕ) : ℝ) ≤ ε * (Fintype.card F : ℝ))
        (_hbits : 2 ≤ 2 ^ bundleBits)
        (_hInput : 0 < inputRepeat) (_hProof : 0 < proofRepeat) (_hA : 0 < bundleBits)
        (_hsampling0 : 0 < samplingDelta) (_hsampling1 : samplingDelta ≤ 1)
        (_hinput_lt : samplingDelta < inputFarDelta) (_hinput_le_one : inputFarDelta ≤ 1)
        (_hparam : 419904 * (1 / (Fintype.card F : ℝ) + lambda) /
          (samplingDelta ^ 2 *
            ((inputN : ℝ) / (Fintype.card F : ℝ) ^ (n + 1))) ≤ samplingDelta / 12)
        (_hproof_param : (1 / (Fintype.card F : ℝ) + lambda) * (1 / 4 : ℝ) /
          (1 / 12 : ℝ) ^ (2 : ℕ) ≤ samplingDelta / 12)
        (_hτ : 0 ≤ inputFarDelta - samplingDelta / 324)
        (_hthreshold : rho ≤ bundledPhysicalGeneralWindowWeightedRobustThreshold rep
          (generalSamplingSlotUpper inputN n F samplingDelta) inputRepeat
          proofRepeat (Fintype.card (Fin h → ZMod 2)) bundleBits inputN n F ε
          samplingDelta inputFarDelta),
        ∃ V : PCPPVerifier Unit inputN
            (binaryProofLength bundleBits (bundledProofLength F (n + 1))) 1
            (binaryQueryCount bundleBits
              (weightedQueryCount
                (factorialQueryCount
                  (bundledPhysicalGeneralFullQueryCountRep rep F
                    (Fintype.card (Fin h → ZMod 2))))
                inputRepeat proofRepeat))
            (GeneralTestRandom F Y (5 * B) n (Fintype.card (Fin h → ZMod 2))
              (nonzeroDirectionPivot (F := F) direction hdirY))
            (fun _ W => circuitValueLanguage inputN X W) inputFarDelta (1 - rho),
          V.RobustSoundness rho := by
  classical
  obtain ⟨α, hα, hV⟩ :=
    exists_bundledPhysicalGeneralWindow_weightedBinaryPCPPVerifierRep rep hrep
  refine ⟨α, hα, ?_⟩
  intro F _ _ _ _ Y _ _ inputN f n h B bundleBits inputRepeat proofRepeat
    lambda ε samplingDelta inputFarDelta rho basis hh4 hhf hhh X hBeq hmh hGateCard direction
    hdirY hcard hcardEq hn hdim hlambda hsmall hlambdaBound hcardY hεpos hε100 hεα hFsize hbits
    hInput hProof hA hsampling0 hsampling1 hinput_lt hinput_le_one hparam hproof_param hτ
    hthreshold
  subst hBeq
  have hFpos : (0 : ℝ) < (Fintype.card F : ℝ) := by
    have : 0 < Fintype.card F := Fintype.card_pos
    exact_mod_cast this
  have hnat := generalWindow_card_ge (F := F) (m := n + 1) (h := h) hε100 hFsize
  exact hV F Y inputN f n h
    (generalWindowAssignmentDegree (n + 1) h) (generalWindowConstraintDegree (n + 1) h)
    (generalWindowGateDegree (n + 1) h) generalWindowPsiDegree
    (generalWindowDegreeBound (n + 1) h) bundleBits inputRepeat proofRepeat
    lambda ε samplingDelta inputFarDelta rho basis hh4 hhf hhh X hmh hGateCard direction hdirY
    (fun _ _ => 0) (fun _ _ _ _ => 0) hcard hcardEq hn
    (le_trans (generalWindowAssignmentDegree_le (n + 1) h) hnat)
    (le_trans (generalWindowConstraintDegree_le (Nat.succ_pos n) h) hnat)
    hdim hlambda hsmall hlambdaBound hcardY hεpos hεα
    (fun j => generalWindow_hgate basis hhf _ _ j)
    (totalDegree_constantGateRuleInterpolate_le basis hh4 hGateCard)
    (generalWindow_hresDegree₀ (n + 1) h) (generalWindow_hresDegree₁ (n + 1) h)
    (generalWindow_hrootZero (F := F) hFpos hFsize)
    (generalWindow_hrootEdge (F := F) hFpos hFsize)
    hbits hInput hProof hA hsampling0 hsampling1 hinput_lt hinput_le_one (by linarith)
    (generalWindow_hdegreeParam (F := F) hFpos (by linarith) hFsize)
    (by
      have := generalWindowDegreeBound_succ_le (n + 1) h
      omega)
    hparam hproof_param hτ (generalWindow_hassignment (n + 1) h)
    (fun _i j b => generalWindow_hconstraint (n + 1) h (by omega) b)
    (generalWindow_hdegree (n + 1) h) hthreshold

/-! ### 2. The circuit-uniform window verifier -/

set_option linter.unusedVariables.analyzeTactics true in
set_option maxHeartbeats 1000000 in
/-- **The general-`m` window verifier, uniform in the circuit.**

The general-`m` analogue of `exists_uniformBundledPhysicalShort_weightedBinaryPCPPVerifier`:
`proofLen`, `queryCount` and the randomness type are functions of the size parameters alone, so
this is a single PCP of proximity for the Circuit Value pair language `circuitValueLanguage inputN`,
with proximity parameter `inputFarDelta`, soundness error `1 - rho` and expected robustness `rho`.

Every hypothesis is independent of the circuit: `hparam` measures the input-location density by
`inputN / |F|^m` rather than by the instance's `Probability.eventProb`, and the threshold
`bundledPhysicalGeneralWindowWeightedRobustThreshold` takes only size parameters.

The divisibility `hmh : (n + 1) · h = uniformRouteDimension inputN` remains a hypothesis.  It is
`X`-free because of the padding `inputPaddedTranslatedCircuit`, and it is restrictive: see
`not_dvd_uniformRouteDimension`. -/
theorem exists_uniformGeneralWindowVerifier (rep : ℕ) (hrep : 0 < rep) :
    ∃ α : ℝ, 0 < α ∧
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
        (Y : Type) [Fintype Y] [Nonempty Y]
        (inputN f n h bundleBits inputRepeat proofRepeat : ℕ)
        (lambda ε samplingDelta inputFarDelta rho : ℝ)
        (basis : Module.Basis (Fin f) (ZMod 2) F)
        (hh4 : 4 ≤ f) (hhf : h ≤ f) (hhh : 0 < h)
        (_hmh : (n + 1) * h = uniformRouteDimension inputN)
        (hGateCard : Fintype.card ConstantGateType ≤ Fintype.card F)
        (direction : Y → (Fin (n + 1) → F))
        (hdirY : ∀ y : Y, direction y ≠ 0)
        (_hcard : Fintype.card
          (bundledProofAlphabet F (5 * uniformRouteDimension inputN) (n + 1)) ≤ 2 ^ bundleBits)
        (_hcardEq : Fintype.card
          (bundledProofAlphabet F (5 * uniformRouteDimension inputN) (n + 1)) = 2 ^ bundleBits)
        (_hn : 0 < inputN)
        (_hdim : ((n : ℝ) + 1) ≤ α * (Fintype.card F : ℝ) / fieldBitSize F)
        (_hlambda : 0 ≤ lambda)
        (_hsmall : finiteFieldSmallBias (F := F) direction lambda)
        (_hlambdaBound : lambda ≤ α / (((n : ℝ) + 1) * fieldBitSize F))
        (_hcardY : (Fintype.card Y : ℝ) ≤ (Fintype.card F : ℝ) ^ (n + 1))
        (_hεpos : 0 < ε) (_hε100 : ε ≤ 1 / 100) (_hεα : ε / 2 ^ 28 ≤ α)
        (_hFsize : ((generalWindowRootNumerator (n + 1) h : ℕ) : ℝ) ≤ ε * (Fintype.card F : ℝ))
        (_hbits : 2 ≤ 2 ^ bundleBits)
        (_hInput : 0 < inputRepeat) (_hProof : 0 < proofRepeat) (_hA : 0 < bundleBits)
        (_hsampling0 : 0 < samplingDelta) (_hsampling1 : samplingDelta ≤ 1)
        (_hinput_lt : samplingDelta < inputFarDelta) (_hinput_le_one : inputFarDelta ≤ 1)
        (_hparam : 419904 * (1 / (Fintype.card F : ℝ) + lambda) /
          (samplingDelta ^ 2 *
            ((inputN : ℝ) / (Fintype.card F : ℝ) ^ (n + 1))) ≤ samplingDelta / 12)
        (_hproof_param : (1 / (Fintype.card F : ℝ) + lambda) * (1 / 4 : ℝ) /
          (1 / 12 : ℝ) ^ (2 : ℕ) ≤ samplingDelta / 12)
        (_hτ : 0 ≤ inputFarDelta - samplingDelta / 324)
        (_hthreshold : rho ≤ bundledPhysicalGeneralWindowWeightedRobustThreshold rep
          (generalSamplingSlotUpper inputN n F samplingDelta) inputRepeat
          proofRepeat (Fintype.card (Fin h → ZMod 2)) bundleBits inputN n F ε
          samplingDelta inputFarDelta),
        ∃ V : PCPPVerifier (CircuitValueInput inputN) inputN
            (binaryProofLength bundleBits (bundledProofLength F (n + 1))) 1
            (binaryQueryCount bundleBits
              (weightedQueryCount
                (factorialQueryCount
                  (bundledPhysicalGeneralFullQueryCountRep rep F
                    (Fintype.card (Fin h → ZMod 2))))
                inputRepeat proofRepeat))
            (GeneralTestRandom F Y (5 * uniformRouteDimension inputN) n
              (Fintype.card (Fin h → ZMod 2))
              (nonzeroDirectionPivot (F := F) direction hdirY))
            (circuitValueLanguage inputN) inputFarDelta (1 - rho),
          V.RobustSoundness rho := by
  classical
  obtain ⟨α, hα, hV⟩ := exists_generalWindowNamedVerifier_of_routeDimension_eq rep hrep
  refine ⟨α, hα, ?_⟩
  intro F _ _ _ _ Y _ _ inputN f n h bundleBits inputRepeat proofRepeat
    lambda ε samplingDelta inputFarDelta rho basis hh4 hhf hhh hmh hGateCard direction
    hdirY hcard hcardEq hn hdim hlambda hsmall hlambdaBound hcardY hεpos hε100 hεα hFsize hbits
    hInput hProof hA hsampling0 hsampling1 hinput_lt hinput_le_one hparam hproof_param hτ
    hthreshold
  have hall := fun X : CircuitValueInput inputN =>
    hV F Y inputN f n h (uniformRouteDimension inputN) bundleBits inputRepeat proofRepeat
      lambda ε samplingDelta inputFarDelta rho basis hh4 hhf hhh X
      (inputPaddedTranslatedCircuit_routeDimension_eq X) hmh hGateCard direction hdirY
      hcard hcardEq hn hdim hlambda hsmall hlambdaBound hcardY hεpos hε100 hεα hFsize hbits
      hInput hProof hA hsampling0 hsampling1 hinput_lt hinput_le_one hparam hproof_param hτ
      hthreshold
  choose V hVsound using hall
  exact ⟨PCPPVerifier.ofPointwise V, PCPPVerifier.ofPointwise_robustSoundness V hVsound⟩

end

end
end PCP.BGHSV04
