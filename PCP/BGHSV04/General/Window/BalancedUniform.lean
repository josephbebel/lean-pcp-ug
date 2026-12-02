import PCP.BGHSV04.General.Window.PadBalancedPCPP
import PCP.BGHSV04.General.RouteDivisibility

/-!
# The balanced general-`m` window verifier, uniform in the circuit

`PCP.BGHSV04.General.RouteDivisibility` applies the factorial-count window verifier theorem to the
circuit padded so that its route dimension is divisible by `m`, and glues the result into one
verifier indexed by `CircuitValueInput inputN`. This file does the same for the balanced verifier
theorem of `PCP.BGHSV04.General.Window.PadBalancedPCPP`, whose query count
`binaryQueryCount bundleBits (weightedQueryCount (balancedQueryCount M L) …)` is the
`generalWindowPackagedQueryCount` of `PCP.BGHSV04.MainConstruct.QueryConstant`.

The two steps are those of `PCP.BGHSV04.General.RouteDivisibility`: the block padding supplies the
divisibility hypothesis `hmh` by construction (`blockPaddedTranslatedCircuit_hmh`), and
`blockPaddedTranslatedCircuit_routeDimension_eq` makes the query positions independent of the
circuit, so `PCPPVerifier.ofPointwise` can glue the family. The cost of the balanced arity is the
single `- 1/L` in `bundledPhysicalGeneralWindowBalancedWeightedRobustThreshold`.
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


/-! ### The window verifier at the `m`-divisibly padded instance -/

set_option linter.unusedVariables.analyzeTactics true in
set_option maxHeartbeats 4000000 in
/-- **The balanced general-`m` window verifier at the `m`-divisibly padded instance.**

There is `α > 0` such that for every `L > 0`, every `rep > 0` and parameters satisfying the listed
hypotheses, the circuit `blockPaddedTranslatedCircuit (n + 1) X.2.1 X.1.2` of route dimension `B`
has a balanced window verifier with the stated query count and robustness. No divisibility
hypothesis appears: the block height is `blockHeight (n + 1) inputN` and the route dimension is a
multiple of `n + 1` by construction (`blockPaddedTranslatedCircuit_hmh`).

This is the balanced analogue of `exists_generalWindowNamedVerifier_of_routeDimension_eq`, with
`inputPaddedTranslatedCircuit X.2.1 X.1.2` replaced by `blockPaddedTranslatedCircuit (n + 1) X.2.1
X.1.2`. Both are `padTranslatedCircuit` at two pad counts, and the window verifier theorem at an
arbitrary pad count is `exists_padGeneralWindowBalanced_weightedBinaryPCPPVerifierAlpha`.

The constant `α` is quantified outside `rep` and `L`. It is the low-degree constant of
`exists_blockedGeneral_binaryDistance_quantitative_constant`, which does not depend on the
repetition count, and the parameter selection of `exists_generalMainConstructExpectedRobust` needs
to choose `α` before `ε`, `|F|` and `rep`. -/
theorem exists_blockPaddedGeneralWindowBalancedNamedVerifierAlphaUniformL_of_routeDimension_eq :
    ∃ α : ℝ, 0 < α ∧
      ∀ (L : ℕ), 0 < L →
      ∀ (rep : ℕ), 0 < rep →
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
        (Y : Type) [Fintype Y] [Nonempty Y]
        (inputN f n B bundleBits inputRepeat proofRepeat : ℕ)
        (lambda ε samplingDelta inputFarDelta rho : ℝ)
        (basis : Module.Basis (Fin f) (ZMod 2) F)
        (hh4 : 4 ≤ f) (hhf : blockHeight (n + 1) inputN ≤ f)
        (X : CircuitValueInput inputN)
        (_hBeq : RouteDimension (blockPaddedTranslatedCircuit (n + 1) X.2.1 X.1.2) = B)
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
        (_hFsize : ((generalWindowRootNumerator (n + 1) (blockHeight (n + 1) inputN) : ℕ) : ℝ) ≤
          ε * (Fintype.card F : ℝ))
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
        (_hthreshold : rho ≤ bundledPhysicalGeneralWindowBalancedWeightedRobustThreshold rep
          (generalSamplingSlotUpper inputN n F samplingDelta) inputRepeat proofRepeat
          (Fintype.card (Fin (blockHeight (n + 1) inputN) → ZMod 2)) bundleBits inputN n L F ε
          samplingDelta inputFarDelta),
        ∃ V : PCPPVerifier Unit inputN
            (binaryProofLength bundleBits (bundledProofLength F (n + 1))) 1
            (binaryQueryCount bundleBits
              (weightedQueryCount
                (balancedQueryCount
                  (bundledPhysicalGeneralFullQueryCountRep rep F
                    (Fintype.card (Fin (blockHeight (n + 1) inputN) → ZMod 2))) L)
                inputRepeat proofRepeat))
            (GeneralTestRandom F Y (5 * B) n
              (Fintype.card (Fin (blockHeight (n + 1) inputN) → ZMod 2))
              (nonzeroDirectionPivot (F := F) direction hdirY))
            (fun _ W => circuitValueLanguage inputN X W) inputFarDelta (1 - rho),
          V.RobustSoundness rho ∧
            ∀ (x : Unit) (R : GeneralTestRandom F Y (5 * B) n
                (Fintype.card (Fin (blockHeight (n + 1) inputN) → ZMod 2))
                (nonzeroDirectionPivot (F := F) direction hdirY)), Set.Nonempty
              {w : Fin (binaryQueryCount bundleBits
                  (weightedQueryCount
                    (balancedQueryCount
                      (bundledPhysicalGeneralFullQueryCountRep rep F
                        (Fintype.card (Fin (blockHeight (n + 1) inputN) → ZMod 2))) L)
                    inputRepeat proofRepeat)) → Fin (2 ^ 1) |
                V.toQueryVerifier.acceptLocal x R w} := by
  classical
  obtain ⟨α, hα, hVall⟩ := exists_padGeneralWindowBalanced_weightedBinaryPCPPVerifierAlphaUniformL
  refine ⟨α, hα, ?_⟩
  intro L hL rep _hrep
  have hV := hVall L hL rep _hrep
  intro F _ _ _ _ Y _ _ inputN f n B bundleBits inputRepeat proofRepeat
    lambda ε samplingDelta inputFarDelta rho basis hh4 hhf X hBeq hGateCard direction
    hdirY hcard hcardEq hn hdim hlambda hsmall hlambdaBound hcardY hεpos hε100 hεα hFsize hbits
    hInput hProof hA hsampling0 hsampling1 hinput_lt hinput_le_one hparam hproof_param hτ
    hthreshold
  subst hBeq
  have hFpos : (0 : ℝ) < (Fintype.card F : ℝ) := by
    have : 0 < Fintype.card F := Fintype.card_pos
    exact_mod_cast this
  have hhh : 0 < blockHeight (n + 1) inputN := blockHeight_pos (Nat.succ_pos n) inputN
  have hnat := generalWindow_card_ge (F := F) (m := n + 1)
    (h := blockHeight (n + 1) inputN) hε100 hFsize
  exact hV F Y inputN f n (blockHeight (n + 1) inputN)
    (generalWindowAssignmentDegree (n + 1) (blockHeight (n + 1) inputN))
    (generalWindowConstraintDegree (n + 1) (blockHeight (n + 1) inputN))
    (generalWindowGateDegree (n + 1) (blockHeight (n + 1) inputN)) generalWindowPsiDegree
    (generalWindowDegreeBound (n + 1) (blockHeight (n + 1) inputN)) bundleBits
    inputRepeat proofRepeat lambda ε samplingDelta inputFarDelta rho basis hh4 hhf hhh X
    (blockPaddedTranslatedCircuit_hmh n X) hGateCard direction hdirY
    (fun _ _ => 0) (fun _ _ _ _ => 0) hcard hcardEq hn
    (le_trans (generalWindowAssignmentDegree_le (n + 1) _) hnat)
    (le_trans (generalWindowConstraintDegree_le (Nat.succ_pos n) _) hnat)
    hdim hlambda hsmall hlambdaBound hcardY hεpos hεα
    (fun j => generalWindow_hgate basis hhf _ _ j)
    (totalDegree_constantGateRuleInterpolate_le basis hh4 hGateCard)
    (generalWindow_hresDegree₀ (n + 1) _) (generalWindow_hresDegree₁ (n + 1) _)
    (generalWindow_hrootZero (F := F) hFpos hFsize)
    (generalWindow_hrootEdge (F := F) hFpos hFsize)
    hbits hInput hProof hA hsampling0 hsampling1 hinput_lt hinput_le_one (by linarith)
    (generalWindow_hdegreeParam (F := F) hFpos (by linarith) hFsize)
    (by
      have := generalWindowDegreeBound_succ_le (n + 1) (blockHeight (n + 1) inputN)
      omega)
    hparam hproof_param hτ (generalWindow_hassignment (n + 1) _)
    (fun _i j b => generalWindow_hconstraint (n + 1) _ (by omega) b)
    (generalWindow_hdegree (n + 1) _) hthreshold

/-! ### The circuit-uniform verifier -/

set_option linter.unusedVariables.analyzeTactics true in
set_option maxHeartbeats 1000000 in
/-- **The balanced general-`m` window verifier, uniform in the circuit.**

A single PCP of proximity for `circuitValueLanguage inputN` at ambient dimension `m = n + 1`, with
no hypothesis relating `m` to the route dimension, because the circuit is padded to route
dimension `blockedRouteDimension (n + 1) inputN`.

It is derived from
`exists_blockPaddedGeneralWindowBalancedNamedVerifierAlphaUniformL_of_routeDimension_eq`:
`blockPaddedTranslatedCircuit_routeDimension_eq` makes the query positions independent of the
circuit, and `PCPPVerifier.ofPointwise` glues the family. -/
theorem exists_uniformBlockPaddedGeneralWindowBalancedVerifierAlphaUniformL :
    ∃ α : ℝ, 0 < α ∧
      ∀ (L : ℕ), 0 < L →
      ∀ (rep : ℕ), 0 < rep →
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
        (Y : Type) [Fintype Y] [Nonempty Y]
        (inputN f n bundleBits inputRepeat proofRepeat : ℕ)
        (lambda ε samplingDelta inputFarDelta rho : ℝ)
        (basis : Module.Basis (Fin f) (ZMod 2) F)
        (hh4 : 4 ≤ f) (hhf : blockHeight (n + 1) inputN ≤ f)
        (hGateCard : Fintype.card ConstantGateType ≤ Fintype.card F)
        (direction : Y → (Fin (n + 1) → F))
        (hdirY : ∀ y : Y, direction y ≠ 0)
        (_hcard : Fintype.card (bundledProofAlphabet F
          (5 * blockedRouteDimension (n + 1) inputN) (n + 1)) ≤ 2 ^ bundleBits)
        (_hcardEq : Fintype.card (bundledProofAlphabet F
          (5 * blockedRouteDimension (n + 1) inputN) (n + 1)) = 2 ^ bundleBits)
        (_hn : 0 < inputN)
        (_hdim : ((n : ℝ) + 1) ≤ α * (Fintype.card F : ℝ) / fieldBitSize F)
        (_hlambda : 0 ≤ lambda)
        (_hsmall : finiteFieldSmallBias (F := F) direction lambda)
        (_hlambdaBound : lambda ≤ α / (((n : ℝ) + 1) * fieldBitSize F))
        (_hcardY : (Fintype.card Y : ℝ) ≤ (Fintype.card F : ℝ) ^ (n + 1))
        (_hεpos : 0 < ε) (_hε100 : ε ≤ 1 / 100) (_hεα : ε / 2 ^ 28 ≤ α)
        (_hFsize : ((generalWindowRootNumerator (n + 1) (blockHeight (n + 1) inputN) : ℕ) : ℝ) ≤
          ε * (Fintype.card F : ℝ))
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
        (_hthreshold : rho ≤ bundledPhysicalGeneralWindowBalancedWeightedRobustThreshold rep
          (generalSamplingSlotUpper inputN n F samplingDelta) inputRepeat proofRepeat
          (Fintype.card (Fin (blockHeight (n + 1) inputN) → ZMod 2)) bundleBits inputN n L F ε
          samplingDelta inputFarDelta),
        ∃ V : PCPPVerifier (CircuitValueInput inputN) inputN
            (binaryProofLength bundleBits (bundledProofLength F (n + 1))) 1
            (binaryQueryCount bundleBits
              (weightedQueryCount
                (balancedQueryCount
                  (bundledPhysicalGeneralFullQueryCountRep rep F
                    (Fintype.card (Fin (blockHeight (n + 1) inputN) → ZMod 2))) L)
                inputRepeat proofRepeat))
            (GeneralTestRandom F Y (5 * blockedRouteDimension (n + 1) inputN) n
              (Fintype.card (Fin (blockHeight (n + 1) inputN) → ZMod 2))
              (nonzeroDirectionPivot (F := F) direction hdirY))
            (circuitValueLanguage inputN) inputFarDelta (1 - rho),
          V.RobustSoundness rho ∧
            ∀ (x : CircuitValueInput inputN)
              (R : GeneralTestRandom F Y (5 * blockedRouteDimension (n + 1) inputN) n
                (Fintype.card (Fin (blockHeight (n + 1) inputN) → ZMod 2))
                (nonzeroDirectionPivot (F := F) direction hdirY)), Set.Nonempty
              {w : Fin (binaryQueryCount bundleBits
                  (weightedQueryCount
                    (balancedQueryCount
                      (bundledPhysicalGeneralFullQueryCountRep rep F
                        (Fintype.card (Fin (blockHeight (n + 1) inputN) → ZMod 2))) L)
                    inputRepeat proofRepeat)) → Fin (2 ^ 1) |
                V.toQueryVerifier.acceptLocal x R w} := by
  classical
  obtain ⟨α, hα, hVall⟩ :=
    exists_blockPaddedGeneralWindowBalancedNamedVerifierAlphaUniformL_of_routeDimension_eq
  refine ⟨α, hα, ?_⟩
  intro L hL rep hrep
  have hV := hVall L hL rep hrep
  intro F _ _ _ _ Y _ _ inputN f n bundleBits inputRepeat proofRepeat
    lambda ε samplingDelta inputFarDelta rho basis hh4 hhf hGateCard direction hdirY
    hcard hcardEq hn hdim hlambda hsmall hlambdaBound hcardY hεpos hε100 hεα hFsize hbits
    hInput hProof hA hsampling0 hsampling1 hinput_lt hinput_le_one hparam hproof_param hτ
    hthreshold
  have hall := fun X : CircuitValueInput inputN =>
    hV F Y inputN f n (blockedRouteDimension (n + 1) inputN) bundleBits inputRepeat proofRepeat
      lambda ε samplingDelta inputFarDelta rho basis hh4 hhf X
      (blockPaddedTranslatedCircuit_routeDimension_eq (n + 1) (Nat.succ_pos n) X)
      hGateCard direction hdirY hcard hcardEq hn hdim hlambda hsmall hlambdaBound hcardY
      hεpos hε100 hεα hFsize hbits hInput hProof hA hsampling0 hsampling1 hinput_lt
      hinput_le_one hparam hproof_param hτ hthreshold
  choose V hVsound hVlocal using hall
  exact ⟨PCPPVerifier.ofPointwise V, PCPPVerifier.ofPointwise_robustSoundness V hVsound,
    fun x R => hVlocal x () R⟩


set_option linter.unusedVariables.analyzeTactics true in
/-- **The balanced window verifier at the padded instance, for a fixed arity width `L`.**

The case of `exists_blockPaddedGeneralWindowBalancedNamedVerifierAlphaUniformL_of_routeDimension_eq`
at one `L`. -/
theorem exists_blockPaddedGeneralWindowBalancedNamedVerifierAlpha_of_routeDimension_eq
    (L : ℕ) (hL : 0 < L) :
    ∃ α : ℝ, 0 < α ∧
      ∀ (rep : ℕ), 0 < rep →
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
        (Y : Type) [Fintype Y] [Nonempty Y]
        (inputN f n B bundleBits inputRepeat proofRepeat : ℕ)
        (lambda ε samplingDelta inputFarDelta rho : ℝ)
        (basis : Module.Basis (Fin f) (ZMod 2) F)
        (hh4 : 4 ≤ f) (hhf : blockHeight (n + 1) inputN ≤ f)
        (X : CircuitValueInput inputN)
        (_hBeq : RouteDimension (blockPaddedTranslatedCircuit (n + 1) X.2.1 X.1.2) = B)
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
        (_hFsize : ((generalWindowRootNumerator (n + 1) (blockHeight (n + 1) inputN) : ℕ) : ℝ) ≤
          ε * (Fintype.card F : ℝ))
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
        (_hthreshold : rho ≤ bundledPhysicalGeneralWindowBalancedWeightedRobustThreshold rep
          (generalSamplingSlotUpper inputN n F samplingDelta) inputRepeat proofRepeat
          (Fintype.card (Fin (blockHeight (n + 1) inputN) → ZMod 2)) bundleBits inputN n L F ε
          samplingDelta inputFarDelta),
        ∃ V : PCPPVerifier Unit inputN
            (binaryProofLength bundleBits (bundledProofLength F (n + 1))) 1
            (binaryQueryCount bundleBits
              (weightedQueryCount
                (balancedQueryCount
                  (bundledPhysicalGeneralFullQueryCountRep rep F
                    (Fintype.card (Fin (blockHeight (n + 1) inputN) → ZMod 2))) L)
                inputRepeat proofRepeat))
            (GeneralTestRandom F Y (5 * B) n
              (Fintype.card (Fin (blockHeight (n + 1) inputN) → ZMod 2))
              (nonzeroDirectionPivot (F := F) direction hdirY))
            (fun _ W => circuitValueLanguage inputN X W) inputFarDelta (1 - rho),
          V.RobustSoundness rho ∧
            ∀ (x : Unit) (R : GeneralTestRandom F Y (5 * B) n
                (Fintype.card (Fin (blockHeight (n + 1) inputN) → ZMod 2))
                (nonzeroDirectionPivot (F := F) direction hdirY)), Set.Nonempty
              {w : Fin (binaryQueryCount bundleBits
                  (weightedQueryCount
                    (balancedQueryCount
                      (bundledPhysicalGeneralFullQueryCountRep rep F
                        (Fintype.card (Fin (blockHeight (n + 1) inputN) → ZMod 2))) L)
                    inputRepeat proofRepeat)) → Fin (2 ^ 1) |
                V.toQueryVerifier.acceptLocal x R w} := by
  obtain ⟨α, hα, h⟩ :=
    exists_blockPaddedGeneralWindowBalancedNamedVerifierAlphaUniformL_of_routeDimension_eq
  refine ⟨α, hα, ?_⟩
  intro rep hrep F _ _ _ _ Y _ _ inputN f n B bundleBits inputRepeat proofRepeat
    lambda ε samplingDelta inputFarDelta rho loss basis hh4 hhf X hBeq hGateCard
  exact h L hL rep hrep F Y inputN f n B bundleBits inputRepeat proofRepeat
    lambda ε samplingDelta inputFarDelta rho loss basis hh4 hhf X hBeq hGateCard

set_option linter.unusedVariables.analyzeTactics true in
/-- **The circuit-uniform balanced window verifier at a fixed arity width `L`.**

The case of `exists_uniformBlockPaddedGeneralWindowBalancedVerifierAlphaUniformL` at one `L`. -/
theorem exists_uniformBlockPaddedGeneralWindowBalancedVerifierAlpha
    (L : ℕ) (hL : 0 < L) :
    ∃ α : ℝ, 0 < α ∧
      ∀ (rep : ℕ), 0 < rep →
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
        (Y : Type) [Fintype Y] [Nonempty Y]
        (inputN f n bundleBits inputRepeat proofRepeat : ℕ)
        (lambda ε samplingDelta inputFarDelta rho : ℝ)
        (basis : Module.Basis (Fin f) (ZMod 2) F)
        (hh4 : 4 ≤ f) (hhf : blockHeight (n + 1) inputN ≤ f)
        (hGateCard : Fintype.card ConstantGateType ≤ Fintype.card F)
        (direction : Y → (Fin (n + 1) → F))
        (hdirY : ∀ y : Y, direction y ≠ 0)
        (_hcard : Fintype.card (bundledProofAlphabet F
          (5 * blockedRouteDimension (n + 1) inputN) (n + 1)) ≤ 2 ^ bundleBits)
        (_hcardEq : Fintype.card (bundledProofAlphabet F
          (5 * blockedRouteDimension (n + 1) inputN) (n + 1)) = 2 ^ bundleBits)
        (_hn : 0 < inputN)
        (_hdim : ((n : ℝ) + 1) ≤ α * (Fintype.card F : ℝ) / fieldBitSize F)
        (_hlambda : 0 ≤ lambda)
        (_hsmall : finiteFieldSmallBias (F := F) direction lambda)
        (_hlambdaBound : lambda ≤ α / (((n : ℝ) + 1) * fieldBitSize F))
        (_hcardY : (Fintype.card Y : ℝ) ≤ (Fintype.card F : ℝ) ^ (n + 1))
        (_hεpos : 0 < ε) (_hε100 : ε ≤ 1 / 100) (_hεα : ε / 2 ^ 28 ≤ α)
        (_hFsize : ((generalWindowRootNumerator (n + 1) (blockHeight (n + 1) inputN) : ℕ) : ℝ) ≤
          ε * (Fintype.card F : ℝ))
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
        (_hthreshold : rho ≤ bundledPhysicalGeneralWindowBalancedWeightedRobustThreshold rep
          (generalSamplingSlotUpper inputN n F samplingDelta) inputRepeat proofRepeat
          (Fintype.card (Fin (blockHeight (n + 1) inputN) → ZMod 2)) bundleBits inputN n L F ε
          samplingDelta inputFarDelta),
        ∃ V : PCPPVerifier (CircuitValueInput inputN) inputN
            (binaryProofLength bundleBits (bundledProofLength F (n + 1))) 1
            (binaryQueryCount bundleBits
              (weightedQueryCount
                (balancedQueryCount
                  (bundledPhysicalGeneralFullQueryCountRep rep F
                    (Fintype.card (Fin (blockHeight (n + 1) inputN) → ZMod 2))) L)
                inputRepeat proofRepeat))
            (GeneralTestRandom F Y (5 * blockedRouteDimension (n + 1) inputN) n
              (Fintype.card (Fin (blockHeight (n + 1) inputN) → ZMod 2))
              (nonzeroDirectionPivot (F := F) direction hdirY))
            (circuitValueLanguage inputN) inputFarDelta (1 - rho),
          V.RobustSoundness rho ∧
            ∀ (x : CircuitValueInput inputN)
              (R : GeneralTestRandom F Y (5 * blockedRouteDimension (n + 1) inputN) n
                (Fintype.card (Fin (blockHeight (n + 1) inputN) → ZMod 2))
                (nonzeroDirectionPivot (F := F) direction hdirY)), Set.Nonempty
              {w : Fin (binaryQueryCount bundleBits
                  (weightedQueryCount
                    (balancedQueryCount
                      (bundledPhysicalGeneralFullQueryCountRep rep F
                        (Fintype.card (Fin (blockHeight (n + 1) inputN) → ZMod 2))) L)
                    inputRepeat proofRepeat)) → Fin (2 ^ 1) |
                V.toQueryVerifier.acceptLocal x R w} := by
  obtain ⟨α, hα, h⟩ := exists_uniformBlockPaddedGeneralWindowBalancedVerifierAlphaUniformL
  refine ⟨α, hα, ?_⟩
  intro rep hrep F _ _ _ _ Y _ _ inputN f n bundleBits inputRepeat proofRepeat
    lambda ε samplingDelta inputFarDelta rho basis hh4 hhf hGateCard
  exact h L hL rep hrep F Y inputN f n bundleBits inputRepeat proofRepeat
    lambda ε samplingDelta inputFarDelta rho basis hh4 hhf hGateCard
end

end
end PCP.BGHSV04
