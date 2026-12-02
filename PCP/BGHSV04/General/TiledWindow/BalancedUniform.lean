import PCP.BGHSV04.General.TiledWindow.PadBalancedPCPP
import PCP.BGHSV04.General.RouteDivisibility

/-!
# The balanced tiled general-`m` verifier, uniform in the circuit

This file builds, for the Main Construct of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan
(*Robust PCPs of Proximity, Shorter PCPs and Applications to Coding*, Theorem 3.1), a single
balanced, tiled PCPP verifier for `circuitValueLanguage inputN` at ambient dimension `m = n + 1`,
with no hypothesis that `m` divides the route dimension of the circuit. It is the tiled analogue of
`PCP.BGHSV04.General.Window.BalancedUniform`, where the input positions are read through a tiling
of fixed width `w`.

The two steps come from `PCP.BGHSV04.General.RouteDivisibility`: padding the circuit so that its
route dimension is a multiple of `m` gives the divisibility hypothesis `hmh` by construction
(`blockPaddedTranslatedCircuit_hmh`), and `blockPaddedTranslatedCircuit_routeDimension_eq` makes the
route dimension independent of the circuit, so that `PCPPVerifier.ofPointwise` can glue the
verifiers for the individual circuits into one.

The query count of the resulting verifier is
`binaryQueryCount bundleBits (weightedQueryCount (balancedQueryCount ((7|F| + h) + w) L) …)`, in
which the repetition count `rep` of the untiled construction does not occur, so there is no factor
`m^{Θ(m)}`.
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


/-! ### The verifier at the `m`-divisibly padded instance -/

set_option linter.unusedVariables.analyzeTactics true in
set_option maxHeartbeats 4000000 in
/-- **The general-`m` tiled balanced verifier at the `m`-divisibly padded instance.** There is
`α > 0` such that for every arity width `L > 0`, tiling width `w > 0` and circuit `X` whose padded
route dimension is `B`, under the listed parameter conditions, there is a binary PCPP verifier
for the fixed circuit `X` (input type `Unit`, implicit input checked against
`circuitValueLanguage inputN X`) at proximity `inputFarDelta`, with robust soundness `rho` and
satisfiable local tests.

No divisibility hypothesis appears, because the block height is `blockHeight (n + 1) inputN` and
the route dimension of the padded circuit is a multiple of `n + 1` by construction
(`blockPaddedTranslatedCircuit_hmh`). The statement is the tiled balanced analogue of
`exists_generalWindowNamedVerifier_of_routeDimension_eq` (`PCP.BGHSV04.General.Window.Uniform`),
with `inputPaddedTranslatedCircuit X.2.1 X.1.2` replaced by
`blockPaddedTranslatedCircuit (n + 1) X.2.1 X.1.2`. Both circuits are `padTranslatedCircuit`
(`PCP.BGHSV04.Fanout.PaddedInstance`) at different pad counts, and the proof applies
`exists_padGeneralTiledBalanced_weightedBinaryPCPPVerifierAlphaUniformL`, which holds at an
arbitrary pad count.

**Quantifier order.** The statement is `∃ α, ∀ w, …`, not `∀ w, ∃ α, …`. The constant `α` of the
low-degree test analysis of Ben-Sasson–Sudan–Vadhan–Wigderson does not depend on the width (it
comes from `exists_blockedGeneral_binaryDistance_quantitative_constant`), and the parameter
selection chooses `α`, then `ε`, then `|F|`, then `w`, which requires this order. -/
theorem exists_blockPaddedGeneralTiledBalancedNamedVerifierAlphaUniformL_of_routeDimension_eq :
    ∃ α : ℝ, 0 < α ∧
      ∀ (L : ℕ), 0 < L →
      ∀ (w : ℕ), 0 < w →
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
        (Y : Type) [Fintype Y] [Nonempty Y]
        (inputN f n B bundleBits inputRepeat proofRepeat : ℕ)
        (lambda ε samplingDelta inputFarDelta rho loss : ℝ)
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
        (_hslotw : generalSamplingSlotUpper inputN n F samplingDelta ≤ w)
        (_hlossbound :
          ((generalSamplingSlotUpper inputN n F samplingDelta : ℕ) : ℝ) / (w : ℝ) ≤ loss)
        (_hτ : 0 ≤ inputFarDelta - samplingDelta / 324 - loss)
        (_hthreshold : rho ≤ bundledPhysicalGeneralTiledBalancedWeightedRobustThreshold w
          inputRepeat proofRepeat
          (Fintype.card (Fin (blockHeight (n + 1) inputN) → ZMod 2)) bundleBits L F ε
          samplingDelta inputFarDelta loss),
        ∃ V : PCPPVerifier Unit inputN
            (binaryProofLength bundleBits (bundledProofLength F (n + 1))) 1
            (binaryQueryCount bundleBits
              (weightedQueryCount
                (balancedQueryCount
                  (bundledPhysicalGeneralFullQueryCountTiled w F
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
                      (bundledPhysicalGeneralFullQueryCountTiled w F
                        (Fintype.card (Fin (blockHeight (n + 1) inputN) → ZMod 2))) L)
                    inputRepeat proofRepeat)) → Fin (2 ^ 1) |
                V.toQueryVerifier.acceptLocal x R w} := by
  classical
  obtain ⟨α, hα, hVall⟩ := exists_padGeneralTiledBalanced_weightedBinaryPCPPVerifierAlphaUniformL
  refine ⟨α, hα, ?_⟩
  intro L hL w _hwpos
  have hV := hVall L hL w _hwpos
  intro F _ _ _ _ Y _ _ inputN f n B bundleBits inputRepeat proofRepeat
    lambda ε samplingDelta inputFarDelta rho loss basis hh4 hhf X hBeq hGateCard direction
    hdirY hcard hcardEq hn hdim hlambda hsmall hlambdaBound hcardY hεpos hε100 hεα hFsize hbits
    hInput hProof hA hsampling0 hsampling1 hinput_lt hinput_le_one hparam hproof_param
    hslotw hlossbound hτ hthreshold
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
    inputRepeat proofRepeat lambda ε samplingDelta inputFarDelta rho loss basis hh4 hhf hhh X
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
    hparam hproof_param hslotw hlossbound hτ (generalWindow_hassignment (n + 1) _)
    (fun _i j b => generalWindow_hconstraint (n + 1) _ (by omega) b)
    (generalWindow_hdegree (n + 1) _) hthreshold

/-! ### The circuit-uniform verifier -/

set_option linter.unusedVariables.analyzeTactics true in
set_option maxHeartbeats 1000000 in
/-- **The general-`m` tiled balanced verifier, uniform in the circuit.** There is `α > 0` such that
for every `L > 0` and `w > 0`, under the listed parameter conditions, there is a single binary PCPP
verifier for `circuitValueLanguage inputN` at ambient dimension `m = n + 1` with robust soundness
`rho` and satisfiable local tests, with no hypothesis relating `m` to the route dimension, because
the circuit is padded to route dimension `blockedRouteDimension (n + 1) inputN`. This is the form
used by `exists_generalMainConstructCarrier`.

It follows from
`exists_blockPaddedGeneralTiledBalancedNamedVerifierAlphaUniformL_of_routeDimension_eq`:
`blockPaddedTranslatedCircuit_routeDimension_eq` makes the route dimension independent of the
circuit, and `PCPPVerifier.ofPointwise` glues the family of verifiers. -/
theorem exists_uniformBlockPaddedGeneralTiledBalancedVerifierAlphaUniformL :
    ∃ α : ℝ, 0 < α ∧
      ∀ (L : ℕ), 0 < L →
      ∀ (w : ℕ), 0 < w →
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
        (Y : Type) [Fintype Y] [Nonempty Y]
        (inputN f n bundleBits inputRepeat proofRepeat : ℕ)
        (lambda ε samplingDelta inputFarDelta rho loss : ℝ)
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
        (_hslotw : generalSamplingSlotUpper inputN n F samplingDelta ≤ w)
        (_hlossbound :
          ((generalSamplingSlotUpper inputN n F samplingDelta : ℕ) : ℝ) / (w : ℝ) ≤ loss)
        (_hτ : 0 ≤ inputFarDelta - samplingDelta / 324 - loss)
        (_hthreshold : rho ≤ bundledPhysicalGeneralTiledBalancedWeightedRobustThreshold w
          inputRepeat proofRepeat
          (Fintype.card (Fin (blockHeight (n + 1) inputN) → ZMod 2)) bundleBits L F ε
          samplingDelta inputFarDelta loss),
        ∃ V : PCPPVerifier (CircuitValueInput inputN) inputN
            (binaryProofLength bundleBits (bundledProofLength F (n + 1))) 1
            (binaryQueryCount bundleBits
              (weightedQueryCount
                (balancedQueryCount
                  (bundledPhysicalGeneralFullQueryCountTiled w F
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
                      (bundledPhysicalGeneralFullQueryCountTiled w F
                        (Fintype.card (Fin (blockHeight (n + 1) inputN) → ZMod 2))) L)
                    inputRepeat proofRepeat)) → Fin (2 ^ 1) |
                V.toQueryVerifier.acceptLocal x R w} := by
  classical
  obtain ⟨α, hα, hVall⟩ :=
    exists_blockPaddedGeneralTiledBalancedNamedVerifierAlphaUniformL_of_routeDimension_eq
  refine ⟨α, hα, ?_⟩
  intro L hL w hwpos
  have hV := hVall L hL w hwpos
  intro F _ _ _ _ Y _ _ inputN f n bundleBits inputRepeat proofRepeat
    lambda ε samplingDelta inputFarDelta rho loss basis hh4 hhf hGateCard direction hdirY
    hcard hcardEq hn hdim hlambda hsmall hlambdaBound hcardY hεpos hε100 hεα hFsize hbits
    hInput hProof hA hsampling0 hsampling1 hinput_lt hinput_le_one hparam hproof_param
    hslotw hlossbound hτ hthreshold
  have hall := fun X : CircuitValueInput inputN =>
    hV F Y inputN f n (blockedRouteDimension (n + 1) inputN) bundleBits inputRepeat proofRepeat
      lambda ε samplingDelta inputFarDelta rho loss basis hh4 hhf X
      (blockPaddedTranslatedCircuit_routeDimension_eq (n + 1) (Nat.succ_pos n) X)
      hGateCard direction hdirY hcard hcardEq hn hdim hlambda hsmall hlambdaBound hcardY
      hεpos hε100 hεα hFsize hbits hInput hProof hA hsampling0 hsampling1 hinput_lt
      hinput_le_one hparam hproof_param hslotw hlossbound hτ hthreshold
  choose V hVsound hVlocal using hall
  exact ⟨PCPPVerifier.ofPointwise V, PCPPVerifier.ofPointwise_robustSoundness V hVsound,
    fun x R => hVlocal x () R⟩


set_option linter.unusedVariables.analyzeTactics true in
/-- `exists_blockPaddedGeneralTiledBalancedNamedVerifierAlphaUniformL_of_routeDimension_eq` at a
fixed arity width `L`. -/
theorem exists_blockPaddedGeneralTiledBalancedNamedVerifierAlpha_of_routeDimension_eq
    (L : ℕ) (hL : 0 < L) :
    ∃ α : ℝ, 0 < α ∧
      ∀ (w : ℕ), 0 < w →
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
        (Y : Type) [Fintype Y] [Nonempty Y]
        (inputN f n B bundleBits inputRepeat proofRepeat : ℕ)
        (lambda ε samplingDelta inputFarDelta rho loss : ℝ)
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
        (_hslotw : generalSamplingSlotUpper inputN n F samplingDelta ≤ w)
        (_hlossbound :
          ((generalSamplingSlotUpper inputN n F samplingDelta : ℕ) : ℝ) / (w : ℝ) ≤ loss)
        (_hτ : 0 ≤ inputFarDelta - samplingDelta / 324 - loss)
        (_hthreshold : rho ≤ bundledPhysicalGeneralTiledBalancedWeightedRobustThreshold w
          inputRepeat proofRepeat
          (Fintype.card (Fin (blockHeight (n + 1) inputN) → ZMod 2)) bundleBits L F ε
          samplingDelta inputFarDelta loss),
        ∃ V : PCPPVerifier Unit inputN
            (binaryProofLength bundleBits (bundledProofLength F (n + 1))) 1
            (binaryQueryCount bundleBits
              (weightedQueryCount
                (balancedQueryCount
                  (bundledPhysicalGeneralFullQueryCountTiled w F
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
                      (bundledPhysicalGeneralFullQueryCountTiled w F
                        (Fintype.card (Fin (blockHeight (n + 1) inputN) → ZMod 2))) L)
                    inputRepeat proofRepeat)) → Fin (2 ^ 1) |
                V.toQueryVerifier.acceptLocal x R w} := by
  obtain ⟨α, hα, h⟩ :=
    exists_blockPaddedGeneralTiledBalancedNamedVerifierAlphaUniformL_of_routeDimension_eq
  refine ⟨α, hα, ?_⟩
  intro w hw F _ _ _ _ Y _ _ inputN f n B bundleBits inputRepeat proofRepeat
    lambda ε samplingDelta inputFarDelta rho loss basis hh4 hhf X hBeq hGateCard
  exact h L hL w hw F Y inputN f n B bundleBits inputRepeat proofRepeat
    lambda ε samplingDelta inputFarDelta rho loss basis hh4 hhf X hBeq hGateCard

set_option linter.unusedVariables.analyzeTactics true in
/-- `exists_uniformBlockPaddedGeneralTiledBalancedVerifierAlphaUniformL` at a fixed arity width
`L`. -/
theorem exists_uniformBlockPaddedGeneralTiledBalancedVerifierAlpha
    (L : ℕ) (hL : 0 < L) :
    ∃ α : ℝ, 0 < α ∧
      ∀ (w : ℕ), 0 < w →
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
        (Y : Type) [Fintype Y] [Nonempty Y]
        (inputN f n bundleBits inputRepeat proofRepeat : ℕ)
        (lambda ε samplingDelta inputFarDelta rho loss : ℝ)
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
        (_hslotw : generalSamplingSlotUpper inputN n F samplingDelta ≤ w)
        (_hlossbound :
          ((generalSamplingSlotUpper inputN n F samplingDelta : ℕ) : ℝ) / (w : ℝ) ≤ loss)
        (_hτ : 0 ≤ inputFarDelta - samplingDelta / 324 - loss)
        (_hthreshold : rho ≤ bundledPhysicalGeneralTiledBalancedWeightedRobustThreshold w
          inputRepeat proofRepeat
          (Fintype.card (Fin (blockHeight (n + 1) inputN) → ZMod 2)) bundleBits L F ε
          samplingDelta inputFarDelta loss),
        ∃ V : PCPPVerifier (CircuitValueInput inputN) inputN
            (binaryProofLength bundleBits (bundledProofLength F (n + 1))) 1
            (binaryQueryCount bundleBits
              (weightedQueryCount
                (balancedQueryCount
                  (bundledPhysicalGeneralFullQueryCountTiled w F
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
                      (bundledPhysicalGeneralFullQueryCountTiled w F
                        (Fintype.card (Fin (blockHeight (n + 1) inputN) → ZMod 2))) L)
                    inputRepeat proofRepeat)) → Fin (2 ^ 1) |
                V.toQueryVerifier.acceptLocal x R w} := by
  obtain ⟨α, hα, h⟩ := exists_uniformBlockPaddedGeneralTiledBalancedVerifierAlphaUniformL
  refine ⟨α, hα, ?_⟩
  intro w hw F _ _ _ _ Y _ _ inputN f n bundleBits inputRepeat proofRepeat
    lambda ε samplingDelta inputFarDelta rho loss basis hh4 hhf hGateCard direction hdirY
    hcard hcardEq hn hdim hlambda hsmall hlambdaBound hcardY hεpos hε100 hεα hFsize hbits
    hInput hProof hA hsampling0 hsampling1 hinput_lt hinput_le_one hparam hproof_param hslotw
    hlossbound hτ hthreshold
  exact h L hL w hw F Y inputN f n bundleBits inputRepeat proofRepeat
    lambda ε samplingDelta inputFarDelta rho loss basis hh4 hhf hGateCard direction hdirY
    hcard hcardEq hn hdim hlambda hsmall hlambdaBound hcardY hεpos hε100 hεα hFsize hbits
    hInput hProof hA hsampling0 hsampling1 hinput_lt hinput_le_one hparam hproof_param hslotw
    hlossbound hτ hthreshold

end

end
end PCP.BGHSV04
