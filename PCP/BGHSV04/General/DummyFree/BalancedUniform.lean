import PCP.BGHSV04.General.DummyFree.BalancedPCPP
import PCP.BGHSV04.General.Window.BalancedArityCycle

/-!
# The balanced dummy-free general-`m` window verifier, uniform in the circuit

The analogue of `PCP.BGHSV04.General.Window.BalancedUniform` for the binary verifier without the
weighting layer ("dummy-free") of `PCP.BGHSV04.General.DummyFree.BalancedPCPP`.  The two steps
are the same: the block padding gives `(n + 1) * h = RouteDimension …` by construction
(`blockPaddedTranslatedCircuit_hmh`), and `blockPaddedTranslatedCircuit_routeDimension_eq` makes
the slot type independent of the circuit, so that `PCPPVerifier.ofPointwise` can glue the family
of verifiers into one.  The parameter choices (`generalWindowAssignmentDegree`, …) and the
discharge of the side conditions are those of the weighted construction; only the binary layer,
hence the query count and the threshold, differ.

This is the verifier used for the general-`m` Main Construct (Theorem 3.1 of
Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan): its threshold is
`bundledPhysicalGeneralWindowBaseBalancedRobustThreshold`, whose input and proof shares are
complementary, so `exists_generalWindowBase_universalConstant` reaches the range `δ ≤ γ/c` of
Theorem 3.1.  The weighted verifier does not reach it (`exists_delta_gamma_outside_window`).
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

set_option linter.unusedVariables.analyzeTactics true in
set_option maxHeartbeats 4000000 in
/-- **The dummy-free balanced general-`m` window verifier for the block-padded circuit.**

The analogue of
`exists_blockPaddedGeneralWindowBalancedNamedVerifierAlphaUniformL_of_routeDimension_eq` without
the weighting layer.  The constant `α` is chosen before both `L` and `rep`. -/
theorem exists_blockPaddedGeneralWindowBaseBalancedNamedVerifierAlphaUniformL_of_routeDimension_eq :
    ∃ α : ℝ, 0 < α ∧
      ∀ (L : ℕ), 0 < L →
      ∀ (rep : ℕ), 0 < rep →
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
        (Y : Type) [Fintype Y] [Nonempty Y]
        (inputN f n B bundleBits : ℕ)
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
        (_hbits : 2 ≤ 2 ^ bundleBits) (_hA : 0 < bundleBits)
        (_hsampling0 : 0 < samplingDelta) (_hsampling1 : samplingDelta ≤ 1)
        (_hinput_lt : samplingDelta < inputFarDelta) (_hinput_le_one : inputFarDelta ≤ 1)
        (_hparam : 419904 * (1 / (Fintype.card F : ℝ) + lambda) /
          (samplingDelta ^ 2 *
            ((inputN : ℝ) / (Fintype.card F : ℝ) ^ (n + 1))) ≤ samplingDelta / 12)
        (_hproof_param : (1 / (Fintype.card F : ℝ) + lambda) * (1 / 4 : ℝ) /
          (1 / 12 : ℝ) ^ (2 : ℕ) ≤ samplingDelta / 12)
        (_hτ : 0 ≤ inputFarDelta - samplingDelta / 324)
        (_hthreshold : rho ≤ bundledPhysicalGeneralWindowBaseBalancedRobustThreshold rep
          (generalSamplingSlotUpper inputN n F samplingDelta)
          (Fintype.card (Fin (blockHeight (n + 1) inputN) → ZMod 2)) bundleBits inputN n L F ε
          samplingDelta inputFarDelta),
        ∃ V : PCPPVerifier Unit inputN
            (binaryProofLength bundleBits (bundledProofLength F (n + 1))) 1
            (binaryQueryCount bundleBits
              (balancedQueryCount
                (bundledPhysicalGeneralFullQueryCountRep rep F
                  (Fintype.card (Fin (blockHeight (n + 1) inputN) → ZMod 2))) L))
            (GeneralTestRandom F Y (5 * B) n
              (Fintype.card (Fin (blockHeight (n + 1) inputN) → ZMod 2))
              (nonzeroDirectionPivot (F := F) direction hdirY))
            (fun _ W => circuitValueLanguage inputN X W) inputFarDelta (1 - rho),
          V.RobustSoundness rho ∧
            ∀ (x : Unit) (R : GeneralTestRandom F Y (5 * B) n
                (Fintype.card (Fin (blockHeight (n + 1) inputN) → ZMod 2))
                (nonzeroDirectionPivot (F := F) direction hdirY)), Set.Nonempty
              {w : Fin (binaryQueryCount bundleBits
                  (balancedQueryCount
                    (bundledPhysicalGeneralFullQueryCountRep rep F
                      (Fintype.card (Fin (blockHeight (n + 1) inputN) → ZMod 2))) L)) →
                Fin (2 ^ 1) | V.toQueryVerifier.acceptLocal x R w} := by
  classical
  obtain ⟨α, hα, hVall⟩ := exists_padGeneralWindowBaseBalanced_binaryPCPPVerifierAlphaUniformL
  refine ⟨α, hα, ?_⟩
  intro L hL rep _hrep
  have hV := hVall L hL rep _hrep
  intro F _ _ _ _ Y _ _ inputN f n B bundleBits
    lambda ε samplingDelta inputFarDelta rho basis hh4 hhf X hBeq hGateCard direction
    hdirY hcard hcardEq hn hdim hlambda hsmall hlambdaBound hcardY hεpos hε100 hεα hFsize hbits
    hA hsampling0 hsampling1 hinput_lt hinput_le_one hparam hproof_param hτ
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
    lambda ε samplingDelta inputFarDelta rho basis hh4 hhf hhh X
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
    hbits hA hsampling0 hsampling1 hinput_lt hinput_le_one (by linarith)
    (generalWindow_hdegreeParam (F := F) hFpos (by linarith) hFsize)
    (by
      have := generalWindowDegreeBound_succ_le (n + 1) (blockHeight (n + 1) inputN)
      omega)
    hparam hproof_param hτ (generalWindow_hassignment (n + 1) _)
    (fun _i j b => generalWindow_hconstraint (n + 1) _ (by omega) b)
    (generalWindow_hdegree (n + 1) _) hthreshold

set_option linter.unusedVariables.analyzeTactics true in
set_option maxHeartbeats 1000000 in
/-- **The dummy-free balanced general-`m` window verifier, uniform in the circuit.**

The analogue of `exists_uniformBlockPaddedGeneralWindowBalancedVerifierAlphaUniformL` without the
weighting layer.  There is `α > 0` such that for every `L > 0`, `rep > 0` and parameters
satisfying the listed hypotheses, with `rho` at most
`bundledPhysicalGeneralWindowBaseBalancedRobustThreshold`, there is a single PCPP verifier for
`circuitValueLanguage inputN` at proximity `inputFarDelta` and ambient dimension `m = n + 1`, with
`binaryQueryCount bundleBits (balancedQueryCount M L)` queries (the weighted count divided by
`inputRepeat + proofRepeat`), robust soundness `rho`, and nonempty accepted local views at every
input and random string.  No divisibility hypothesis on the circuit size is needed. -/
theorem exists_uniformBlockPaddedGeneralWindowBaseBalancedVerifierAlphaUniformL :
    ∃ α : ℝ, 0 < α ∧
      ∀ (L : ℕ), 0 < L →
      ∀ (rep : ℕ), 0 < rep →
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
        (Y : Type) [Fintype Y] [Nonempty Y]
        (inputN f n bundleBits : ℕ)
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
        (_hbits : 2 ≤ 2 ^ bundleBits) (_hA : 0 < bundleBits)
        (_hsampling0 : 0 < samplingDelta) (_hsampling1 : samplingDelta ≤ 1)
        (_hinput_lt : samplingDelta < inputFarDelta) (_hinput_le_one : inputFarDelta ≤ 1)
        (_hparam : 419904 * (1 / (Fintype.card F : ℝ) + lambda) /
          (samplingDelta ^ 2 *
            ((inputN : ℝ) / (Fintype.card F : ℝ) ^ (n + 1))) ≤ samplingDelta / 12)
        (_hproof_param : (1 / (Fintype.card F : ℝ) + lambda) * (1 / 4 : ℝ) /
          (1 / 12 : ℝ) ^ (2 : ℕ) ≤ samplingDelta / 12)
        (_hτ : 0 ≤ inputFarDelta - samplingDelta / 324)
        (_hthreshold : rho ≤ bundledPhysicalGeneralWindowBaseBalancedRobustThreshold rep
          (generalSamplingSlotUpper inputN n F samplingDelta)
          (Fintype.card (Fin (blockHeight (n + 1) inputN) → ZMod 2)) bundleBits inputN n L F ε
          samplingDelta inputFarDelta),
        ∃ V : PCPPVerifier (CircuitValueInput inputN) inputN
            (binaryProofLength bundleBits (bundledProofLength F (n + 1))) 1
            (binaryQueryCount bundleBits
              (balancedQueryCount
                (bundledPhysicalGeneralFullQueryCountRep rep F
                  (Fintype.card (Fin (blockHeight (n + 1) inputN) → ZMod 2))) L))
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
                  (balancedQueryCount
                    (bundledPhysicalGeneralFullQueryCountRep rep F
                      (Fintype.card (Fin (blockHeight (n + 1) inputN) → ZMod 2))) L)) →
                Fin (2 ^ 1) | V.toQueryVerifier.acceptLocal x R w} := by
  classical
  obtain ⟨α, hα, hVall⟩ :=
    exists_blockPaddedGeneralWindowBaseBalancedNamedVerifierAlphaUniformL_of_routeDimension_eq
  refine ⟨α, hα, ?_⟩
  intro L hL rep hrep
  have hV := hVall L hL rep hrep
  intro F _ _ _ _ Y _ _ inputN f n bundleBits
    lambda ε samplingDelta inputFarDelta rho basis hh4 hhf hGateCard direction hdirY
    hcard hcardEq hn hdim hlambda hsmall hlambdaBound hcardY hεpos hε100 hεα hFsize hbits
    hA hsampling0 hsampling1 hinput_lt hinput_le_one hparam hproof_param hτ
    hthreshold
  have hall := fun X : CircuitValueInput inputN =>
    hV F Y inputN f n (blockedRouteDimension (n + 1) inputN) bundleBits
      lambda ε samplingDelta inputFarDelta rho basis hh4 hhf X
      (blockPaddedTranslatedCircuit_routeDimension_eq (n + 1) (Nat.succ_pos n) X)
      hGateCard direction hdirY hcard hcardEq hn hdim hlambda hsmall hlambdaBound hcardY
      hεpos hε100 hεα hFsize hbits hA hsampling0 hsampling1 hinput_lt
      hinput_le_one hparam hproof_param hτ hthreshold
  choose V hVsound hVlocal using hall
  exact ⟨PCPPVerifier.ofPointwise V, PCPPVerifier.ofPointwise_robustSoundness V hVsound,
    fun x R => hVlocal x () R⟩

set_option linter.unusedVariables.analyzeTactics true in
/-- **The circuit-uniform dummy-free balanced window verifier at a fixed `L`.**

The statement of `exists_uniformBlockPaddedGeneralWindowBaseBalancedVerifierAlphaUniformL` for one
fixed `L > 0`, with `α` allowed to depend on `L`. -/
theorem exists_uniformBlockPaddedGeneralWindowBaseBalancedVerifierAlpha
    (L : ℕ) (hL : 0 < L) :
    ∃ α : ℝ, 0 < α ∧
      ∀ (rep : ℕ), 0 < rep →
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
        (Y : Type) [Fintype Y] [Nonempty Y]
        (inputN f n bundleBits : ℕ)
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
        (_hbits : 2 ≤ 2 ^ bundleBits) (_hA : 0 < bundleBits)
        (_hsampling0 : 0 < samplingDelta) (_hsampling1 : samplingDelta ≤ 1)
        (_hinput_lt : samplingDelta < inputFarDelta) (_hinput_le_one : inputFarDelta ≤ 1)
        (_hparam : 419904 * (1 / (Fintype.card F : ℝ) + lambda) /
          (samplingDelta ^ 2 *
            ((inputN : ℝ) / (Fintype.card F : ℝ) ^ (n + 1))) ≤ samplingDelta / 12)
        (_hproof_param : (1 / (Fintype.card F : ℝ) + lambda) * (1 / 4 : ℝ) /
          (1 / 12 : ℝ) ^ (2 : ℕ) ≤ samplingDelta / 12)
        (_hτ : 0 ≤ inputFarDelta - samplingDelta / 324)
        (_hthreshold : rho ≤ bundledPhysicalGeneralWindowBaseBalancedRobustThreshold rep
          (generalSamplingSlotUpper inputN n F samplingDelta)
          (Fintype.card (Fin (blockHeight (n + 1) inputN) → ZMod 2)) bundleBits inputN n L F ε
          samplingDelta inputFarDelta),
        ∃ V : PCPPVerifier (CircuitValueInput inputN) inputN
            (binaryProofLength bundleBits (bundledProofLength F (n + 1))) 1
            (binaryQueryCount bundleBits
              (balancedQueryCount
                (bundledPhysicalGeneralFullQueryCountRep rep F
                  (Fintype.card (Fin (blockHeight (n + 1) inputN) → ZMod 2))) L))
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
                  (balancedQueryCount
                    (bundledPhysicalGeneralFullQueryCountRep rep F
                      (Fintype.card (Fin (blockHeight (n + 1) inputN) → ZMod 2))) L)) →
                Fin (2 ^ 1) | V.toQueryVerifier.acceptLocal x R w} := by
  obtain ⟨α, hα, h⟩ := exists_uniformBlockPaddedGeneralWindowBaseBalancedVerifierAlphaUniformL
  refine ⟨α, hα, ?_⟩
  intro rep hrep F _ _ _ _ Y _ _ inputN f n bundleBits
    lambda ε samplingDelta inputFarDelta rho basis hh4 hhf hGateCard direction hdirY
    hcard hcardEq hn hdim hlambda hsmall hlambdaBound hcardY hεpos hε100 hεα hFsize hbits
    hA hsampling0 hsampling1 hinput_lt hinput_le_one hparam hproof_param hτ hthreshold
  exact h L hL rep hrep F Y inputN f n bundleBits
    lambda ε samplingDelta inputFarDelta rho basis hh4 hhf hGateCard direction hdirY
    hcard hcardEq hn hdim hlambda hsmall hlambdaBound hcardY hεpos hε100 hεα hFsize hbits
    hA hsampling0 hsampling1 hinput_lt hinput_le_one hparam hproof_param hτ hthreshold

/-- **The balanced dummy-free threshold from the unbalanced one at `γ/2`.**

For `0 < γ < 1/2`, `0 < δ` and `L ≥ ⌈4/(γδ)⌉`: if `(1 - (γ/2)/3)² δ` is at most the unbalanced
threshold `bundledPhysicalGeneralWindowBaseRobustThreshold`, then `(1 - γ/3)² δ` is at most the
balanced one.  This is `balancedThreshold_ge_of_halved`, which holds for any unbalanced threshold;
the analogue of `generalWindowBalancedThreshold_ge_of_halved`. -/
theorem generalWindowBaseBalancedThreshold_ge_of_halved
    (rep slotUpper nodeCount bundleBits inputN n L : ℕ)
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {ε samplingDelta δ γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hδ0 : 0 < δ)
    (hL : ⌈4 / (γ * δ)⌉₊ ≤ L)
    (hthr : (1 - (γ / 2) / 3) ^ 2 * δ ≤
      bundledPhysicalGeneralWindowBaseRobustThreshold rep slotUpper nodeCount bundleBits inputN n
        F ε samplingDelta δ) :
    (1 - γ / 3) ^ 2 * δ ≤
      bundledPhysicalGeneralWindowBaseBalancedRobustThreshold rep slotUpper nodeCount bundleBits
        inputN n L F ε samplingDelta δ := by
  rw [bundledPhysicalGeneralWindowBaseBalancedRobustThreshold_eq]
  exact balancedThreshold_ge_of_halved hγ0 hγ1 hδ0 hL hthr

end

end
end PCP.BGHSV04
