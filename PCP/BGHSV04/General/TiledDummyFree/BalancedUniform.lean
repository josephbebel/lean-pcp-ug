import PCP.BGHSV04.General.TiledDummyFree.PadBalancedPCPP
import PCP.BGHSV04.General.RouteDivisibility
import PCP.BGHSV04.General.Window.BalancedArityCycle

/-!
# The balanced tiled dummy-free general-`m` verifier, uniform in the circuit

This file proves the general-`m` robust PCP of proximity for Circuit Value used for Theorem 3.1 of
Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan (*Robust PCPs of Proximity*), in the version that is
both tiled and dummy-free. Each modification fixes a different defect of the other versions:

* **Tiled** (compare `PCP.BGHSV04.General.TiledWindow.BalancedUniform`): the input queries are `w`
  positions tiled over the line's input slot, so the query slot type has the same size on every
  line, the repetition count `rep` does not occur, and the query count has no `m`-dependent
  exponent.
* **Dummy-free** (compare `PCP.BGHSV04.General.DummyFree.BalancedUniform`): in the §8.3 weighting
  the two oracle masses are capped separately, which forces `δ = O(γ²ε)`
  (`exists_delta_gamma_outside_window`); in the dummy-free verifier the masses are complementary, so
  `δ ≤ γ/c` suffices.

The verifier's query count is
`binaryQueryCount bundleBits (balancedQueryCount ((7|F| + h) + w) L)`, with no `rep` and no
`weightedQueryCount` factor. Its robustness threshold is
`bundledPhysicalGeneralBaseTiledBalancedRobustThreshold`, whose input and proof shares are
complementary.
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


/-! ### The verifier at the block-padded circuit -/

set_option maxHeartbeats 4000000 in
/-- **The general-`m` verifier at the block-padded circuit.**  There is a constant `α > 0` such
that for every `L > 0`, every width `w > 0`, and all parameters satisfying the listed numeric
conditions, every Circuit Value instance `X` whose block-padded circuit
`blockPaddedTranslatedCircuit (n + 1) X.2.1 X.1.2` has route dimension `B` has a PCP of proximity
verifier with proximity parameter `inputFarDelta`, robust soundness at `rho` and nonempty local
accepting sets, with query count
`binaryQueryCount bundleBits (balancedQueryCount ((7|F| + h) + w) L)`.

No divisibility hypothesis between `n + 1` and the route dimension is needed: the block height is
`blockHeight (n + 1) inputN` and the route dimension of the block-padded circuit is a multiple of
`n + 1` by construction (`blockPaddedTranslatedCircuit_hmh`). The proof instantiates
`exists_padGeneralBaseTiledBalanced_binaryPCPPVerifierAlphaUniformL`, which is stated for an
arbitrary pad count of `padTranslatedCircuit`. Compare
`exists_generalWindowNamedVerifier_of_routeDimension_eq`.

**Quantifier order.**  The statement is `∃ α, ∀ w, …`, not `∀ w, ∃ α, …`. The constant `α` comes
from the case split of Lemma 8.8
(`exists_blockedGeneral_binaryDistance_quantitative_constant`), which does not depend on the width,
and the parameter selection chooses `α`, then `ε`, then `|F|`, then `w`. -/
theorem exists_blockPaddedGeneralBaseTiledBalancedNamedVerifierAlphaUniformL_of_routeDimension_eq :
    ∃ α : ℝ, 0 < α ∧
      ∀ (L : ℕ), 0 < L →
      ∀ (w : ℕ), 0 < w →
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
        (Y : Type) [Fintype Y] [Nonempty Y]
        (inputN f n B bundleBits : ℕ)
        (lambda ε samplingDelta inputFarDelta rho loss : ℝ),
        (Module.Basis (Fin f) (ZMod 2) F) →
        (4 ≤ f) →
        (blockHeight (n + 1) inputN ≤ f) →
        ∀ (X : CircuitValueInput inputN),
        (RouteDimension (blockPaddedTranslatedCircuit (n + 1) X.2.1 X.1.2) = B) →
        (Fintype.card ConstantGateType ≤ Fintype.card F) →
        ∀ (direction : Y → (Fin (n + 1) → F)) (hdirY : ∀ y : Y, direction y ≠ 0),
        (Fintype.card (bundledProofAlphabet F (5 * B) (n + 1)) ≤ 2 ^ bundleBits) →
        (Fintype.card (bundledProofAlphabet F (5 * B) (n + 1)) = 2 ^ bundleBits) →
        (0 < inputN) →
        (((n : ℝ) + 1) ≤ α * (Fintype.card F : ℝ) / fieldBitSize F) →
        (0 ≤ lambda) →
        (finiteFieldSmallBias (F := F) direction lambda) →
        (lambda ≤ α / (((n : ℝ) + 1) * fieldBitSize F)) →
        ((Fintype.card Y : ℝ) ≤ (Fintype.card F : ℝ) ^ (n + 1)) →
        (0 < ε) →
        (ε ≤ 1 / 100) →
        (ε / 2 ^ 28 ≤ α) →
        (((generalWindowRootNumerator (n + 1) (blockHeight (n + 1) inputN) : ℕ) : ℝ) ≤
          ε * (Fintype.card F : ℝ)) →
        (2 ≤ 2 ^ bundleBits) →
        (0 < bundleBits) →
        (0 < samplingDelta) →
        (samplingDelta ≤ 1) →
        (samplingDelta < inputFarDelta) →
        (inputFarDelta ≤ 1) →
        (419904 * (1 / (Fintype.card F : ℝ) + lambda) /
          (samplingDelta ^ 2 *
            ((inputN : ℝ) / (Fintype.card F : ℝ) ^ (n + 1))) ≤ samplingDelta / 12) →
        ((1 / (Fintype.card F : ℝ) + lambda) * (1 / 4 : ℝ) /
          (1 / 12 : ℝ) ^ (2 : ℕ) ≤ samplingDelta / 12) →
        (generalSamplingSlotUpper inputN n F samplingDelta ≤ w) →
        ((((generalSamplingSlotUpper inputN n F samplingDelta : ℕ) : ℝ) / (w : ℝ)) ≤ loss) →
        (0 ≤ inputFarDelta - samplingDelta / 324 - loss) →
        (rho ≤ bundledPhysicalGeneralBaseTiledBalancedRobustThreshold w
          (Fintype.card (Fin (blockHeight (n + 1) inputN) → ZMod 2)) bundleBits L F ε
          samplingDelta inputFarDelta loss) →
        ∃ V : PCPPVerifier Unit inputN
            (binaryProofLength bundleBits (bundledProofLength F (n + 1))) 1
            (binaryQueryCount bundleBits
              (balancedQueryCount
                (bundledPhysicalGeneralFullQueryCountTiled w F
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
                    (bundledPhysicalGeneralFullQueryCountTiled w F
                      (Fintype.card (Fin (blockHeight (n + 1) inputN) → ZMod 2))) L)) →
                Fin (2 ^ 1) | V.toQueryVerifier.acceptLocal x R w} := by
  classical
  obtain ⟨α, hα, hVall⟩ := exists_padGeneralBaseTiledBalanced_binaryPCPPVerifierAlphaUniformL
  refine ⟨α, hα, ?_⟩
  intro L hL w _hwpos
  have hV := hVall L hL w _hwpos
  intro F _ _ _ _ Y _ _ inputN f n B bundleBits
    lambda ε samplingDelta inputFarDelta rho loss basis hh4 hhf X hBeq hGateCard direction
    hdirY hcard hcardEq hn hdim hlambda hsmall hlambdaBound hcardY hεpos hε100 hεα hFsize hbits
    hA hsampling0 hsampling1 hinput_lt hinput_le_one hparam hproof_param
    hslotw hlossbound hτ hthreshold
  subst hBeq
  have hFpos : (0 : ℝ) < (Fintype.card F : ℝ) := by
    have : 0 < Fintype.card F := Fintype.card_pos
    exact_mod_cast this
  have hhh : 0 < blockHeight (n + 1) inputN := blockHeight_pos (Nat.succ_pos n) inputN
  have hnat := generalWindow_card_ge (F := F) (m := n + 1)
    (h := blockHeight (n + 1) inputN) hε100 hFsize
  have hresult := hV F Y inputN f n (blockHeight (n + 1) inputN)
    (generalWindowAssignmentDegree (n + 1) (blockHeight (n + 1) inputN))
    (generalWindowConstraintDegree (n + 1) (blockHeight (n + 1) inputN))
    (generalWindowGateDegree (n + 1) (blockHeight (n + 1) inputN)) generalWindowPsiDegree
    (generalWindowDegreeBound (n + 1) (blockHeight (n + 1) inputN)) bundleBits
    lambda ε samplingDelta inputFarDelta rho loss basis hh4 hhf hhh X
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
    hparam hproof_param hslotw hlossbound hτ (generalWindow_hassignment (n + 1) _)
    (fun _i j b => generalWindow_hconstraint (n + 1) _ (by omega) b)
    (generalWindow_hdegree (n + 1) _) hthreshold
  obtain ⟨V, hrobust, hnonempty, _hidentity⟩ := hresult
  exact ⟨V, hrobust, hnonempty⟩

/-! ### The circuit-uniform verifier -/

set_option maxHeartbeats 1000000 in
/-- **The general-`m` verifier, uniform in the circuit.**  There is `α > 0` such that for every
`L > 0`, `w > 0` and parameters satisfying the numeric conditions there is a single PCP of
proximity verifier for `circuitValueLanguage inputN` at ambient dimension `m = n + 1`, robustly
sound at `rho`, with nonempty local accepting sets. There is no hypothesis relating `m` to the route
dimension, because the route is padded to `blockedRouteDimension (n + 1) inputN`.

The proof applies
`exists_blockPaddedGeneralBaseTiledBalancedNamedVerifierAlphaUniformL_of_routeDimension_eq` to
every instance `X`, using `blockPaddedTranslatedCircuit_routeDimension_eq`, and glues the family
with `PCPPVerifier.ofPointwise`. -/
theorem exists_uniformBlockPaddedGeneralBaseTiledBalancedVerifierAlphaUniformL :
    ∃ α : ℝ, 0 < α ∧
      ∀ (L : ℕ), 0 < L →
      ∀ (w : ℕ), 0 < w →
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
        (Y : Type) [Fintype Y] [Nonempty Y]
        (inputN f n bundleBits : ℕ)
        (lambda ε samplingDelta inputFarDelta rho loss : ℝ),
        (Module.Basis (Fin f) (ZMod 2) F) →
        (4 ≤ f) →
        (blockHeight (n + 1) inputN ≤ f) →
        (Fintype.card ConstantGateType ≤ Fintype.card F) →
        ∀ (direction : Y → (Fin (n + 1) → F)) (hdirY : ∀ y : Y, direction y ≠ 0),
        (Fintype.card (bundledProofAlphabet F
          (5 * blockedRouteDimension (n + 1) inputN) (n + 1)) ≤ 2 ^ bundleBits) →
        (Fintype.card (bundledProofAlphabet F
          (5 * blockedRouteDimension (n + 1) inputN) (n + 1)) = 2 ^ bundleBits) →
        (0 < inputN) →
        (((n : ℝ) + 1) ≤ α * (Fintype.card F : ℝ) / fieldBitSize F) →
        (0 ≤ lambda) →
        (finiteFieldSmallBias (F := F) direction lambda) →
        (lambda ≤ α / (((n : ℝ) + 1) * fieldBitSize F)) →
        ((Fintype.card Y : ℝ) ≤ (Fintype.card F : ℝ) ^ (n + 1)) →
        (0 < ε) →
        (ε ≤ 1 / 100) →
        (ε / 2 ^ 28 ≤ α) →
        (((generalWindowRootNumerator (n + 1) (blockHeight (n + 1) inputN) : ℕ) : ℝ) ≤
          ε * (Fintype.card F : ℝ)) →
        (2 ≤ 2 ^ bundleBits) →
        (0 < bundleBits) →
        (0 < samplingDelta) →
        (samplingDelta ≤ 1) →
        (samplingDelta < inputFarDelta) →
        (inputFarDelta ≤ 1) →
        (419904 * (1 / (Fintype.card F : ℝ) + lambda) /
          (samplingDelta ^ 2 *
            ((inputN : ℝ) / (Fintype.card F : ℝ) ^ (n + 1))) ≤ samplingDelta / 12) →
        ((1 / (Fintype.card F : ℝ) + lambda) * (1 / 4 : ℝ) /
          (1 / 12 : ℝ) ^ (2 : ℕ) ≤ samplingDelta / 12) →
        (generalSamplingSlotUpper inputN n F samplingDelta ≤ w) →
        ((((generalSamplingSlotUpper inputN n F samplingDelta : ℕ) : ℝ) / (w : ℝ)) ≤ loss) →
        (0 ≤ inputFarDelta - samplingDelta / 324 - loss) →
        (rho ≤ bundledPhysicalGeneralBaseTiledBalancedRobustThreshold w
          (Fintype.card (Fin (blockHeight (n + 1) inputN) → ZMod 2)) bundleBits L F ε
          samplingDelta inputFarDelta loss) →
        ∃ V : PCPPVerifier (CircuitValueInput inputN) inputN
            (binaryProofLength bundleBits (bundledProofLength F (n + 1))) 1
            (binaryQueryCount bundleBits
              (balancedQueryCount
                (bundledPhysicalGeneralFullQueryCountTiled w F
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
                    (bundledPhysicalGeneralFullQueryCountTiled w F
                      (Fintype.card (Fin (blockHeight (n + 1) inputN) → ZMod 2))) L)) →
                Fin (2 ^ 1) | V.toQueryVerifier.acceptLocal x R w} := by
  classical
  obtain ⟨α, hα, hVall⟩ :=
    exists_blockPaddedGeneralBaseTiledBalancedNamedVerifierAlphaUniformL_of_routeDimension_eq
  refine ⟨α, hα, ?_⟩
  intro L hL w hwpos
  have hV := hVall L hL w hwpos
  intro F _ _ _ _ Y _ _ inputN f n bundleBits
    lambda ε samplingDelta inputFarDelta rho loss basis hh4 hhf hGateCard direction hdirY
    hcard hcardEq hn hdim hlambda hsmall hlambdaBound hcardY hεpos hε100 hεα hFsize hbits
    hA hsampling0 hsampling1 hinput_lt hinput_le_one hparam hproof_param
    hslotw hlossbound hτ hthreshold
  have hall := fun X : CircuitValueInput inputN =>
    hV F Y inputN f n (blockedRouteDimension (n + 1) inputN) bundleBits
      lambda ε samplingDelta inputFarDelta rho loss basis hh4 hhf X
      (blockPaddedTranslatedCircuit_routeDimension_eq (n + 1) (Nat.succ_pos n) X)
      hGateCard direction hdirY hcard hcardEq hn hdim hlambda hsmall hlambdaBound hcardY
      hεpos hε100 hεα hFsize hbits hA hsampling0 hsampling1 hinput_lt
      hinput_le_one hparam hproof_param hslotw hlossbound hτ hthreshold
  choose V hVsound hVlocal using hall
  exact ⟨PCPPVerifier.ofPointwise V, PCPPVerifier.ofPointwise_robustSoundness V hVsound,
    fun x R => hVlocal x () R⟩


/-- The verifier of
`exists_blockPaddedGeneralBaseTiledBalancedNamedVerifierAlphaUniformL_of_routeDimension_eq` at a
fixed `L`: the same statement with `α` allowed to depend on `L`. -/
theorem exists_blockPaddedGeneralBaseTiledBalancedNamedVerifierAlpha_of_routeDimension_eq
    (L : ℕ) (hL : 0 < L) :
    ∃ α : ℝ, 0 < α ∧
      ∀ (w : ℕ), 0 < w →
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
        (Y : Type) [Fintype Y] [Nonempty Y]
        (inputN f n B bundleBits : ℕ)
        (lambda ε samplingDelta inputFarDelta rho loss : ℝ),
        (Module.Basis (Fin f) (ZMod 2) F) →
        (4 ≤ f) →
        (blockHeight (n + 1) inputN ≤ f) →
        ∀ (X : CircuitValueInput inputN),
        (RouteDimension (blockPaddedTranslatedCircuit (n + 1) X.2.1 X.1.2) = B) →
        (Fintype.card ConstantGateType ≤ Fintype.card F) →
        ∀ (direction : Y → (Fin (n + 1) → F)) (hdirY : ∀ y : Y, direction y ≠ 0),
        (Fintype.card (bundledProofAlphabet F (5 * B) (n + 1)) ≤ 2 ^ bundleBits) →
        (Fintype.card (bundledProofAlphabet F (5 * B) (n + 1)) = 2 ^ bundleBits) →
        (0 < inputN) →
        (((n : ℝ) + 1) ≤ α * (Fintype.card F : ℝ) / fieldBitSize F) →
        (0 ≤ lambda) →
        (finiteFieldSmallBias (F := F) direction lambda) →
        (lambda ≤ α / (((n : ℝ) + 1) * fieldBitSize F)) →
        ((Fintype.card Y : ℝ) ≤ (Fintype.card F : ℝ) ^ (n + 1)) →
        (0 < ε) →
        (ε ≤ 1 / 100) →
        (ε / 2 ^ 28 ≤ α) →
        (((generalWindowRootNumerator (n + 1) (blockHeight (n + 1) inputN) : ℕ) : ℝ) ≤
          ε * (Fintype.card F : ℝ)) →
        (2 ≤ 2 ^ bundleBits) →
        (0 < bundleBits) →
        (0 < samplingDelta) →
        (samplingDelta ≤ 1) →
        (samplingDelta < inputFarDelta) →
        (inputFarDelta ≤ 1) →
        (419904 * (1 / (Fintype.card F : ℝ) + lambda) /
          (samplingDelta ^ 2 *
            ((inputN : ℝ) / (Fintype.card F : ℝ) ^ (n + 1))) ≤ samplingDelta / 12) →
        ((1 / (Fintype.card F : ℝ) + lambda) * (1 / 4 : ℝ) /
          (1 / 12 : ℝ) ^ (2 : ℕ) ≤ samplingDelta / 12) →
        (generalSamplingSlotUpper inputN n F samplingDelta ≤ w) →
        ((((generalSamplingSlotUpper inputN n F samplingDelta : ℕ) : ℝ) / (w : ℝ)) ≤ loss) →
        (0 ≤ inputFarDelta - samplingDelta / 324 - loss) →
        (rho ≤ bundledPhysicalGeneralBaseTiledBalancedRobustThreshold w
          (Fintype.card (Fin (blockHeight (n + 1) inputN) → ZMod 2)) bundleBits L F ε
          samplingDelta inputFarDelta loss) →
        ∃ V : PCPPVerifier Unit inputN
            (binaryProofLength bundleBits (bundledProofLength F (n + 1))) 1
            (binaryQueryCount bundleBits
              (balancedQueryCount
                (bundledPhysicalGeneralFullQueryCountTiled w F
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
                    (bundledPhysicalGeneralFullQueryCountTiled w F
                      (Fintype.card (Fin (blockHeight (n + 1) inputN) → ZMod 2))) L)) →
                Fin (2 ^ 1) | V.toQueryVerifier.acceptLocal x R w} := by
  obtain ⟨α, hα, h⟩ :=
    exists_blockPaddedGeneralBaseTiledBalancedNamedVerifierAlphaUniformL_of_routeDimension_eq
  exact ⟨α, hα, h L hL⟩

/-- The verifier of `exists_uniformBlockPaddedGeneralBaseTiledBalancedVerifierAlphaUniformL` at a
fixed `L`: the same statement with `α` allowed to depend on `L`. -/
theorem exists_uniformBlockPaddedGeneralBaseTiledBalancedVerifierAlpha
    (L : ℕ) (hL : 0 < L) :
    ∃ α : ℝ, 0 < α ∧
      ∀ (w : ℕ), 0 < w →
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
        (Y : Type) [Fintype Y] [Nonempty Y]
        (inputN f n bundleBits : ℕ)
        (lambda ε samplingDelta inputFarDelta rho loss : ℝ),
        (Module.Basis (Fin f) (ZMod 2) F) →
        (4 ≤ f) →
        (blockHeight (n + 1) inputN ≤ f) →
        (Fintype.card ConstantGateType ≤ Fintype.card F) →
        ∀ (direction : Y → (Fin (n + 1) → F)) (hdirY : ∀ y : Y, direction y ≠ 0),
        (Fintype.card (bundledProofAlphabet F
          (5 * blockedRouteDimension (n + 1) inputN) (n + 1)) ≤ 2 ^ bundleBits) →
        (Fintype.card (bundledProofAlphabet F
          (5 * blockedRouteDimension (n + 1) inputN) (n + 1)) = 2 ^ bundleBits) →
        (0 < inputN) →
        (((n : ℝ) + 1) ≤ α * (Fintype.card F : ℝ) / fieldBitSize F) →
        (0 ≤ lambda) →
        (finiteFieldSmallBias (F := F) direction lambda) →
        (lambda ≤ α / (((n : ℝ) + 1) * fieldBitSize F)) →
        ((Fintype.card Y : ℝ) ≤ (Fintype.card F : ℝ) ^ (n + 1)) →
        (0 < ε) →
        (ε ≤ 1 / 100) →
        (ε / 2 ^ 28 ≤ α) →
        (((generalWindowRootNumerator (n + 1) (blockHeight (n + 1) inputN) : ℕ) : ℝ) ≤
          ε * (Fintype.card F : ℝ)) →
        (2 ≤ 2 ^ bundleBits) →
        (0 < bundleBits) →
        (0 < samplingDelta) →
        (samplingDelta ≤ 1) →
        (samplingDelta < inputFarDelta) →
        (inputFarDelta ≤ 1) →
        (419904 * (1 / (Fintype.card F : ℝ) + lambda) /
          (samplingDelta ^ 2 *
            ((inputN : ℝ) / (Fintype.card F : ℝ) ^ (n + 1))) ≤ samplingDelta / 12) →
        ((1 / (Fintype.card F : ℝ) + lambda) * (1 / 4 : ℝ) /
          (1 / 12 : ℝ) ^ (2 : ℕ) ≤ samplingDelta / 12) →
        (generalSamplingSlotUpper inputN n F samplingDelta ≤ w) →
        ((((generalSamplingSlotUpper inputN n F samplingDelta : ℕ) : ℝ) / (w : ℝ)) ≤ loss) →
        (0 ≤ inputFarDelta - samplingDelta / 324 - loss) →
        (rho ≤ bundledPhysicalGeneralBaseTiledBalancedRobustThreshold w
          (Fintype.card (Fin (blockHeight (n + 1) inputN) → ZMod 2)) bundleBits L F ε
          samplingDelta inputFarDelta loss) →
        ∃ V : PCPPVerifier (CircuitValueInput inputN) inputN
            (binaryProofLength bundleBits (bundledProofLength F (n + 1))) 1
            (binaryQueryCount bundleBits
              (balancedQueryCount
                (bundledPhysicalGeneralFullQueryCountTiled w F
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
                    (bundledPhysicalGeneralFullQueryCountTiled w F
                      (Fintype.card (Fin (blockHeight (n + 1) inputN) → ZMod 2))) L)) →
                Fin (2 ^ 1) | V.toQueryVerifier.acceptLocal x R w} := by
  obtain ⟨α, hα, h⟩ := exists_uniformBlockPaddedGeneralBaseTiledBalancedVerifierAlphaUniformL
  exact ⟨α, hα, h L hL⟩

/-- **The balanced threshold from the unbalanced one at `γ/2`.**  If `0 < γ < 1/2`, `0 < δ`,
`L ≥ ⌈4/(γδ)⌉` and the unbalanced tiled threshold is at least `(1 - (γ/2)/3)²·δ`, then the
balanced tiled threshold is at least `(1 - γ/3)²·δ`: the `1 / L` loss is paid from the slack of
halving `γ`, by `balancedThreshold_ge_of_halved`. Compare
`generalWindowBaseBalancedThreshold_ge_of_halved`. -/
theorem generalBaseTiledBalancedThreshold_ge_of_halved
    (w nodeCount bundleBits L : ℕ)
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {ε samplingDelta δ γ loss : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hδ0 : 0 < δ)
    (hL : ⌈4 / (γ * δ)⌉₊ ≤ L)
    (hthr : (1 - (γ / 2) / 3) ^ 2 * δ ≤
      bundledPhysicalGeneralBaseTiledRobustThreshold w nodeCount bundleBits F ε samplingDelta δ
        loss) :
    (1 - γ / 3) ^ 2 * δ ≤
      bundledPhysicalGeneralBaseTiledBalancedRobustThreshold w nodeCount bundleBits L F ε
        samplingDelta δ loss := by
  rw [bundledPhysicalGeneralBaseTiledBalancedRobustThreshold_eq]
  exact balancedThreshold_ge_of_halved hγ0 hγ1 hδ0 hL hthr

end

end
end PCP.BGHSV04
