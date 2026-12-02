import PCP.BGHSV04.General.Window.Uniform
import PCP.BGHSV04.Fanout.BlockPadding
import PCP.BGHSV04.General.Window.PadPCPP

/-!
# The block-height divisibility, and the padded circuit that provides it

The general-`m` window verifier is first stated at the padded Circuit Value instance of the `m = 1`
construction, `inputPaddedTranslatedCircuit X.2.1 X.1.2`, whose route dimension is exactly
`uniformRouteDimension inputN` (`inputPaddedTranslatedCircuit_routeDimension_eq`).  Its block
hypothesis

`hmh : (n + 1) · h = RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)`

therefore demands `m ∣ uniformRouteDimension inputN` at ambient dimension `m = n + 1`.

This divisibility fails in general: `not_dvd_uniformRouteDimension` shows that for every `m ≥ 2`
there is a circuit size at which it fails.  The route dimension is a function of the size parameter
alone (no choice of instance `X` changes it), so the hypothesis cannot be met by padding to the
`m = 1` target.

The circuit is padded further instead: `PCP.BGHSV04.Fanout.BlockPadding` pads to
`blockedRouteDimension m n = m · blockHeight m n`, the least multiple of `m` that is at least
`uniformRouteDimension n`, and `blockPaddedTranslatedCircuit_blockFactorization` gives `hmh` by
construction, for every `m` and every instance.

**The cost is a factor below `2^m` in the node count, which the query bound already allows.**
`blockPaddedNodeCount_lt`: the padded expanded-node count `2 ^ blockedRouteDimension m n` is
`< 2^m · (5 · (3n + 19))`.  So the figure `5 · (3n + 19)` in the query clause of
`PCP.BGHSV04.MainConstruct.General` does not change: the inflation is absorbed by the factor `2^m`
that clause already has (the same `2^m` that `pow_blockHeight_pow_lt` produces).  In particular the
inflation is constant for fixed `m` and does not grow with `n`.

The window verifier at `blockPaddedTranslatedCircuit` is
`exists_blockPaddedGeneralWindowNamedVerifier_of_routeDimension_eq`, and its circuit-uniform form is
`exists_uniformBlockPaddedGeneralWindowVerifier`.  The mechanism is
`PCP.BGHSV04.Fanout.PaddedInstance`: `inputPaddedTranslatedCircuit C hk` and
`blockPaddedTranslatedCircuit m C hk` are the same construction `padTranslatedCircuit C hk p` at
two pad counts `p ≥ 17`, so the window verifier is stated over `p` once and instantiated twice.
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

/-! ### 1. The divisibility fails -/

/-- A ceiling logarithm pinned between two consecutive powers. -/
theorem clog_two_eq_of_bounds {N d : ℕ} (hlow : 2 ^ (d - 1) < N) (hhigh : N ≤ 2 ^ d)
    (hd : 0 < d) : Nat.clog 2 N = d := by
  have h1 : Nat.clog 2 N ≤ d := (Nat.clog_le_iff_le_pow (by norm_num)).2 hhigh
  have h2 : d - 1 < Nat.clog 2 N := (Nat.lt_clog_iff_pow_lt (by norm_num)).2 hlow
  omega

theorem uniformRouteDimension_one : uniformRouteDimension 1 = 7 := by
  have : (5 * (3 * 1 + 19)) = 110 := by norm_num
  rw [uniformRouteDimension, this]
  exact clog_two_eq_of_bounds (by norm_num) (by norm_num) (by norm_num)

theorem uniformRouteDimension_hundred : uniformRouteDimension 100 = 11 := by
  have : (5 * (3 * 100 + 19)) = 1595 := by norm_num
  rw [uniformRouteDimension, this]
  exact clog_two_eq_of_bounds (by norm_num) (by norm_num) (by norm_num)

/-- **The block-height divisibility fails at the `m = 1` padding target.**

For every ambient dimension `m ≥ 2` there is a positive circuit size `n` with
`¬ m ∣ uniformRouteDimension n`, so the window verifier's `hmh` cannot be met at the `m = 1`
padding target.  (`uniformRouteDimension 1 = 7` and `uniformRouteDimension 100 = 11`; no `m ≥ 2`
divides both.) -/
theorem not_dvd_uniformRouteDimension {m : ℕ} (hm : 2 ≤ m) :
    ∃ n : ℕ, 0 < n ∧ ¬ m ∣ uniformRouteDimension n := by
  by_cases h7 : m ∣ uniformRouteDimension 1
  · refine ⟨100, by norm_num, ?_⟩
    rw [uniformRouteDimension_one] at h7
    have hle : m ≤ 7 := Nat.le_of_dvd (by norm_num) h7
    have hm7 : m = 7 := by
      interval_cases m <;> omega
    rw [uniformRouteDimension_hundred, hm7]
    omega
  · exact ⟨1, by norm_num, h7⟩

/-! ### 2. The padded circuit, and what it costs -/

/-- **The cost of padding the route dimension up to a multiple of `m`.**

The `m`-divisibly padded instance has `2 ^ blockedRouteDimension m n` expanded nodes, and that is
below `2^m · (5 · (3n + 19))`: a factor less than `2^m` above the node count `5 · (3n + 19)` of the
`m = 1` construction, constant for fixed `m` and independent of `n`.

This is the same `2^m` that `pow_blockHeight_pow_lt` contributes, so the query clause of
`exists_generalMainConstruct` is unchanged by the padding. -/
theorem blockPaddedNodeCount_lt {m : ℕ} (hm : 0 < m) (n : ℕ) :
    2 ^ blockedRouteDimension m n < 2 ^ m * (5 * (3 * n + 19)) := by
  have hmono : 2 ^ blockedRouteDimension m n ≤ 2 ^ (uniformRouteDimension n + (m - 1)) :=
    Nat.pow_le_pow_right (by norm_num) (by have := blockedRouteDimension_lt hm n; omega)
  have hsplit : 2 ^ (uniformRouteDimension n + (m - 1)) =
      2 ^ m * 2 ^ (uniformRouteDimension n - 1) := by
    rw [← pow_add]
    congr 1
    have := uniformRouteDimension_pos n
    omega
  have hclog : 2 ^ (uniformRouteDimension n - 1) < 5 * (3 * n + 19) :=
    pow_pred_uniformRouteDimension_lt n
  calc 2 ^ blockedRouteDimension m n ≤ 2 ^ (uniformRouteDimension n + (m - 1)) := hmono
    _ = 2 ^ m * 2 ^ (uniformRouteDimension n - 1) := hsplit
    _ < 2 ^ m * (5 * (3 * n + 19)) := by
        have : 0 < 2 ^ m := Nat.two_pow_pos m
        gcongr

/-- The window verifier's `hmh`, `(n + 1) · blockHeight (n + 1) inputN = RouteDimension (…)`,
holds for the `m`-divisibly padded circuit for every `(n, X)`; `not_dvd_uniformRouteDimension`
shows it fails in general at the `m = 1` padding target. -/
theorem blockPaddedTranslatedCircuit_hmh {inputN : ℕ} (n : ℕ) (X : CircuitValueInput inputN) :
    (n + 1) * blockHeight (n + 1) inputN =
      RouteDimension (blockPaddedTranslatedCircuit (n + 1) X.2.1 X.1.2) :=
  blockPaddedTranslatedCircuit_blockFactorization (n + 1) (Nat.succ_pos n) X

/-! ### 3. The window verifier at the `m`-divisibly padded instance -/

set_option linter.unusedVariables.analyzeTactics true in
set_option maxHeartbeats 4000000 in
/-- **The general-`m` window verifier at the `m`-divisibly padded instance.**

No divisibility hypothesis appears, because the block height is `blockHeight (n + 1) inputN` and
the route dimension is a multiple of `n + 1` by construction (`blockPaddedTranslatedCircuit_hmh`).

This is `exists_generalWindowNamedVerifier_of_routeDimension_eq`
(`PCP.BGHSV04.General.Window.Uniform`) with `inputPaddedTranslatedCircuit X.2.1 X.1.2` replaced
throughout by `blockPaddedTranslatedCircuit (n + 1) X.2.1 X.1.2`.  The replacement is possible
because the two circuits are the same construction at two pad counts (`padTranslatedCircuit`,
`PCP.BGHSV04.Fanout.PaddedInstance`) and the window verifier is stated over that pad count, in
`exists_padGeneralWindow_weightedBinaryPCPPVerifierRep`. -/
theorem exists_blockPaddedGeneralWindowNamedVerifier_of_routeDimension_eq
    (rep : ℕ) (_hrep : 0 < rep) :
    ∃ α : ℝ, 0 < α ∧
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
        (_hthreshold : rho ≤ bundledPhysicalGeneralWindowWeightedRobustThreshold rep
          (generalSamplingSlotUpper inputN n F samplingDelta) inputRepeat proofRepeat
          (Fintype.card (Fin (blockHeight (n + 1) inputN) → ZMod 2)) bundleBits inputN n F ε
          samplingDelta inputFarDelta),
        ∃ V : PCPPVerifier Unit inputN
            (binaryProofLength bundleBits (bundledProofLength F (n + 1))) 1
            (binaryQueryCount bundleBits
              (weightedQueryCount
                (factorialQueryCount
                  (bundledPhysicalGeneralFullQueryCountRep rep F
                    (Fintype.card (Fin (blockHeight (n + 1) inputN) → ZMod 2))))
                inputRepeat proofRepeat))
            (GeneralTestRandom F Y (5 * B) n
              (Fintype.card (Fin (blockHeight (n + 1) inputN) → ZMod 2))
              (nonzeroDirectionPivot (F := F) direction hdirY))
            (fun _ W => circuitValueLanguage inputN X W) inputFarDelta (1 - rho),
          V.RobustSoundness rho := by
  classical
  obtain ⟨α, hα, hV⟩ := exists_padGeneralWindow_weightedBinaryPCPPVerifierRep rep _hrep
  refine ⟨α, hα, ?_⟩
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

/-! ### 4. The circuit-uniform verifier at the padded circuit -/

set_option linter.unusedVariables.analyzeTactics true in
set_option maxHeartbeats 1000000 in
/-- **The general-`m` window verifier, uniform in the circuit and with no divisibility hypothesis.**

The form used by `exists_generalMainConstructCarrier`: a single PCP of proximity for
`circuitValueLanguage inputN` at ambient dimension `m = n + 1`, with no hypothesis relating `m` to
the route dimension, because the circuit has been padded to `blockedRouteDimension (n + 1) inputN`.

It is derived from `exists_blockPaddedGeneralWindowNamedVerifier_of_routeDimension_eq`:
`blockPaddedTranslatedCircuit_routeDimension_eq` makes the query positions independent of the
circuit, and `PCPPVerifier.ofPointwise` combines the family into one verifier. -/
theorem exists_uniformBlockPaddedGeneralWindowVerifier (rep : ℕ) (hrep : 0 < rep) :
    ∃ α : ℝ, 0 < α ∧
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
        (_hthreshold : rho ≤ bundledPhysicalGeneralWindowWeightedRobustThreshold rep
          (generalSamplingSlotUpper inputN n F samplingDelta) inputRepeat proofRepeat
          (Fintype.card (Fin (blockHeight (n + 1) inputN) → ZMod 2)) bundleBits inputN n F ε
          samplingDelta inputFarDelta),
        ∃ V : PCPPVerifier (CircuitValueInput inputN) inputN
            (binaryProofLength bundleBits (bundledProofLength F (n + 1))) 1
            (binaryQueryCount bundleBits
              (weightedQueryCount
                (factorialQueryCount
                  (bundledPhysicalGeneralFullQueryCountRep rep F
                    (Fintype.card (Fin (blockHeight (n + 1) inputN) → ZMod 2))))
                inputRepeat proofRepeat))
            (GeneralTestRandom F Y (5 * blockedRouteDimension (n + 1) inputN) n
              (Fintype.card (Fin (blockHeight (n + 1) inputN) → ZMod 2))
              (nonzeroDirectionPivot (F := F) direction hdirY))
            (circuitValueLanguage inputN) inputFarDelta (1 - rho),
          V.RobustSoundness rho := by
  classical
  obtain ⟨α, hα, hV⟩ := exists_blockPaddedGeneralWindowNamedVerifier_of_routeDimension_eq rep hrep
  refine ⟨α, hα, ?_⟩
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
  choose V hVsound using hall
  exact ⟨PCPPVerifier.ofPointwise V, PCPPVerifier.ofPointwise_robustSoundness V hVsound⟩

end

end
end PCP.BGHSV04
