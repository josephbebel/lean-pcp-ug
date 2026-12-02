import PCP.BGHSV04.General.TiledWindow.PadPCPP
import PCP.BGHSV04.General.Balanced.RobustnessTiled
import PCP.BGHSV04.General.Balanced.PadCompletenessTiled
import PCP.BGHSV04.General.Balanced.NonemptyTiled

/-!
# The balanced tiled general-`m` PCPP verifier at an arbitrary pad count

This file proves `exists_padGeneralTiledBalanced_weightedBinaryPCPPVerifierAlphaUniformL`, the
balanced binary PCPP verifier of the tiled general-`m` construction (Main Construct, Theorem 3.1 of
Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan, *Robust PCPs of Proximity, Shorter PCPs and
Applications to Coding*), for a circuit padded by an arbitrary pad count. It is the tiled analogue
of `PCP.BGHSV04.General.Window.PadBalancedPCPP`. Before the binary encoding, the query count is
`balancedQueryCount ((7|F| + h) + w) L = ((7|F| + h) + w) · L`, which involves neither `rep` nor
the sampled line, so no factor `m^{Θ(m)}` appears.

Completeness is that of the tiled verifier with the factorial query count, transported by
`padCanonical_bundledPhysicalGeneralBalanced_canonical_completenessTiled`; soundness is its
averaged bound, less the `1 / L` of `generalBalancedTiled_avg_sub_le_of_avg_le`.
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

/-- The robustness threshold of the balanced tiled general-`m` verifier:
`bundledPhysicalGeneralTiledWeightedRobustThreshold` minus `1 / L`. -/
def bundledPhysicalGeneralTiledBalancedWeightedRobustThreshold
    (w inputRepeat proofRepeat nodeCount bundleBits L : ℕ)
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (ε samplingDelta inputFarDelta tilingLoss : ℝ) : ℝ :=
  bundledPhysicalGeneralTiledWeightedRobustThreshold w inputRepeat proofRepeat nodeCount
      bundleBits F ε samplingDelta inputFarDelta tilingLoss -
    1 / (L : ℝ)

theorem bundledPhysicalGeneralTiledBalancedWeightedRobustThreshold_eq
    (w inputRepeat proofRepeat nodeCount bundleBits L : ℕ)
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (ε samplingDelta inputFarDelta tilingLoss : ℝ) :
    bundledPhysicalGeneralTiledBalancedWeightedRobustThreshold w inputRepeat proofRepeat nodeCount
        bundleBits L F ε samplingDelta inputFarDelta tilingLoss =
      bundledPhysicalGeneralTiledWeightedRobustThreshold w inputRepeat proofRepeat nodeCount
          bundleBits F ε samplingDelta inputFarDelta tilingLoss -
        1 / (L : ℝ) := rfl

/-- The balanced tiled threshold is at most the tiled threshold, since `1 / L ≥ 0`. -/
theorem bundledPhysicalGeneralTiledBalancedWeightedRobustThreshold_le
    (w inputRepeat proofRepeat nodeCount bundleBits L : ℕ)
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (ε samplingDelta inputFarDelta tilingLoss : ℝ) :
    bundledPhysicalGeneralTiledBalancedWeightedRobustThreshold w inputRepeat proofRepeat nodeCount
        bundleBits L F ε samplingDelta inputFarDelta tilingLoss ≤
      bundledPhysicalGeneralTiledWeightedRobustThreshold w inputRepeat proofRepeat nodeCount
        bundleBits F ε samplingDelta inputFarDelta tilingLoss := by
  rw [bundledPhysicalGeneralTiledBalancedWeightedRobustThreshold_eq]
  have : (0 : ℝ) ≤ 1 / (L : ℝ) := by positivity
  linarith

set_option linter.unusedVariables.analyzeTactics true in
set_option maxHeartbeats 60000000 in
/-- **The balanced binary PCPP verifier of the tiled construction.** There is `α > 0` such that for
every arity width `L > 0`, tiling width `w > 0` and pad count, under the listed parameter
conditions, if `rho` is at most the balanced tiled threshold (the tiled threshold minus `1 / L`),
there is a binary PCPP verifier for the padded circuit at proximity `inputFarDelta` with robust
soundness `rho` and satisfiable local tests, whose query count is
`binaryQueryCount bundleBits (weightedQueryCount (balancedQueryCount M L) …)` with
`balancedQueryCount M L = M · L`.

This is `exists_padGeneralTiled_weightedBinaryPCPPVerifierAlpha` with the polynomial query count
`M · L` in place of the factorial one. Completeness is transported by
`padCanonical_bundledPhysicalGeneralBalanced_canonical_completenessTiled`; soundness is the
averaged bound of the factorial verifier, less the `1 / L` of
`generalBalancedTiled_avg_sub_le_of_avg_le`. Together with
`generalWindowTiledPackagedQueryCount_pow_lt_of_le` (`PCP.BGHSV04.General.TiledWindow.QueryCount`)
this gives the query count `n^{1/m}·poly(log n, 1/δ)` of Theorem 3.1, which the factorial query
count does not (`generalWindowBinaryQueryCount_ge_factorial`).

**Quantifier order.** Both `L` and the tiling width `w` are quantified inside `∃ α`. The constant
`α` of the low-degree test analysis of Ben-Sasson–Sudan–Vadhan–Wigderson comes from
`exists_padGeneralTiled_soundness_constantAlpha`, which does not depend on `L` or `w`, and the
parameter selection fixes the universal constant (hence `α`) before `γ` and `δ`, while both the
arity width and the tiling width grow like `1/(γ·δ)`. This requires the order `∃ α, ∀ L`. -/
theorem exists_padGeneralTiledBalanced_weightedBinaryPCPPVerifierAlphaUniformL :
    ∃ α : ℝ, 0 < α ∧
      ∀ (L : ℕ), 0 < L →
      ∀ (w : ℕ), 0 < w →
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
        (Y : Type) [Fintype Y] [Nonempty Y]
        (inputN f n h dA dP gateDegree psiDegree degreeBound bundleBits
          inputRepeat proofRepeat : ℕ)
        (lambda ε samplingDelta inputFarDelta rho loss : ℝ)
        (basis : Module.Basis (Fin f) (ZMod 2) F)
        (hh4 : 4 ≤ f) (hhf : h ≤ f) (hhh : 0 < h)
        {padCount : ℕ} [Fact (17 ≤ padCount)]
        (X : CircuitValueInput inputN)
        (hmh : (n + 1) * h =
          RouteDimension (padTranslatedCircuitOf X padCount))
        (hGateCard : Fintype.card ConstantGateType ≤ Fintype.card F)
        (direction : Y → (Fin (n + 1) → F))
        (hdirY : ∀ y : Y, direction y ≠ 0)
        (assignment : Fin (5 * RouteDimension
          (padTranslatedCircuitOf X padCount)) → (Fin (n + 1) → F) → F)
        (constraint : Fin (5 * RouteDimension
          (padTranslatedCircuitOf X padCount)) →
            Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
        (hcard : Fintype.card (bundledProofAlphabet F
          (5 * RouteDimension (padTranslatedCircuitOf X padCount)) (n + 1)) ≤
            2 ^ bundleBits)
        (hcardEq : Fintype.card (bundledProofAlphabet F
          (5 * RouteDimension (padTranslatedCircuitOf X padCount)) (n + 1)) =
            2 ^ bundleBits)
        (hn : 0 < inputN)
        (hdA : 5 * dA ≤ Fintype.card F)
        (hdP : 5 * dP ≤ Fintype.card F)
        (hdim : ((n : ℝ) + 1) ≤ α * (Fintype.card F : ℝ) / fieldBitSize F)
        (hlambda : 0 ≤ lambda)
        (hsmall : finiteFieldSmallBias (F := F) direction lambda)
        (hlambdaBound : lambda ≤ α / (((n : ℝ) + 1) * fieldBitSize F))
        (hcardY : (Fintype.card Y : ℝ) ≤ (Fintype.card F : ℝ) ^ (n + 1))
        (hεpos : 0 < ε)
        (hεα : ε / 2 ^ 28 ≤ α)
        (hgate : ∀ j,
          (structuredGateInterpolants basis hhf (canonicalConstantGateNodesOf hGateCard)
            (canonicalConstantGateTableBlocked
              (padTranslatedCircuitOf X padCount) hmh
              (padTranslatedCircuitOf_routeDimension_ge_five X padCount)) j).totalDegree ≤ gateDegree)
        (hpsi : (gateRuleInterpolate (canonicalConstantGateNodesOf hGateCard)
          (fun v : Fin 4 → ZMod 2 =>
            structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0)
          (constantGateRule (F := F))).totalDegree ≤ psiDegree)
        (hresDegree₀ : max ((n + 1) * dP)
          (Fintype.card (Fin 4 → ZMod 2) * ((n + 1) * dA)) ≤ degreeBound)
        (hresDegree₁ : max ((n + 1) * dP)
          (psiDegree * max gateDegree ((n + 1) * dA)) ≤ degreeBound)
        (hrootZero : ((((n + 1) * dP + Fintype.card (Fin h → ZMod 2) : ℕ) : ℝ) /
          (Fintype.card F : ℝ)) ≤ ε)
        (hrootEdge : (degreeBound : ℝ) / (Fintype.card F : ℝ) ≤ ε)
        (hbits : 2 ≤ 2 ^ bundleBits)
        (hInput : 0 < inputRepeat)
        (hProof : 0 < proofRepeat)
        (hA : 0 < bundleBits)
        (hsampling0 : 0 < samplingDelta)
        (hsampling1 : samplingDelta ≤ 1)
        (hinput_lt : samplingDelta < inputFarDelta)
        (hinput_le_one : inputFarDelta ≤ 1)
        (hε : 8 * ε ≤ (1 / 4 : ℝ))
        (hdegree_param : ((degreeBound + 1 : ℕ) : ℝ) /
          (Fintype.card F : ℝ) ≤ 1 / 6)
        (hdegree_card : degreeBound + 1 ≤ Fintype.card F)
        (_ : 419904 * (1 / (Fintype.card F : ℝ) + lambda) /
          (samplingDelta ^ 2 *
            ((inputN : ℝ) / (Fintype.card F : ℝ) ^ (n + 1))) ≤ samplingDelta / 12)
        (_ : (1 / (Fintype.card F : ℝ) + lambda) * (1 / 4 : ℝ) /
          (1 / 12 : ℝ) ^ (2 : ℕ) ≤ samplingDelta / 12)
        (_ : generalSamplingSlotUpper inputN n F samplingDelta ≤ w)
        (_ :
          ((generalSamplingSlotUpper inputN n F samplingDelta : ℕ) : ℝ) / (w : ℝ) ≤ loss)
        (_ : 0 ≤ inputFarDelta - samplingDelta / 324 - loss)
        (_ : (n + 1) * Fintype.card (Fin h → ZMod 2) ≤ dA)
        (_ : ∀ (_i : Fin (5 * RouteDimension
          (padTranslatedCircuitOf X padCount))) (j : Fin (n + 2)) (b : Fin 2),
          (if b = 0 then
              Fintype.card (Fin 4 → ZMod 2) *
                ((n + 1) * Fintype.card (Fin h → ZMod 2))
            else
              ((Fintype.card ConstantGateType - 1) +
                3 * (Fintype.card (Fin 4 → ZMod 2) - 1)) *
                ((n + 1) * Fintype.card (Fin h → ZMod 2))) +
            (j : ℕ) * (Fintype.card (Fin h → ZMod 2) - 1) ≤ dP)
        (_ : (n + 1) * Fintype.card (Fin h → ZMod 2) ≤ degreeBound)
        (_ : rho ≤ bundledPhysicalGeneralTiledBalancedWeightedRobustThreshold w
          inputRepeat proofRepeat (Fintype.card (Fin h → ZMod 2)) bundleBits L F ε
          samplingDelta inputFarDelta loss),
        let l := 5 * RouteDimension (padTranslatedCircuitOf X padCount)
        let nodeCount := Fintype.card (Fin h → ZMod 2)
        let pivot := nonzeroDirectionPivot (F := F) direction hdirY
        ∃ V : PCPPVerifier Unit inputN
            (binaryProofLength bundleBits (bundledProofLength F (n + 1))) 1
            (binaryQueryCount bundleBits
              (weightedQueryCount
                (balancedQueryCount
                  (bundledPhysicalGeneralFullQueryCountTiled w F nodeCount) L)
                inputRepeat proofRepeat))
            (GeneralTestRandom F Y l n nodeCount pivot)
            (fun _ W => circuitValueLanguage inputN X W) inputFarDelta (1 - rho),
          V.RobustSoundness rho ∧
            ∀ (x : Unit) (R : GeneralTestRandom F Y l n nodeCount pivot), Set.Nonempty
              {w : Fin (binaryQueryCount bundleBits
                  (weightedQueryCount
                    (balancedQueryCount
                      (bundledPhysicalGeneralFullQueryCountTiled w F nodeCount) L)
                    inputRepeat proofRepeat)) → Fin (2 ^ 1) |
                V.toQueryVerifier.acceptLocal x R w} := by
  classical
  obtain ⟨α, hα, hsoundAll⟩ := exists_padGeneralTiled_soundness_constantAlpha
  refine ⟨α, hα, ?_⟩
  intro L hL w hwpos
  have hsound := hsoundAll w hwpos
  intro F _ _ _ _ Y _ _ inputN f n h dA dP gateDegree psiDegree degreeBound bundleBits
    inputRepeat proofRepeat lambda ε samplingDelta inputFarDelta rho loss basis hh4 hhf hhh
    padCount _ X hmh
    hGateCard direction hdirY assignment constraint hcard hcardEq hn hdA hdP hdim hlambda
    hsmall hlambdaBound hcardY hεpos hεα hgate hpsi hresDegree₀ hresDegree₁ hrootZero
    hrootEdge hbits hInput hProof hA hsampling0 hsampling1 hinput_lt hinput_le_one hε
    hdegree_param hdegree_card hparam hproof_param hslotw hlossbound hτ hassignment hconstraint
    hdegree hthreshold
  dsimp only
  let l := 5 * RouteDimension (padTranslatedCircuitOf X padCount)
  let hl : 0 < l := padTranslatedCircuitOf_layerPos X padCount
  let nodeCount := Fintype.card (Fin h → ZMod 2)
  let nodes : Fin nodeCount → F := structuredHNodes basis hhf
  let pivot := nonzeroDirectionPivot (F := F) direction hdirY
  let nextLayer : Fin l → Fin l := wrappedDeBruijnLayerSuccessor hl
  let edgeFlag : Fin l → Fin 2 := bundledPhysicalEdgeLineFlag h nextLayer
  let edgeNudge : Fin l → F := bundledPhysicalEdgeBasisNudge (l := l) basis hhf hhh
  let psi1 : MvPolynomial (Fin 4) F :=
    gateRuleInterpolate (canonicalConstantGateNodesOf hGateCard)
      (fun v : Fin 4 → ZMod 2 => structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0)
      (constantGateRule (F := F))
  let gatePolynomial : Fin l → MvPolynomial (Fin (n + 1)) F :=
    structuredGateInterpolants basis hhf (canonicalConstantGateNodesOf hGateCard)
      (canonicalConstantGateTableBlocked
        (padTranslatedCircuitOf X padCount) hmh
        (padTranslatedCircuitOf_routeDimension_ge_five X padCount))
  let inputPoint := padGeneralRawInputPoint basis hhf X hmh
  let MV := bundledPhysicalGeneralSymbolQueryVerifierTiled w
    (assignmentDegree := dA) (constraintDegree := dP) (degreeBound := degreeBound)
    basis hh4 hl hn inputPoint
    hcard hbits h nodes direction pivot nextLayer edgeFlag edgeNudge
    (structuredEdgeRule₀ basis hh4) (structuredEdgeRule₁ psi1 gatePolynomial)
    assignment constraint
  let MVb := bundledPhysicalGeneralBalancedSymbolQueryVerifierTiled w L
    (assignmentDegree := dA) (constraintDegree := dP) (degreeBound := degreeBound)
    basis hh4 hl hn inputPoint
    hcard hbits h nodes direction pivot nextLayer edgeFlag edgeNudge
    (structuredEdgeRule₀ basis hh4) (structuredEdgeRule₁ psi1 gatePolynomial)
    assignment constraint
  have hMV_eq
      (assignment' : Fin l → (Fin (n + 1) → F) → F)
      (constraint' : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F) :
      bundledPhysicalGeneralSymbolQueryVerifierTiled w
        (assignmentDegree := dA) (constraintDegree := dP) (degreeBound := degreeBound)
        basis hh4 hl hn inputPoint
        hcard hbits h nodes direction pivot nextLayer edgeFlag edgeNudge
        (structuredEdgeRule₀ basis hh4) (structuredEdgeRule₁ psi1 gatePolynomial)
        assignment' constraint' = MV := by
    rfl
  have hMVb_eq
      (assignment' : Fin l → (Fin (n + 1) → F) → F)
      (constraint' : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F) :
      bundledPhysicalGeneralBalancedSymbolQueryVerifierTiled w L
        (assignmentDegree := dA) (constraintDegree := dP) (degreeBound := degreeBound)
        basis hh4 hl hn inputPoint
        hcard hbits h nodes direction pivot nextLayer edgeFlag edgeNudge
        (structuredEdgeRule₀ basis hh4) (structuredEdgeRule₁ psi1 gatePolynomial)
        assignment' constraint' = MVb := by
    rfl
  have hProofLen : 0 < bundledProofLength F (n + 1) := by
    rw [bundledProofLength_eq]
    positivity
  let WVb := exactWeightedMixedQueryVerifier MVb hn hProofLen hInput hProof
  let Q := exactWeightedBinaryQueryVerifier MVb hn hProofLen hInput hProof hA
  have hline : Nonempty (canonicalLineCarrier (F := F) pivot) :=
    nonempty_canonicalLineCarrier pivot
  have hzero : Nonempty (zeroPropagationRandom F l (n + 1)) :=
    nonempty_zeroPropagationRandom (F := F) (n := n) hl
  have hgeneral : Nonempty (GeneralTestRandom F Y l n nodeCount pivot) := by
    let algebraic : AlgebraicTestRandom F Y l n nodeCount pivot :=
      { lowLine := Classical.choice hline
        edgeFiber := fun _ => 0
        zeroLine := Classical.choice hzero
        identityFiber := fun _ => 0 }
    let zeroBase : axisLineBase F (n + 1) (0 : Fin (n + 1)) :=
      ⟨fun _ => 0, by simp⟩
    exact ⟨(algebraic, zeroBase)⟩
  let : Nonempty (GeneralTestRandom F Y l n nodeCount pivot) := hgeneral
  have hdist : ∀ (W : ImplicitInput inputN 1),
      IsFarFromLanguage (circuitValueLanguage inputN) X W inputFarDelta →
      ∀ π : Fin (binaryProofLength bundleBits (bundledProofLength F (n + 1))) → Fin 2,
      rho ≤ Probability.avg (fun R : GeneralTestRandom F Y l n nodeCount pivot =>
        binaryLocalDistToAccept WVb hA () (combineProof W π) R) := by
    intro W hfar π
    have hinputZ :
        (fun i => eccBoolToFinTwo (binaryExtractInput (combineProof W π) i)) = W := by
      funext i
      simp [binaryExtractInput, combineProof]
    have hfarZ : IsFarFromLanguage (circuitValueLanguage inputN) X
        (fun i => eccBoolToFinTwo (binaryExtractInput (combineProof W π) i))
        inputFarDelta := by
      rw [hinputZ]
      exact hfar
    have hbound := hsound F Y inputN f n h dA dP gateDegree psiDegree degreeBound
      bundleBits inputRepeat proofRepeat lambda ε samplingDelta inputFarDelta loss basis hh4 hhf
      hhh X hmh hGateCard direction hdirY (combineProof W π) hcard hcardEq hn hfarZ hdA hdP
      hdim hlambda hsmall hlambdaBound hcardY hεpos hεα hgate hpsi hresDegree₀ hresDegree₁
      hrootZero hrootEdge hbits hInput hProof hA hsampling0 hsampling1 hinput_lt
      hinput_le_one hε hdegree_param hdegree_card hparam hproof_param hslotw hlossbound hτ
    dsimp only [l, hl, nodeCount, nodes, pivot, nextLayer, edgeFlag, edgeNudge, psi1,
      gatePolynomial, inputPoint, MV] at hMV_eq hbound
    rw [hMV_eq] at hbound
    have hbal := generalBalancedTiled_avg_sub_le_of_avg_le w L hL
      (assignmentDegree := dA) (constraintDegree := dP) (degreeBound := degreeBound)
      (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
      basis hh4 hl hn inputPoint
      hcard hbits hA hProofLen hInput hProof h nodes direction pivot nextLayer edgeFlag
      edgeNudge (structuredEdgeRule₀ basis hh4) (structuredEdgeRule₁ psi1 gatePolynomial)
      assignment constraint (combineProof W π) hgeneral hbound
    refine hthreshold.trans ?_
    rw [bundledPhysicalGeneralTiledBalancedWeightedRobustThreshold_eq]
    simpa [WVb, MVb, binaryLocalDistToAccept] using hbal
  refine ⟨{
    toQueryVerifier := Q
    completeness := ?_
    soundness := ?_ }, ?_, ?_⟩
  · intro _ W hW
    let σ : Fin inputN → Bool := fun i => eccFinTwoToBool (W i)
    have hσ : ∀ i : Fin inputN, eccBoolToFinTwo (σ i) = W i := by
      intro i
      simp [σ]
    have hdec : ∀ j : Fin 2, eccFinTwoToBool j = decide (j = 1) := by decide
    have hsat : X.2.1.satByInput
        (fun i => σ (Fin.castLE X.1.2 i)) := by
      refine cast (congrArg _ ?_) hW
      funext i
      exact (hdec (W (Fin.castLE X.1.2 i))).symm
    have hDval : (padTranslatedCircuitOf X padCount).eval σ
        (padTranslatedCircuitOf X padCount).output = true := by
      calc
        _ = X.2.1.value (fun i => σ (Fin.castLE X.1.2 i)) X.2.1.output := by
          simpa using padTranslatedCircuit_eval_of_input X.2.1 X.1.2 padCount σ
        _ = true := by
          simpa [PCP.Circuit.satByInput] using hsat
    have houtput : (fanoutCircuit
        (padTranslatedCircuitOf X padCount)).eval σ
        (fanoutCircuit (padTranslatedCircuitOf X padCount)).output = true := by
      rw [fanoutCircuit_preserves_function]
      exact hDval
    let canonicalAssignment := padCanonicalRawAssignment basis hh4 hhf X hmh σ
      (padTranslatedCircuitOf_routeDimension_ge_five X padCount)
    let canonicalConstraint := padCanonicalRawConstraint basis hh4 hhf hhh X hmh hGateCard σ
      (padTranslatedCircuitOf_routeDimension_ge_five X padCount)
    let proofSymbols := bundledPhysicalBinaryProof hcard h canonicalAssignment canonicalConstraint
    let proofBits : Fin (bundledProofLength F (n + 1)) → Fin bundleBits → Bool :=
      fun q => symbolBits (proofSymbols q)
    refine ⟨augmentedBinaryProof bundleBits (bundledProofLength F (n + 1)) proofBits, ?_⟩
    intro R
    have hsymbol := padCanonical_bundledPhysicalGeneralBalanced_canonical_completenessTiled
      w L basis hh4 hhf hhh hn X hmh σ houtput
      (padTranslatedCircuitOf_routeDimension_ge_five X padCount)
      hGateCard hcard hbits direction pivot hassignment hconstraint hdegree R
    rw [hMVb_eq] at hsymbol
    have hweighted : MVb.accepts () σ proofBits R := by
      simpa [canonicalAssignment, canonicalConstraint, proofSymbols, proofBits] using hsymbol
    have hbinary := (exactWeightedBinaryQueryVerifier_accepts_augmented_iff
      MVb hn hProofLen hInput hProof hA () σ proofBits R).2 hweighted
    have horacle : binaryAugmentedOracle σ proofBits =
        combineProof W
          (augmentedBinaryProof bundleBits (bundledProofLength F (n + 1)) proofBits) := by
      funext q
      induction q using Fin.addCases with
      | left i => simp [binaryAugmentedOracle, combineProof, hσ]
      | right j => simp [binaryAugmentedOracle, combineProof]
    simpa [Q, horacle] using hbinary
  · rintro ⟨⟩ W hfar π
    exact binaryProofQueryVerifier_acceptanceProb_le_one_sub_of_avg_localDist
      (V := WVb) hA () (combineProof W π) (hdist W hfar π)
  · rintro ⟨⟩ W hfar π
    exact hdist W hfar π
  · rintro ⟨⟩ R
    exact exactWeightedBinaryQueryVerifier_acceptLocal_nonempty MVb hn hProofLen hInput hProof hA
      () R
      (bundledPhysicalGeneralBalanced_acceptingBaseCandidates_nonemptyTiled w L basis hh4 hl hn
        inputPoint hcard hbits h nodes
        direction pivot nextLayer edgeFlag edgeNudge (structuredEdgeRule₀ basis hh4)
        (structuredEdgeRule₁ psi1 gatePolynomial) assignment constraint R)


set_option linter.unusedVariables.analyzeTactics true in
/-- `exists_padGeneralTiledBalanced_weightedBinaryPCPPVerifierAlphaUniformL` at a fixed arity width
`L`. -/
theorem exists_padGeneralTiledBalanced_weightedBinaryPCPPVerifierAlpha
    (L : ℕ) (hL : 0 < L) :
    ∃ α : ℝ, 0 < α ∧
      ∀ (w : ℕ), 0 < w →
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
        (Y : Type) [Fintype Y] [Nonempty Y]
        (inputN f n h dA dP gateDegree psiDegree degreeBound bundleBits
          inputRepeat proofRepeat : ℕ)
        (lambda ε samplingDelta inputFarDelta rho loss : ℝ)
        (basis : Module.Basis (Fin f) (ZMod 2) F)
        (hh4 : 4 ≤ f) (hhf : h ≤ f) (hhh : 0 < h)
        {padCount : ℕ} [Fact (17 ≤ padCount)]
        (X : CircuitValueInput inputN)
        (hmh : (n + 1) * h =
          RouteDimension (padTranslatedCircuitOf X padCount))
        (hGateCard : Fintype.card ConstantGateType ≤ Fintype.card F)
        (direction : Y → (Fin (n + 1) → F))
        (hdirY : ∀ y : Y, direction y ≠ 0)
        (assignment : Fin (5 * RouteDimension
          (padTranslatedCircuitOf X padCount)) → (Fin (n + 1) → F) → F)
        (constraint : Fin (5 * RouteDimension
          (padTranslatedCircuitOf X padCount)) →
            Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
        (hcard : Fintype.card (bundledProofAlphabet F
          (5 * RouteDimension (padTranslatedCircuitOf X padCount)) (n + 1)) ≤
            2 ^ bundleBits)
        (hcardEq : Fintype.card (bundledProofAlphabet F
          (5 * RouteDimension (padTranslatedCircuitOf X padCount)) (n + 1)) =
            2 ^ bundleBits)
        (hn : 0 < inputN)
        (hdA : 5 * dA ≤ Fintype.card F)
        (hdP : 5 * dP ≤ Fintype.card F)
        (hdim : ((n : ℝ) + 1) ≤ α * (Fintype.card F : ℝ) / fieldBitSize F)
        (hlambda : 0 ≤ lambda)
        (hsmall : finiteFieldSmallBias (F := F) direction lambda)
        (hlambdaBound : lambda ≤ α / (((n : ℝ) + 1) * fieldBitSize F))
        (hcardY : (Fintype.card Y : ℝ) ≤ (Fintype.card F : ℝ) ^ (n + 1))
        (hεpos : 0 < ε)
        (hεα : ε / 2 ^ 28 ≤ α)
        (hgate : ∀ j,
          (structuredGateInterpolants basis hhf (canonicalConstantGateNodesOf hGateCard)
            (canonicalConstantGateTableBlocked
              (padTranslatedCircuitOf X padCount) hmh
              (padTranslatedCircuitOf_routeDimension_ge_five X padCount)) j).totalDegree ≤ gateDegree)
        (hpsi : (gateRuleInterpolate (canonicalConstantGateNodesOf hGateCard)
          (fun v : Fin 4 → ZMod 2 =>
            structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0)
          (constantGateRule (F := F))).totalDegree ≤ psiDegree)
        (hresDegree₀ : max ((n + 1) * dP)
          (Fintype.card (Fin 4 → ZMod 2) * ((n + 1) * dA)) ≤ degreeBound)
        (hresDegree₁ : max ((n + 1) * dP)
          (psiDegree * max gateDegree ((n + 1) * dA)) ≤ degreeBound)
        (hrootZero : ((((n + 1) * dP + Fintype.card (Fin h → ZMod 2) : ℕ) : ℝ) /
          (Fintype.card F : ℝ)) ≤ ε)
        (hrootEdge : (degreeBound : ℝ) / (Fintype.card F : ℝ) ≤ ε)
        (hbits : 2 ≤ 2 ^ bundleBits)
        (hInput : 0 < inputRepeat)
        (hProof : 0 < proofRepeat)
        (hA : 0 < bundleBits)
        (hsampling0 : 0 < samplingDelta)
        (hsampling1 : samplingDelta ≤ 1)
        (hinput_lt : samplingDelta < inputFarDelta)
        (hinput_le_one : inputFarDelta ≤ 1)
        (hε : 8 * ε ≤ (1 / 4 : ℝ))
        (hdegree_param : ((degreeBound + 1 : ℕ) : ℝ) /
          (Fintype.card F : ℝ) ≤ 1 / 6)
        (hdegree_card : degreeBound + 1 ≤ Fintype.card F)
        (_ : 419904 * (1 / (Fintype.card F : ℝ) + lambda) /
          (samplingDelta ^ 2 *
            ((inputN : ℝ) / (Fintype.card F : ℝ) ^ (n + 1))) ≤ samplingDelta / 12)
        (_ : (1 / (Fintype.card F : ℝ) + lambda) * (1 / 4 : ℝ) /
          (1 / 12 : ℝ) ^ (2 : ℕ) ≤ samplingDelta / 12)
        (_ : generalSamplingSlotUpper inputN n F samplingDelta ≤ w)
        (_ :
          ((generalSamplingSlotUpper inputN n F samplingDelta : ℕ) : ℝ) / (w : ℝ) ≤ loss)
        (_ : 0 ≤ inputFarDelta - samplingDelta / 324 - loss)
        (_ : (n + 1) * Fintype.card (Fin h → ZMod 2) ≤ dA)
        (_ : ∀ (_i : Fin (5 * RouteDimension
          (padTranslatedCircuitOf X padCount))) (j : Fin (n + 2)) (b : Fin 2),
          (if b = 0 then
              Fintype.card (Fin 4 → ZMod 2) *
                ((n + 1) * Fintype.card (Fin h → ZMod 2))
            else
              ((Fintype.card ConstantGateType - 1) +
                3 * (Fintype.card (Fin 4 → ZMod 2) - 1)) *
                ((n + 1) * Fintype.card (Fin h → ZMod 2))) +
            (j : ℕ) * (Fintype.card (Fin h → ZMod 2) - 1) ≤ dP)
        (_ : (n + 1) * Fintype.card (Fin h → ZMod 2) ≤ degreeBound)
        (_ : rho ≤ bundledPhysicalGeneralTiledBalancedWeightedRobustThreshold w
          inputRepeat proofRepeat (Fintype.card (Fin h → ZMod 2)) bundleBits L F ε
          samplingDelta inputFarDelta loss),
        let l := 5 * RouteDimension (padTranslatedCircuitOf X padCount)
        let nodeCount := Fintype.card (Fin h → ZMod 2)
        let pivot := nonzeroDirectionPivot (F := F) direction hdirY
        ∃ V : PCPPVerifier Unit inputN
            (binaryProofLength bundleBits (bundledProofLength F (n + 1))) 1
            (binaryQueryCount bundleBits
              (weightedQueryCount
                (balancedQueryCount
                  (bundledPhysicalGeneralFullQueryCountTiled w F nodeCount) L)
                inputRepeat proofRepeat))
            (GeneralTestRandom F Y l n nodeCount pivot)
            (fun _ W => circuitValueLanguage inputN X W) inputFarDelta (1 - rho),
          V.RobustSoundness rho ∧
            ∀ (x : Unit) (R : GeneralTestRandom F Y l n nodeCount pivot), Set.Nonempty
              {w : Fin (binaryQueryCount bundleBits
                  (weightedQueryCount
                    (balancedQueryCount
                      (bundledPhysicalGeneralFullQueryCountTiled w F nodeCount) L)
                    inputRepeat proofRepeat)) → Fin (2 ^ 1) |
                V.toQueryVerifier.acceptLocal x R w} := by
  obtain ⟨α, hα, hUniform⟩ :=
    exists_padGeneralTiledBalanced_weightedBinaryPCPPVerifierAlphaUniformL
  exact ⟨α, hα, fun (w : ℕ) (hw : 0 < w) =>
    fun (F : Type) [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
      (Y : Type) [Fintype Y] [Nonempty Y]
      (inputN f n h dA dP gateDegree psiDegree degreeBound bundleBits
        inputRepeat proofRepeat : ℕ)
      (lambda ε samplingDelta inputFarDelta rho loss : ℝ)
      (basis : Module.Basis (Fin f) (ZMod 2) F)
      (hh4 : 4 ≤ f) (hhf : h ≤ f) (hhh : 0 < h)
      {padCount : ℕ} [Fact (17 ≤ padCount)]
      (X : CircuitValueInput inputN)
      (hmh : (n + 1) * h = RouteDimension (padTranslatedCircuitOf X padCount))
      (hGateCard : Fintype.card ConstantGateType ≤ Fintype.card F)
      (direction : Y → (Fin (n + 1) → F)) (hdirY : ∀ y : Y, direction y ≠ 0)
      (assignment : Fin (5 * RouteDimension (padTranslatedCircuitOf X padCount)) →
        (Fin (n + 1) → F) → F)
      (constraint : Fin (5 * RouteDimension (padTranslatedCircuitOf X padCount)) →
        Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
      (hcard : Fintype.card (bundledProofAlphabet F
        (5 * RouteDimension (padTranslatedCircuitOf X padCount)) (n + 1)) ≤ 2 ^ bundleBits)
      (hcardEq : Fintype.card (bundledProofAlphabet F
        (5 * RouteDimension (padTranslatedCircuitOf X padCount)) (n + 1)) = 2 ^ bundleBits)
      (hn : 0 < inputN) (hdA : 5 * dA ≤ Fintype.card F) (hdP : 5 * dP ≤ Fintype.card F)
      (hdim : ((n : ℝ) + 1) ≤ α * (Fintype.card F : ℝ) / fieldBitSize F)
      (hlambda : 0 ≤ lambda) (hsmall : finiteFieldSmallBias (F := F) direction lambda)
      (hlambdaBound : lambda ≤ α / (((n : ℝ) + 1) * fieldBitSize F))
      (hcardY : (Fintype.card Y : ℝ) ≤ (Fintype.card F : ℝ) ^ (n + 1))
      (hεpos : 0 < ε) (hεα : ε / 2 ^ 28 ≤ α)
      (hgate : ∀ j, (structuredGateInterpolants basis hhf
        (canonicalConstantGateNodesOf hGateCard)
        (canonicalConstantGateTableBlocked (padTranslatedCircuitOf X padCount) hmh
          (padTranslatedCircuitOf_routeDimension_ge_five X padCount)) j).totalDegree ≤ gateDegree)
      (hpsi : (gateRuleInterpolate (canonicalConstantGateNodesOf hGateCard)
        (fun v : Fin 4 → ZMod 2 => structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0)
        (constantGateRule (F := F))).totalDegree ≤ psiDegree)
      (hresDegree₀ : max ((n + 1) * dP)
        (Fintype.card (Fin 4 → ZMod 2) * ((n + 1) * dA)) ≤ degreeBound)
      (hresDegree₁ : max ((n + 1) * dP)
        (psiDegree * max gateDegree ((n + 1) * dA)) ≤ degreeBound)
      (hrootZero : ((((n + 1) * dP + Fintype.card (Fin h → ZMod 2) : ℕ) : ℝ) /
        (Fintype.card F : ℝ)) ≤ ε)
      (hrootEdge : (degreeBound : ℝ) / (Fintype.card F : ℝ) ≤ ε)
      (hbits : 2 ≤ 2 ^ bundleBits) (hInput : 0 < inputRepeat) (hProof : 0 < proofRepeat)
      (hA : 0 < bundleBits) (hsampling0 : 0 < samplingDelta) (hsampling1 : samplingDelta ≤ 1)
      (hinput_lt : samplingDelta < inputFarDelta) (hinput_le_one : inputFarDelta ≤ 1)
      (hε : 8 * ε ≤ (1 / 4 : ℝ))
      (hdegree_param : ((degreeBound + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ) ≤ 1 / 6)
      (hdegree_card : degreeBound + 1 ≤ Fintype.card F)
      (hparam : 419904 * (1 / (Fintype.card F : ℝ) + lambda) /
        (samplingDelta ^ 2 * ((inputN : ℝ) / (Fintype.card F : ℝ) ^ (n + 1))) ≤ samplingDelta / 12)
      (hproof_param : (1 / (Fintype.card F : ℝ) + lambda) * (1 / 4 : ℝ) /
        (1 / 12 : ℝ) ^ (2 : ℕ) ≤ samplingDelta / 12)
      (hslotw : generalSamplingSlotUpper inputN n F samplingDelta ≤ w)
      (hlossbound : ((generalSamplingSlotUpper inputN n F samplingDelta : ℕ) : ℝ) / (w : ℝ) ≤ loss)
      (hτ : 0 ≤ inputFarDelta - samplingDelta / 324 - loss)
      (hassignment : (n + 1) * Fintype.card (Fin h → ZMod 2) ≤ dA)
      (hconstraint : ∀ (_i : Fin (5 * RouteDimension (padTranslatedCircuitOf X padCount)))
        (j : Fin (n + 2)) (b : Fin 2),
        (if b = 0 then Fintype.card (Fin 4 → ZMod 2) *
          ((n + 1) * Fintype.card (Fin h → ZMod 2)) else
          ((Fintype.card ConstantGateType - 1) +
            3 * (Fintype.card (Fin 4 → ZMod 2) - 1)) *
            ((n + 1) * Fintype.card (Fin h → ZMod 2))) +
          (j : ℕ) * (Fintype.card (Fin h → ZMod 2) - 1) ≤ dP)
      (hdegree : (n + 1) * Fintype.card (Fin h → ZMod 2) ≤ degreeBound)
      (hthreshold : rho ≤ bundledPhysicalGeneralTiledBalancedWeightedRobustThreshold w
        inputRepeat proofRepeat (Fintype.card (Fin h → ZMod 2)) bundleBits L F ε
        samplingDelta inputFarDelta loss) =>
      hUniform L hL w hw F Y inputN f n h dA dP gateDegree psiDegree degreeBound bundleBits
        inputRepeat proofRepeat lambda ε samplingDelta inputFarDelta rho loss basis hh4 hhf hhh
        X hmh hGateCard direction hdirY assignment constraint hcard hcardEq hn hdA hdP hdim
        hlambda hsmall hlambdaBound hcardY hεpos hεα hgate hpsi hresDegree₀ hresDegree₁ hrootZero
        hrootEdge hbits hInput hProof hA hsampling0 hsampling1 hinput_lt hinput_le_one hε
        hdegree_param hdegree_card hparam hproof_param hslotw hlossbound hτ hassignment hconstraint
        hdegree hthreshold⟩

end

end
end PCP.BGHSV04
