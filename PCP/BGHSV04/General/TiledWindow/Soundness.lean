import PCP.BGHSV04.General.FullCarrier.Soundness
import PCP.BGHSV04.General.TiledWindow.Dispatch
import PCP.BGHSV04.Fanout.PaddedInstance

/-!
# Lemma 8.8 soundness for the tiled general verifier

This file proves the soundness half of Lemma 8.8 of Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan
(*Robust PCPs of Proximity*) for the general-`m` verifier
`bundledPhysicalGeneralSymbolQueryVerifierTiled`, whose local view reads a fixed number `w` of input
positions on every line (the *tiled* query set `bundledPhysicalGeneralFullQuerySlotTiled`). For a
Circuit Value instance whose implicit input is far from the language, the average local distance
to acceptance of the binary verifier is at least
`bundledPhysicalGeneralTiledWeightedRobustThreshold`.
The proof follows `exists_padGeneralWindow_soundness_constantAlpha`, with the tiled verifier and
threshold in place of the Sampling-window ones.

The tiled version has two further hypotheses on the width `w`: it must be at least the Sampling
Lemma's upper bound `generalSamplingSlotUpper` on the number of input locations on a line, and the
resulting Claim 8.5 tiling imbalance `generalSamplingSlotUpper / w` must be at most `loss`. Both
hold at the width `generalWindowTiledWidth` (`generalWindowTiledWidth_ge_slot` and
`generalWindowTiledWidth_loss_le`).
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
set_option maxHeartbeats 60000000 in
/-- **Lemma 8.8 soundness for the tiled general verifier**, for the padded circuit
`padTranslatedCircuitOf X padCount` with any `padCount ≥ 17`.

There is a constant `α > 0` such that, for every width `w > 0` and all parameters satisfying the
listed field-size, degree, small-bias and Sampling hypotheses, if the implicit input of `X` is
`inputFarDelta`-far from Circuit Value then the average over the random string of
`binaryLocalDistToAccept` for the verifier is at least
`bundledPhysicalGeneralTiledWeightedRobustThreshold`. That threshold normalises every share by the
exact tiled query count `(7|F| + h) + w`. The width hypotheses require `w` to be at least
`generalSamplingSlotUpper` and the imbalance `generalSamplingSlotUpper / w` to be at most `loss`. -/
theorem exists_padGeneralTiled_soundness_constantAlpha :
    ∃ α : ℝ, 0 < α ∧
      ∀ (w : ℕ), 0 < w →
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
        (Y : Type) [Fintype Y] [Nonempty Y]
        (inputN f n h dA dP gateDegree psiDegree degreeBound bundleBits
          inputRepeat proofRepeat : ℕ)
        (lambda ε samplingDelta inputFarDelta loss : ℝ)
        (basis : Module.Basis (Fin f) (ZMod 2) F)
        (hh4 : 4 ≤ f) (hhf : h ≤ f) (hhh : 0 < h)
        {padCount : ℕ} [Fact (17 ≤ padCount)]
        (X : CircuitValueInput inputN)
        (hmh : (n + 1) * h =
          RouteDimension (padTranslatedCircuitOf X padCount))
        (hGateCard : Fintype.card ConstantGateType ≤ Fintype.card F)
        (direction : Y → (Fin (n + 1) → F))
        (hdirY : ∀ y : Y, direction y ≠ 0)
        (z : Fin (inputN + binaryProofLength bundleBits
          (bundledProofLength F (n + 1))) → Fin 2)
        (hcard : Fintype.card (bundledProofAlphabet F
          (5 * RouteDimension (padTranslatedCircuitOf X padCount)) (n + 1)) ≤
            2 ^ bundleBits)
        (hcardEq : Fintype.card (bundledProofAlphabet F
          (5 * RouteDimension (padTranslatedCircuitOf X padCount)) (n + 1)) =
            2 ^ bundleBits),
        let W : ImplicitInput inputN 1 :=
          fun i => eccBoolToFinTwo (binaryExtractInput z i)
        let l := 5 * RouteDimension (padTranslatedCircuitOf X padCount)
        let hl : 0 < l := padTranslatedCircuitOf_layerPos X padCount
        let nodeCount := Fintype.card (Fin h → ZMod 2)
        let nodes : Fin nodeCount → F := structuredHNodes basis hhf
        let pivot := nonzeroDirectionPivot (F := F) direction hdirY
        let nextLayer : Fin l → Fin l := wrappedDeBruijnLayerSuccessor hl
        let edgeFlag : Fin l → Fin 2 := bundledPhysicalEdgeLineFlag h nextLayer
        let edgeNudge : Fin l → F :=
          bundledPhysicalEdgeBasisNudge (l := l) basis hhf hhh
        let psi1 : MvPolynomial (Fin 4) F :=
          gateRuleInterpolate (canonicalConstantGateNodesOf hGateCard)
            (fun v : Fin 4 → ZMod 2 =>
              structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0)
            (constantGateRule (F := F))
        let gatePolynomial : Fin l → MvPolynomial (Fin (n + 1)) F :=
          structuredGateInterpolants basis hhf
            (canonicalConstantGateNodesOf hGateCard)
            (canonicalConstantGateTableBlocked
              (padTranslatedCircuitOf X padCount) hmh
              (padTranslatedCircuitOf_routeDimension_ge_five X padCount))
        ∀ (hn : 0 < inputN)
          (_ : IsFarFromLanguage (circuitValueLanguage inputN) X W inputFarDelta)
          (hdA : 5 * dA ≤ Fintype.card F)
          (hdP : 5 * dP ≤ Fintype.card F)
          (hdim : ((n : ℝ) + 1) ≤ α * (Fintype.card F : ℝ) / fieldBitSize F)
          (hlambda : 0 ≤ lambda)
          (hsmall : finiteFieldSmallBias (F := F) direction lambda)
          (hlambdaBound : lambda ≤ α / (((n : ℝ) + 1) * fieldBitSize F))
          (hcardY : (Fintype.card Y : ℝ) ≤ (Fintype.card F : ℝ) ^ (n + 1))
          (hεpos : 0 < ε)
          (hεα : ε / 2 ^ 28 ≤ α)
          (_ : ∀ j, (gatePolynomial j).totalDegree ≤ gateDegree)
          (_ : psi1.totalDegree ≤ psiDegree)
          (hresDegree₀ : max ((n + 1) * dP)
            (Fintype.card (Fin 4 → ZMod 2) * ((n + 1) * dA)) ≤ degreeBound)
          (hresDegree₁ : max ((n + 1) * dP)
            (psiDegree * max gateDegree ((n + 1) * dA)) ≤ degreeBound)
          (_ : ((((n + 1) * dP + nodeCount : ℕ) : ℝ) /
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
          (_ : 0 ≤ inputFarDelta - samplingDelta / 324 - loss),
        let proof : Fin (bundledProofLength F (n + 1)) → Fin (2 ^ bundleBits) :=
          fun i => Fin.ofBits (binaryDecodedProofNearest z i)
        let oracle : (Fin (n + 1) → F) → bundledProofAlphabet F l (n + 1) := fun x =>
          Classical.choose (fieldSymbolDecode_total_of_card_eq hcardEq
            (proof (bundledProofPosition x)))
        let assignment := generalEdgeAssignmentOfOracle h oracle
        let constraint := generalEdgeConstraintOfOracle h oracle
        let inputPoint := padGeneralRawInputPoint basis hhf X hmh
        let hProofLen : 0 < bundledProofLength F (n + 1) := by
          rw [bundledProofLength_eq]
          positivity
        let V := bundledPhysicalGeneralSymbolQueryVerifierTiled w
          (assignmentDegree := dA) (constraintDegree := dP) (degreeBound := degreeBound)
          basis hh4 hl hn inputPoint
          hcard hbits h nodes direction pivot nextLayer edgeFlag edgeNudge
          (structuredEdgeRule₀ basis hh4) (structuredEdgeRule₁ psi1 gatePolynomial)
          assignment constraint
        bundledPhysicalGeneralTiledWeightedRobustThreshold w inputRepeat proofRepeat nodeCount
            bundleBits F ε samplingDelta inputFarDelta loss ≤
          Probability.avg (fun R : GeneralTestRandom F Y l n nodeCount pivot =>
            binaryLocalDistToAccept
              (exactWeightedMixedQueryVerifier V hn hProofLen hInput hProof)
              hA () z R) := by
  classical
  obtain ⟨α, hα, hquant⟩ := exists_blockedGeneral_binaryDistance_quantitative_constant
  refine ⟨α, hα, ?_⟩
  intro w hwpos F _ _ _ _ Y _ _ inputN f n h dA dP gateDegree psiDegree degreeBound bundleBits
    inputRepeat proofRepeat lambda ε samplingDelta inputFarDelta loss basis hh4 hhf hhh
    padCount _ X hmh
    hGateCard direction hdirY z hcard hcardEq
  dsimp only
  intro hn hfar hdA hdP hdim hlambda hsmall hlambdaBound hcardY hεpos hεα hgate hpsi
    hresDegree₀ hresDegree₁ hrootZero hrootEdge hbits hInput hProof hA hsampling0
    hsampling1 hinput_lt hinput_le_one hε hdegree_param hdegree_card hparam hproof_param
    hslotw hlossbound hτ
  let W : ImplicitInput inputN 1 := fun i => eccBoolToFinTwo (binaryExtractInput z i)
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
  let proof : Fin (bundledProofLength F (n + 1)) → Fin (2 ^ bundleBits) :=
    fun i => Fin.ofBits (binaryDecodedProofNearest z i)
  let oracle : (Fin (n + 1) → F) → bundledProofAlphabet F l (n + 1) := fun x =>
    Classical.choose (fieldSymbolDecode_total_of_card_eq hcardEq
      (proof (bundledProofPosition x)))
  let assignment := generalEdgeAssignmentOfOracle h oracle
  let constraint := generalEdgeConstraintOfOracle h oracle
  have hdecode : ∀ x,
      fieldSymbolDecode (proof (bundledProofPosition x)) = some (oracle x) := by
    intro x
    exact Classical.choose_spec (fieldSymbolDecode_total_of_card_eq hcardEq
      (proof (bundledProofPosition x)))
  have hdir : ∀ y : Y, direction y (pivot y) ≠ 0 := by
    intro y
    exact nonzeroDirectionPivot_spec direction hdirY y
  have hsplit := hquant F Y inputN f n h dA dP gateDegree psiDegree degreeBound bundleBits
    lambda ε inputFarDelta basis hh4 hhf hhh X hmh hGateCard W direction pivot oracle proof
    hcard hdecode hn hfar hdir hdA hdP hdim hlambda hsmall hlambdaBound hcardY hεpos hεα
    hgate hpsi hresDegree₀ hresDegree₁ hrootZero hrootEdge
  have hcase :
      let physicalMass : ℝ :=
        (Fintype.card (bundledPhysicalGeneralQuerySlot F nodeCount) : ℝ) *
          Probability.avg (fun R : GeneralTestRandom F Y l n nodeCount pivot =>
            distanceToCode
              (bundledPhysicalGeneralBinaryAcceptingCode pivot h dA dP nodes nextLayer
                edgeFlag edgeNudge (structuredEdgeRule₀ basis hh4)
                  (structuredEdgeRule₁ psi1 gatePolynomial) R.1)
              (fun q =>
                (Fin.append
                  (fun i => boolSymbol hbits (binaryExtractInput z i))
                  (fun i => Fin.ofBits (binaryDecodedProofNearest z i)))
                (Fin.natAdd inputN
                  (bundledPhysicalGeneralQueryPosition direction pivot nodes R.1 R.2 q))))
      (Fintype.card F : ℝ) * (ε / 2 ^ 28) ≤ physicalMass ∨
        ∃ A : Fin l → MvPolynomial (Fin (n + 1)) F,
          ∃ P : Fin l → Fin (n + 2) → Fin 2 → MvPolynomial (Fin (n + 1)) F,
            (∀ i, (A i).totalDegree ≤ degreeBound) ∧
            (∀ i, relativeDistance (assignment i)
              (fun x => MvPolynomial.eval x (A i)) < 8 * ε) ∧
            (∀ i j b, (P i j b).totalDegree ≤ (n + 1) * dP ∧
              relativeDistance (constraint i j b)
                (fun x => MvPolynomial.eval x (P i j b)) < 8 * ε) ∧
            ((Fintype.card F : ℝ) * (1 - 9 * ε) ≤ physicalMass ∨
              (Fintype.card (Fin 2 × F) : ℝ) * ((1 - 19 * ε) / 2) ≤ physicalMass ∨
              (Fintype.card F : ℝ) * ((1 - 41 * ε) / 5) ≤ physicalMass ∨
              blockedGeneralInputFar basis hh4 hhf X hmh W inputFarDelta A) := by
    dsimp only
    have hdegreeA_le : (n + 1) * dA ≤ degreeBound :=
      (Nat.le_mul_of_pos_left ((n + 1) * dA) Fintype.card_pos).trans
        ((Nat.le_max_right _ _).trans hresDegree₀)
    have hpoint (R : GeneralTestRandom F Y l n nodeCount pivot) :
        distanceToCode
            {w |
              (bundledPhysicalGeneralVerifier hcard h direction pivot dA dP nodes nextLayer
                edgeFlag edgeNudge (structuredEdgeRule₀ basis hh4)
                  (structuredEdgeRule₁ psi1 gatePolynomial)
                  (generalRawAssignmentOfOracle h oracle)
                  (generalRawConstraintOfOracle h oracle)).acceptLocal () R w}
            ((bundledPhysicalGeneralVerifier hcard h direction pivot dA dP nodes nextLayer
              edgeFlag edgeNudge (structuredEdgeRule₀ basis hh4)
                (structuredEdgeRule₁ psi1 gatePolynomial)
                (generalRawAssignmentOfOracle h oracle)
                (generalRawConstraintOfOracle h oracle)).localView () proof R) =
          distanceToCode
            (bundledPhysicalGeneralBinaryAcceptingCode pivot h dA dP nodes nextLayer
              edgeFlag edgeNudge (structuredEdgeRule₀ basis hh4)
                (structuredEdgeRule₁ psi1 gatePolynomial) R.1)
            (fun q =>
              (Fin.append
                (fun i => boolSymbol hbits (binaryExtractInput z i))
                (fun i => Fin.ofBits (binaryDecodedProofNearest z i)))
              (Fin.natAdd inputN
                (bundledPhysicalGeneralQueryPosition direction pivot nodes R.1 R.2 q))) := by
      calc
        _ = distanceToCode
              (bundledPhysicalGeneralBinaryAcceptingCode pivot h dA dP nodes nextLayer
                edgeFlag edgeNudge (structuredEdgeRule₀ basis hh4)
                  (structuredEdgeRule₁ psi1 gatePolynomial) R.1)
              (fun q => proof
                (bundledPhysicalGeneralQueryPosition direction pivot nodes R.1 R.2 q)) :=
          bundledPhysicalGeneralVerifier_localDistance_eq_carrier hcard direction pivot h dA dP
            nodes nextLayer edgeFlag edgeNudge (structuredEdgeRule₀ basis hh4)
            (structuredEdgeRule₁ psi1 gatePolynomial)
            (generalRawAssignmentOfOracle h oracle) (generalRawConstraintOfOracle h oracle) R proof
        _ = _ := by
          congr 1
          funext q
          simp [proof]
    have hmass :
        (Fintype.card (bundledPhysicalGeneralQuerySlot F nodeCount) : ℝ) *
            Probability.avg (fun R : GeneralTestRandom F Y l n nodeCount pivot =>
              distanceToCode
                {w |
                  (bundledPhysicalGeneralVerifier hcard h direction pivot dA dP nodes nextLayer
                    edgeFlag edgeNudge (structuredEdgeRule₀ basis hh4)
                      (structuredEdgeRule₁ psi1 gatePolynomial)
                      (generalRawAssignmentOfOracle h oracle)
                      (generalRawConstraintOfOracle h oracle)).acceptLocal () R w}
                ((bundledPhysicalGeneralVerifier hcard h direction pivot dA dP nodes nextLayer
                  edgeFlag edgeNudge (structuredEdgeRule₀ basis hh4)
                    (structuredEdgeRule₁ psi1 gatePolynomial)
                    (generalRawAssignmentOfOracle h oracle)
                    (generalRawConstraintOfOracle h oracle)).localView () proof R)) =
          (Fintype.card (bundledPhysicalGeneralQuerySlot F nodeCount) : ℝ) *
            Probability.avg (fun R : GeneralTestRandom F Y l n nodeCount pivot =>
              distanceToCode
                (bundledPhysicalGeneralBinaryAcceptingCode pivot h dA dP nodes nextLayer
                  edgeFlag edgeNudge (structuredEdgeRule₀ basis hh4)
                    (structuredEdgeRule₁ psi1 gatePolynomial) R.1)
                (fun q =>
                  (Fin.append
                    (fun i => boolSymbol hbits (binaryExtractInput z i))
                    (fun i => Fin.ofBits (binaryDecodedProofNearest z i)))
                  (Fin.natAdd inputN
                    (bundledPhysicalGeneralQueryPosition direction pivot nodes R.1 R.2 q)))) := by
      congr 1
      apply congrArg Probability.avg
      funext R
      exact hpoint R
    rw [hmass] at hsplit
    rcases hsplit with hlow | ⟨A, P, hdegreeA, hcloseA, hcloseP, halternative⟩
    · exact Or.inl hlow
    · refine Or.inr ⟨A, P, ?_, ?_, ?_, halternative⟩
      · intro i
        exact (hdegreeA i).trans hdegreeA_le
      · simpa [assignment] using hcloseA
      · simpa [constraint] using hcloseP
  exact bundledPhysicalGeneralTiled_binaryLocalDistance_avg_ge_of_quantitativeCase
    w hwpos basis hh4 hhf hn X hmh direction hdirY nodes nextLayer edgeFlag edgeNudge
    (structuredEdgeRule₀ basis hh4) (structuredEdgeRule₁ psi1 gatePolynomial)
    assignment constraint hcard hbits hInput hProof hA z oracle hdecode (by
      intro x
      unfold assignment generalEdgeAssignmentOfOracle
      simp only [Nat.zero_div, zero_add]
      change oracle (leftCyclicShiftIterate 1 (rightCyclicShiftIterate 1 x)) _ = _
      rw [leftCyclicShiftIterate_rightCyclicShiftIterate]) hsmall hlambda hsampling0
    hsampling1 hinput_lt hinput_le_one hε hdegree_param hdegree_card hparam hproof_param
    hslotw hlossbound hτ hcase


set_option linter.unusedVariables.analyzeTactics true in
/-- **Lemma 8.8 soundness for the tiled general verifier**, for the padded circuit
`inputPaddedTranslatedCircuit X.2.1 X.1.2`, obtained from
`exists_padGeneralTiled_soundness_constantAlpha`. -/
theorem exists_bundledPhysicalGeneralTiled_soundness_constantAlpha :
    ∃ α : ℝ, 0 < α ∧
      ∀ (w : ℕ), 0 < w →
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
        (Y : Type) [Fintype Y] [Nonempty Y]
        (inputN f n h dA dP gateDegree psiDegree degreeBound bundleBits
          inputRepeat proofRepeat : ℕ)
        (lambda ε samplingDelta inputFarDelta loss : ℝ)
        (basis : Module.Basis (Fin f) (ZMod 2) F)
        (hh4 : 4 ≤ f) (hhf : h ≤ f) (hhh : 0 < h)
        (X : CircuitValueInput inputN)
        (hmh : (n + 1) * h =
          RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2))
        (hGateCard : Fintype.card ConstantGateType ≤ Fintype.card F)
        (direction : Y → (Fin (n + 1) → F))
        (hdirY : ∀ y : Y, direction y ≠ 0)
        (z : Fin (inputN + binaryProofLength bundleBits
          (bundledProofLength F (n + 1))) → Fin 2)
        (hcard : Fintype.card (bundledProofAlphabet F
          (5 * RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) (n + 1)) ≤
            2 ^ bundleBits)
        (hcardEq : Fintype.card (bundledProofAlphabet F
          (5 * RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) (n + 1)) =
            2 ^ bundleBits),
        let W : ImplicitInput inputN 1 :=
          fun i => eccBoolToFinTwo (binaryExtractInput z i)
        let l := 5 * RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)
        let hl : 0 < l := commonTwoIndexLayerPos X
        let nodeCount := Fintype.card (Fin h → ZMod 2)
        let nodes : Fin nodeCount → F := structuredHNodes basis hhf
        let pivot := nonzeroDirectionPivot (F := F) direction hdirY
        let nextLayer : Fin l → Fin l := wrappedDeBruijnLayerSuccessor hl
        let edgeFlag : Fin l → Fin 2 := bundledPhysicalEdgeLineFlag h nextLayer
        let edgeNudge : Fin l → F :=
          bundledPhysicalEdgeBasisNudge (l := l) basis hhf hhh
        let psi1 : MvPolynomial (Fin 4) F :=
          gateRuleInterpolate (canonicalConstantGateNodesOf hGateCard)
            (fun v : Fin 4 → ZMod 2 =>
              structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0)
            (constantGateRule (F := F))
        let gatePolynomial : Fin l → MvPolynomial (Fin (n + 1)) F :=
          structuredGateInterpolants basis hhf
            (canonicalConstantGateNodesOf hGateCard)
            (canonicalConstantGateTableBlocked
              (inputPaddedTranslatedCircuit X.2.1 X.1.2) hmh
              (commonTwoIndexRouteDimension_ge_five X))
        ∀ (hn : 0 < inputN)
          (_ : IsFarFromLanguage (circuitValueLanguage inputN) X W inputFarDelta)
          (hdA : 5 * dA ≤ Fintype.card F)
          (hdP : 5 * dP ≤ Fintype.card F)
          (hdim : ((n : ℝ) + 1) ≤ α * (Fintype.card F : ℝ) / fieldBitSize F)
          (hlambda : 0 ≤ lambda)
          (hsmall : finiteFieldSmallBias (F := F) direction lambda)
          (hlambdaBound : lambda ≤ α / (((n : ℝ) + 1) * fieldBitSize F))
          (hcardY : (Fintype.card Y : ℝ) ≤ (Fintype.card F : ℝ) ^ (n + 1))
          (hεpos : 0 < ε)
          (hεα : ε / 2 ^ 28 ≤ α)
          (_ : ∀ j, (gatePolynomial j).totalDegree ≤ gateDegree)
          (_ : psi1.totalDegree ≤ psiDegree)
          (hresDegree₀ : max ((n + 1) * dP)
            (Fintype.card (Fin 4 → ZMod 2) * ((n + 1) * dA)) ≤ degreeBound)
          (hresDegree₁ : max ((n + 1) * dP)
            (psiDegree * max gateDegree ((n + 1) * dA)) ≤ degreeBound)
          (_ : ((((n + 1) * dP + nodeCount : ℕ) : ℝ) /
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
          (_ : 0 ≤ inputFarDelta - samplingDelta / 324 - loss),
        let proof : Fin (bundledProofLength F (n + 1)) → Fin (2 ^ bundleBits) :=
          fun i => Fin.ofBits (binaryDecodedProofNearest z i)
        let oracle : (Fin (n + 1) → F) → bundledProofAlphabet F l (n + 1) := fun x =>
          Classical.choose (fieldSymbolDecode_total_of_card_eq hcardEq
            (proof (bundledProofPosition x)))
        let assignment := generalEdgeAssignmentOfOracle h oracle
        let constraint := generalEdgeConstraintOfOracle h oracle
        let inputPoint := blockedGeneralRawInputPoint basis hhf X hmh
        let hProofLen : 0 < bundledProofLength F (n + 1) := by
          rw [bundledProofLength_eq]
          positivity
        let V := bundledPhysicalGeneralSymbolQueryVerifierTiled w
          (assignmentDegree := dA) (constraintDegree := dP) (degreeBound := degreeBound)
          basis hh4 hl hn inputPoint
          hcard hbits h nodes direction pivot nextLayer edgeFlag edgeNudge
          (structuredEdgeRule₀ basis hh4) (structuredEdgeRule₁ psi1 gatePolynomial)
          assignment constraint
        bundledPhysicalGeneralTiledWeightedRobustThreshold w inputRepeat proofRepeat nodeCount
            bundleBits F ε samplingDelta inputFarDelta loss ≤
          Probability.avg (fun R : GeneralTestRandom F Y l n nodeCount pivot =>
            binaryLocalDistToAccept
              (exactWeightedMixedQueryVerifier V hn hProofLen hInput hProof)
              hA () z R) :=
  by
  obtain ⟨α, hα, hgenAll⟩ := exists_padGeneralTiled_soundness_constantAlpha
  refine ⟨α, hα, ?_⟩
  intro w hwpos
  have hgen := hgenAll w hwpos
  intro F _ _ _ _ Y _ _ inputN f n h dA dP gateDegree psiDegree degreeBound bundleBits
    inputRepeat proofRepeat lambda ε samplingDelta inputFarDelta loss basis hh4 hhf hhh X hmh
  exact hgen F Y inputN f n h dA dP gateDegree psiDegree degreeBound bundleBits
    inputRepeat proofRepeat lambda ε samplingDelta inputFarDelta loss basis hh4 hhf hhh X hmh

end

end
end PCP.BGHSV04
