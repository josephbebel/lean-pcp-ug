import PCP.BGHSV04.General.FullCarrier.BlockedCompleteness
import PCP.BGHSV04.General.ExactWeightedDispatch
import PCP.BGHSV04.Fanout.PaddedInstance

/-!
# Soundness of the exact-weighted binary verifier at general ambient dimension

This file proves the soundness half of Lemma 8.8 of Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan,
*Robust PCPs of Proximity*, for the exact-weighted binary verifier on the full query carrier at
general ambient dimension: for a Circuit Value instance whose input is far from the language, the
expected binary local distance to acceptance is at least
`bundledPhysicalGeneralExactWeightedRobustThreshold`. The first result identifies the local
distance of the verifier's `Fin`-indexed view with the distance in the accepting code indexed by
the query set `bundledPhysicalGeneralQuerySlot F h`.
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


set_option maxHeartbeats 1200000 in
/-- Enumerating the general-dimensional algebraic-test query set by `Fin` does not change the
local distance of a proof's view to the accepting code. -/
theorem bundledPhysicalGeneralVerifier_localDistance_eq_carrier
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h bundleBits : ℕ}
    (hcard : Fintype.card (bundledProofAlphabet F l (n + 1)) ≤ 2 ^ bundleBits)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (shiftHeight assignmentDegree constraintDegree : ℕ)
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (R : GeneralTestRandom F Y l n h pivot)
    (proof : Fin (bundledProofLength F (n + 1)) → Fin (2 ^ bundleBits)) :
    distanceToCode
        {w : Fin (bundledPhysicalGeneralQueryCount F h) → Fin (2 ^ bundleBits) |
          (bundledPhysicalGeneralVerifier hcard shiftHeight direction pivot assignmentDegree
            constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
            assignment constraint).acceptLocal () R w}
        ((bundledPhysicalGeneralVerifier hcard shiftHeight direction pivot assignmentDegree
          constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
          assignment constraint).localView () proof R) =
      distanceToCode
        (bundledPhysicalGeneralBinaryAcceptingCode (bundleBits := bundleBits) pivot shiftHeight
          assignmentDegree constraintDegree nodes nextLayer edgeFlag edgeNudge
          edgeRule₀ edgeRule₁ R.1)
        (fun q => proof
          (bundledPhysicalGeneralQueryPosition direction pivot nodes R.1 R.2 q)) := by
  let C := bundledPhysicalGeneralBinaryAcceptingCode (bundleBits := bundleBits) pivot shiftHeight
    assignmentDegree constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ R.1
  have hC : C.Nonempty :=
    bundledPhysicalGeneralBinaryAcceptingCode_nonempty hcard pivot shiftHeight assignmentDegree
      constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ R.1
  have hreindex := bundledPhysicalGeneralBinaryAcceptingCode_fin_reindex pivot shiftHeight
    assignmentDegree constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ R.1
    hC
    ((bundledPhysicalGeneralVerifier hcard shiftHeight direction pivot assignmentDegree
      constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
      assignment constraint).localView () proof R)
  simpa [C, bundledPhysicalGeneralBinaryAcceptingCode,
    PCP.QueryPCPVerifier.localView, bundledPhysicalGeneralVerifier] using
    hreindex

set_option linter.unusedVariables.analyzeTactics true in
set_option maxHeartbeats 60000000 in
/-- Lemma 8.8 soundness at general ambient dimension, for the exact-weighted binary verifier.

There is a constant `α > 0` such that, for every Circuit Value instance whose input is
`inputFarDelta`-far from the language, every binary proof `z`, and parameters satisfying the
listed conditions, the expected binary local distance to acceptance is at least
`bundledPhysicalGeneralExactWeightedRobustThreshold`. The nearest-decoded proof determines one
field oracle; the proof applies the quantitative case split
`exists_blockedGeneral_binaryDistance_quantitative_constant` to it and concludes with
`bundledPhysicalGeneral_exactWeighted_binaryLocalDistance_avg_ge_of_quantitativeCase`. -/
theorem exists_padGeneral_exactWeighted_soundness_constantRep
    (rep : ℕ) (hrep : 0 < rep) :
    ∃ α : ℝ, 0 < α ∧
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
        (Y : Type) [Fintype Y] [Nonempty Y]
        (inputN f n h dA dP gateDegree psiDegree degreeBound bundleBits
          inputRepeat proofRepeat : ℕ)
        (lambda ε samplingDelta inputFarDelta : ℝ)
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
          (_ : 0 ≤ inputFarDelta - samplingDelta / 324),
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
        let V := bundledPhysicalGeneralSymbolQueryVerifierRep rep
          (assignmentDegree := dA) (constraintDegree := dP) (degreeBound := degreeBound)
          basis hh4 hl inputPoint (padGeneralRawInputPoint_injective basis hhf X hmh)
          hcard hbits h nodes direction pivot nextLayer edgeFlag edgeNudge
          (structuredEdgeRule₀ basis hh4) (structuredEdgeRule₁ psi1 gatePolynomial)
          assignment constraint
        bundledPhysicalGeneralExactWeightedRobustThreshold rep inputRepeat proofRepeat nodeCount
            bundleBits inputN n F ε samplingDelta inputFarDelta ≤
          Probability.avg (fun R : GeneralTestRandom F Y l n nodeCount pivot =>
            binaryLocalDistToAccept
              (exactWeightedMixedQueryVerifier V hn hProofLen hInput hProof)
              hA () z R) := by
  classical
  obtain ⟨α, hα, hquant⟩ := exists_blockedGeneral_binaryDistance_quantitative_constant
  refine ⟨α, hα, ?_⟩
  intro F _ _ _ _ Y _ _ inputN f n h dA dP gateDegree psiDegree degreeBound bundleBits
    inputRepeat proofRepeat lambda ε samplingDelta inputFarDelta basis hh4 hhf hhh
    padCount _ X hmh
    hGateCard direction hdirY z hcard hcardEq
  dsimp only
  intro hn hfar hdA hdP hdim hlambda hsmall hlambdaBound hcardY hεpos hεα hgate hpsi
    hresDegree₀ hresDegree₁ hrootZero hrootEdge hbits hInput hProof hA hsampling0
    hsampling1 hinput_lt hinput_le_one hε hdegree_param hdegree_card hparam hproof_param hτ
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
  exact bundledPhysicalGeneral_exactWeighted_binaryLocalDistance_avg_ge_of_quantitativeCase
    rep hrep basis hh4 hhf hn X hmh direction hdirY nodes nextLayer edgeFlag edgeNudge
    (structuredEdgeRule₀ basis hh4) (structuredEdgeRule₁ psi1 gatePolynomial)
    assignment constraint hcard hbits hInput hProof hA z oracle hdecode (by
      intro x
      unfold assignment generalEdgeAssignmentOfOracle
      simp only [Nat.zero_div, zero_add]
      change oracle (leftCyclicShiftIterate 1 (rightCyclicShiftIterate 1 x)) _ = _
      rw [leftCyclicShiftIterate_rightCyclicShiftIterate]) hsmall hlambda hsampling0
    hsampling1 hinput_lt hinput_le_one hε hdegree_param hdegree_card hparam hproof_param hτ hcase


set_option linter.unusedVariables.analyzeTactics true in
/-- `exists_padGeneral_exactWeighted_soundness_constantRep` with the input embedding written as
`blockedGeneralRawInputPoint`, which unfolds to `padGeneralRawInputPoint`. -/
theorem exists_bundledPhysicalGeneral_exactWeighted_soundness_constantRep
    (rep : ℕ) (hrep : 0 < rep) :
    ∃ α : ℝ, 0 < α ∧
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
        (Y : Type) [Fintype Y] [Nonempty Y]
        (inputN f n h dA dP gateDegree psiDegree degreeBound bundleBits
          inputRepeat proofRepeat : ℕ)
        (lambda ε samplingDelta inputFarDelta : ℝ)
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
          (_ : 0 ≤ inputFarDelta - samplingDelta / 324),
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
        let V := bundledPhysicalGeneralSymbolQueryVerifierRep rep
          (assignmentDegree := dA) (constraintDegree := dP) (degreeBound := degreeBound)
          basis hh4 hl inputPoint (blockedGeneralRawInputPoint_injective basis hhf X hmh)
          hcard hbits h nodes direction pivot nextLayer edgeFlag edgeNudge
          (structuredEdgeRule₀ basis hh4) (structuredEdgeRule₁ psi1 gatePolynomial)
          assignment constraint
        bundledPhysicalGeneralExactWeightedRobustThreshold rep inputRepeat proofRepeat nodeCount
            bundleBits inputN n F ε samplingDelta inputFarDelta ≤
          Probability.avg (fun R : GeneralTestRandom F Y l n nodeCount pivot =>
            binaryLocalDistToAccept
              (exactWeightedMixedQueryVerifier V hn hProofLen hInput hProof)
              hA () z R) :=
  by
  obtain ⟨α, hα, hgen⟩ := exists_padGeneral_exactWeighted_soundness_constantRep rep hrep
  refine ⟨α, hα, ?_⟩
  intro F _ _ _ _ Y _ _ inputN f n h dA dP gateDegree psiDegree degreeBound bundleBits
    inputRepeat proofRepeat lambda ε samplingDelta inputFarDelta basis hh4 hhf hhh X hmh
  dsimp only
  intro hn hfar hdA hdP hdim hlambda hsmall hlambdaBound hcardY hεpos hεα hgate hpsi
    hresDegree₀ hresDegree₁ hrootZero hrootEdge hbits hInput hProof hA hsampling0
    hsampling1 hinput_lt hinput_le_one hε hdegree_param hdegree_card hparam hproof_param hτ
  exact hgen F Y inputN f n h dA dP gateDegree psiDegree degreeBound bundleBits
    inputRepeat proofRepeat lambda ε samplingDelta inputFarDelta basis hh4 hhf hhh X hmh
    hn hfar hdA hdP hdim hlambda hsmall hlambdaBound hcardY hεpos hεα hgate hpsi
    hresDegree₀ hresDegree₁ hrootZero hrootEdge hbits hInput hProof hA hsampling0
    hsampling1 hinput_lt hinput_le_one hε hdegree_param hdegree_card hparam hproof_param hτ

end

end
end PCP.BGHSV04
