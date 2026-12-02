import PCP.BGHSV04.General.FullCarrier.Soundness
import PCP.BGHSV04.Common.Binary.Verifier

/-!
# The binary PCPP verifier at general ambient dimension

This file assembles the canonical completeness proof and the exact-weighted soundness bound of the
general-dimensional verifier on the full query carrier (Lemma 8.8 of Ben-Sasson–Goldreich–
Harsha–Sudan–Vadhan, *Robust PCPs of Proximity*) into a binary `PCPPVerifier` in the sense of
Definitions 2.3 and 2.6, for Circuit Value instances.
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

set_option maxHeartbeats 60000000 in
/-- Binary PCPP for Circuit Value at general ambient dimension, from the Lemma 8.8 verifier on the
full query carrier. For each `rep > 0` there is a constant `α > 0` such that, for every field `F`,
direction family and parameters satisfying the listed degree, field-size, small-bias and sampling
conditions, and every `rho` at most `bundledPhysicalGeneralExactWeightedRobustThreshold`, there is a
binary PCPP verifier for `circuitValueLanguage inputN X` with proximity parameter `inputFarDelta`
and soundness error `1 - rho` that has robust soundness `rho`. -/
theorem exists_bundledPhysicalGeneral_weightedBinaryPCPPVerifierRep
    (rep : ℕ) (hrep : 0 < rep) :
    ∃ α : ℝ, 0 < α ∧
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
        (Y : Type) [Fintype Y] [Nonempty Y]
        (inputN f n h dA dP gateDegree psiDegree degreeBound bundleBits
          inputRepeat proofRepeat : ℕ)
        (lambda ε samplingDelta inputFarDelta rho : ℝ)
        (basis : Module.Basis (Fin f) (ZMod 2) F)
        (hh4 : 4 ≤ f) (hhf : h ≤ f),
        (0 < h) →
        ∀ (X : CircuitValueInput inputN)
        (hmh : (n + 1) * h =
          RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2))
        (hGateCard : Fintype.card ConstantGateType ≤ Fintype.card F)
        (direction : Y → (Fin (n + 1) → F))
        (hdirY : ∀ y : Y, direction y ≠ 0),
        (Fin (5 * RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) →
          (Fin (n + 1) → F) → F) →
        (Fin (5 * RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) →
          Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F) →
        (Fintype.card (bundledProofAlphabet F
          (5 * RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) (n + 1)) ≤
            2 ^ bundleBits) →
        (Fintype.card (bundledProofAlphabet F
          (5 * RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) (n + 1)) =
            2 ^ bundleBits) →
        (0 < inputN) →
        (5 * dA ≤ Fintype.card F) →
        (5 * dP ≤ Fintype.card F) →
        (((n : ℝ) + 1) ≤ α * (Fintype.card F : ℝ) / fieldBitSize F) →
        (0 ≤ lambda) →
        (finiteFieldSmallBias (F := F) direction lambda) →
        (lambda ≤ α / (((n : ℝ) + 1) * fieldBitSize F)) →
        ((Fintype.card Y : ℝ) ≤ (Fintype.card F : ℝ) ^ (n + 1)) →
        (0 < ε) →
        (ε / 2 ^ 28 ≤ α) →
        (∀ j,
          (structuredGateInterpolants basis hhf (canonicalConstantGateNodesOf hGateCard)
            (canonicalConstantGateTableBlocked
              (inputPaddedTranslatedCircuit X.2.1 X.1.2) hmh
              (commonTwoIndexRouteDimension_ge_five X)) j).totalDegree ≤ gateDegree) →
        ((gateRuleInterpolate (canonicalConstantGateNodesOf hGateCard)
          (fun v : Fin 4 → ZMod 2 =>
            structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0)
          (constantGateRule (F := F))).totalDegree ≤ psiDegree) →
        (max ((n + 1) * dP)
          (Fintype.card (Fin 4 → ZMod 2) * ((n + 1) * dA)) ≤ degreeBound) →
        (max ((n + 1) * dP)
          (psiDegree * max gateDegree ((n + 1) * dA)) ≤ degreeBound) →
        (((((n + 1) * dP + Fintype.card (Fin h → ZMod 2) : ℕ) : ℝ) /
          (Fintype.card F : ℝ)) ≤ ε) →
        ((degreeBound : ℝ) / (Fintype.card F : ℝ) ≤ ε) →
        (2 ≤ 2 ^ bundleBits) →
        (0 < inputRepeat) →
        (0 < proofRepeat) →
        (0 < bundleBits) →
        (0 < samplingDelta) →
        (samplingDelta ≤ 1) →
        (samplingDelta < inputFarDelta) →
        (inputFarDelta ≤ 1) →
        (8 * ε ≤ (1 / 4 : ℝ)) →
        ((((degreeBound + 1 : ℕ) : ℝ) /
          (Fintype.card F : ℝ) ≤ 1 / 6)) →
        (degreeBound + 1 ≤ Fintype.card F) →
        (419904 * (1 / (Fintype.card F : ℝ) + lambda) /
          (samplingDelta ^ 2 *
            ((inputN : ℝ) / (Fintype.card F : ℝ) ^ (n + 1))) ≤ samplingDelta / 12) →
        ((1 / (Fintype.card F : ℝ) + lambda) * (1 / 4 : ℝ) /
          (1 / 12 : ℝ) ^ (2 : ℕ) ≤ samplingDelta / 12) →
        (0 ≤ inputFarDelta - samplingDelta / 324) →
        ((n + 1) * Fintype.card (Fin h → ZMod 2) ≤ dA) →
        (∀ (_i : Fin (5 * RouteDimension
          (inputPaddedTranslatedCircuit X.2.1 X.1.2))) (j : Fin (n + 2)) (b : Fin 2),
          (if b = 0 then
              Fintype.card (Fin 4 → ZMod 2) *
                ((n + 1) * Fintype.card (Fin h → ZMod 2))
            else
              ((Fintype.card ConstantGateType - 1) +
                3 * (Fintype.card (Fin 4 → ZMod 2) - 1)) *
                ((n + 1) * Fintype.card (Fin h → ZMod 2))) +
            (j : ℕ) * (Fintype.card (Fin h → ZMod 2) - 1) ≤ dP) →
        ((n + 1) * Fintype.card (Fin h → ZMod 2) ≤ degreeBound) →
        (rho ≤ bundledPhysicalGeneralExactWeightedRobustThreshold rep inputRepeat
          proofRepeat (Fintype.card (Fin h → ZMod 2)) bundleBits inputN n F ε
          samplingDelta inputFarDelta) →
        let l := 5 * RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)
        let nodeCount := Fintype.card (Fin h → ZMod 2)
        let pivot := nonzeroDirectionPivot (F := F) direction hdirY
        ∃ V : PCPPVerifier Unit inputN
            (binaryProofLength bundleBits (bundledProofLength F (n + 1))) 1
            (binaryQueryCount bundleBits
              (weightedQueryCount
                (factorialQueryCount
                  (bundledPhysicalGeneralFullQueryCountRep rep F nodeCount))
                inputRepeat proofRepeat))
            (GeneralTestRandom F Y l n nodeCount pivot)
            (fun _ W => circuitValueLanguage inputN X W) inputFarDelta (1 - rho),
          V.RobustSoundness rho := by
  classical
  obtain ⟨α, hα, hsound⟩ :=
    exists_bundledPhysicalGeneral_exactWeighted_soundness_constantRep rep hrep
  refine ⟨α, hα, ?_⟩
  intro F _ _ _ _ Y _ _ inputN f n h dA dP gateDegree psiDegree degreeBound bundleBits
    inputRepeat proofRepeat lambda ε samplingDelta inputFarDelta rho basis hh4 hhf hhh X hmh
    hGateCard direction hdirY assignment constraint hcard hcardEq hn hdA hdP hdim hlambda
    hsmall hlambdaBound hcardY hεpos hεα hgate hpsi hresDegree₀ hresDegree₁ hrootZero
    hrootEdge hbits hInput hProof hA hsampling0 hsampling1 hinput_lt hinput_le_one hε
    hdegree_param hdegree_card hparam hproof_param hτ hassignment hconstraint hdegree hthreshold
  dsimp only
  let l := 5 * RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)
  let hl : 0 < l := commonTwoIndexLayerPos X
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
        (inputPaddedTranslatedCircuit X.2.1 X.1.2) hmh
        (commonTwoIndexRouteDimension_ge_five X))
  let inputPoint := blockedGeneralRawInputPoint basis hhf X hmh
  let MV := bundledPhysicalGeneralSymbolQueryVerifierRep rep
    (assignmentDegree := dA) (constraintDegree := dP) (degreeBound := degreeBound)
    basis hh4 hl inputPoint (blockedGeneralRawInputPoint_injective basis hhf X hmh)
    hcard hbits h nodes direction pivot nextLayer edgeFlag edgeNudge
    (structuredEdgeRule₀ basis hh4) (structuredEdgeRule₁ psi1 gatePolynomial)
    assignment constraint
  have hMV_eq
      (assignment' : Fin l → (Fin (n + 1) → F) → F)
      (constraint' : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F) :
      bundledPhysicalGeneralSymbolQueryVerifierRep rep
        (assignmentDegree := dA) (constraintDegree := dP) (degreeBound := degreeBound)
        basis hh4 hl inputPoint (blockedGeneralRawInputPoint_injective basis hhf X hmh)
        hcard hbits h nodes direction pivot nextLayer edgeFlag edgeNudge
        (structuredEdgeRule₀ basis hh4) (structuredEdgeRule₁ psi1 gatePolynomial)
        assignment' constraint' = MV := by
    rfl
  have hProofLen : 0 < bundledProofLength F (n + 1) := by
    rw [bundledProofLength_eq]
    positivity
  let WV := exactWeightedMixedQueryVerifier MV hn hProofLen hInput hProof
  let Q := exactWeightedBinaryQueryVerifier MV hn hProofLen hInput hProof hA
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
        binaryLocalDistToAccept WV hA () (combineProof W π) R) := by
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
      bundleBits inputRepeat proofRepeat lambda ε samplingDelta inputFarDelta basis hh4 hhf hhh
      X hmh hGateCard direction hdirY (combineProof W π) hcard hcardEq hn hfarZ hdA hdP
      hdim hlambda hsmall hlambdaBound hcardY hεpos hεα hgate hpsi hresDegree₀ hresDegree₁
      hrootZero hrootEdge hbits hInput hProof hA hsampling0 hsampling1 hinput_lt
      hinput_le_one hε hdegree_param hdegree_card hparam hproof_param hτ
    exact hthreshold.trans (by
      dsimp only [l, hl, nodeCount, nodes, pivot, nextLayer, edgeFlag, edgeNudge, psi1,
        gatePolynomial, inputPoint, MV] at hMV_eq hbound
      rw [hMV_eq] at hbound
      simpa [WV, binaryLocalDistToAccept] using hbound)
  refine ⟨{
    toQueryVerifier := Q
    completeness := ?_
    soundness := ?_ }, ?_⟩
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
    have hDval : (inputPaddedTranslatedCircuit X.2.1 X.1.2).eval σ
        (inputPaddedTranslatedCircuit X.2.1 X.1.2).output = true := by
      calc
        _ = X.2.1.value (fun i => σ (Fin.castLE X.1.2 i)) X.2.1.output := by
          simpa using inputPaddedTranslatedCircuit_eval_of_input X.2.1 X.1.2 σ
        _ = true := by
          simpa [PCP.Circuit.satByInput] using hsat
    have houtput : (fanoutCircuit
        (inputPaddedTranslatedCircuit X.2.1 X.1.2)).eval σ
        (fanoutCircuit (inputPaddedTranslatedCircuit X.2.1 X.1.2)).output = true := by
      rw [fanoutCircuit_preserves_function]
      exact hDval
    let canonicalAssignment := blockedCanonicalRawAssignment basis hh4 hhf X hmh σ
      (commonTwoIndexRouteDimension_ge_five X)
    let canonicalConstraint := blockedCanonicalRawConstraint basis hh4 hhf hhh X hmh hGateCard σ
      (commonTwoIndexRouteDimension_ge_five X)
    let proofSymbols := bundledPhysicalBinaryProof hcard h canonicalAssignment canonicalConstraint
    let proofBits : Fin (bundledProofLength F (n + 1)) → Fin bundleBits → Bool :=
      fun q => symbolBits (proofSymbols q)
    refine ⟨augmentedBinaryProof bundleBits (bundledProofLength F (n + 1)) proofBits, ?_⟩
    intro R
    have hsymbol := blockedCanonical_bundledPhysicalGeneral_canonical_completenessRep rep basis
      hh4 hhf hhh X hmh σ houtput (commonTwoIndexRouteDimension_ge_five X) hGateCard hcard
      hbits direction pivot hassignment hconstraint hdegree R
    rw [hMV_eq] at hsymbol
    have hweighted : MV.accepts () σ proofBits R := by
      simpa [canonicalAssignment, canonicalConstraint, proofSymbols, proofBits] using hsymbol
    have hbinary := (exactWeightedBinaryQueryVerifier_accepts_augmented_iff
      MV hn hProofLen hInput hProof hA () σ proofBits R).2 hweighted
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
      (V := WV) hA () (combineProof W π) (hdist W hfar π)
  · rintro ⟨⟩ W hfar π
    exact hdist W hfar π

end

end
end PCP.BGHSV04
