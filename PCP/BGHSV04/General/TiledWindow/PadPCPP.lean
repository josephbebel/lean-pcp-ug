import PCP.BGHSV04.General.TiledWindow.PCPP
import PCP.BGHSV04.Fanout.PaddedInstance

/-!
# The tiled general-`m` PCPP verifier at an arbitrary pad count

`exists_bundledPhysicalGeneralTiled_weightedBinaryPCPPVerifierAlpha`
(`PCP.BGHSV04.General.TiledWindow.PCPP`) is stated for the circuit
`inputPaddedTranslatedCircuit X.2.1 X.1.2`, the padding used at `m = 1`. Its route dimension is a
function of the size parameter alone, so the block hypothesis `(n + 1) · h = RouteDimension …` of
that theorem is not satisfiable in general, as `not_dvd_uniformRouteDimension`
(`PCP.BGHSV04.General.RouteDivisibility`) shows.

This file proves the same statement, `exists_padGeneralTiled_weightedBinaryPCPPVerifierAlpha`, for
`padTranslatedCircuitOf X padCount`, with the pad count a parameter subject only to
`17 ≤ padCount`. Every lemma the proof uses is stated for an arbitrary pad count, so the proof is
unchanged. The two instances are `routePadCount X.2.1 X.1.2` (the padding at `m = 1`) and
`blockRoutePadCount m X.2.1 X.1.2` (the `m`-divisible padding of `PCP.BGHSV04.Fanout.BlockPadding`),
and only the second satisfies the block hypothesis.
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
/-- **The binary PCPP verifier of the tiled construction, at an arbitrary pad count.** For every
tiling width `w > 0` there is `α > 0` such that, for every pad count `padCount ≥ 17` and under the
listed parameter conditions, if `rho ≤ bundledPhysicalGeneralTiledWeightedRobustThreshold w …`,
there is a binary PCPP verifier for the circuit `X` (input type `Unit`) at proximity
`inputFarDelta` with robust soundness `rho`, built on `padTranslatedCircuitOf X padCount`.

`exists_bundledPhysicalGeneralTiled_weightedBinaryPCPPVerifierAlpha` is the case
`padCount = routePadCount X.2.1 X.1.2`; the case `padCount = blockRoutePadCount (n + 1) X.2.1 X.1.2`
makes the block hypothesis `(n + 1) · h = RouteDimension …` hold by construction. -/
theorem exists_padGeneralTiled_weightedBinaryPCPPVerifierAlpha
    (w : ℕ) (hwpos : 0 < w) :
    ∃ α : ℝ, 0 < α ∧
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
        (hparam : 419904 * (1 / (Fintype.card F : ℝ) + lambda) /
          (samplingDelta ^ 2 *
            ((inputN : ℝ) / (Fintype.card F : ℝ) ^ (n + 1))) ≤ samplingDelta / 12)
        (hproof_param : (1 / (Fintype.card F : ℝ) + lambda) * (1 / 4 : ℝ) /
          (1 / 12 : ℝ) ^ (2 : ℕ) ≤ samplingDelta / 12)
        (hslotw : generalSamplingSlotUpper inputN n F samplingDelta ≤ w)
        (hlossbound :
          ((generalSamplingSlotUpper inputN n F samplingDelta : ℕ) : ℝ) / (w : ℝ) ≤ loss)
        (hτ : 0 ≤ inputFarDelta - samplingDelta / 324 - loss)
        (hassignment : (n + 1) * Fintype.card (Fin h → ZMod 2) ≤ dA)
        (hconstraint : ∀ (_i : Fin (5 * RouteDimension
          (padTranslatedCircuitOf X padCount))) (j : Fin (n + 2)) (b : Fin 2),
          (if b = 0 then
              Fintype.card (Fin 4 → ZMod 2) *
                ((n + 1) * Fintype.card (Fin h → ZMod 2))
            else
              ((Fintype.card ConstantGateType - 1) +
                3 * (Fintype.card (Fin 4 → ZMod 2) - 1)) *
                ((n + 1) * Fintype.card (Fin h → ZMod 2))) +
            (j : ℕ) * (Fintype.card (Fin h → ZMod 2) - 1) ≤ dP)
        (hdegree : (n + 1) * Fintype.card (Fin h → ZMod 2) ≤ degreeBound)
        (hthreshold : rho ≤ bundledPhysicalGeneralTiledWeightedRobustThreshold w inputRepeat
          proofRepeat (Fintype.card (Fin h → ZMod 2)) bundleBits F ε
          samplingDelta inputFarDelta loss),
        let l := 5 * RouteDimension (padTranslatedCircuitOf X padCount)
        let nodeCount := Fintype.card (Fin h → ZMod 2)
        let pivot := nonzeroDirectionPivot (F := F) direction hdirY
        ∃ V : PCPPVerifier Unit inputN
            (binaryProofLength bundleBits (bundledProofLength F (n + 1))) 1
            (binaryQueryCount bundleBits
              (weightedQueryCount
                (factorialQueryCount
                  (bundledPhysicalGeneralFullQueryCountTiled w F nodeCount))
                inputRepeat proofRepeat))
            (GeneralTestRandom F Y l n nodeCount pivot)
            (fun _ W => circuitValueLanguage inputN X W) inputFarDelta (1 - rho),
          V.RobustSoundness rho := by
  classical
  obtain ⟨α, hα, hsoundAll⟩ := exists_padGeneralTiled_soundness_constantAlpha
  have hsound := hsoundAll w hwpos
  refine ⟨α, hα, ?_⟩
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
      bundleBits inputRepeat proofRepeat lambda ε samplingDelta inputFarDelta loss basis hh4 hhf
      hhh X hmh hGateCard direction hdirY (combineProof W π) hcard hcardEq hn hfarZ hdA hdP
      hdim hlambda hsmall hlambdaBound hcardY hεpos hεα hgate hpsi hresDegree₀ hresDegree₁
      hrootZero hrootEdge hbits hInput hProof hA hsampling0 hsampling1 hinput_lt
      hinput_le_one hε hdegree_param hdegree_card hparam hproof_param hslotw hlossbound hτ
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
    have hsymbol := padCanonical_bundledPhysicalGeneral_canonical_completenessTiled w basis
      hh4 hhf hhh hn X hmh σ houtput
      (padTranslatedCircuitOf_routeDimension_ge_five X padCount) hGateCard hcard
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
