import PCP.BGHSV04.General.BinaryCaseSplit
import PCP.BGHSV04.General.FullCarrier.WeightedPhysical
import PCP.BGHSV04.General.FullCarrier.SamplingLemma
import PCP.BGHSV04.Claim85.RawInputDensity
import PCP.BGHSV04.Fanout.PaddedInstance

/-!
# Lemma 8.8 for the weighted general-`m` verifier with a fixed query-count bound

Part of the general-`m` proof of Lemma 8.8 of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan,
*Robust PCPs of Proximity, Shorter PCPs and Applications to Coding*. This file combines the four
quantitative algebraic alternatives of Lemma 8.8 and the sampled Claim 8.5 input alternative into
a lower bound on the expected binary local distance of `exactWeightedMixedQueryVerifier` applied to
the general-`m` symbol-query verifier. Every alternative is normalised by the same query-count
bound `bundledPhysicalGeneralFullQueryCountRep rep F nodeCount`, which does not depend on the random
string, and uses the same outer proof and input weights `proofRepeat`, `inputRepeat`.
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

variable {padCount : ℕ} [Fact (17 ≤ padCount)]

/-- The robustness threshold of the weighted general-`m` verifier with the fixed query-count bound
`M = bundledPhysicalGeneralFullQueryCountRep rep F nodeCount`: the minimum of the four algebraic
terms `s · |F|·ε/2^28`, `s · |F|·(1 - 9ε)`, `s · 2|F|·(1 - 19ε)/2`, `s · |F|·(1 - 41ε)/5`, where
`s = spielmanRobustFactor bundleBits · proofRepeat / (M · (inputRepeat + proofRepeat))`, and the
input term `min (spielmanRobustFactor bundleBits · proofLower) inputLower · (1 - samplingDelta/3)`.
-/
def bundledPhysicalGeneralExactWeightedRobustThreshold
    (rep inputRepeat proofRepeat nodeCount bundleBits inputN n : ℕ)
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (ε samplingDelta inputFarDelta : ℝ) : ℝ :=
  let M : ℝ := bundledPhysicalGeneralFullQueryCountRep rep F nodeCount
  let weightTotal : ℝ := inputRepeat + proofRepeat
  let physicalScale : ℝ :=
    spielmanRobustFactor bundleBits * ((proofRepeat : ℝ) / M / weightTotal)
  let slotLower : ℝ :=
    (1 - samplingDelta / 648) * ((inputN : ℝ) / (Fintype.card F : ℝ) ^ n)
  let slotRatio : ℝ := (rep : ℝ) * slotLower / Fintype.card F
  let proofLower : ℝ :=
    (Fintype.card F : ℝ) / M / weightTotal * ((proofRepeat : ℝ) / 2)
  let inputLower : ℝ :=
    (Fintype.card F : ℝ) / M / weightTotal *
      ((inputRepeat : ℝ) * slotRatio * (inputFarDelta - samplingDelta / 324))
  min
    (physicalScale * ((Fintype.card F : ℝ) * (ε / 2 ^ 28)))
    (min
      (physicalScale * ((Fintype.card F : ℝ) * (1 - 9 * ε)))
      (min
        (physicalScale *
          ((Fintype.card (Fin 2 × F) : ℝ) * ((1 - 19 * ε) / 2)))
        (min
          (physicalScale * ((Fintype.card F : ℝ) * ((1 - 41 * ε) / 5)))
          (min (spielmanRobustFactor bundleBits * proofLower) inputLower *
            (1 - samplingDelta / 3)))))

set_option maxHeartbeats 30000000 in
/-- **Lemma 8.8 from its quantitative alternatives, for the weighted verifier.**

If the decoded proof satisfies one of the alternatives in `hcase` (the algebraic mass
`physicalMass` is at least `|F|·ε/2^28`; or there are low-degree polynomials `A`, `P` that are
`8ε`-close to the tables and either the mass is at least one of `|F|(1 - 9ε)`,
`2|F|(1 - 19ε)/2`, `|F|(1 - 41ε)/5`, or the input is far in the sense of
`blockedGeneralInputFar`), then the expected binary local distance to acceptance of
`exactWeightedMixedQueryVerifier V …` is at least
`bundledPhysicalGeneralExactWeightedRobustThreshold …`. -/
theorem bundledPhysicalGeneral_exactWeighted_binaryLocalDistance_avg_ge_of_quantitativeCase
    (rep : ℕ) (hrep : 0 < rep)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Nonempty Y] [Algebra (ZMod 2) F]
    {inputN f n shiftHeight dA dP nodeCount bundleBits degreeBound
      inputRepeat proofRepeat : ℕ}
    {lambda ε samplingDelta inputFarDelta : ℝ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : shiftHeight ≤ f) (hn : 0 < inputN)
    (X : CircuitValueInput inputN)
    (hmh : (n + 1) * shiftHeight =
      RouteDimension (padTranslatedCircuitOf X padCount))
    (direction : Y → (Fin (n + 1) → F))
    (hdirY : ∀ y : Y, direction y ≠ 0)
    (nodes : Fin nodeCount → F)
    (nextLayer : Fin (5 * RouteDimension
      (padTranslatedCircuitOf X padCount)) →
        Fin (5 * RouteDimension (padTranslatedCircuitOf X padCount)))
    (edgeFlag : Fin (5 * RouteDimension
      (padTranslatedCircuitOf X padCount)) → Fin 2)
    (edgeNudge : Fin (5 * RouteDimension
      (padTranslatedCircuitOf X padCount)) → F)
    (edgeRule₀ edgeRule₁ :
      (Fin (5 * RouteDimension (padTranslatedCircuitOf X padCount)) ×
        (Fin (n + 1) → F)) → F → F → F → F)
    (assignment : Fin (5 * RouteDimension
      (padTranslatedCircuitOf X padCount)) → (Fin (n + 1) → F) → F)
    (constraint : Fin (5 * RouteDimension
      (padTranslatedCircuitOf X padCount)) →
        Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (hcard : Fintype.card (bundledProofAlphabet F
      (5 * RouteDimension (padTranslatedCircuitOf X padCount)) (n + 1)) ≤
        2 ^ bundleBits)
    (hbits : 2 ≤ 2 ^ bundleBits)
    (hInput : 0 < inputRepeat) (hProof : 0 < proofRepeat)
    (hA : 0 < bundleBits)
    (z : Fin (inputN + binaryProofLength bundleBits (bundledProofLength F (n + 1))) → Fin 2)
    (decodedAt : (Fin (n + 1) → F) → bundledProofAlphabet F
      (5 * RouteDimension (padTranslatedCircuitOf X padCount)) (n + 1))
    (hdecodeAt : ∀ x,
      fieldSymbolDecode (F := bundledProofAlphabet F
        (5 * RouteDimension (padTranslatedCircuitOf X padCount)) (n + 1))
        (Fin.ofBits (binaryDecodedProofNearest z (bundledProofPosition x))) = some (decodedAt x))
    (hraw : ∀ x,
      assignment ⟨0, padTranslatedCircuitOf_layerPos X padCount⟩ (rightCyclicShift x) =
        decodedAt x (assignmentSlot ⟨0, padTranslatedCircuitOf_layerPos X padCount⟩))
    (hsmall : finiteFieldSmallBias direction lambda)
    (hlambda : 0 ≤ lambda)
    (hsampling0 : 0 < samplingDelta) (hsampling1 : samplingDelta ≤ 1)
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
    (hτ : 0 ≤ inputFarDelta - samplingDelta / 324)
    (hcase :
      let l := 5 * RouteDimension (padTranslatedCircuitOf X padCount)
      let pivot := nonzeroDirectionPivot (F := F) direction hdirY
      let physicalMass : ℝ :=
        (Fintype.card (bundledPhysicalGeneralQuerySlot F nodeCount) : ℝ) *
          Probability.avg (fun R : GeneralTestRandom F Y l n nodeCount pivot =>
            distanceToCode
              (bundledPhysicalGeneralBinaryAcceptingCode pivot shiftHeight dA dP nodes nextLayer
                edgeFlag edgeNudge edgeRule₀ edgeRule₁ R.1)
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
              blockedGeneralInputFar basis hh4 hhf X hmh
                (fun i => eccBoolToFinTwo (binaryExtractInput z i)) inputFarDelta A)) :
    let l := 5 * RouteDimension (padTranslatedCircuitOf X padCount)
    let hl : 0 < l := padTranslatedCircuitOf_layerPos X padCount
    let pivot := nonzeroDirectionPivot (F := F) direction hdirY
    let inputPoint := padGeneralRawInputPoint basis hhf X hmh
    let V := bundledPhysicalGeneralSymbolQueryVerifierRep rep
      (assignmentDegree := dA) (constraintDegree := dP) (degreeBound := degreeBound)
      basis hh4 hl inputPoint (padGeneralRawInputPoint_injective basis hhf X hmh)
      hcard hbits shiftHeight nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
      assignment constraint
    bundledPhysicalGeneralExactWeightedRobustThreshold rep inputRepeat proofRepeat nodeCount
        bundleBits inputN n F ε samplingDelta inputFarDelta ≤
      Probability.avg (fun R : GeneralTestRandom F Y l n nodeCount pivot =>
        binaryLocalDistToAccept
          (exactWeightedMixedQueryVerifier V hn (by
            rw [bundledProofLength_eq]
            positivity) hInput hProof)
          hA () z R) := by
  classical
  dsimp only
  let l := 5 * RouteDimension (padTranslatedCircuitOf X padCount)
  let hl : 0 < l := padTranslatedCircuitOf_layerPos X padCount
  let pivot := nonzeroDirectionPivot (F := F) direction hdirY
  let inputPoint := padGeneralRawInputPoint basis hhf X hmh
  let physicalMass : ℝ :=
    (Fintype.card (bundledPhysicalGeneralQuerySlot F nodeCount) : ℝ) *
      Probability.avg (fun R : GeneralTestRandom F Y l n nodeCount pivot =>
        distanceToCode
          (bundledPhysicalGeneralBinaryAcceptingCode pivot shiftHeight dA dP nodes nextLayer
            edgeFlag edgeNudge edgeRule₀ edgeRule₁ R.1)
          (fun q =>
            (Fin.append
              (fun i => boolSymbol hbits (binaryExtractInput z i))
              (fun i => Fin.ofBits (binaryDecodedProofNearest z i)))
            (Fin.natAdd inputN
              (bundledPhysicalGeneralQueryPosition direction pivot nodes R.1 R.2 q))))
  let V := bundledPhysicalGeneralSymbolQueryVerifierRep rep
    (assignmentDegree := dA) (constraintDegree := dP) (degreeBound := degreeBound)
    basis hh4 hl inputPoint (padGeneralRawInputPoint_injective basis hhf X hmh)
    hcard hbits shiftHeight nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
    assignment constraint
  let target := bundledPhysicalGeneralExactWeightedRobustThreshold rep inputRepeat proofRepeat
    nodeCount bundleBits inputN n F ε samplingDelta inputFarDelta
  let M : ℝ := bundledPhysicalGeneralFullQueryCountRep rep F nodeCount
  let weightTotal : ℝ := inputRepeat + proofRepeat
  let physicalScale : ℝ :=
    spielmanRobustFactor bundleBits * ((proofRepeat : ℝ) / M / weightTotal)
  let slotLower : ℝ :=
    (1 - samplingDelta / 648) * ((inputN : ℝ) / (Fintype.card F : ℝ) ^ n)
  let slotRatio : ℝ := (rep : ℝ) * slotLower / Fintype.card F
  let proofLower : ℝ :=
    (Fintype.card F : ℝ) / M / weightTotal * ((proofRepeat : ℝ) / 2)
  let inputLower : ℝ :=
    (Fintype.card F : ℝ) / M / weightTotal *
      ((inputRepeat : ℝ) * slotRatio * (inputFarDelta - samplingDelta / 324))
  have hthLow : target ≤ physicalScale *
      ((Fintype.card F : ℝ) * (ε / 2 ^ 28)) := by
    exact min_le_left _ _
  have hthTerminal : target ≤ physicalScale *
      ((Fintype.card F : ℝ) * (1 - 9 * ε)) := by
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hthZero : target ≤ physicalScale *
      ((Fintype.card (Fin 2 × F) : ℝ) * ((1 - 19 * ε) / 2)) := by
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hthEdge : target ≤ physicalScale *
      ((Fintype.card F : ℝ) * ((1 - 41 * ε) / 5)) := by
    exact (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
  have hthInput : target ≤
      min (spielmanRobustFactor bundleBits * proofLower) inputLower *
        (1 - samplingDelta / 3) := by
    exact (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))
  have hphysical (mass : ℝ) (hmass : mass ≤ physicalMass) :
      physicalScale * mass ≤
        Probability.avg (fun R : GeneralTestRandom F Y l n nodeCount pivot =>
          binaryLocalDistToAccept
            (exactWeightedMixedQueryVerifier V hn (by
              rw [bundledProofLength_eq]
              positivity) hInput hProof)
            hA () z R) := by
    change spielmanRobustFactor bundleBits *
        ((proofRepeat : ℝ) /
          (bundledPhysicalGeneralFullQueryCountRep rep F nodeCount : ℝ) /
          (inputRepeat + proofRepeat : ℝ)) * mass ≤ _
    exact bundledPhysicalGeneral_outerWeighted_binaryLocalDistance_avg_ge_of_physicalMass rep
      (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
      (assignmentDegree := dA) (constraintDegree := dP) (degreeBound := degreeBound)
      basis hh4 hl inputPoint
      (padGeneralRawInputPoint_injective basis hhf X hmh) hcard hbits hn hInput hProof hA
      shiftHeight nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
      assignment constraint z mass hmass
  rcases hcase with hlow | ⟨A, P, hdegreeA, hcloseA, hcloseP, halternative⟩
  · exact hthLow.trans (hphysical _ hlow)
  rcases halternative with hterminal | hzero | hedge | hinput
  · exact hthTerminal.trans (hphysical _ hterminal)
  · exact hthZero.trans (hphysical _ hzero)
  · exact hthEdge.trans (hphysical _ hedge)
  · let correctedPoly : canonicalLineCarrier (F := F) pivot → Polynomial F := fun line =>
      canonicalLineRestriction line.2.1 (direction line.1)
        (blockedGeneralRawCorrectedPolynomial A ⟨0, padTranslatedCircuitOf_layerPos X padCount⟩)
    let correctedWord := blockedGeneralCorrectedInputWord basis hh4 hhf X hmh A
    have hrepair : 1 - samplingDelta / 4 ≤
        Probability.eventProb (fun line : canonicalLineCarrier (F := F) pivot =>
          claim85LocalRepairEvent
            (fun _ t => decodedAt (canonicalLinePoint direction pivot line t)
              (assignmentSlot ⟨0, hl⟩))
            (fun _ => correctedPoly line)
            (fun s => claim85InputRepairDistance
              (fun s => finiteFieldLineEventDensity (inputLocationEvent inputPoint) direction
                (s.1, s.2.1))
              (fun s => finiteFieldLineEventDensity
                (inputMismatchEvent inputPoint
                  (fun i => eccBoolToFinTwo (binaryExtractInput z i)) correctedWord)
                direction (s.1, s.2.1)) s)
            degreeBound (inputFarDelta - samplingDelta / 324) line) := by
      have hrawRepair := blockedGeneral_claim85_rawInputRepair
        (assignmentDegree := degreeBound) basis hh4 hhf hn X hmh
        (fun i => eccBoolToFinTwo (binaryExtractInput z i)) A assignment direction hdirY
        hsmall hlambda hsampling0
        (hdegreeA ⟨0, hl⟩) (hcloseA _) hinput hε hinput_lt
        hinput_le_one hdegree_param hdegree_card hparam hproof_param
      have hzero : (⟨0, hl⟩ : Fin l) =
          (⟨0, padTranslatedCircuitOf_layerPos X padCount⟩ : Fin
            (5 * RouteDimension (padTranslatedCircuitOf X padCount))) := by
        rfl
      rw [hzero]
      simpa [pivot, inputPoint, correctedPoly, correctedWord, hraw,
        canonicalLinePoint_eq_subfieldLineMap, claim85LocalRepairEvent] using hrawRepair
    have hcorrected : ∀ line,
        ∀ i : proximityInputSlot direction pivot line inputPoint,
          ∀ t : F,
            inputPoint i.1 = canonicalLinePoint direction pivot line t →
            correctedWord i.1 =
              if zmodTwoToBool (basis.repr ((correctedPoly line).eval t) ⟨2, by omega⟩)
              then 1 else 0 := by
      intro line i t hpoint
      simpa [inputPoint, correctedWord, correctedPoly, pivot, hl] using
        (blockedGeneralRawCorrectedInputWord_eq_canonicalLineRestriction basis hh4 hhf X hmh
          direction pivot line A i.1 t hpoint)
    have hC : ∀ R, (exactWeightedAcceptingBaseCandidates V () R).Nonempty := by
      intro R
      rcases bundledPhysicalGeneralSymbolAcceptingCodeRep_nonempty
        (assignmentDegree := dA) (constraintDegree := dP) (degreeBound := degreeBound)
        rep basis hh4 hl inputPoint
        (padGeneralRawInputPoint_injective basis hhf X hmh) hcard hbits shiftHeight nodes
        direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint R
        with ⟨c, hc, hcompat⟩
      refine ⟨c, ?_⟩
      simp only [exactWeightedAcceptingBaseCandidates, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact ⟨hc, hcompat⟩
    have hsample := bundledPhysicalGeneral_claim85Sampling_binaryLocalDistance_avg_geRep
      rep hrep basis hh4 hl inputPoint
      (padGeneralRawInputPoint_injective basis hhf X hmh) hcard hbits hInput hProof hn hA
      shiftHeight nodes direction hdirY nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
      assignment constraint z decodedAt hdecodeAt correctedPoly correctedWord hcorrected hrepair
      hsmall hlambda hsampling0 hsampling1 hparam hτ hC
    exact hthInput.trans (by
      simpa [V, pivot, inputPoint, l, hl, M, weightTotal, slotLower, slotRatio, proofLower,
        inputLower, correctedPoly, correctedWord] using hsample)

end

end
end PCP.BGHSV04
