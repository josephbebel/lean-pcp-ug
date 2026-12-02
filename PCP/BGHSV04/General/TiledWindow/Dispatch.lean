import PCP.BGHSV04.General.ExactWeightedDispatch
import PCP.BGHSV04.General.TiledWindow.PhysicalArm
import PCP.BGHSV04.General.TiledWindow.InputAverage
import PCP.BGHSV04.General.TiledWindow.Threshold
import PCP.BGHSV04.Fanout.PaddedInstance

/-!
# The case analysis of Lemma 8.8 for the tiled, exact-weighted general-`m` verifier

The soundness proof of Lemma 8.8 of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan (*Robust PCPs
of Proximity, Shorter PCPs and Applications to Coding*) splits into five cases: either the
distance of the local view from the accepting code is large on one of the four algebraic tests,
or the assignment and constraint polynomials are close to low-degree and the input is far. This
file proves, for the tiled verifier `bundledPhysicalGeneralSymbolQueryVerifierTiled w` with the
§8.3 weighting, that in each case the expected binary distance to acceptance is at least
`bundledPhysicalGeneralTiledWeightedRobustThreshold`.

The argument is that of `PCP.BGHSV04.General.Window.Dispatch`, with two differences. Every share is
taken against the exact tiled query count `(7|F| + h) + w`, and the four algebraic cases lose
nothing to deviations from the mean: the tiled local view has the same size on every line, so
`bundledPhysicalGeneral_outerWeighted_binaryLocalDistance_avg_ge_of_physicalMassTiled` needs no
good event. The good event of the input case is unchanged (probability `5·samplingDelta/12` of
failure), but its Sampling upper tail is used to bound the Claim-8.5 imbalance of the tiling.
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

set_option maxHeartbeats 30000000 in
/-- **Lemma 8.8's case analysis for the tiled verifier.** If one of the five alternatives of
`hcase` holds (the average distance of the local view from the accepting code is at least one of
the four algebraic thresholds, or the assignment and constraints are `8ε`-close to low-degree
polynomials and the input is `inputFarDelta`-far), then the expected binary distance to acceptance
of the §8.3 weighted mix (`exactWeightedMixedQueryVerifier`) of
`bundledPhysicalGeneralSymbolQueryVerifierTiled w` is at least
`bundledPhysicalGeneralTiledWeightedRobustThreshold`.

This is `bundledPhysicalGeneralWindow_binaryLocalDistance_avg_ge_of_quantitativeCase` for the tiled
verifier: every share is normalised by the exact tiled query count `(7|F| + h) + w`, the four
algebraic cases have no deviation loss, the input case allows failure probability
`5·samplingDelta/12`, and its `τ` is reduced by the tiling imbalance `loss`. -/
theorem bundledPhysicalGeneralTiled_binaryLocalDistance_avg_ge_of_quantitativeCase
    (w : ℕ) (hwpos : 0 < w)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Nonempty Y] [Algebra (ZMod 2) F]
    {inputN f n shiftHeight dA dP nodeCount bundleBits degreeBound
      inputRepeat proofRepeat : ℕ}
    {lambda ε samplingDelta inputFarDelta loss : ℝ}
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
    (hslotw : generalSamplingSlotUpper inputN n F samplingDelta ≤ w)
    (hlossbound : ((generalSamplingSlotUpper inputN n F samplingDelta : ℕ) : ℝ) / (w : ℝ) ≤ loss)
    (hτ : 0 ≤ inputFarDelta - samplingDelta / 324 - loss)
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
    let V := bundledPhysicalGeneralSymbolQueryVerifierTiled w
      (assignmentDegree := dA) (constraintDegree := dP) (degreeBound := degreeBound)
      basis hh4 hl hn inputPoint
      hcard hbits shiftHeight nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
      assignment constraint
    bundledPhysicalGeneralTiledWeightedRobustThreshold w inputRepeat proofRepeat nodeCount
        bundleBits F ε samplingDelta inputFarDelta loss ≤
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
  let V := bundledPhysicalGeneralSymbolQueryVerifierTiled w
    (assignmentDegree := dA) (constraintDegree := dP) (degreeBound := degreeBound)
    basis hh4 hl hn inputPoint
    hcard hbits shiftHeight nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
    assignment constraint
  let target := bundledPhysicalGeneralTiledWeightedRobustThreshold w inputRepeat proofRepeat
    nodeCount bundleBits F ε samplingDelta inputFarDelta loss
  let Wn : ℕ := bundledPhysicalGeneralFullQueryCountTiled w F nodeCount
  let M : ℝ := (Wn : ℝ)
  let weightTotal : ℝ := inputRepeat + proofRepeat
  let physicalScale : ℝ :=
    spielmanRobustFactor bundleBits * ((proofRepeat : ℝ) / M / weightTotal)
  let slotRatio : ℝ := (w : ℝ) / Fintype.card F
  let proofLower : ℝ :=
    (Fintype.card F : ℝ) / M / weightTotal * ((proofRepeat : ℝ) / 2)
  let inputLower : ℝ :=
    (Fintype.card F : ℝ) / M / weightTotal *
      ((inputRepeat : ℝ) * slotRatio * (inputFarDelta - samplingDelta / 324 - loss))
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
        (1 - samplingDelta / 2) := by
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
    have hmain :=
      bundledPhysicalGeneral_outerWeighted_binaryLocalDistance_avg_ge_of_physicalMassTiled
      w (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
      (assignmentDegree := dA) (constraintDegree := dP) (degreeBound := degreeBound)
      basis hh4 hl hn inputPoint
      hcard hbits hInput hProof hA
      shiftHeight nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
      assignment constraint z mass hmass
    calc physicalScale * mass ≤ _ := by
          simpa [physicalScale, M, Wn] using hmain
      _ = _ := rfl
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
      rcases bundledPhysicalGeneralSymbolAcceptingCodeTiled_nonempty
        (assignmentDegree := dA) (constraintDegree := dP) (degreeBound := degreeBound)
        w basis hh4 hl hn inputPoint hcard hbits shiftHeight nodes
        direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint R
        with ⟨c, hc, hcompat⟩
      refine ⟨c, ?_⟩
      simp only [exactWeightedAcceptingBaseCandidates, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact ⟨hc, hcompat⟩
    have hsample := bundledPhysicalGeneral_claim85Sampling_binaryLocalDistance_avg_tiled_ge
      w hwpos basis hh4 hl inputPoint
      (padGeneralRawInputPoint_injective basis hhf X hmh) hcard hbits hInput hProof hn hA
      shiftHeight nodes direction hdirY nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
      assignment constraint z decodedAt hdecodeAt correctedPoly correctedWord hcorrected hrepair
      hsmall hlambda hsampling0 hsampling1 hparam hslotw hlossbound hτ hC
    have huniform : (0 : ℝ) ≤ min (spielmanRobustFactor bundleBits * proofLower) inputLower := by
      have hpf : (0 : ℝ) ≤ proofLower := by
        dsimp [proofLower, M, Wn]
        positivity
      have hin : (0 : ℝ) ≤ inputLower := by
        have hratio : (0 : ℝ) ≤ slotRatio := by
          dsimp [slotRatio]; positivity
        have hnn : (0 : ℝ) ≤ (inputRepeat : ℝ) * slotRatio *
            (inputFarDelta - samplingDelta / 324 - loss) :=
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hratio) hτ
        have hcoef : (0 : ℝ) ≤ (Fintype.card F : ℝ) / M / weightTotal := by
          dsimp [M, Wn, weightTotal]; positivity
        exact mul_nonneg hcoef hnn
      exact le_min (mul_nonneg spielmanRobustFactor_nonneg hpf) hin
    have hweaken : min (spielmanRobustFactor bundleBits * proofLower) inputLower *
        (1 - samplingDelta / 2) ≤
        min (spielmanRobustFactor bundleBits * proofLower) inputLower *
          (1 - 5 * samplingDelta / 12) :=
      mul_le_mul_of_nonneg_left (by linarith) huniform
    exact hthInput.trans (hweaken.trans (by
      simpa [V, pivot, inputPoint, l, hl, M, Wn, weightTotal, slotRatio, proofLower,
        inputLower, correctedPoly, correctedWord] using hsample))


end

end
end PCP.BGHSV04
