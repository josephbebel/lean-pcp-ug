import PCP.BGHSV04.General.ExactWeightedDispatch
import PCP.BGHSV04.General.DummyFree.Threshold
import PCP.BGHSV04.General.DummyFree.PhysicalArm
import PCP.BGHSV04.General.DummyFree.InputArm
import PCP.BGHSV04.Fanout.PaddedInstance

/-!
# The Lemma 8.8 case split for the dummy-free general verifier, against the Sampling window

The analogue of `PCP.BGHSV04.General.Window.Dispatch` for the threshold
`bundledPhysicalGeneralWindowBaseRobustThreshold` of the binary verifier without the §8.3
weighting layer ("dummy-free").  The five alternatives, the Sampling-window normalisation and the
deviation loss are the same; the difference is that every share is taken against the local view of
`bundledPhysicalGeneralSymbolQueryVerifierRep` itself rather than its weighted version, so the
four algebraic alternatives are scaled by `1/W` instead of `wP/W`.
`PCP.BGHSV04.General.Window.QuadraticDelta` explains why this matters.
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
/-- **The Lemma 8.8 case split against the dummy-free Sampling-window threshold.**

The analogue of `bundledPhysicalGeneralWindow_binaryLocalDistance_avg_ge_of_quantitativeCase` for
`bundledPhysicalGeneralWindowBaseRobustThreshold`.  Suppose the quantitative case split `hcase`
holds for the decoded binary proof `z`: either the scaled average decoded distance
`physicalMass` is at least `|F| · ε/2^28`, or there are `8ε`-close corrected tables for which one
of the three numerical bounds on `physicalMass` or the input-farness alternative holds.  Then the
average over random strings of the local distance to acceptance of the dummy-free symbol verifier
is at least the threshold.  Each share is normalised by the Sampling window, the four algebraic
alternatives pay the deviation loss, and the input alternative's allowance for the good sampling
event is `5·samplingDelta/12`. -/
theorem bundledPhysicalGeneralWindowBase_binaryLocalDistance_avg_ge_of_quantitativeCase
    (rep : ℕ) (hrep : 0 < rep)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Nonempty Y] [Algebra (ZMod 2) F]
    {inputN f n shiftHeight dA dP nodeCount bundleBits degreeBound : ℕ}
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
    bundledPhysicalGeneralWindowBaseRobustThreshold rep
        (generalSamplingSlotUpper inputN n F samplingDelta) nodeCount
        bundleBits inputN n F ε samplingDelta inputFarDelta ≤
      Probability.avg (fun R : GeneralTestRandom F Y l n nodeCount pivot =>
        binaryLocalDistToAccept V hA () z R) := by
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
  let target := bundledPhysicalGeneralWindowBaseRobustThreshold rep
    (generalSamplingSlotUpper inputN n F samplingDelta)
    nodeCount bundleBits inputN n F ε samplingDelta inputFarDelta
  let Wn : ℕ := bundledPhysicalGeneralQueryCount F nodeCount + Fintype.card F +
    rep * generalSamplingSlotUpper inputN n F samplingDelta
  let M : ℝ := (Wn : ℝ)
  let loss : ℝ := generalWindowDeviationLoss nodeCount F samplingDelta
  let physicalScale : ℝ := spielmanRobustFactor bundleBits * (1 / M)
  let slotLower : ℝ :=
    (1 - samplingDelta / 648) * ((inputN : ℝ) / (Fintype.card F : ℝ) ^ n)
  let proofLower : ℝ := (Fintype.card F : ℝ) / M / 2
  let inputLower : ℝ :=
    (rep : ℝ) * slotLower / M * (inputFarDelta - samplingDelta / 324)
  have hthLow : target ≤ physicalScale *
      ((Fintype.card F : ℝ) * (ε / 2 ^ 28) - loss) := by
    exact min_le_left _ _
  have hthTerminal : target ≤ physicalScale *
      ((Fintype.card F : ℝ) * (1 - 9 * ε) - loss) := by
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hthZero : target ≤ physicalScale *
      ((Fintype.card (Fin 2 × F) : ℝ) * ((1 - 19 * ε) / 2) - loss) := by
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hthEdge : target ≤ physicalScale *
      ((Fintype.card F : ℝ) * ((1 - 41 * ε) / 5) - loss) := by
    exact (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
  have hthInput : target ≤
      min (spielmanRobustFactor bundleBits * proofLower) inputLower *
        (1 - samplingDelta / 2) := by
    exact (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))
  let goodSlot : GeneralTestRandom F Y l n nodeCount pivot → Prop := fun R =>
    (Nat.card (proximityInputSlot direction pivot R.1.lowLine inputPoint) : ℝ) ≤
      (1 + samplingDelta / 648) * ((inputN : ℝ) / (Fintype.card F : ℝ) ^ n)
  have hgoodBound : ∀ R, goodSlot R →
      Nat.card (bundledPhysicalGeneralFullQuerySlotRep rep direction pivot inputPoint R) ≤ Wn := by
    intro R hR
    have hfloor : Nat.card (proximityInputSlot direction pivot R.1.lowLine inputPoint) ≤
        generalSamplingSlotUpper inputN n F samplingDelta := by
      unfold generalSamplingSlotUpper
      exact Nat.le_floor hR
    exact bundledPhysicalGeneralFullQuerySlot_card_le_window rep direction pivot inputPoint R
      (padGeneralRawInputPoint_injective basis hhf X hmh) _ hfloor
  have hbadSlot : Probability.eventProb (fun R : GeneralTestRandom F Y l n nodeCount pivot =>
      ¬ goodSlot R) ≤ samplingDelta / 12 := by
    have hline := eventProb_proximityInputSlot_natCard_gt_le_of_smallBias
      direction hdirY inputPoint (padGeneralRawInputPoint_injective basis hhf X hmh)
      lambda samplingDelta hsmall hlambda hsampling0 hn hparam
    have htransport := generalTestRandom_eventProb_lowLine_eq (F := F) (Y := Y) (l := l)
      (n := n) (h := nodeCount) hl pivot
      (fun line => ¬ ((Nat.card (proximityInputSlot direction pivot line inputPoint) : ℝ) ≤
        (1 + samplingDelta / 648) * ((inputN : ℝ) / (Fintype.card F : ℝ) ^ n)))
    rw [show (fun R : GeneralTestRandom F Y l n nodeCount pivot => ¬ goodSlot R) =
        (fun R : GeneralTestRandom F Y l n nodeCount pivot =>
          ¬ ((Nat.card (proximityInputSlot direction pivot R.1.lowLine inputPoint) : ℝ) ≤
            (1 + samplingDelta / 648) *
              ((inputN : ℝ) / (Fintype.card F : ℝ) ^ n))) from rfl, htransport]
    simpa only [pivot, not_le] using hline
  have hWpos : 0 < Wn := by
    have := Fintype.card_pos (α := F)
    have hbase := bundledPhysicalGeneralQueryCount_pos F nodeCount
    dsimp [Wn]
    omega
  have hphysical (mass : ℝ) (hmass : mass ≤ physicalMass) :
      physicalScale * (mass - loss) ≤
        Probability.avg (fun R : GeneralTestRandom F Y l n nodeCount pivot =>
          binaryLocalDistToAccept V hA () z R) := by
    have hmain := bundledPhysicalGeneral_windowBase_binaryLocalDistance_avg_ge_of_physicalMass
      rep (assignmentDegree := dA) (constraintDegree := dP) (degreeBound := degreeBound)
      basis hh4 hl inputPoint
      (padGeneralRawInputPoint_injective basis hhf X hmh) hcard hbits hA
      shiftHeight nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
      assignment constraint z Wn hWpos goodSlot hgoodBound hbadSlot mass hmass
    simpa [physicalScale, M, Wn, loss, generalWindowDeviationLoss,
      bundledPhysicalGeneralQueryCount] using hmain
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
    have hsample := bundledPhysicalGeneral_claim85Sampling_binaryLocalDistance_avg_windowBase_geRep
      rep hrep basis hh4 hl inputPoint
      (padGeneralRawInputPoint_injective basis hhf X hmh) hcard hbits hn hA
      shiftHeight nodes direction hdirY nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
      assignment constraint z decodedAt hdecodeAt correctedPoly correctedWord hcorrected hrepair
      hsmall hlambda hsampling0 hsampling1 hparam hτ hC
    have huniform : (0 : ℝ) ≤ min (spielmanRobustFactor bundleBits * proofLower) inputLower := by
      have hpf : (0 : ℝ) ≤ proofLower := by
        dsimp [proofLower, M, Wn]
        positivity
      have hin : (0 : ℝ) ≤ inputLower := by
        dsimp [inputLower, slotLower, M, Wn]
        have h648 : (0 : ℝ) ≤ 1 - samplingDelta / 648 := by linarith
        positivity
      exact le_min (mul_nonneg spielmanRobustFactor_nonneg hpf) hin
    have hweaken : min (spielmanRobustFactor bundleBits * proofLower) inputLower *
        (1 - samplingDelta / 2) ≤
        min (spielmanRobustFactor bundleBits * proofLower) inputLower *
          (1 - 5 * samplingDelta / 12) :=
      mul_le_mul_of_nonneg_left (by linarith) huniform
    have hFne : (Fintype.card F : ℝ) ≠ 0 := by
      have : 0 < Fintype.card F := Fintype.card_pos
      positivity
    have hmatch : min (spielmanRobustFactor bundleBits * proofLower) inputLower =
        min (spielmanRobustFactor bundleBits *
            ((Fintype.card F : ℝ) / (Wn : ℝ) * (1 / 2 : ℝ)))
          ((Fintype.card F : ℝ) / (Wn : ℝ) *
            ((rep : ℝ) * slotLower / (Fintype.card F : ℝ) *
              (inputFarDelta - samplingDelta / 324))) := by
      dsimp only [proofLower, inputLower, M]
      congr 1
      · ring
      · field_simp
    have hfinal : min (spielmanRobustFactor bundleBits *
            ((Fintype.card F : ℝ) / (Wn : ℝ) * (1 / 2 : ℝ)))
          ((Fintype.card F : ℝ) / (Wn : ℝ) *
            ((rep : ℝ) * slotLower / (Fintype.card F : ℝ) *
              (inputFarDelta - samplingDelta / 324))) *
          (1 - 5 * samplingDelta / 12) ≤
        Probability.avg (fun R : GeneralTestRandom F Y l n nodeCount pivot =>
          binaryLocalDistToAccept V hA () z R) := by
      simpa [V, pivot, inputPoint, l, hl, M, Wn, slotLower,
        correctedPoly, correctedWord] using hsample
    refine hthInput.trans (hweaken.trans ?_)
    rw [hmatch]
    exact hfinal

end

end
end PCP.BGHSV04
