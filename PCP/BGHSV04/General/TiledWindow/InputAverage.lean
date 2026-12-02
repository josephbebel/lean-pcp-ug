import PCP.BGHSV04.General.TiledWindow.LocalDistance
import PCP.BGHSV04.General.Window.Threshold

/-!
# The Claim 8.5 average for the tiled general-`m` verifier

This file proves `bundledPhysicalGeneral_claim85Sampling_binaryLocalDistance_avg_tiled_ge`, the
input case of the soundness proof (Claim 8.5 and Lemma 8.8 of Ben-Sasson, Goldreich, Harsha, Sudan
and Vadhan, *Robust PCPs of Proximity, Shorter PCPs and Applications to Coding*) for the tiled
verifier `bundledPhysicalGeneralSymbolQueryVerifierTiled w`. It is the tiled analogue of
`bundledPhysicalGeneral_claim85Sampling_binaryLocalDistance_avg_window_geRep`
(`PCP.BGHSV04.General.Window.InputArm`).

The good event is the same: the Claim-8.5 repair event together with the two tails of the
Sampling Lemma, with failure probability at most `5·samplingDelta/12`. It is used differently. The
untiled argument needs the upper tail to bound the size of the query set on a line, which
depends on the line's input positions (`hgoodBound`); in the tiled verifier that size is fixed,
and the upper tail instead bounds the Claim-8.5 tiling imbalance `Nat.card I₀(R) / w`. A bound
valid on every line would only be `C/w`, which `tiledInputArm_absoluteLoss_fails` shows is too
large.

The bound `slotUpper` here is `generalSamplingSlotUpper`, the quantity against which
`PCP.BGHSV04.General.TiledWindow.ProofShare` takes the second term of the tiling width.
-/

namespace PCP.BGHSV04
section

open PCP
open PCP.MRLowDegree
open PCP.RobustLTC
open PCP.BGHSV04.TwoIndex
open PCP.BGHSV04.TwoIndex.FanoutCircuit

noncomputable section

set_option maxHeartbeats 24000000 in
/-- **Claim 8.5 for the tiled verifier.** Under the Claim-8.5 repair hypotheses and the Sampling
conditions, the expected binary distance to acceptance of the §8.3 weighted mix of
`bundledPhysicalGeneralSymbolQueryVerifierTiled w` is at least
`min (factor·proofLower) inputLower · (1 - 5·samplingDelta/12)`.

The input share is the line-independent `w / ((7|F| + h) + w)`, and the input term's `τ` is
reduced by the tiling imbalance `loss`, which on the good event is at most
`generalSamplingSlotUpper / w`. -/
theorem bundledPhysicalGeneral_claim85Sampling_binaryLocalDistance_avg_tiled_ge
    (w : ℕ) (hwpos : 0 < w)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Nonempty Y] [Algebra (ZMod 2) F]
    {f K l n h bundleBits assignmentDegree constraintDegree degreeBound
      inputRepeat proofRepeat : ℕ}
    {lambda samplingDelta τ loss : ℝ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hl : 0 < l)
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (hinj : Function.Injective inputPoint)
    (hcard : Fintype.card (bundledProofAlphabet F l (n + 1)) ≤ 2 ^ bundleBits)
    (hbits : 2 ≤ 2 ^ bundleBits)
    (hInput : 0 < inputRepeat) (hProof : 0 < proofRepeat)
    (hK : 0 < K) (hA : 0 < bundleBits)
    (shiftHeight : ℕ)
    (nodes : Fin h → F)
    (direction : Y → (Fin (n + 1) → F))
    (hdirY : ∀ y : Y, direction y ≠ 0)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (z : Fin (K + binaryProofLength bundleBits (bundledProofLength F (n + 1))) → Fin 2)
    (decodedAt : (Fin (n + 1) → F) → bundledProofAlphabet F l (n + 1))
    (hdecodeAt : ∀ x,
      fieldSymbolDecode (F := bundledProofAlphabet F l (n + 1))
        (Fin.ofBits (binaryDecodedProofNearest z (bundledProofPosition x))) = some (decodedAt x))
    (correctedPoly : canonicalLineCarrier (F := F)
      (nonzeroDirectionPivot (F := F) direction hdirY) → Polynomial F)
    (correctedWord : Fin K → Fin 2)
    (hcorrected : ∀ line,
      ∀ i : proximityInputSlot direction
        (nonzeroDirectionPivot (F := F) direction hdirY) line inputPoint,
        ∀ t : F,
          inputPoint i.1 = canonicalLinePoint direction
            (nonzeroDirectionPivot (F := F) direction hdirY) line t →
            correctedWord i.1 =
              if zmodTwoToBool (basis.repr ((correctedPoly line).eval t) ⟨2, by omega⟩)
              then 1 else 0)
    (hrepairProbability : 1 - samplingDelta / 4 ≤
      Probability.eventProb (fun line : canonicalLineCarrier (F := F)
          (nonzeroDirectionPivot (F := F) direction hdirY) =>
        claim85LocalRepairEvent
          (fun _ t => decodedAt (canonicalLinePoint direction
            (nonzeroDirectionPivot (F := F) direction hdirY) line t)
            (assignmentSlot ⟨0, hl⟩))
          (fun _ => correctedPoly line)
          (fun s => claim85InputRepairDistance
            (fun s => finiteFieldLineEventDensity (inputLocationEvent inputPoint) direction
              (s.1, s.2.1))
            (fun s => finiteFieldLineEventDensity
              (inputMismatchEvent inputPoint
                (fun i => eccBoolToFinTwo (binaryExtractInput z i)) correctedWord)
              direction (s.1, s.2.1)) s)
          degreeBound τ line))
    (hsmall : finiteFieldSmallBias direction lambda)
    (hlambda : 0 ≤ lambda)
    (hsampling0 : 0 < samplingDelta)
    (hsampling1 : samplingDelta ≤ 1)
    (hparam : 419904 * (1 / (Fintype.card F : ℝ) + lambda) /
      (samplingDelta ^ 2 * ((K : ℝ) / (Fintype.card F : ℝ) ^ (n + 1))) ≤
        samplingDelta / 12)
    (hslotw : generalSamplingSlotUpper K n F samplingDelta ≤ w)
    (hlossbound : ((generalSamplingSlotUpper K n F samplingDelta : ℕ) : ℝ) / (w : ℝ) ≤ loss)
    (hτ : 0 ≤ τ - loss)
    (hC : ∀ R, (exactWeightedAcceptingBaseCandidates
      (bundledPhysicalGeneralSymbolQueryVerifierTiled w
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 hl hK inputPoint hcard hbits shiftHeight nodes
        direction (nonzeroDirectionPivot (F := F) direction hdirY) nextLayer edgeFlag edgeNudge
        edgeRule₀ edgeRule₁ assignment constraint) () R).Nonempty) :
    let pivot := nonzeroDirectionPivot (F := F) direction hdirY
    let V := bundledPhysicalGeneralSymbolQueryVerifierTiled w
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hl hK inputPoint hcard hbits shiftHeight nodes
      direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint
    let M : ℕ := bundledPhysicalGeneralFullQueryCountTiled w F h
    let slotRatio : ℝ := (w : ℝ) / Fintype.card F
    let proofLower : ℝ := (Fintype.card F : ℝ) / (M : ℝ) /
      (inputRepeat + proofRepeat : ℝ) * ((proofRepeat : ℝ) / 2)
    let inputLower : ℝ := (Fintype.card F : ℝ) / (M : ℝ) /
      (inputRepeat + proofRepeat : ℝ) * ((inputRepeat : ℝ) * slotRatio * (τ - loss))
    let uniform := min (spielmanRobustFactor bundleBits * proofLower) inputLower
    let hProofLen : 0 < bundledProofLength F (n + 1) := by
      rw [bundledProofLength_eq]
      positivity
    uniform * (1 - 5 * samplingDelta / 12) ≤
      Probability.avg (fun R : GeneralTestRandom F Y l n h pivot =>
        binaryLocalDistToAccept
          (exactWeightedMixedQueryVerifier V hK hProofLen hInput hProof)
          hA () z R) := by
  classical
  dsimp only
  let pivot := nonzeroDirectionPivot (F := F) direction hdirY
  let Line := canonicalLineCarrier (F := F) pivot
  let slotLower : ℝ :=
    (1 - samplingDelta / 648) * ((K : ℝ) / (Fintype.card F : ℝ) ^ n)
  let slotUpperR : ℝ :=
    (1 + samplingDelta / 648) * ((K : ℝ) / (Fintype.card F : ℝ) ^ n)
  let repairEvent : Line → Prop := fun line => claim85LocalRepairEvent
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
    degreeBound τ line
  let slotEvent : Line → Prop := fun line => slotLower ≤
    (Nat.card (proximityInputSlot direction pivot line inputPoint) : ℝ)
  let slotUpperEvent : Line → Prop := fun line =>
    (Nat.card (proximityInputSlot direction pivot line inputPoint) : ℝ) ≤ slotUpperR
  let lineGood : Line → Prop := fun line =>
    repairEvent line ∧ slotEvent line ∧ slotUpperEvent line
  let good : GeneralTestRandom F Y l n h pivot → Prop := fun R => lineGood R.1.lowLine
  let : Nonempty Line := by
    obtain ⟨y⟩ := (inferInstance : Nonempty Y)
    exact ⟨⟨y, ⟨0, by simp⟩⟩⟩
  let : DecidablePred repairEvent := fun _ => Classical.propDecidable _
  let : DecidablePred slotEvent := fun _ => Classical.propDecidable _
  let : DecidablePred slotUpperEvent := fun _ => Classical.propDecidable _
  let : DecidablePred lineGood := fun _ => Classical.propDecidable _
  let : DecidablePred good := fun _ => Classical.propDecidable _
  have hrepairGood : 1 - samplingDelta / 4 ≤ Probability.eventProb repairEvent := by
    simpa [repairEvent, Line, pivot] using hrepairProbability
  have hrepairBad : Probability.eventProb (fun line : Line => ¬ repairEvent line) ≤
      samplingDelta / 4 := by
    rw [Probability.eventProb_not_eq_one_sub]
    linarith
  have hslotBad : Probability.eventProb (fun line : Line => ¬ slotEvent line) ≤
      samplingDelta / 12 := by
    have hbad := eventProb_proximityInputSlot_natCard_lt_le_of_smallBias
      direction hdirY inputPoint hinj lambda samplingDelta hsmall hlambda hsampling0 hK hparam
    simpa only [Line, pivot, slotEvent, slotLower, not_le] using hbad
  have hslotUpperBad : Probability.eventProb (fun line : Line => ¬ slotUpperEvent line) ≤
      samplingDelta / 12 := by
    have hbad := eventProb_proximityInputSlot_natCard_gt_le_of_smallBias
      direction hdirY inputPoint hinj lambda samplingDelta hsmall hlambda hsampling0 hK hparam
    simpa only [Line, pivot, slotUpperEvent, slotUpperR, not_le] using hbad
  have hlineBad : Probability.eventProb (fun line : Line => ¬ lineGood line) ≤
      5 * samplingDelta / 12 := by
    have hunion := Probability.eventProb_union3_le_of_bounds
      (δA := samplingDelta / 4)
      (δB := samplingDelta / 12)
      (δC := samplingDelta / 12)
      (Bad := fun line : Line => ¬ lineGood line)
      (A := fun line : Line => ¬ repairEvent line)
      (B := fun line : Line => ¬ slotEvent line)
      (C := fun line : Line => ¬ slotUpperEvent line)
      (hBad := by
        intro line hline
        by_cases hr : repairEvent line
        · by_cases hs : slotEvent line
          · exact Or.inr (Or.inr (fun hu => hline ⟨hr, hs, hu⟩))
          · exact Or.inr (Or.inl hs)
        · exact Or.inl hr)
      hrepairBad hslotBad hslotUpperBad
    linarith
  have hlineGood : 1 - 5 * samplingDelta / 12 ≤ Probability.eventProb lineGood := by
    have hcomplement : Probability.eventProb (fun line : Line => ¬ lineGood line) =
        1 - Probability.eventProb lineGood := Probability.eventProb_not_eq_one_sub lineGood
    rw [hcomplement] at hlineBad
    linarith
  have hgood : 1 - 5 * samplingDelta / 12 ≤ Probability.eventProb good := by
    rw [show Probability.eventProb good = Probability.eventProb lineGood by
      exact generalTestRandom_eventProb_lowLine_eq hl pivot lineGood]
    exact hlineGood
  have hslotLowerPos : 0 < slotLower := by
    dsimp [slotLower]
    have hKreal : (0 : ℝ) < K := by exact_mod_cast hK
    have hFreal : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
    have hcoef : 0 < 1 - samplingDelta / 648 := by nlinarith
    positivity
  have hfloor : ∀ R : GeneralTestRandom F Y l n h pivot, good R →
      Nat.card (proximityInputSlot direction pivot R.1.lowLine inputPoint) ≤
        generalSamplingSlotUpper K n F samplingDelta := by
    intro R hR
    unfold generalSamplingSlotUpper
    exact Nat.le_floor hR.2.2
  have hwGood : ∀ R : GeneralTestRandom F Y l n h pivot, good R →
      Nat.card (proximityInputSlot direction pivot R.1.lowLine inputPoint) ≤ w := by
    intro R hR
    exact le_trans (hfloor R hR) hslotw
  have hlossGood : ∀ R : GeneralTestRandom F Y l n h pivot, good R →
      (Nat.card (proximityInputSlot direction pivot R.1.lowLine inputPoint) : ℝ) / (w : ℝ) ≤
        loss := by
    intro R hR
    have hwR : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hwpos
    have hnum : (Nat.card (proximityInputSlot direction pivot R.1.lowLine inputPoint) : ℝ) ≤
        ((generalSamplingSlotUpper K n F samplingDelta : ℕ) : ℝ) := by
      exact_mod_cast hfloor R hR
    have hstep : (Nat.card (proximityInputSlot direction pivot R.1.lowLine inputPoint) : ℝ) /
        (w : ℝ) ≤ ((generalSamplingSlotUpper K n F samplingDelta : ℕ) : ℝ) / (w : ℝ) := by
      gcongr
    exact le_trans hstep hlossbound
  have hIposGood : ∀ R : GeneralTestRandom F Y l n h pivot, good R →
      0 < Nat.card (proximityInputSlot direction pivot R.1.lowLine inputPoint) := by
    intro R hR
    have hlow : slotLower ≤
        (Nat.card (proximityInputSlot direction pivot R.1.lowLine inputPoint) : ℝ) := hR.2.1
    have : (0 : ℝ) < (Nat.card (proximityInputSlot direction pivot R.1.lowLine inputPoint) : ℝ) :=
      lt_of_lt_of_le hslotLowerPos hlow
    exact_mod_cast this
  have haverage := bundledPhysicalGeneral_goodLine_binaryLocalDistance_avg_tiled_ge
    (w := w) (loss := loss) (τ := τ) (budget := 5 * samplingDelta / 12)
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hl inputPoint hinj hcard hbits hInput hProof hK hA
    hwpos shiftHeight
    nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment
    constraint z decodedAt hdecodeAt (fun R => correctedPoly R.1.lowLine) correctedWord
    good hgood
    (by intro line; exact nonzeroDirectionPivot_spec (F := F) direction hdirY line.1)
    hτ hwGood hlossGood hIposGood
    (by intro R _; exact hcorrected R.1.lowLine)
    (by intro R hR; exact hR.1)
    (by intro R; simpa [pivot] using hC R)
  simpa [pivot] using haverage

end

end
end PCP.BGHSV04
