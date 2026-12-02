import PCP.BGHSV04.General.FullCarrier.GoodLineAverage
import PCP.BGHSV04.General.LowDegree.BundledBranch

/-!
# Claim 8.5 averaged with the Sampling Lemma at general ambient dimension

This file combines the averaged Claim 8.5 bound of Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan,
*Robust PCPs of Proximity*, with the Sampling Lemma (Appendix B.3). The good event is the
intersection of the canonical-line repair event (probability at least `1 - samplingDelta/4`) with
the event that the line meets at least `(1 - samplingDelta/648)·K/|F|^n` input locations
(failure probability at most `samplingDelta/12`). Events on the canonical line are transferred to
the full random seed `GeneralTestRandom` through its low-line marginal.
-/

namespace PCP.BGHSV04
section

open PCP
open PCP.MRLowDegree
open PCP.RobustLTC
open PCP.BGHSV04.TwoIndex
open PCP.BGHSV04.TwoIndex.FanoutCircuit

noncomputable section

/-- An event depending only on the low line of a `GeneralTestRandom` seed has the same probability
as the corresponding event on canonical lines: the extra first-axis Zero-Propagation base in the
seed does not change the low-line marginal. -/
theorem generalTestRandom_eventProb_lowLine_eq
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Nonempty Y] {l n h : ℕ} (hl : 0 < l) (pivot : Y → Fin (n + 1))
    (event : canonicalLineCarrier (F := F) pivot → Prop) :
    Probability.eventProb (fun R : GeneralTestRandom F Y l n h pivot => event R.1.lowLine) =
      Probability.eventProb event := by
  classical
  let line : canonicalLineCarrier (F := F) pivot :=
    ⟨Classical.choice (inferInstance : Nonempty Y), ⟨0, by simp⟩⟩
  let zeroSample : zeroPropagationRandom F l (n + 1) :=
    ⟨0, ⟨⟨0, hl⟩, ⟨0, ⟨0, by simp⟩⟩⟩⟩
  let : Nonempty (AlgebraicTestRandom F Y l n h pivot) :=
    ⟨{
      lowLine := line
      edgeFiber := fun _ => 0
      zeroLine := zeroSample
      identityFiber := fun _ => 0
    }⟩
  let : Nonempty (axisLineBase F (n + 1) (0 : Fin (n + 1))) :=
    ⟨⟨0, by simp⟩⟩
  unfold Probability.eventProb
  change Probability.avg (fun R : AlgebraicTestRandom F Y l n h pivot ×
      axisLineBase F (n + 1) (0 : Fin (n + 1)) =>
        if event R.1.lowLine then (1 : ℝ) else 0) = _
  have hprod := Probability.avg_prod_eq_avg_avg
    (fun (r : AlgebraicTestRandom F Y l n h pivot)
      (_ : axisLineBase F (n + 1) (0 : Fin (n + 1))) =>
        if event r.lowLine then (1 : ℝ) else 0)
  rw [hprod]
  simp_rw [Probability.avg_const]
  exact algebraicTestRandom_avg_comp_lowLine_general hl pivot
    (fun line => if event line then (1 : ℝ) else 0)

set_option maxHeartbeats 24000000 in
/-- Claim 8.5 with the Sampling Lemma. If the Claim 8.5 repair event has probability at least
`1 - samplingDelta/4` over canonical lines and the Sampling Lemma's parameter condition holds, the
average over seeds of the binary local distance to acceptance of the mixed verifier is at least
`uniform * (1 - samplingDelta/3)`, where `uniform` is the minimum of the proof-side and input-side
bounds evaluated at the slot lower bound `(1 - samplingDelta/648)·K/|F|^n`. -/
theorem bundledPhysicalGeneral_claim85Sampling_binaryLocalDistance_avg_geRep
    (rep : ℕ) (hrep : 0 < rep)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Nonempty Y] [Algebra (ZMod 2) F]
    {f K l n h bundleBits assignmentDegree constraintDegree degreeBound
      inputRepeat proofRepeat : ℕ}
    {lambda samplingDelta τ : ℝ}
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
    (hτ : 0 ≤ τ)
    (hC : ∀ R, (exactWeightedAcceptingBaseCandidates
      (bundledPhysicalGeneralSymbolQueryVerifierRep rep
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 hl inputPoint hinj hcard hbits shiftHeight nodes
        direction (nonzeroDirectionPivot (F := F) direction hdirY) nextLayer edgeFlag edgeNudge
        edgeRule₀ edgeRule₁ assignment constraint) () R).Nonempty) :
    let pivot := nonzeroDirectionPivot (F := F) direction hdirY
    let V := bundledPhysicalGeneralSymbolQueryVerifierRep rep
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hl inputPoint hinj hcard hbits shiftHeight nodes
      direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint
    let M := bundledPhysicalGeneralFullQueryCountRep rep F h
    let slotLower : ℝ :=
      (1 - samplingDelta / 648) * ((K : ℝ) / (Fintype.card F : ℝ) ^ n)
    let slotRatio : ℝ := ((rep : ℝ) * slotLower) / Fintype.card F
    let proofLower : ℝ := (Fintype.card F : ℝ) / M /
      (inputRepeat + proofRepeat : ℝ) * ((proofRepeat : ℝ) / 2)
    let inputLower : ℝ := (Fintype.card F : ℝ) / M /
      (inputRepeat + proofRepeat : ℝ) * ((inputRepeat : ℝ) * slotRatio * τ)
    let uniform := min (spielmanRobustFactor bundleBits * proofLower) inputLower
    let hProofLen : 0 < bundledProofLength F (n + 1) := by
      rw [bundledProofLength_eq]
      positivity
    uniform * (1 - samplingDelta / 3) ≤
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
  let lineGood : Line → Prop := fun line => repairEvent line ∧ slotEvent line
  let good : GeneralTestRandom F Y l n h pivot → Prop := fun R => lineGood R.1.lowLine
  let : Nonempty Line := by
    obtain ⟨y⟩ := (inferInstance : Nonempty Y)
    exact ⟨⟨y, ⟨0, by simp⟩⟩⟩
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
  have hlineBad : Probability.eventProb (fun line : Line => ¬ lineGood line) ≤
      samplingDelta / 3 := by
    have hunion := Probability.eventProb_union3_le_of_bounds
      (δA := samplingDelta / 4)
      (δB := samplingDelta / 12)
      (δC := 0)
      (Bad := fun line : Line => ¬ lineGood line)
      (A := fun line : Line => ¬ repairEvent line)
      (B := fun line : Line => ¬ slotEvent line)
      (C := fun _ : Line => False)
      (hBad := by
        intro line hline
        by_cases hr : repairEvent line
        · right
          left
          exact fun hs => hline ⟨hr, hs⟩
        · exact Or.inl hr)
      hrepairBad hslotBad (by simp)
    linarith
  have hlineGood : 1 - samplingDelta / 3 ≤ Probability.eventProb lineGood := by
    have hcomplement : Probability.eventProb (fun line : Line => ¬ lineGood line) =
        1 - Probability.eventProb lineGood := Probability.eventProb_not_eq_one_sub lineGood
    rw [hcomplement] at hlineBad
    linarith
  have hgood : 1 - samplingDelta / 3 ≤ Probability.eventProb good := by
    rw [show Probability.eventProb good = Probability.eventProb lineGood by
      exact generalTestRandom_eventProb_lowLine_eq hl pivot lineGood]
    exact hlineGood
  have hslotLowerPos : 0 < slotLower := by
    dsimp [slotLower]
    have hKreal : (0 : ℝ) < K := by exact_mod_cast hK
    have hFreal : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
    have hcoef : 0 < 1 - samplingDelta / 648 := by nlinarith
    positivity
  have haverage := bundledPhysicalGeneral_goodLine_binaryLocalDistance_avg_geRep
    (slotLower := slotLower) (τ := τ) (η := samplingDelta / 3) rep hrep
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hl inputPoint hinj hcard hbits hInput hProof hK hA
    shiftHeight
    nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment
    constraint z decodedAt hdecodeAt (fun R => correctedPoly R.1.lowLine) correctedWord good
    hgood hslotLowerPos
    (by intro R hR; exact hR.2)
    (by intro line; exact nonzeroDirectionPivot_spec (F := F) direction hdirY line.1)
    hτ
    (by intro R _; exact hcorrected R.1.lowLine)
    (by intro R hR; exact hR.1)
    (by intro R; simpa [pivot] using hC R)
  simpa [pivot, slotLower] using haverage

end

end
end PCP.BGHSV04
