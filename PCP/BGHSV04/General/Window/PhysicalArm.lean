import PCP.BGHSV04.General.FullCarrier.WeightedPhysical
import PCP.BGHSV04.General.Window.Threshold

/-!
# The four algebraic alternatives against the Sampling window

`bundledPhysicalGeneral_outerWeighted_binaryLocalDistance_avg_ge_of_physicalMass` (module
`PCP.BGHSV04.General.FullCarrier.WeightedPhysical`) bounds the contribution of the four algebraic
alternatives of Lemma 8.8 to the proof part of the weighted verifier, using the line-independent
bound `M = bundledPhysicalGeneralFullQueryCountRep rep F h` on the number of query positions. Its
proof first gets the pointwise coefficient `proofRepeat / N(R) / (inputRepeat + proofRepeat)`,
where `N(R) = Nat.card (bundledPhysicalGeneralFullQuerySlotRep …)` is the size of the local view at
the random string `R`, and then weakens it with `N(R) ≤ M`.

That weakening is too costly: `M` counts each repeated Proximity input query as a whole line, and
`PCP.BGHSV04.General.ThresholdReach` shows the resulting threshold cannot reach Theorem 3.1's
expected robustness. This file keeps the coefficient with `N(R)` bounded by the window `W` on a good
event (the lines obeying the Sampling Lemma's upper tail), and gives up the average over the
exceptional lines. That loss is the additive term `badProb · |proof-side query positions|` in the
conclusion of `bundledPhysicalGeneral_windowWeighted_binaryLocalDistance_avg_ge_of_physicalMass`,
which `bundledPhysicalGeneralWindowWeightedRobustThreshold` includes as
`generalWindowDeviationLoss`. The input term has no comparable loss, because it is already
restricted to a good event.
-/

namespace PCP.BGHSV04
section

open PCP
open PCP.MRLowDegree
open PCP.RobustLTC
open PCP.BGHSV04.TwoIndex
open PCP.BGHSV04.TwoIndex.FanoutCircuit

noncomputable section

/-- **Averaging a nonnegative bounded quantity on a good event.**

If `f ≤ B`, `g ≥ 0`, `coef ≥ 0`, `coef · f ≤ g` on the good event, and the bad event has probability
at most `badProb`, then `coef · (avg f - badProb · B) ≤ avg g`. This is the arithmetic behind the
deviation loss of the window threshold. -/
theorem avg_masked_ge_of_bounded {α : Type*} [Fintype α] [Nonempty α]
    (good : α → Prop) (f g : α → ℝ) {B coef badProb : ℝ}
    (hcoef : 0 ≤ coef) (hB : 0 ≤ B)
    (hfB : ∀ a, f a ≤ B)
    (hbad : Probability.eventProb (fun a => ¬ good a) ≤ badProb)
    (hg0 : ∀ a, 0 ≤ g a) (hg : ∀ a, good a → coef * f a ≤ g a) :
    coef * (Probability.avg f - badProb * B) ≤ Probability.avg g := by
  classical
  set bad : α → Prop := fun a => ¬ good a with hbadDef
  let : DecidablePred bad := fun _ => Classical.propDecidable _
  have hbad' : Probability.avg (fun a => if bad a then (1 : ℝ) else 0) ≤ badProb := hbad
  have hmle : ∀ a, (if good a then coef * f a else 0) ≤ g a := by
    intro a
    by_cases ha : good a
    · simpa [ha] using hg a ha
    · simpa [ha] using hg0 a
  have hsplit : (fun a => if good a then coef * f a else 0) =
      fun a => coef * f a - (if good a then 0 else coef * f a) := by
    funext a
    by_cases ha : good a <;> simp [ha]
  have hgle : ∀ a, (if good a then 0 else coef * f a) ≤
      coef * B * (if bad a then 1 else 0) := by
    intro a
    by_cases ha : good a
    · simp [ha, hbadDef]
    · have : coef * f a ≤ coef * B := mul_le_mul_of_nonneg_left (hfB a) hcoef
      simpa [ha, hbadDef] using this
  have havgG : Probability.avg (fun a => if good a then 0 else coef * f a) ≤ coef * B * badProb := by
    refine (Probability.avg_le_avg hgle).trans ?_
    rw [Probability.avg_mul_left]
    exact mul_le_mul_of_nonneg_left hbad' (by positivity)
  have hlin : Probability.avg (fun a => coef * f a - (if good a then 0 else coef * f a)) =
      coef * Probability.avg f - Probability.avg (fun a => if good a then 0 else coef * f a) := by
    rw [Probability.avg_sub, Probability.avg_mul_left]
  have hmask : coef * (Probability.avg f - badProb * B) ≤
      Probability.avg (fun a => if good a then coef * f a else 0) := by
    rw [hsplit, hlin]
    have hgoal : coef * (Probability.avg f - badProb * B) =
        coef * Probability.avg f - coef * B * badProb := by ring
    rw [hgoal]
    linarith
  exact hmask.trans (Probability.avg_le_avg hmle)

set_option maxHeartbeats 30000000 in
/-- **The algebraic alternatives against a bound that holds on a good event.**

The analogue of `bundledPhysicalGeneral_outerWeighted_binaryLocalDistance_avg_ge_of_physicalMass`
with the line-independent bound `M` replaced by any `W` that bounds the local view on a good event
whose complement has probability at most `badProb`; the cost is the additive deviation loss
`badProb · |bundledPhysicalGeneralQuerySlot F h|`. -/
theorem bundledPhysicalGeneral_windowWeighted_binaryLocalDistance_avg_ge_of_physicalMass
    (rep : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Nonempty Y] [Algebra (ZMod 2) F]
    {f K l n h bundleBits assignmentDegree constraintDegree degreeBound
      inputRepeat proofRepeat : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hl : 0 < l)
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (hinj : Function.Injective inputPoint)
    (hcard : Fintype.card (bundledProofAlphabet F l (n + 1)) ≤ 2 ^ bundleBits)
    (hbits : 2 ≤ 2 ^ bundleBits)
    (hK : 0 < K) (hInput : 0 < inputRepeat) (hProof : 0 < proofRepeat)
    (hA : 0 < bundleBits)
    (shiftHeight : ℕ)
    (nodes : Fin h → F)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (z : Fin (K + binaryProofLength bundleBits (bundledProofLength F (n + 1))) → Fin 2)
    (W : ℕ) (hWpos : 0 < W)
    (good : GeneralTestRandom F Y l n h pivot → Prop)
    (hgoodBound : ∀ R, good R →
      Nat.card (bundledPhysicalGeneralFullQuerySlotRep rep direction pivot inputPoint R) ≤ W)
    {badProb : ℝ}
    (hbad : Probability.eventProb (fun R : GeneralTestRandom F Y l n h pivot => ¬ good R) ≤ badProb)
    (physicalMass : ℝ)
    (hphysicalMass : physicalMass ≤
      (Fintype.card (bundledPhysicalGeneralQuerySlot F h) : ℝ) *
        Probability.avg (fun R : GeneralTestRandom F Y l n h pivot =>
          distanceToCode
            (bundledPhysicalGeneralBinaryAcceptingCode pivot shiftHeight assignmentDegree
              constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ R.1)
            (fun q =>
              (Fin.append
                (fun i => boolSymbol hbits (binaryExtractInput z i))
                (fun i => Fin.ofBits (binaryDecodedProofNearest z i)))
              (Fin.natAdd K
                (bundledPhysicalGeneralQueryPosition direction pivot nodes R.1 R.2 q))))) :
    spielmanRobustFactor bundleBits *
        ((proofRepeat : ℝ) / (W : ℝ) / (inputRepeat + proofRepeat : ℝ)) *
        (physicalMass -
          badProb * (Fintype.card (bundledPhysicalGeneralQuerySlot F h) : ℝ)) ≤
      Probability.avg (fun R : GeneralTestRandom F Y l n h pivot =>
        binaryLocalDistToAccept
          (exactWeightedMixedQueryVerifier
            (bundledPhysicalGeneralSymbolQueryVerifierRep rep
              (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
              (degreeBound := degreeBound) basis hh4 hl inputPoint hinj hcard hbits shiftHeight
              nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment
              constraint)
            hK (by
              rw [bundledProofLength_eq]
              positivity)
            hInput hProof)
          hA () z R) := by
  classical
  let : DecidablePred good := fun _ => Classical.propDecidable _
  have hline : Nonempty (canonicalLineCarrier (F := F) pivot) :=
    nonempty_canonicalLineCarrier pivot
  have hzero : Nonempty (zeroPropagationRandom F l (n + 1)) :=
    nonempty_zeroPropagationRandom (F := F) (n := n) hl
  have hgeneral : Nonempty (GeneralTestRandom F Y l n h pivot) := by
    let algebraic : AlgebraicTestRandom F Y l n h pivot :=
      { lowLine := Classical.choice hline
        edgeFiber := fun _ => 0
        zeroLine := Classical.choice hzero
        identityFiber := fun _ => 0 }
    let zeroBase : axisLineBase F (n + 1) (0 : Fin (n + 1)) :=
      ⟨fun _ => 0, by simp⟩
    exact ⟨(algebraic, zeroBase)⟩
  let : Nonempty (GeneralTestRandom F Y l n h pivot) := hgeneral
  let Vfull := bundledPhysicalGeneralFullQueryVerifierRep rep
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hl inputPoint hinj hcard hbits shiftHeight nodes
    direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint
  let Vsym := symbolQueryLift Vfull hbits
  let M := bundledPhysicalGeneralFullQueryCountRep rep F h
  let proofCard :=
    Fintype.card (bundledPhysicalGeneralQuerySlot F h) + Fintype.card F
  let proofDecoded : Fin (K + bundledProofLength F (n + 1)) → Fin (2 ^ bundleBits) :=
    Fin.append
      (fun i => boolSymbol hbits (binaryExtractInput z i))
      (fun i => Fin.ofBits (binaryDecodedProofNearest z i))
  let branchMass : GeneralTestRandom F Y l n h pivot → ℝ := fun R =>
    (Fintype.card (bundledPhysicalGeneralQuerySlot F h) : ℝ) *
      distanceToCode
        (bundledPhysicalGeneralBinaryAcceptingCode pivot shiftHeight assignmentDegree
          constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ R.1)
        (fun q => proofDecoded (Fin.natAdd K
          (bundledPhysicalGeneralQueryPosition direction pivot nodes R.1 R.2 q)))
  have hQ : 0 < factorialQueryCount M := Nat.factorial_pos _
  have hProofLen : 0 < bundledProofLength F (n + 1) := by
    rw [bundledProofLength_eq]
    positivity
  have hsum : 0 < inputRepeat + proofRepeat := by omega
  have hsumReal : (0 : ℝ) < inputRepeat + proofRepeat := by
    exact_mod_cast hsum
  have hWReal : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hWpos
  have hproofCard : (0 : ℝ) < proofCard := by
    dsimp [proofCard]
    positivity
  have hphysNonneg : (0 : ℝ) ≤ (Fintype.card (bundledPhysicalGeneralQuerySlot F h) : ℝ) := by
    positivity
  have hbranchNonneg (R : GeneralTestRandom F Y l n h pivot) : 0 ≤ branchMass R := by
    dsimp [branchMass]
    exact mul_nonneg (by positivity) (distanceToCode_nonneg _ _)
  have hbranchBound (R : GeneralTestRandom F Y l n h pivot) :
      branchMass R ≤ (Fintype.card (bundledPhysicalGeneralQuerySlot F h) : ℝ) := by
    let : Nonempty (bundledPhysicalGeneralQuerySlot F h) := ⟨Sum.inl 0⟩
    obtain ⟨cw, hcw⟩ := bundledPhysicalGeneralBinaryAcceptingCode_nonempty hcard pivot
      shiftHeight assignmentDegree constraintDegree nodes nextLayer edgeFlag edgeNudge
      edgeRule₀ edgeRule₁ R.1
    have hle : distanceToCode
        (bundledPhysicalGeneralBinaryAcceptingCode pivot shiftHeight assignmentDegree
          constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ R.1)
        (fun q => proofDecoded (Fin.natAdd K
          (bundledPhysicalGeneralQueryPosition direction pivot nodes R.1 R.2 q))) ≤ 1 :=
      (distanceToCode_le hcw).trans (Proximity.relativeDistance_le_one_of_nonempty _ cw)
    dsimp [branchMass]
    nlinarith [distanceToCode_nonneg
      (bundledPhysicalGeneralBinaryAcceptingCode pivot shiftHeight assignmentDegree
        constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ R.1)
      (fun q => proofDecoded (Fin.natAdd K
        (bundledPhysicalGeneralQueryPosition direction pivot nodes R.1 R.2 q)))]
  have hC : ∀ R, (exactWeightedAcceptingBaseCandidates Vsym () R).Nonempty := by
    intro R
    rcases bundledPhysicalGeneralSymbolAcceptingCodeRep_nonempty
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) rep basis hh4 hl inputPoint hinj hcard hbits shiftHeight
      nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint R
      with ⟨c, hacc, hcompat⟩
    refine ⟨c, ?_⟩
    simp only [exactWeightedAcceptingBaseCandidates, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨hacc, hcompat⟩
  have hP : ∀ R, 0 < (weightedProofCarrier
      (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) Vsym () R).card := by
    intro R
    let S := bundledPhysicalGeneralFullQuerySlotRep rep direction pivot inputPoint R
    let N := Nat.card S
    let t := factorialQueryRepeat M N
    have hRepeat := bundledPhysicalGeneralFullQuerySlot_repeat_specRep rep direction pivot
      inputPoint R hinj
    have hRepeat' : N * t = factorialQueryCount M := by
      simpa [N, t, M] using hRepeat
    have hprod : 0 < N * t := by
      rw [hRepeat']
      exact hQ
    have ht : 0 < t := Nat.pos_of_mul_pos_left hprod
    have hcards := bundledPhysicalGeneral_weightedCarrier_cardsRep rep
      (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hl inputPoint hinj hcard hbits shiftHeight nodes
      direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint R
    have hcardEq : (weightedProofCarrier
        (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) Vsym () R).card =
        proofRepeat * t * proofCard := by
      simpa [Vsym, Vfull, M, N, t, proofCard,
        bundledPhysicalGeneralSymbolQueryVerifierRep] using hcards.1
    rw [hcardEq]
    exact Nat.mul_pos (Nat.mul_pos hProof ht) (by positivity)
  have hrho : ∀ R c, c ∈ exactWeightedAcceptingBaseCandidates Vsym () R →
      branchMass R / (proofCard : ℝ) ≤
        weightedProofRelativeDistance (inputRepeat := inputRepeat)
          (proofRepeat := proofRepeat) Vsym () R
          (Vsym.localView () (binaryExtractInput z) (binaryDecodedProofNearest z) R) c := by
    intro R c hc
    have hfixed := bundledPhysicalGeneral_weightedProofRelativeDistance_ge_of_physicalDistance
      rep (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hl inputPoint hinj hcard hbits hProof shiftHeight
      nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint
      z c R (by simpa [Vsym, Vfull, bundledPhysicalGeneralSymbolQueryVerifierRep] using hc)
      (branchMass R) (by
        dsimp [branchMass, proofDecoded]
        exact le_rfl)
    have hfixed' : branchMass R ≤ (proofCard : ℝ) *
        weightedProofRelativeDistance (inputRepeat := inputRepeat)
          (proofRepeat := proofRepeat) Vsym () R
          (Vsym.localView () (binaryExtractInput z) (binaryDecodedProofNearest z) R) c := by
      simpa [proofCard, Vsym, Vfull, bundledPhysicalGeneralSymbolQueryVerifierRep] using hfixed
    apply (div_le_iff₀ hproofCard).2
    simpa only [mul_comm] using hfixed'
  have htransport :=
    exactWeightedBinaryLocalDistToAccept_avg_ge_of_weightedProofRelativeDistance
      Vsym hQ hK hProofLen hInput hProof hA () (fun _ => z)
      (fun R => branchMass R / (proofCard : ℝ)) hC hP hrho
  have hcoef (R : GeneralTestRandom F Y l n h pivot) (hR : good R) :
      (proofRepeat : ℝ) / (W : ℝ) / (inputRepeat + proofRepeat : ℝ) ≤
        ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          Vsym () R).card : ℝ) /
          (weightedQueryCount (factorialQueryCount M) inputRepeat proofRepeat : ℝ) *
          (1 / (proofCard : ℝ)) := by
    let S := bundledPhysicalGeneralFullQuerySlotRep rep direction pivot inputPoint R
    let N := Nat.card S
    let t := factorialQueryRepeat M N
    have hRepeat := bundledPhysicalGeneralFullQuerySlot_repeat_specRep rep direction pivot
      inputPoint R hinj
    have hRepeat' : N * t = factorialQueryCount M := by
      simpa [N, t, M] using hRepeat
    have hprod : 0 < N * t := by
      rw [hRepeat']
      exact hQ
    have hNpos : 0 < N := Nat.pos_of_mul_pos_right hprod
    have ht : 0 < t := Nat.pos_of_mul_pos_left hprod
    have hNbound : N ≤ W := hgoodBound R hR
    have hNReal : (0 : ℝ) < N := by exact_mod_cast hNpos
    have hNboundReal : (N : ℝ) ≤ (W : ℝ) := by exact_mod_cast hNbound
    have hrepeatReal : (N : ℝ) * (t : ℝ) = factorialQueryCount M := by
      exact_mod_cast hRepeat'
    have hcards := bundledPhysicalGeneral_weightedCarrier_cardsRep rep
      (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hl inputPoint hinj hcard hbits shiftHeight nodes
      direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint R
    have hcardEq : (weightedProofCarrier
        (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) Vsym () R).card =
        proofRepeat * t * proofCard := by
      simpa [Vsym, Vfull, M, N, t, proofCard,
        bundledPhysicalGeneralSymbolQueryVerifierRep] using hcards.1
    have heq :
        ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          Vsym () R).card : ℝ) /
            (weightedQueryCount (factorialQueryCount M) inputRepeat proofRepeat : ℝ) *
            (1 / (proofCard : ℝ)) =
          (proofRepeat : ℝ) / (N : ℝ) / (inputRepeat + proofRepeat : ℝ) := by
      rw [hcardEq]
      dsimp [weightedQueryCount]
      norm_num [Nat.cast_mul, Nat.cast_add]
      rw [← hrepeatReal]
      field_simp [ne_of_gt hNReal, ne_of_gt hsumReal, ne_of_gt ht, ne_of_gt hproofCard]
    calc
      (proofRepeat : ℝ) / (W : ℝ) / (inputRepeat + proofRepeat : ℝ) ≤
          (proofRepeat : ℝ) / (N : ℝ) / (inputRepeat + proofRepeat : ℝ) := by
        apply div_le_div_of_nonneg_right
        · apply div_le_div_of_nonneg_left
          · positivity
          · exact hNReal
          · exact hNboundReal
        · exact hsumReal.le
      _ = _ := heq.symm
  set coefW : ℝ := (proofRepeat : ℝ) / (W : ℝ) / (inputRepeat + proofRepeat : ℝ) with hcoefWDef
  have hcoefNonneg : 0 ≤ coefW := by rw [hcoefWDef]; positivity
  let ratioTerm : GeneralTestRandom F Y l n h pivot → ℝ := fun R =>
    ((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
      Vsym () R).card : ℝ) /
      (weightedQueryCount (factorialQueryCount M) inputRepeat proofRepeat : ℝ) *
      (branchMass R / (proofCard : ℝ))
  have hratio0 : ∀ R, 0 ≤ ratioTerm R := by
    intro R
    have h1 : 0 ≤ branchMass R / (proofCard : ℝ) :=
      div_nonneg (hbranchNonneg R) hproofCard.le
    dsimp [ratioTerm]
    positivity
  have hratioGood : ∀ R, good R → coefW * branchMass R ≤ ratioTerm R := by
    intro R hR
    have hmul := mul_le_mul_of_nonneg_right (hcoef R hR) (hbranchNonneg R)
    dsimp [ratioTerm]
    calc
      coefW * branchMass R ≤
          (((weightedProofCarrier (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
            Vsym () R).card : ℝ) /
            (weightedQueryCount (factorialQueryCount M) inputRepeat proofRepeat : ℝ) *
            (1 / (proofCard : ℝ))) * branchMass R := hmul
      _ = _ := by ring
  have hmassAvg : physicalMass ≤ Probability.avg branchMass := by
    calc
      physicalMass ≤
          (Fintype.card (bundledPhysicalGeneralQuerySlot F h) : ℝ) *
            Probability.avg (fun R : GeneralTestRandom F Y l n h pivot =>
              distanceToCode
                (bundledPhysicalGeneralBinaryAcceptingCode pivot shiftHeight assignmentDegree
                  constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ R.1)
                (fun q => proofDecoded (Fin.natAdd K
                  (bundledPhysicalGeneralQueryPosition direction pivot nodes R.1 R.2 q)))) := by
        simpa [proofDecoded] using hphysicalMass
      _ = Probability.avg branchMass := by
        rw [Probability.avg_mul_left]
  have hmasked := avg_masked_ge_of_bounded (α := GeneralTestRandom F Y l n h pivot) good
    branchMass ratioTerm (coef := coefW)
    (B := (Fintype.card (bundledPhysicalGeneralQuerySlot F h) : ℝ)) (badProb := badProb)
    hcoefNonneg hphysNonneg hbranchBound hbad hratio0 hratioGood
  have hstart : coefW *
      (physicalMass - badProb * (Fintype.card (bundledPhysicalGeneralQuerySlot F h) : ℝ)) ≤
      coefW * (Probability.avg branchMass -
        badProb * (Fintype.card (bundledPhysicalGeneralQuerySlot F h) : ℝ)) := by
    refine mul_le_mul_of_nonneg_left ?_ hcoefNonneg
    linarith
  calc
    spielmanRobustFactor bundleBits * coefW *
        (physicalMass - badProb * (Fintype.card (bundledPhysicalGeneralQuerySlot F h) : ℝ)) =
      spielmanRobustFactor bundleBits *
        (coefW *
          (physicalMass -
            badProb * (Fintype.card (bundledPhysicalGeneralQuerySlot F h) : ℝ))) := by ring
    _ ≤ spielmanRobustFactor bundleBits * Probability.avg ratioTerm :=
      mul_le_mul_of_nonneg_left (hstart.trans hmasked) spielmanRobustFactor_nonneg
    _ ≤ Probability.avg (fun R => binaryLocalDistToAccept
        (exactWeightedMixedQueryVerifier Vsym hK hProofLen hInput hProof)
          hA () z R) := htransport
    _ = _ := by
      rfl

end

end
end PCP.BGHSV04
