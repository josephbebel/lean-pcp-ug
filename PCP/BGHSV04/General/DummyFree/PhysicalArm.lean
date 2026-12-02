import PCP.BGHSV04.General.Window.PhysicalArm
import PCP.BGHSV04.Binary.DummyFreeShare

/-!
# The algebraic-test alternative for the general-`m` verifier without dummy padding

Part of the soundness analysis of the Main Construct of Ben-Sasson, Goldreich, Harsha, Sudan and
Vadhan, *Robust PCPs of Proximity, Shorter PCPs and Applications to Coding*.
`bundledPhysicalGeneral_windowWeighted_binaryLocalDistance_avg_ge_of_physicalMass` bounds the
algebraic alternatives (the queries `bundledPhysicalGeneralQuerySlot` into the proof oracle)
against the *dummy-padded* local view of §8.3, whose proof share is

`(weightedProofCarrier).card / weightedQueryCount = wP · (proofCard / N)`,

the product of the proof share `wP` of the outer weighting and the proof share `proofCard/N` of
the base local view. That product forces `δ = O(γ²ε)`
(`PCP.BGHSV04.General.Window.QuadraticDelta`).

This file proves the same bound for the *bare* verifier, as `PCP.BGHSV04.Binary.DummyFreeShare`
does for `m = 1`. There the proof share is `|P|/queryCount = proofCard/N`, with no factor `wP`, so
the coefficient is `1/N ≥ 1/W`, one factor of `γ` better. The loss from the bad event is handled
by `avg_masked_ge_of_bounded`, as before.
-/

namespace PCP.BGHSV04
section

open PCP.MRLowDegree
open PCP.RobustLTC
open PCP.BGHSV04.TwoIndex
open PCP.BGHSV04.TwoIndex.FanoutCircuit

noncomputable section

set_option maxHeartbeats 30000000 in
/-- **The algebraic-test mass bound without dummy padding.**

Let `good` be an event of probability at least `1 - badProb` on which the local view has at most
`W` queries, and let `physicalMass` be at most `|Q|` times the average distance of the decoded
proof restricted to the algebraic queries `Q = bundledPhysicalGeneralQuerySlot F h` from the
accepting code. Then the expected binary local distance to acceptance is at least
`spielmanRobustFactor bundleBits · (1/W) · (physicalMass - badProb · |Q|)`. This is the analogue
of `bundledPhysicalGeneral_windowWeighted_binaryLocalDistance_avg_ge_of_physicalMass` without the
§8.3 weighting: the coefficient is `1/W` instead of `proofRepeat/W/(inputRepeat + proofRepeat)`. -/
theorem bundledPhysicalGeneral_windowBase_binaryLocalDistance_avg_ge_of_physicalMass
    (rep : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Nonempty Y] [Algebra (ZMod 2) F]
    {f K l n h bundleBits assignmentDegree constraintDegree degreeBound : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hl : 0 < l)
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (hinj : Function.Injective inputPoint)
    (hcard : Fintype.card (bundledProofAlphabet F l (n + 1)) ≤ 2 ^ bundleBits)
    (hbits : 2 ≤ 2 ^ bundleBits)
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
    spielmanRobustFactor bundleBits * (1 / (W : ℝ)) *
        (physicalMass -
          badProb * (Fintype.card (bundledPhysicalGeneralQuerySlot F h) : ℝ)) ≤
      Probability.avg (fun R : GeneralTestRandom F Y l n h pivot =>
        binaryLocalDistToAccept
          (bundledPhysicalGeneralSymbolQueryVerifierRep rep
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
            (degreeBound := degreeBound) basis hh4 hl inputPoint hinj hcard hbits shiftHeight
            nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment
            constraint)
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
  set M := bundledPhysicalGeneralFullQueryCountRep rep F h with hM
  set Vsym := bundledPhysicalGeneralSymbolQueryVerifierRep rep
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hl inputPoint hinj hcard hbits shiftHeight nodes
    direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint
    with hVsym
  set proofCard : ℝ :=
    ((Fintype.card (bundledPhysicalGeneralQuerySlot F h) + Fintype.card F : ℕ) : ℝ)
    with hproofCardDef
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
  have hQR : (0 : ℝ) < (factorialQueryCount M : ℝ) := by exact_mod_cast hQ
  have hWReal : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hWpos
  have hproofCard : (0 : ℝ) < proofCard := by
    rw [hproofCardDef]
    have : 0 < Fintype.card (bundledPhysicalGeneralQuerySlot F h) + Fintype.card F := by
      have := Fintype.card_pos (α := F)
      omega
    exact_mod_cast this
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
  -- the number of times each local view is repeated in the factorial query count
  have hcards := fun R => bundledPhysicalGeneral_weightedCarrier_cardsRep rep
    (inputRepeat := 1) (proofRepeat := 1)
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hl inputPoint hinj hcard hbits shiftHeight nodes
    direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint R
  have hPcard : ∀ R : GeneralTestRandom F Y l n h pivot,
      (weightedProofCarrier (inputRepeat := 1) (proofRepeat := 1) Vsym () R).card =
        factorialQueryRepeat M
            (Nat.card (bundledPhysicalGeneralFullQuerySlotRep rep direction pivot inputPoint R)) *
          (Fintype.card (bundledPhysicalGeneralQuerySlot F h) + Fintype.card F) := by
    intro R
    simpa [hVsym, hM] using (hcards R).1
  have hrepeat : ∀ R : GeneralTestRandom F Y l n h pivot,
      Nat.card (bundledPhysicalGeneralFullQuerySlotRep rep direction pivot inputPoint R) *
        factorialQueryRepeat M
          (Nat.card (bundledPhysicalGeneralFullQuerySlotRep rep direction pivot inputPoint R)) =
        factorialQueryCount M := by
    intro R
    simpa [hM] using
      bundledPhysicalGeneralFullQuerySlot_repeat_specRep rep direction pivot inputPoint R hinj
  have hNpos : ∀ R : GeneralTestRandom F Y l n h pivot,
      0 < Nat.card (bundledPhysicalGeneralFullQuerySlotRep rep direction pivot inputPoint R) := by
    intro R
    have hprod : 0 < Nat.card
        (bundledPhysicalGeneralFullQuerySlotRep rep direction pivot inputPoint R) *
        factorialQueryRepeat M
          (Nat.card (bundledPhysicalGeneralFullQuerySlotRep rep direction pivot inputPoint R)) := by
      rw [hrepeat R]; exact hQ
    exact Nat.pos_of_mul_pos_right hprod
  have htpos : ∀ R : GeneralTestRandom F Y l n h pivot,
      0 < factorialQueryRepeat M
        (Nat.card (bundledPhysicalGeneralFullQuerySlotRep rep direction pivot inputPoint R)) := by
    intro R
    have hprod : 0 < Nat.card
        (bundledPhysicalGeneralFullQuerySlotRep rep direction pivot inputPoint R) *
        factorialQueryRepeat M
          (Nat.card (bundledPhysicalGeneralFullQuerySlotRep rep direction pivot inputPoint R)) := by
      rw [hrepeat R]; exact hQ
    exact Nat.pos_of_mul_pos_left hprod
  -- the proof share without dummy padding, pointwise
  let ratioTerm : GeneralTestRandom F Y l n h pivot → ℝ := fun R =>
    ((weightedProofCarrier (inputRepeat := 1) (proofRepeat := 1) Vsym () R).card : ℝ) /
      (factorialQueryCount M : ℝ) * (branchMass R / proofCard)
  have hratio0 : ∀ R, 0 ≤ ratioTerm R := by
    intro R
    have h1 : 0 ≤ branchMass R / proofCard :=
      div_nonneg (hbranchNonneg R) hproofCard.le
    dsimp [ratioTerm]
    positivity
  have hpoint : ∀ R, spielmanRobustFactor bundleBits * ratioTerm R ≤
      binaryLocalDistToAccept Vsym hA () z R := by
    intro R
    have hP : 0 < (weightedProofCarrier (inputRepeat := 1) (proofRepeat := 1) Vsym () R).card := by
      rw [hPcard R]
      refine Nat.mul_pos (htpos R) ?_
      have := Fintype.card_pos (α := F)
      omega
    have hCr : Set.Nonempty {c | Vsym.acceptLocal () R c ∧ Vsym.queryCompatible () R c} := by
      rcases bundledPhysicalGeneralSymbolAcceptingCodeRep_nonempty
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) rep basis hh4 hl inputPoint hinj hcard hbits shiftHeight
        nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment
        constraint R with ⟨c, hc, hcompat⟩
      exact ⟨c, hc, hcompat⟩
    have hbase : ∀ c, Vsym.acceptLocal () R c → Vsym.queryCompatible () R c →
        branchMass R / proofCard ≤
          weightedProofRelativeDistance (inputRepeat := 1) (proofRepeat := 1) Vsym () R
            (binaryDecodedLocalViewNearest Vsym hA () z R) c := by
      intro c hacc hcompat
      have hc : c ∈ exactWeightedAcceptingBaseCandidates Vsym () R := by
        simp only [exactWeightedAcceptingBaseCandidates, Finset.mem_filter, Finset.mem_univ,
          true_and]
        exact ⟨hacc, hcompat⟩
      have hfixed := bundledPhysicalGeneral_weightedProofRelativeDistance_ge_of_physicalDistance
        rep (inputRepeat := 1) (proofRepeat := 1)
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 hl inputPoint hinj hcard hbits Nat.one_pos
        shiftHeight nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
        assignment constraint z c R (by simpa [hVsym] using hc)
        (branchMass R) (by
          dsimp [branchMass, proofDecoded]
          exact le_rfl)
      rw [binaryDecodedLocalViewNearest_eq_localView_extracted Vsym hA () z R]
      refine (div_le_iff₀ hproofCard).2 ?_
      have hfixed' : branchMass R ≤ proofCard *
          weightedProofRelativeDistance (inputRepeat := 1) (proofRepeat := 1) Vsym () R
            (Vsym.localView () (binaryExtractInput z) (binaryDecodedProofNearest z) R) c := by
        simpa [hVsym, hproofCardDef] using hfixed
      exact hfixed'.trans (le_of_eq (mul_comm _ _))
    exact binaryLocalDistToAccept_ge_proofShare Vsym hA hQ () z R hP hCr hbase
  -- the good-event coefficient
  have hcoef : ∀ R, good R →
      (1 : ℝ) / (W : ℝ) ≤
        ((weightedProofCarrier (inputRepeat := 1) (proofRepeat := 1) Vsym () R).card : ℝ) /
          (factorialQueryCount M : ℝ) * (1 / proofCard) := by
    intro R hR
    have hNReal : (0 : ℝ) <
        (Nat.card (bundledPhysicalGeneralFullQuerySlotRep rep direction pivot inputPoint R) : ℝ) := by
      exact_mod_cast hNpos R
    have htReal : (0 : ℝ) < (factorialQueryRepeat M
        (Nat.card (bundledPhysicalGeneralFullQuerySlotRep rep direction pivot inputPoint R)) : ℝ) := by
      exact_mod_cast htpos R
    have hrepeatReal :
        (Nat.card (bundledPhysicalGeneralFullQuerySlotRep rep direction pivot inputPoint R) : ℝ) *
          (factorialQueryRepeat M
            (Nat.card (bundledPhysicalGeneralFullQuerySlotRep rep direction pivot inputPoint
              R)) : ℝ) = (factorialQueryCount M : ℝ) := by
      exact_mod_cast hrepeat R
    have hNboundReal :
        (Nat.card (bundledPhysicalGeneralFullQuerySlotRep rep direction pivot inputPoint R) : ℝ) ≤
          (W : ℝ) := by
      exact_mod_cast hgoodBound R hR
    have heq : ((weightedProofCarrier (inputRepeat := 1) (proofRepeat := 1) Vsym () R).card : ℝ) /
          (factorialQueryCount M : ℝ) * (1 / proofCard) =
        1 / (Nat.card (bundledPhysicalGeneralFullQuerySlotRep rep direction pivot inputPoint
          R) : ℝ) := by
      rw [hPcard R, hproofCardDef, ← hrepeatReal]
      push_cast
      field_simp
    rw [heq]
    exact one_div_le_one_div_of_le hNReal hNboundReal
  have hratioGood : ∀ R, good R → (1 / (W : ℝ)) * branchMass R ≤ ratioTerm R := by
    intro R hR
    have hmul := mul_le_mul_of_nonneg_right (hcoef R hR) (hbranchNonneg R)
    dsimp [ratioTerm]
    calc (1 / (W : ℝ)) * branchMass R ≤
        (((weightedProofCarrier (inputRepeat := 1) (proofRepeat := 1) Vsym () R).card : ℝ) /
          (factorialQueryCount M : ℝ) * (1 / proofCard)) * branchMass R := hmul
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
      _ = Probability.avg branchMass := by rw [Probability.avg_mul_left]
  have hmasked := avg_masked_ge_of_bounded (α := GeneralTestRandom F Y l n h pivot) good
    branchMass ratioTerm (coef := 1 / (W : ℝ))
    (B := (Fintype.card (bundledPhysicalGeneralQuerySlot F h) : ℝ)) (badProb := badProb)
    (by positivity) hphysNonneg hbranchBound hbad hratio0 hratioGood
  have hstart : (1 / (W : ℝ)) *
      (physicalMass - badProb * (Fintype.card (bundledPhysicalGeneralQuerySlot F h) : ℝ)) ≤
      (1 / (W : ℝ)) * (Probability.avg branchMass -
        badProb * (Fintype.card (bundledPhysicalGeneralQuerySlot F h) : ℝ)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith
  calc
    spielmanRobustFactor bundleBits * (1 / (W : ℝ)) *
        (physicalMass - badProb * (Fintype.card (bundledPhysicalGeneralQuerySlot F h) : ℝ)) =
      spielmanRobustFactor bundleBits *
        ((1 / (W : ℝ)) *
          (physicalMass -
            badProb * (Fintype.card (bundledPhysicalGeneralQuerySlot F h) : ℝ))) := by ring
    _ ≤ spielmanRobustFactor bundleBits * Probability.avg ratioTerm :=
      mul_le_mul_of_nonneg_left (hstart.trans hmasked) spielmanRobustFactor_nonneg
    _ = Probability.avg (fun R => spielmanRobustFactor bundleBits * ratioTerm R) := by
      rw [Probability.avg_mul_left]
    _ ≤ Probability.avg (fun R => binaryLocalDistToAccept Vsym hA () z R) := Probability.avg_le_avg hpoint

end

end
end PCP.BGHSV04
