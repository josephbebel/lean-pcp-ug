import PCP.BGHSV04.General.FullCarrier.Average
import PCP.BGHSV04.Binary.MixedDistance

/-!
# Binary distance for the full general-`m` verifier

The alphabet change of Section 8.3 of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan, *Robust PCPs
of Proximity, Shorter PCPs and Applications to Coding*, for the full general-`m` verifier (algebraic
queries together with the Proximity line and input queries). The file first shows that the
symbol-query verifier has a query-compatible accepting word at the mixed alphabet
(`bundledPhysicalGeneralSymbolAcceptingCodeRep_nonempty`), as the symbol-lift distance comparison
requires. It then normalises the weighted distance by the query-count bound
`bundledPhysicalGeneralFullQueryCountRep rep F h` and applies the distance of the Spielman block
code (`bundledPhysicalGeneral_binaryLocalDistance_avg_ge_of_physicalMass`).
-/

namespace PCP.BGHSV04
section

open PCP
open PCP.MRLowDegree
open PCP.RobustLTC

noncomputable section

set_option maxHeartbeats 12000000 in
/-- For every random string, the symbol-query verifier
`bundledPhysicalGeneralSymbolQueryVerifierRep rep …` has an accepting word at the mixed alphabet
that is query-compatible. Algebraic and line queries take proof-symbol values, and the zero
Proximity witness makes every repeated input query the Boolean value `false`. -/
theorem bundledPhysicalGeneralSymbolAcceptingCodeRep_nonempty (rep : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {f K l n h bundleBits assignmentDegree constraintDegree degreeBound : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hl : 0 < l)
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (hinj : Function.Injective inputPoint)
    (hcard : Fintype.card (bundledProofAlphabet F l (n + 1)) ≤ 2 ^ bundleBits)
    (hbits : 2 ≤ 2 ^ bundleBits)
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
    (R : GeneralTestRandom F Y l n h pivot) :
    let MV := bundledPhysicalGeneralSymbolQueryVerifierRep rep
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hl inputPoint hinj hcard hbits shiftHeight nodes
      direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint
    Set.Nonempty
      {w : Fin (factorialQueryCount
          (bundledPhysicalGeneralFullQueryCountRep rep F h)) → MixedQueryAnswer bundleBits |
        MV.acceptLocal () R w ∧ MV.queryCompatible () R w} := by
  classical
  dsimp
  have hRepeat := bundledPhysicalGeneralFullQuerySlot_repeat_specRep rep direction pivot
    inputPoint R hinj
  obtain ⟨physicalView, hphysical⟩ :=
    bundledPhysicalGeneralBinaryAcceptingCode_nonempty hcard pivot shiftHeight assignmentDegree
      constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ R.1
  let proximityView :
      proximityQuerySlotRep rep direction pivot R.1.lowLine inputPoint →
        Fin (2 ^ bundleBits) := fun q =>
    match q with
    | Sum.inl _ => fieldSymbolEncode hcard (fun _ => (0 : F))
    | Sum.inr _ => binarySymbolEncode hbits 0
  have hproximity :
      bundledPhysicalGeneralProximityAcceptsRep rep basis hh4 hl inputPoint hbits degreeBound
        direction pivot R.1.lowLine proximityView := by
    refine ⟨0, by simp, ?_, ?_⟩
    · intro x
      refine ⟨fun _ => (0 : F), fieldSymbolDecode_encode hcard _, by simp⟩
    · intro j i x _
      refine ⟨0, ?_, ?_⟩
      · simp [structuredBasisCoordinateValue, binaryFieldValue]
      · simp [proximityView, binarySymbolEncode]
  let localView :
      bundledPhysicalGeneralFullQuerySlotRep rep direction pivot inputPoint R →
        Fin (2 ^ bundleBits) :=
    Sum.elim physicalView proximityView
  have hlocal : bundledPhysicalGeneralFullAcceptsRep rep basis hh4 hl inputPoint hbits
      shiftHeight assignmentDegree constraintDegree degreeBound nodes direction pivot nextLayer
      edgeFlag edgeNudge edgeRule₀ edgeRule₁ R localView := by
    exact ⟨hphysical, hproximity⟩
  let qLocal : Fin (factorialQueryCount
      (bundledPhysicalGeneralFullQueryCountRep rep F h)) →
        bundledPhysicalGeneralFullQuerySlotRep rep direction pivot inputPoint R := fun q =>
    (bundledPhysicalGeneralFullQuerySlot_equivFinRep rep direction pivot inputPoint R hinj).symm
      ((finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1)
  let mixedView : Fin (factorialQueryCount
      (bundledPhysicalGeneralFullQueryCountRep rep F h)) →
        MixedQueryAnswer bundleBits := fun q =>
    match qLocal q with
    | Sum.inl s => Sum.inr (symbolBits (localView (Sum.inl s)))
    | Sum.inr (Sum.inl x) => Sum.inr (symbolBits (localView (Sum.inr (Sum.inl x))))
    | Sum.inr (Sum.inr i) => Sum.inl false
  have hdecode (q : Fin (factorialQueryCount
      (bundledPhysicalGeneralFullQueryCountRep rep F h))) :
      mixedSymbolAnswer hbits (mixedView q) = localView (qLocal q) := by
    cases hq : qLocal q with
    | inl s =>
        simpa [mixedView, hq, mixedSymbolAnswer] using
          (ofBits_symbolBits (localView (Sum.inl s)))
    | inr s =>
        cases hs : s with
        | inl x =>
            simpa [mixedView, hq, hs, mixedSymbolAnswer] using
              (ofBits_symbolBits (localView (Sum.inr (Sum.inl x))))
        | inr i =>
            have hlocalInput :
                localView (Sum.inr (Sum.inr i)) = Fin.castLE hbits 0 := by
              rfl
            rw [hlocalInput]
            simp [mixedView, hq, hs, mixedSymbolAnswer, boolSymbol]
  have hcompat (q : Fin (factorialQueryCount
      (bundledPhysicalGeneralFullQueryCountRep rep F h))) :
      mixedAnswerCompatible
        (symbolQueryTarget
          (bundledPhysicalGeneralFullRepeatedPositionRep rep direction pivot nodes inputPoint R
            hinj hRepeat q))
        (mixedView q) := by
    have hposition :
        bundledPhysicalGeneralFullRepeatedPositionRep rep direction pivot nodes inputPoint R
            hinj hRepeat q =
          bundledPhysicalGeneralFullQueryPositionRep rep direction pivot nodes inputPoint R
            (qLocal q) := by
      rfl
    rw [hposition]
    cases hq : qLocal q with
    | inl s =>
        simp [bundledPhysicalGeneralFullQueryPositionRep, hq, mixedView,
          symbolQueryTarget, mixedAnswerCompatible]
    | inr s =>
        cases hs : s with
        | inl x =>
            simp [bundledPhysicalGeneralFullQueryPositionRep, hq, hs, mixedView,
              symbolQueryTarget, mixedAnswerCompatible]
        | inr i =>
            simp [bundledPhysicalGeneralFullQueryPositionRep, hq, hs, mixedView,
              symbolQueryTarget, mixedAnswerCompatible]
  refine ⟨mixedView, ?_, ?_⟩
  · constructor
    · exact hcompat
    · refine ⟨localView, hlocal, ?_⟩
      intro q
      simpa [bundledPhysicalGeneralFullRepeatedViewRep, qLocal] using hdecode q
  · intro q
    rw [show
      (bundledPhysicalGeneralSymbolQueryVerifierRep rep
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 hl inputPoint hinj hcard hbits shiftHeight nodes
        direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint).query
          () R q =
        symbolQueryTarget
          (bundledPhysicalGeneralFullRepeatedPositionRep rep direction pivot nodes inputPoint R
            hinj hRepeat q) by rfl]
    have hc := hcompat q
    cases htarget : symbolQueryTarget
        (bundledPhysicalGeneralFullRepeatedPositionRep rep direction pivot nodes inputPoint R
          hinj hRepeat q) with
    | inl k =>
        cases hview : mixedView q with
        | inl b => exact ⟨b, rfl⟩
        | inr bits => simp [mixedAnswerCompatible, htarget, hview] at hc
    | inr k =>
        cases hview : mixedView q with
        | inl b => simp [mixedAnswerCompatible, htarget, hview] at hc
        | inr bits => exact ⟨bits, rfl⟩

set_option maxHeartbeats 20000000 in
/-- If `physicalMass ≤ |Q| · E[dist(algebraic part of the decoded proof, accepting code)]`, with
`Q = bundledPhysicalGeneralQuerySlot F h`, then the expected binary local distance to acceptance of
the symbol-query lift of the full general-`m` verifier is at least
`spielmanRobustFactor bundleBits · physicalMass / bundledPhysicalGeneralFullQueryCountRep rep F h`.
-/
theorem bundledPhysicalGeneral_binaryLocalDistance_avg_ge_of_physicalMass (rep : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Nonempty Y] [Algebra (ZMod 2) F]
    {f K l n h bundleBits assignmentDegree constraintDegree degreeBound : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hl : 0 < l)
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (hinj : Function.Injective inputPoint)
    (hcard : Fintype.card (bundledProofAlphabet F l (n + 1)) ≤ 2 ^ bundleBits)
    (hbits : 2 ≤ 2 ^ bundleBits) (hA : 0 < bundleBits)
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
    (physicalMass : ℝ) :
    let V := bundledPhysicalGeneralFullQueryVerifierRep rep
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hl inputPoint hinj hcard hbits shiftHeight nodes
      direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint
    let MV := symbolQueryLift V hbits
    let y := binaryExtractInput z
    let pi := binaryDecodedProofNearest z
    let proofDecoded : Fin (K + bundledProofLength F (n + 1)) → Fin (2 ^ bundleBits) :=
      Fin.append (fun i => boolSymbol hbits (y i)) (fun i => Fin.ofBits (pi i))
    physicalMass ≤
        (Fintype.card (bundledPhysicalGeneralQuerySlot F h) : ℝ) *
          Probability.avg (fun R : GeneralTestRandom F Y l n h pivot =>
            distanceToCode
              (bundledPhysicalGeneralBinaryAcceptingCode pivot shiftHeight assignmentDegree
                constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ R.1)
              (fun q => proofDecoded (Fin.natAdd K
                (bundledPhysicalGeneralQueryPosition direction pivot nodes R.1 R.2 q)))) →
      spielmanRobustFactor bundleBits *
          (physicalMass / (bundledPhysicalGeneralFullQueryCountRep rep F h : ℝ)) ≤
        Probability.avg (fun R : GeneralTestRandom F Y l n h pivot =>
          binaryLocalDistToAccept MV hA () z R) := by
  classical
  dsimp
  let V := bundledPhysicalGeneralFullQueryVerifierRep rep
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hl inputPoint hinj hcard hbits shiftHeight nodes
    direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint
  let MV := symbolQueryLift V hbits
  let y := binaryExtractInput z
  let pi := binaryDecodedProofNearest z
  let proofDecoded : Fin (K + bundledProofLength F (n + 1)) → Fin (2 ^ bundleBits) :=
    Fin.append (fun i => boolSymbol hbits (y i)) (fun i => Fin.ofBits (pi i))
  intro hphysicalMass
  have hweighted :=
    bundledPhysicalGeneralFullVerifier_weightedDistanceMass_ge_of_physicalMass rep
      (degreeBound := degreeBound) basis hh4 hl
      inputPoint hinj hcard hbits shiftHeight nodes direction pivot nextLayer edgeFlag edgeNudge
      edgeRule₀ edgeRule₁ assignment constraint proofDecoded physicalMass hphysicalMass
  have hcardPoint (R : GeneralTestRandom F Y l n h pivot) :
      (Nat.card (bundledPhysicalGeneralFullQuerySlotRep rep direction pivot inputPoint R) : ℝ) *
          distanceToCode {w | V.acceptLocal () R w} (V.localView () proofDecoded R) ≤
        (bundledPhysicalGeneralFullQueryCountRep rep F h : ℝ) *
          distanceToCode {w | V.acceptLocal () R w} (V.localView () proofDecoded R) := by
    apply mul_le_mul_of_nonneg_right
    · exact_mod_cast bundledPhysicalGeneralFullQuerySlot_card_leRep rep direction pivot inputPoint
        R hinj
    · exact distanceToCode_nonneg _ _
  have hweightedBound :
      physicalMass ≤
        (bundledPhysicalGeneralFullQueryCountRep rep F h : ℝ) *
          Probability.avg (fun R : GeneralTestRandom F Y l n h pivot =>
            distanceToCode {w | V.acceptLocal () R w} (V.localView () proofDecoded R)) := by
    refine hweighted.trans ?_
    calc
      Probability.avg (fun R : GeneralTestRandom F Y l n h pivot =>
          (Nat.card
            (bundledPhysicalGeneralFullQuerySlotRep rep direction pivot inputPoint R) : ℝ) *
            distanceToCode {w | V.acceptLocal () R w} (V.localView () proofDecoded R)) ≤
          Probability.avg (fun R : GeneralTestRandom F Y l n h pivot =>
            (bundledPhysicalGeneralFullQueryCountRep rep F h : ℝ) *
              distanceToCode {w | V.acceptLocal () R w} (V.localView () proofDecoded R)) :=
        Probability.avg_le_avg hcardPoint
      _ = _ := Probability.avg_mul_left _ _
  have hMposNat : 0 < bundledPhysicalGeneralFullQueryCountRep rep F h := by
    dsimp [bundledPhysicalGeneralFullQueryCountRep]
    have hbase := bundledPhysicalGeneralQueryCount_pos F h
    omega
  have hMpos : (0 : ℝ) < bundledPhysicalGeneralFullQueryCountRep rep F h := by
    exact_mod_cast hMposNat
  have hnormalized :
      physicalMass / (bundledPhysicalGeneralFullQueryCountRep rep F h : ℝ) ≤
        Probability.avg (fun R : GeneralTestRandom F Y l n h pivot =>
          distanceToCode {w | V.acceptLocal () R w} (V.localView () proofDecoded R)) := by
    apply (div_le_iff₀ hMpos).2
    simpa only [mul_comm] using hweightedBound
  have hhomogeneousPoint (R : GeneralTestRandom F Y l n h pivot) :
      distanceToCode {w | V.acceptLocal () R w} (V.localView () proofDecoded R) ≤
        MixedQueryPCPVerifier.localDistToAccept MV () (MV.localView () y pi R) R := by
    have hCconj : Set.Nonempty
        {w : Fin (factorialQueryCount
            (bundledPhysicalGeneralFullQueryCountRep rep F h)) → MixedQueryAnswer bundleBits |
          MV.acceptLocal () R w ∧ MV.queryCompatible () R w} :=
      bundledPhysicalGeneralSymbolAcceptingCodeRep_nonempty
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) rep basis hh4 hl inputPoint hinj hcard hbits shiftHeight
      nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint R
    have hsubset :
        {w | MV.acceptLocal () R w ∧ MV.queryCompatible () R w} ⊆
          {w | MV.acceptLocal () R w} := fun _ hw => hw.1
    have hCplain : Set.Nonempty
        {w : Fin (factorialQueryCount
            (bundledPhysicalGeneralFullQueryCountRep rep F h)) → MixedQueryAnswer bundleBits |
          MV.acceptLocal () R w} := hCconj.mono hsubset
    refine (symbolQueryLift_localDistToAccept_ge V hbits () y pi R hCplain).trans ?_
    exact distanceToCode_mono_of_subset hsubset hCconj _
  have hhomogeneous :
      Probability.avg (fun R : GeneralTestRandom F Y l n h pivot =>
          distanceToCode {w | V.acceptLocal () R w} (V.localView () proofDecoded R)) ≤
        Probability.avg (fun R : GeneralTestRandom F Y l n h pivot =>
          MixedQueryPCPVerifier.localDistToAccept MV () (MV.localView () y pi R) R) :=
    Probability.avg_le_avg hhomogeneousPoint
  have hQ : 0 < factorialQueryCount
      (bundledPhysicalGeneralFullQueryCountRep rep F h) := by
    dsimp [factorialQueryCount]
    exact Nat.factorial_pos _
  have hbinaryPoint (R : GeneralTestRandom F Y l n h pivot) :
      spielmanRobustFactor bundleBits *
          MixedQueryPCPVerifier.localDistToAccept MV () (MV.localView () y pi R) R ≤
        binaryLocalDistToAccept MV hA () z R := by
    rw [← binaryDecodedLocalViewNearest_eq_localView_extracted MV hA () z R]
    exact binaryLocalDistToAccept_ge_factor_mul_mixed MV hA hQ () z R
  calc
    spielmanRobustFactor bundleBits *
        (physicalMass / (bundledPhysicalGeneralFullQueryCountRep rep F h : ℝ)) ≤
        spielmanRobustFactor bundleBits *
          Probability.avg (fun R : GeneralTestRandom F Y l n h pivot =>
            distanceToCode {w | V.acceptLocal () R w} (V.localView () proofDecoded R)) :=
      mul_le_mul_of_nonneg_left hnormalized spielmanRobustFactor_nonneg
    _ ≤ spielmanRobustFactor bundleBits *
        Probability.avg (fun R : GeneralTestRandom F Y l n h pivot =>
          MixedQueryPCPVerifier.localDistToAccept MV () (MV.localView () y pi R) R) :=
      mul_le_mul_of_nonneg_left hhomogeneous spielmanRobustFactor_nonneg
    _ = Probability.avg (fun R : GeneralTestRandom F Y l n h pivot =>
        spielmanRobustFactor bundleBits *
          MixedQueryPCPVerifier.localDistToAccept MV () (MV.localView () y pi R) R) := by
      rw [Probability.avg_mul_left]
    _ ≤ Probability.avg (fun R : GeneralTestRandom F Y l n h pivot =>
        binaryLocalDistToAccept MV hA () z R) := Probability.avg_le_avg hbinaryPoint

end

end
end PCP.BGHSV04
