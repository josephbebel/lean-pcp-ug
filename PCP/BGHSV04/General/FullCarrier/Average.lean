import PCP.BGHSV04.General.FullCarrier.Distance

/-!
# Averaging the algebraic-query projection for the full general-`m` verifier

Part of the general-`m` soundness analysis of the Main Construct of Ben-Sasson, Goldreich, Harsha,
Sudan and Vadhan, *Robust PCPs of Proximity, Shorter PCPs and Applications to Coding*. The local
view of `bundledPhysicalGeneralFullQueryVerifierRep` consists of the algebraic queries
`bundledPhysicalGeneralQuerySlot F h` together with the Proximity line and input queries,
repeated to a fixed arity. This file shows
(`bundledPhysicalGeneralFullVerifier_weightedDistanceMass_ge_of_physicalMass`), pointwise in the
random string and then on average, that the Hamming distance of the whole local view from its
accepting set, weighted by the number of queries, is at least the weighted distance of its
algebraic part. The pointwise step combines the projection onto the algebraic queries
(`bundledPhysicalGeneralFull_distanceToCode_ge_physicalRep`) with the fact that repeating the
queries does not change the distance
(`bundledPhysicalGeneralFullRepeatedAccepts_distanceToAccept_eqRep`).
-/

namespace PCP.BGHSV04
section

open PCP.MRLowDegree
open PCP.RobustLTC

noncomputable section

set_option maxHeartbeats 12000000 in
/-- Any lower bound `physicalMass` on `|Q| · E[dist(algebraic part, accepting code)]`, with
`Q = bundledPhysicalGeneralQuerySlot F h`, is also a lower bound on the expected weighted distance
`E[|local view| · dist(local view, accepting set)]` of the full verifier
`bundledPhysicalGeneralFullQueryVerifierRep rep …`, whose local view adds the Proximity line and
input queries. -/
theorem bundledPhysicalGeneralFullVerifier_weightedDistanceMass_ge_of_physicalMass (rep : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Nonempty Y] [Algebra (ZMod 2) F]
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
    (proof : Fin (K + bundledProofLength F (n + 1)) → Fin (2 ^ bundleBits))
    (physicalMass : ℝ)
    (hphysicalMass : physicalMass ≤
      (Fintype.card (bundledPhysicalGeneralQuerySlot F h) : ℝ) *
        Probability.avg (fun R : GeneralTestRandom F Y l n h pivot =>
          distanceToCode
            (bundledPhysicalGeneralBinaryAcceptingCode pivot shiftHeight assignmentDegree
              constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ R.1)
            (fun q => proof (Fin.natAdd K
              (bundledPhysicalGeneralQueryPosition direction pivot nodes R.1 R.2 q))))) :
    physicalMass ≤ Probability.avg (fun R : GeneralTestRandom F Y l n h pivot =>
      (Nat.card
        (bundledPhysicalGeneralFullQuerySlotRep rep direction pivot inputPoint R) : ℝ) *
      distanceToCode
        {w | (bundledPhysicalGeneralFullQueryVerifierRep rep
          (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
          (degreeBound := degreeBound) basis hh4 hl inputPoint hinj hcard hbits shiftHeight nodes
          direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment
          constraint).acceptLocal () R w}
        ((bundledPhysicalGeneralFullQueryVerifierRep rep
          (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
          (degreeBound := degreeBound) basis hh4 hl inputPoint hinj hcard hbits shiftHeight nodes
          direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment
          constraint).localView () proof R)) := by
  classical
  let V := bundledPhysicalGeneralFullQueryVerifierRep rep
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hl inputPoint hinj hcard hbits shiftHeight nodes
    direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint
  have hpoint (R : GeneralTestRandom F Y l n h pivot) :
      (Fintype.card (bundledPhysicalGeneralQuerySlot F h) : ℝ) *
          distanceToCode
            (bundledPhysicalGeneralBinaryAcceptingCode pivot shiftHeight assignmentDegree
              constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ R.1)
            (fun q => proof (Fin.natAdd K
              (bundledPhysicalGeneralQueryPosition direction pivot nodes R.1 R.2 q))) ≤
        (Nat.card
          (bundledPhysicalGeneralFullQuerySlotRep rep direction pivot inputPoint R) : ℝ) *
          distanceToCode {w | V.acceptLocal () R w} (V.localView () proof R) := by
    let : Finite (proximityInputSlot direction pivot R.1.lowLine inputPoint) :=
      Finite.of_injective
        (proximityInputWitness (direction := direction) (pivot := pivot)
          (line := R.1.lowLine) (assignmentPoint := inputPoint))
        (proximityInputWitness_injective hinj)
    let : Fintype (proximityInputSlot direction pivot R.1.lowLine inputPoint) :=
      Fintype.ofFinite _
    let : Finite (proximityQuerySlotRep rep direction pivot R.1.lowLine inputPoint) := by
      unfold proximityQuerySlotRep proximityInputSlotRep
      infer_instance
    let : Fintype (proximityQuerySlotRep rep direction pivot R.1.lowLine inputPoint) :=
      Fintype.ofFinite _
    let : DecidableEq
        (proximityQuerySlotRep rep direction pivot R.1.lowLine inputPoint) :=
      Classical.decEq _
    let : Fintype
        (bundledPhysicalGeneralFullQuerySlotRep rep direction pivot inputPoint R) := by
      dsimp [bundledPhysicalGeneralFullQuerySlotRep]
      infer_instance
    let : DecidableEq
        (bundledPhysicalGeneralFullQuerySlotRep rep direction pivot inputPoint R) :=
      instDecidableEqSum
    have hC := bundledPhysicalGeneralFullAcceptingCodeRep_nonempty rep basis hh4 hl inputPoint
      hcard hbits shiftHeight assignmentDegree constraintDegree degreeBound nodes direction pivot
      nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ R
    have hprojection := bundledPhysicalGeneralFull_distanceToCode_ge_physicalRep rep basis hh4 hl
      inputPoint hbits shiftHeight assignmentDegree constraintDegree degreeBound nodes direction
      pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ R
      (fun q => proof (bundledPhysicalGeneralFullQueryPositionRep rep direction pivot nodes
        inputPoint R q)) hC
    have hrepeated := bundledPhysicalGeneralFullRepeatedAccepts_distanceToAccept_eqRep rep basis
      hh4 hl inputPoint hinj hbits shiftHeight assignmentDegree constraintDegree degreeBound nodes
      direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ proof R
      hC
    have hlocalView :
        V.localView () proof R =
          fun q => proof (bundledPhysicalGeneralFullRepeatedPositionRep rep direction pivot nodes
            inputPoint R hinj
            (bundledPhysicalGeneralFullQuerySlot_repeat_specRep rep direction pivot inputPoint R
              hinj) q) := by
      rfl
    have hdistance :
        distanceToCode {w | V.acceptLocal () R w} (V.localView () proof R) =
          distanceToCode
            (bundledPhysicalGeneralFullAcceptingCodeRep rep basis hh4 hl inputPoint hbits
              shiftHeight assignmentDegree constraintDegree degreeBound nodes direction pivot
              nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ R)
            (fun q => proof
              (bundledPhysicalGeneralFullQueryPositionRep rep direction pivot nodes inputPoint R
                q)) := by
      rw [hlocalView]
      simpa [V, bundledPhysicalGeneralFullQueryVerifierRep] using hrepeated
    rw [hdistance]
    simpa only [Nat.card_eq_fintype_card,
      bundledPhysicalGeneralFullQueryPositionRep] using hprojection
  have havg := Probability.avg_le_avg hpoint
  calc
    physicalMass ≤
        (Fintype.card (bundledPhysicalGeneralQuerySlot F h) : ℝ) *
          Probability.avg (fun R : GeneralTestRandom F Y l n h pivot =>
            distanceToCode
              (bundledPhysicalGeneralBinaryAcceptingCode pivot shiftHeight assignmentDegree
                constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ R.1)
              (fun q => proof (Fin.natAdd K
                (bundledPhysicalGeneralQueryPosition direction pivot nodes R.1 R.2 q)))) :=
      hphysicalMass
    _ = Probability.avg (fun R : GeneralTestRandom F Y l n h pivot =>
        (Fintype.card (bundledPhysicalGeneralQuerySlot F h) : ℝ) *
          distanceToCode
            (bundledPhysicalGeneralBinaryAcceptingCode pivot shiftHeight assignmentDegree
              constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ R.1)
            (fun q => proof (Fin.natAdd K
              (bundledPhysicalGeneralQueryPosition direction pivot nodes R.1 R.2 q)))) := by
      rw [Probability.avg_mul_left]
    _ ≤ Probability.avg (fun R : GeneralTestRandom F Y l n h pivot =>
        (Nat.card
          (bundledPhysicalGeneralFullQuerySlotRep rep direction pivot inputPoint R) : ℝ) *
          distanceToCode {w | V.acceptLocal () R w} (V.localView () proof R)) := havg
    _ = _ := rfl

end

end
end PCP.BGHSV04
