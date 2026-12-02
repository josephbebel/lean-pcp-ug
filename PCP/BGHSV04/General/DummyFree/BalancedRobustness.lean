import PCP.BGHSV04.Binary.BareCarrier
import PCP.BGHSV04.General.Balanced.Robustness

/-!
# The `1 / L` robustness loss of balanced repetition, without dummy padding

`PCP.BGHSV04.General.Balanced.Robustness` bounds the `1 / L` loss of balanced repetition for the
verifier with the §8.3 weighting layer (`exactWeightedMixedQueryVerifier`).  This file proves the
same bound for the binary verifier without that layer ("dummy-free"), the one analysed in
`PCP.BGHSV04.General.DummyFree.Soundness`, whose two oracle masses are complementary and which
therefore avoids the `δ = O(γ²ε)` restriction of `PCP.BGHSV04.General.Window.QuadraticDelta`.

Only the slotwise decomposition is new; it uses
`BareBlock.bare_binaryLocalDistToAccept_eq_distanceToCode_slotCode`.  The quantitative comparison
`bundledPhysicalGeneralFullBalanced_blockwise_sub_leRep` holds for an arbitrary block width, so it
applies at width `bundleBits + eccBlockLength bundleBits` instead of
`(inputRepeat + proofRepeat) * (bundleBits + eccBlockLength bundleBits)`.
-/

namespace PCP.BGHSV04
section

open PCP
open PCP.MRLowDegree
open PCP.RobustLTC

noncomputable section

/-! ### 1. The slotwise decomposition at the two general-`m` slot maps -/

set_option maxHeartbeats 1600000 in
/-- **Slotwise decomposition of the dummy-free binary general-`m` local distance.**

The analogue of `bundledPhysicalGeneralFull_binaryLocalDistToAccept_blockwiseRep` without the
`exactWeightedMixedQueryVerifier` layer: there are block sets `E` and a block word `Wb`,
independent of the slot map, such that the local distances of the factorial-arity and balanced
binary verifiers are the slotwise distances for their respective slot maps.  Both verifiers are
slot pullbacks by definition, so the hypotheses of
`BareBlock.bare_binaryLocalDistToAccept_eq_distanceToCode_slotCode` hold by `rfl`. -/
theorem bundledPhysicalGeneralFullBase_binaryLocalDistToAccept_blockwiseRep (rep L : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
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
    (edgeRule₀ edgeRule₁ : (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (z : Fin (K + binaryProofLength bundleBits (bundledProofLength F (n + 1))) → Fin 2)
    (R : GeneralTestRandom F Y l n h pivot) :
    ∃ (E : {lv : bundledPhysicalGeneralFullQuerySlotRep rep direction pivot inputPoint R →
              Fin (2 ^ bundleBits) //
            bundledPhysicalGeneralFullAcceptsRep rep basis hh4 hl inputPoint hbits shiftHeight
              assignmentDegree constraintDegree degreeBound nodes direction pivot nextLayer
              edgeFlag edgeNudge edgeRule₀ edgeRule₁ R lv} →
            bundledPhysicalGeneralFullQuerySlotRep rep direction pivot inputPoint R →
            Finset (Fin (bundleBits + eccBlockLength bundleBits) → Fin 2))
        (Wb : bundledPhysicalGeneralFullQuerySlotRep rep direction pivot inputPoint R →
            (Fin (bundleBits + eccBlockLength bundleBits) → Fin 2)),
      binaryLocalDistToAccept
          (bundledPhysicalGeneralSymbolQueryVerifierRep rep
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
            (degreeBound := degreeBound) basis hh4 hl inputPoint hinj hcard hbits shiftHeight
            nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment
            constraint)
          hA () z R =
        distanceToCode
          (BlockSlot.slotCode E
            (bundledPhysicalGeneralFullFactorialSlotRep rep direction pivot inputPoint R hinj))
          (BlockSlot.slotWord Wb
            (bundledPhysicalGeneralFullFactorialSlotRep rep direction pivot inputPoint R hinj)) ∧
      binaryLocalDistToAccept
          (bundledPhysicalGeneralBalancedSymbolQueryVerifierRep rep L
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
            (degreeBound := degreeBound) basis hh4 hl inputPoint hinj hcard hbits shiftHeight
            nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment
            constraint)
          hA () z R =
        distanceToCode
          (BlockSlot.slotCode E
            (bundledPhysicalGeneralFullBalancedSlotRep rep L direction pivot inputPoint R hinj))
          (BlockSlot.slotWord Wb
            (bundledPhysicalGeneralFullBalancedSlotRep rep L direction pivot inputPoint R
              hinj)) := by
  classical
  refine ⟨BareBlock.blockSet hA hbits
      (bundledPhysicalGeneralFullQueryPositionRep rep direction pivot nodes inputPoint R)
      (bundledPhysicalGeneralFullAcceptsRep rep basis hh4 hl inputPoint hbits shiftHeight
        assignmentDegree constraintDegree degreeBound nodes direction pivot nextLayer edgeFlag
        edgeNudge edgeRule₀ edgeRule₁ R),
    BareBlock.observedBlock
      (bundledPhysicalGeneralFullQueryPositionRep rep direction pivot nodes inputPoint R) z,
    ?_, ?_⟩
  · exact BareBlock.bare_binaryLocalDistToAccept_eq_distanceToCode_slotCode hbits hA
      (bundledPhysicalGeneralFullQueryVerifierRep rep
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 hl inputPoint hinj hcard hbits shiftHeight nodes
        direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint)
      (bundledPhysicalGeneralFullQueryPositionRep rep direction pivot nodes inputPoint R)
      (bundledPhysicalGeneralFullAcceptsRep rep basis hh4 hl inputPoint hbits shiftHeight
        assignmentDegree constraintDegree degreeBound nodes direction pivot nextLayer edgeFlag
        edgeNudge edgeRule₀ edgeRule₁ R)
      (bundledPhysicalGeneralFullFactorialSlotRep rep direction pivot inputPoint R hinj) R
      (fun _ => rfl) (fun _ => Iff.rfl) z
  · exact BareBlock.bare_binaryLocalDistToAccept_eq_distanceToCode_slotCode hbits hA
      (bundledPhysicalGeneralFullBalancedQueryVerifierRep rep L
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 hl inputPoint hinj hcard hbits shiftHeight nodes
        direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint)
      (bundledPhysicalGeneralFullQueryPositionRep rep direction pivot nodes inputPoint R)
      (bundledPhysicalGeneralFullAcceptsRep rep basis hh4 hl inputPoint hbits shiftHeight
        assignmentDegree constraintDegree degreeBound nodes direction pivot nextLayer edgeFlag
        edgeNudge edgeRule₀ edgeRule₁ R)
      (bundledPhysicalGeneralFullBalancedSlotRep rep L direction pivot inputPoint R hinj) R
      (fun _ => rfl) (fun _ => Iff.rfl) z

/-! ### 2. The pointwise `1 / L` transfer -/

set_option maxHeartbeats 1600000 in
/-- **The `1 / L` loss of balanced repetition, pointwise, without dummy padding.**

For `0 < L`, the local distance to acceptance of the balanced dummy-free binary verifier at `z`,
`R` is at least that of the factorial-arity one minus `1 / L`. -/
theorem bundledPhysicalGeneralFullBaseBalanced_binaryLocalDistToAccept_sub_leRep (rep L : ℕ)
    (hL : 0 < L)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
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
    (edgeRule₀ edgeRule₁ : (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (z : Fin (K + binaryProofLength bundleBits (bundledProofLength F (n + 1))) → Fin 2)
    (R : GeneralTestRandom F Y l n h pivot) :
    binaryLocalDistToAccept
        (bundledPhysicalGeneralSymbolQueryVerifierRep rep
          (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
          (degreeBound := degreeBound) basis hh4 hl inputPoint hinj hcard hbits shiftHeight
          nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment
          constraint)
        hA () z R - 1 / (L : ℝ) ≤
      binaryLocalDistToAccept
        (bundledPhysicalGeneralBalancedSymbolQueryVerifierRep rep L
          (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
          (degreeBound := degreeBound) basis hh4 hl inputPoint hinj hcard hbits shiftHeight
          nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment
          constraint)
        hA () z R := by
  classical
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
  let : Fintype (bundledPhysicalGeneralFullQuerySlotRep rep direction pivot inputPoint R) :=
    inferInstanceAs (Fintype (bundledPhysicalGeneralQuerySlot F h ⊕
      proximityQuerySlotRep rep direction pivot R.1.lowLine inputPoint))
  let : DecidableEq (bundledPhysicalGeneralFullQuerySlotRep rep direction pivot inputPoint R) :=
    Classical.decEq _
  obtain ⟨E, Wb, hfacEq, hbalEq⟩ :=
    bundledPhysicalGeneralFullBase_binaryLocalDistToAccept_blockwiseRep rep L
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound)
      basis hh4 hl inputPoint hinj hcard hbits hA shiftHeight nodes
      direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint z R
  rw [hfacEq, hbalEq]
  exact bundledPhysicalGeneralFullBalanced_blockwise_sub_leRep rep L hL hinj R E Wb (by omega)

/-! ### 3. Averaging the pointwise `1 / L` loss -/

set_option maxHeartbeats 1600000 in
/-- **The `1 / L` loss of balanced repetition, averaged, without dummy padding.**

The analogue of `generalBalanced_avg_sub_le_of_avg_le`: for `0 < L`, if the average local
distance of the factorial-arity dummy-free binary verifier is at least `threshold`, then that of
the balanced one is at least `threshold - 1 / L`. -/
theorem generalBaseBalanced_avg_sub_le_of_avg_le (rep L : ℕ) (hL : 0 < L)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {f K l n h bundleBits assignmentDegree constraintDegree degreeBound : ℕ}
    {threshold : ℝ}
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
    (edgeRule₀ edgeRule₁ : (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (z : Fin (K + binaryProofLength bundleBits (bundledProofLength F (n + 1))) → Fin 2)
    (hne : Nonempty (GeneralTestRandom F Y l n h pivot))
    (hfac : threshold ≤
      Probability.avg (fun R : GeneralTestRandom F Y l n h pivot =>
        binaryLocalDistToAccept
          (bundledPhysicalGeneralSymbolQueryVerifierRep rep
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
            (degreeBound := degreeBound) basis hh4 hl inputPoint hinj hcard hbits shiftHeight
            nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment
            constraint)
          hA () z R)) :
    threshold - 1 / (L : ℝ) ≤
      Probability.avg (fun R : GeneralTestRandom F Y l n h pivot =>
        binaryLocalDistToAccept
          (bundledPhysicalGeneralBalancedSymbolQueryVerifierRep rep L
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
            (degreeBound := degreeBound) basis hh4 hl inputPoint hinj hcard hbits shiftHeight
            nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment
            constraint)
          hA () z R) := by
  classical
  let := hne
  have hstep := avg_sub_const_le_avg_of_sub_le_general
    (c := 1 / (L : ℝ))
    (fun R : GeneralTestRandom F Y l n h pivot =>
      bundledPhysicalGeneralFullBaseBalanced_binaryLocalDistToAccept_sub_leRep rep L hL
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound)
        basis hh4 hl inputPoint hinj hcard hbits hA shiftHeight nodes
        direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint z R)
  exact (sub_le_sub_right hfac (1 / (L : ℝ))).trans hstep

end

end
end PCP.BGHSV04
