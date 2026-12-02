import PCP.BGHSV04.General.Balanced.Carrier
import PCP.BGHSV04.Binary.CompositeCarrier

/-!
# The `1 / L` robustness loss of the general-`m` balanced verifier

`PCP.BGHSV04.General.Balanced.Carrier` defines the general-`m` verifier at the polynomial query
count `balancedQueryCount M L = M · L` instead of `factorialQueryCount M = M !`.  This file proves
that the change costs at most `1 / L` in local distance to acceptance, as
`PCP.BGHSV04.Bundle.PCPP.BalancedRobustness` does at `m = 1`:

* both weighted-binary verifiers are pullbacks along a query-to-slot map, and the distance of a
  local view to the accepted views decomposes slot by slot along that map
  (`BlockComposite.binaryLocalDistToAccept_eq_distanceToCode_slotCode`, proved for an arbitrary
  slot-pullback verifier);
* for the factorial-arity slot map (every slot read equally often) and the balanced one, these
  slotwise distances differ by at most `1 / L` (`blockwise_factorial_sub_le_balanced`).

The result is the pointwise inequality
`bundledPhysicalGeneralFullBalanced_binaryLocalDistToAccept_sub_leRep` and its average
`generalBalanced_avg_sub_le_of_avg_le`: every averaged lower bound on the local distance of the
factorial-arity verifier holds for the balanced one after subtracting `1 / L`.

The per-slot sets of accepted blocks may be empty: at an input slot the active copies of the
weighting are Boolean, so an accepted local view with a non-Boolean symbol there has no
compatible block.  The comparison does not need nonemptiness, only that both slot maps are
surjective.
-/

namespace PCP.BGHSV04
section

open PCP
open PCP.MRLowDegree
open PCP.RobustLTC

noncomputable section

/-! ### 1. The slotwise decomposition at the two general-`m` slot maps -/

set_option maxHeartbeats 1600000 in
/-- **Slotwise decomposition of the weighted-binary general-`m` local distance.**

There are block sets `E` and a block word `Wb`, independent of the slot map, such that the local
distance to acceptance of both the factorial-arity and the balanced weighted-binary verifier at
`z`, `R` equals `distanceToCode (slotCode E σ) (slotWord Wb σ)` for the respective slot map `σ`.
Both verifiers are slot pullbacks by definition, so the hypotheses of
`BlockComposite.binaryLocalDistToAccept_eq_distanceToCode_slotCode` hold by `rfl`. -/
theorem bundledPhysicalGeneralFull_binaryLocalDistToAccept_blockwiseRep (rep L : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {f K l n h bundleBits assignmentDegree constraintDegree degreeBound
      inputRepeat proofRepeat : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hl : 0 < l)
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (hinj : Function.Injective inputPoint)
    (hcard : Fintype.card (bundledProofAlphabet F l (n + 1)) ≤ 2 ^ bundleBits)
    (hbits : 2 ≤ 2 ^ bundleBits)
    (hA : 0 < bundleBits) (hK : 0 < K)
    (hProofLen : 0 < bundledProofLength F (n + 1))
    (hInput : 0 < inputRepeat) (hProof : 0 < proofRepeat)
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
            Finset (Fin (BlockComposite.binaryBlockWidth bundleBits inputRepeat proofRepeat) →
              Fin 2))
        (Wb : bundledPhysicalGeneralFullQuerySlotRep rep direction pivot inputPoint R →
            (Fin (BlockComposite.binaryBlockWidth bundleBits inputRepeat proofRepeat) → Fin 2)),
      binaryLocalDistToAccept
          (exactWeightedMixedQueryVerifier
            (bundledPhysicalGeneralSymbolQueryVerifierRep rep
              (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
              (degreeBound := degreeBound) basis hh4 hl inputPoint hinj hcard hbits shiftHeight
              nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment
              constraint)
            (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
            hK hProofLen hInput hProof)
          hA () z R =
        distanceToCode
          (BlockSlot.slotCode E
            (bundledPhysicalGeneralFullFactorialSlotRep rep direction pivot inputPoint R hinj))
          (BlockSlot.slotWord Wb
            (bundledPhysicalGeneralFullFactorialSlotRep rep direction pivot inputPoint R hinj)) ∧
      binaryLocalDistToAccept
          (exactWeightedMixedQueryVerifier
            (bundledPhysicalGeneralBalancedSymbolQueryVerifierRep rep L
              (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
              (degreeBound := degreeBound) basis hh4 hl inputPoint hinj hcard hbits shiftHeight
              nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment
              constraint)
            (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
            hK hProofLen hInput hProof)
          hA () z R =
        distanceToCode
          (BlockSlot.slotCode E
            (bundledPhysicalGeneralFullBalancedSlotRep rep L direction pivot inputPoint R hinj))
          (BlockSlot.slotWord Wb
            (bundledPhysicalGeneralFullBalancedSlotRep rep L direction pivot inputPoint R
              hinj)) := by
  classical
  refine ⟨BlockComposite.blockSet hK hProofLen hA hInput hProof hbits
      (bundledPhysicalGeneralFullQueryPositionRep rep direction pivot nodes inputPoint R)
      (bundledPhysicalGeneralFullAcceptsRep rep basis hh4 hl inputPoint hbits shiftHeight
        assignmentDegree constraintDegree degreeBound nodes direction pivot nextLayer edgeFlag
        edgeNudge edgeRule₀ edgeRule₁ R),
    BlockComposite.observedBlock hK hProofLen
      (bundledPhysicalGeneralFullQueryPositionRep rep direction pivot nodes inputPoint R)
      inputRepeat proofRepeat z, ?_, ?_⟩
  · exact BlockComposite.binaryLocalDistToAccept_eq_distanceToCode_slotCode hbits hA hK hProofLen
      hInput hProof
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
  · exact BlockComposite.binaryLocalDistToAccept_eq_distanceToCode_slotCode hbits hA hK hProofLen
      hInput hProof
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

/-! ### 2. The quantitative comparison of the two slot maps -/

/-- For any block sets `E` and block word `Wb` on the general-`m` slots, the slotwise distance
under the factorial-arity slot map minus `1 / L` is at most the one under the balanced slot map.
This is `blockwise_factorial_sub_le_balanced`, applied with the enumeration of the slots and the
facts `0 < N ≤ M` and `N · (M!/N) = M!` for the slot count `N`. -/
theorem bundledPhysicalGeneralFullBalanced_blockwise_sub_leRep (rep L : ℕ) (hL : 0 < L)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K l n h Cw : ℕ}
    {direction : Y → (Fin (n + 1) → F)} {pivot : Y → Fin (n + 1)}
    {inputPoint : Fin K → (Fin (n + 1) → F)}
    (hinj : Function.Injective inputPoint)
    (R : GeneralTestRandom F Y l n h pivot)
    [Fintype (bundledPhysicalGeneralFullQuerySlotRep rep direction pivot inputPoint R)]
    [DecidableEq (bundledPhysicalGeneralFullQuerySlotRep rep direction pivot inputPoint R)]
    {Λ : Type*}
    (E : Λ → bundledPhysicalGeneralFullQuerySlotRep rep direction pivot inputPoint R →
      Finset (Fin Cw → Fin 2))
    (Wb : bundledPhysicalGeneralFullQuerySlotRep rep direction pivot inputPoint R →
      (Fin Cw → Fin 2))
    (hCw : 0 < Cw) :
    distanceToCode
        (BlockSlot.slotCode E
          (bundledPhysicalGeneralFullFactorialSlotRep rep direction pivot inputPoint R hinj))
        (BlockSlot.slotWord Wb
          (bundledPhysicalGeneralFullFactorialSlotRep rep direction pivot inputPoint R hinj)) -
      1 / (L : ℝ) ≤
    distanceToCode
        (BlockSlot.slotCode E
          (bundledPhysicalGeneralFullBalancedSlotRep rep L direction pivot inputPoint R hinj))
        (BlockSlot.slotWord Wb
          (bundledPhysicalGeneralFullBalancedSlotRep rep L direction pivot inputPoint R hinj)) := by
  classical
  have hpos :=
    bundledPhysicalGeneralFullQuerySlot_card_posRep rep direction pivot inputPoint R hinj
  have hle := bundledPhysicalGeneralFullQuerySlot_card_leRep rep direction pivot inputPoint R hinj
  exact blockwise_factorial_sub_le_balanced E Wb
    (bundledPhysicalGeneralFullQuerySlot_equivFinRep rep direction pivot inputPoint R hinj)
    (Nat.card_eq_fintype_card (α :=
      bundledPhysicalGeneralFullQuerySlotRep rep direction pivot inputPoint R)).symm
    hpos hCw (lt_of_lt_of_le hpos hle) hL hle
    (bundledPhysicalGeneralFullQuerySlot_repeat_specRep rep direction pivot inputPoint R hinj)

/-! ### 3. The pointwise `1 / L` transfer -/

set_option maxHeartbeats 1600000 in
/-- **The `1 / L` loss, pointwise at each random string.**

For `0 < L`, the local distance to acceptance of the balanced weighted-binary verifier at `z`, `R`
is at least that of the factorial-arity verifier minus `1 / L`. -/
theorem bundledPhysicalGeneralFullBalanced_binaryLocalDistToAccept_sub_leRep (rep L : ℕ)
    (hL : 0 < L)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {f K l n h bundleBits assignmentDegree constraintDegree degreeBound
      inputRepeat proofRepeat : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hl : 0 < l)
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (hinj : Function.Injective inputPoint)
    (hcard : Fintype.card (bundledProofAlphabet F l (n + 1)) ≤ 2 ^ bundleBits)
    (hbits : 2 ≤ 2 ^ bundleBits)
    (hA : 0 < bundleBits) (hK : 0 < K)
    (hProofLen : 0 < bundledProofLength F (n + 1))
    (hInput : 0 < inputRepeat) (hProof : 0 < proofRepeat)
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
        (exactWeightedMixedQueryVerifier
          (bundledPhysicalGeneralSymbolQueryVerifierRep rep
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
            (degreeBound := degreeBound) basis hh4 hl inputPoint hinj hcard hbits shiftHeight
            nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment
            constraint)
          (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          hK hProofLen hInput hProof)
        hA () z R - 1 / (L : ℝ) ≤
      binaryLocalDistToAccept
        (exactWeightedMixedQueryVerifier
          (bundledPhysicalGeneralBalancedSymbolQueryVerifierRep rep L
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
            (degreeBound := degreeBound) basis hh4 hl inputPoint hinj hcard hbits shiftHeight
            nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment
            constraint)
          (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          hK hProofLen hInput hProof)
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
    bundledPhysicalGeneralFull_binaryLocalDistToAccept_blockwiseRep rep L
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
      basis hh4 hl inputPoint hinj hcard hbits hA hK hProofLen hInput hProof shiftHeight nodes
      direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint z R
  rw [hfacEq, hbalEq]
  exact bundledPhysicalGeneralFullBalanced_blockwise_sub_leRep rep L hL hinj R E Wb
    (Nat.mul_pos (by omega) (by omega))

/-! ### 4. Averaging the pointwise `1 / L` loss -/

/-- If `u x - c ≤ v x` for every `x`, then `avg u - c ≤ avg v`.  The same statement as
`PCP.BGHSV04.avg_sub_const_le_avg_of_sub_le`, under a separate name so that this module does not
import `PCP.BGHSV04.Bundle.PCPP.BalancedRobustness`. -/
theorem avg_sub_const_le_avg_of_sub_le_general {α : Type*} [Fintype α] [Nonempty α]
    {u v : α → ℝ} {c : ℝ} (h : ∀ x, u x - c ≤ v x) :
    Probability.avg u - c ≤ Probability.avg v := by
  have hmono : Probability.avg (fun x => u x - c) ≤ Probability.avg v := by
    unfold Probability.avg
    gcongr with x
    exact h x
  rwa [PCP.avg_sub_const] at hmono

set_option maxHeartbeats 1600000 in
/-- **The `1 / L` loss, averaged.**

For `0 < L`: if the average over random strings of the local distance of the factorial-arity
general-`m` weighted-binary verifier is at least `threshold`, then the corresponding average for
the balanced verifier is at least `threshold - 1 / L`.  The threshold is arbitrary. -/
theorem generalBalanced_avg_sub_le_of_avg_le (rep L : ℕ) (hL : 0 < L)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {f K l n h bundleBits assignmentDegree constraintDegree degreeBound
      inputRepeat proofRepeat : ℕ}
    {threshold : ℝ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hl : 0 < l)
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (hinj : Function.Injective inputPoint)
    (hcard : Fintype.card (bundledProofAlphabet F l (n + 1)) ≤ 2 ^ bundleBits)
    (hbits : 2 ≤ 2 ^ bundleBits)
    (hA : 0 < bundleBits) (hK : 0 < K)
    (hProofLen : 0 < bundledProofLength F (n + 1))
    (hInput : 0 < inputRepeat) (hProof : 0 < proofRepeat)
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
          (exactWeightedMixedQueryVerifier
            (bundledPhysicalGeneralSymbolQueryVerifierRep rep
              (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
              (degreeBound := degreeBound) basis hh4 hl inputPoint hinj hcard hbits shiftHeight
              nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment
              constraint)
            (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
            hK hProofLen hInput hProof)
          hA () z R)) :
    threshold - 1 / (L : ℝ) ≤
      Probability.avg (fun R : GeneralTestRandom F Y l n h pivot =>
        binaryLocalDistToAccept
          (exactWeightedMixedQueryVerifier
            (bundledPhysicalGeneralBalancedSymbolQueryVerifierRep rep L
              (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
              (degreeBound := degreeBound) basis hh4 hl inputPoint hinj hcard hbits shiftHeight
              nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment
              constraint)
            (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
            hK hProofLen hInput hProof)
          hA () z R) := by
  classical
  let := hne
  have hstep := avg_sub_const_le_avg_of_sub_le_general
    (c := 1 / (L : ℝ))
    (fun R : GeneralTestRandom F Y l n h pivot =>
      bundledPhysicalGeneralFullBalanced_binaryLocalDistToAccept_sub_leRep rep L hL
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        basis hh4 hl inputPoint hinj hcard hbits hA hK hProofLen hInput hProof shiftHeight nodes
        direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint z R)
  exact (sub_le_sub_right hfac (1 / (L : ℝ))).trans hstep

end

end
end PCP.BGHSV04
