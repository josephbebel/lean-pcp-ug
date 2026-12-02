import PCP.BGHSV04.General.Balanced.CarrierTiled
import PCP.BGHSV04.Binary.CompositeCarrier

/-!
# The `1 / L` robustness loss of the fixed-width general-`m` balanced verifier

The analogue of `PCP.BGHSV04.General.Balanced.Robustness` for the fixed-width slot type
`bundledPhysicalGeneralFullQuerySlotTiled`.  The argument is the same: both verifiers are slot
pullbacks of the same slots, so the slotwise decomposition holds by `rfl`/`Iff.rfl`.  For the
fixed-width slots the slot count `N` equals `M = bundledPhysicalGeneralFullQueryCountTiled w F h`
exactly (`bundledPhysicalGeneralFullQuerySlotTiled_card`), which gives the hypothesis `N ≤ M` of
`blockwise_factorial_sub_le_balanced` directly.
-/

namespace PCP.BGHSV04
section

open PCP
open PCP.MRLowDegree
open PCP.RobustLTC

noncomputable section

/-! ### 1. The slotwise decomposition at the two general-`m` slot maps -/

set_option maxHeartbeats 1600000 in
/-- **Slotwise decomposition of the fixed-width weighted-binary general-`m` local distance.**

There are block sets `E` and a block word `Wb`, independent of the slot map, such that the local
distance to acceptance of both the factorial-arity and the balanced weighted-binary verifier at
`z`, `R` equals `distanceToCode (slotCode E σ) (slotWord Wb σ)` for the respective slot map `σ`.
Both verifiers are slot pullbacks by definition, so the hypotheses of
`BlockComposite.binaryLocalDistToAccept_eq_distanceToCode_slotCode` hold by `rfl`. -/
theorem bundledPhysicalGeneralFull_binaryLocalDistToAccept_blockwiseTiled (w L : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {f K l n h bundleBits assignmentDegree constraintDegree degreeBound
      inputRepeat proofRepeat : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hl : 0 < l)
    (hK : 0 < K)
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (hcard : Fintype.card (bundledProofAlphabet F l (n + 1)) ≤ 2 ^ bundleBits)
    (hbits : 2 ≤ 2 ^ bundleBits)
    (hA : 0 < bundleBits)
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
    ∃ (E : {lv : bundledPhysicalGeneralFullQuerySlotTiled w F h →
              Fin (2 ^ bundleBits) //
            bundledPhysicalGeneralFullAcceptsTiled w basis hh4 hl hK inputPoint hbits shiftHeight
              assignmentDegree constraintDegree degreeBound nodes direction pivot nextLayer
              edgeFlag edgeNudge edgeRule₀ edgeRule₁ R lv} →
            bundledPhysicalGeneralFullQuerySlotTiled w F h →
            Finset (Fin (BlockComposite.binaryBlockWidth bundleBits inputRepeat proofRepeat) →
              Fin 2))
        (Wb : bundledPhysicalGeneralFullQuerySlotTiled w F h →
            (Fin (BlockComposite.binaryBlockWidth bundleBits inputRepeat proofRepeat) → Fin 2)),
      binaryLocalDistToAccept
          (exactWeightedMixedQueryVerifier
            (bundledPhysicalGeneralSymbolQueryVerifierTiled w
              (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
              (degreeBound := degreeBound) basis hh4 hl hK inputPoint hcard hbits shiftHeight
              nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment
              constraint)
            (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
            hK hProofLen hInput hProof)
          hA () z R =
        distanceToCode
          (BlockSlot.slotCode E
            (bundledPhysicalGeneralFullFactorialSlotTiled w F h))
          (BlockSlot.slotWord Wb
            (bundledPhysicalGeneralFullFactorialSlotTiled w F h)) ∧
      binaryLocalDistToAccept
          (exactWeightedMixedQueryVerifier
            (bundledPhysicalGeneralBalancedSymbolQueryVerifierTiled w L
              (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
              (degreeBound := degreeBound) basis hh4 hl hK inputPoint hcard hbits shiftHeight
              nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment
              constraint)
            (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
            hK hProofLen hInput hProof)
          hA () z R =
        distanceToCode
          (BlockSlot.slotCode E
            (bundledPhysicalGeneralFullBalancedSlotTiled w L F h))
          (BlockSlot.slotWord Wb
            (bundledPhysicalGeneralFullBalancedSlotTiled w L F h)) := by
  classical
  refine ⟨BlockComposite.blockSet hK hProofLen hA hInput hProof hbits
      (bundledPhysicalGeneralFullQueryPositionTiled w hK direction pivot nodes inputPoint R)
      (bundledPhysicalGeneralFullAcceptsTiled w basis hh4 hl hK inputPoint hbits shiftHeight
        assignmentDegree constraintDegree degreeBound nodes direction pivot nextLayer edgeFlag
        edgeNudge edgeRule₀ edgeRule₁ R),
    BlockComposite.observedBlock hK hProofLen
      (bundledPhysicalGeneralFullQueryPositionTiled w hK direction pivot nodes inputPoint R)
      inputRepeat proofRepeat z, ?_, ?_⟩
  · exact BlockComposite.binaryLocalDistToAccept_eq_distanceToCode_slotCode hbits hA hK hProofLen
      hInput hProof
      (bundledPhysicalGeneralFullQueryVerifierTiled w
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 hl hK inputPoint hcard hbits shiftHeight nodes
        direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint)
      (bundledPhysicalGeneralFullQueryPositionTiled w hK direction pivot nodes inputPoint R)
      (bundledPhysicalGeneralFullAcceptsTiled w basis hh4 hl hK inputPoint hbits shiftHeight
        assignmentDegree constraintDegree degreeBound nodes direction pivot nextLayer edgeFlag
        edgeNudge edgeRule₀ edgeRule₁ R)
      (bundledPhysicalGeneralFullFactorialSlotTiled w F h) R
      (fun _ => rfl) (fun _ => Iff.rfl) z
  · exact BlockComposite.binaryLocalDistToAccept_eq_distanceToCode_slotCode hbits hA hK hProofLen
      hInput hProof
      (bundledPhysicalGeneralFullBalancedQueryVerifierTiled w L
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) basis hh4 hl hK inputPoint hcard hbits shiftHeight nodes
        direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint)
      (bundledPhysicalGeneralFullQueryPositionTiled w hK direction pivot nodes inputPoint R)
      (bundledPhysicalGeneralFullAcceptsTiled w basis hh4 hl hK inputPoint hbits shiftHeight
        assignmentDegree constraintDegree degreeBound nodes direction pivot nextLayer edgeFlag
        edgeNudge edgeRule₀ edgeRule₁ R)
      (bundledPhysicalGeneralFullBalancedSlotTiled w L F h) R
      (fun _ => rfl) (fun _ => Iff.rfl) z

/-! ### 2. The quantitative comparison of the two slot maps -/

/-- For any block sets `E` and block word `Wb` on the fixed-width slots, the slotwise distance
under the factorial-arity slot map minus `1 / L` is at most the one under the balanced slot map.
This is `blockwise_factorial_sub_le_balanced`, applied with the enumeration of the slots and the
facts `0 < N = M` and `N · (M!/N) = M!`. -/
theorem bundledPhysicalGeneralFullBalanced_blockwise_sub_leTiled (w L : ℕ) (hL : 0 < L)
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {h Cw : ℕ}
    [DecidableEq (bundledPhysicalGeneralFullQuerySlotTiled w F h)]
    {Λ : Type*}
    (E : Λ → bundledPhysicalGeneralFullQuerySlotTiled w F h →
      Finset (Fin Cw → Fin 2))
    (Wb : bundledPhysicalGeneralFullQuerySlotTiled w F h →
      (Fin Cw → Fin 2))
    (hCw : 0 < Cw) :
    distanceToCode
        (BlockSlot.slotCode E
          (bundledPhysicalGeneralFullFactorialSlotTiled w F h))
        (BlockSlot.slotWord Wb
          (bundledPhysicalGeneralFullFactorialSlotTiled w F h)) -
      1 / (L : ℝ) ≤
    distanceToCode
        (BlockSlot.slotCode E
          (bundledPhysicalGeneralFullBalancedSlotTiled w L F h))
        (BlockSlot.slotWord Wb
          (bundledPhysicalGeneralFullBalancedSlotTiled w L F h)) := by
  classical
  have hpos := bundledPhysicalGeneralFullQuerySlotTiled_card_pos w F h
  have hle : Nat.card (bundledPhysicalGeneralFullQuerySlotTiled w F h) ≤
      bundledPhysicalGeneralFullQueryCountTiled w F h :=
    le_of_eq (bundledPhysicalGeneralFullQuerySlotTiled_card w F h)
  exact blockwise_factorial_sub_le_balanced E Wb
    (bundledPhysicalGeneralFullQuerySlotTiled_equivFin w F h)
    (Nat.card_eq_fintype_card (α :=
      bundledPhysicalGeneralFullQuerySlotTiled w F h)).symm
    hpos hCw (lt_of_lt_of_le hpos hle) hL hle
    (bundledPhysicalGeneralFullQuerySlotTiled_repeat_spec w F h)

/-! ### 3. The pointwise `1 / L` transfer -/

set_option maxHeartbeats 1600000 in
/-- **The `1 / L` loss, pointwise at each random string.**

For `0 < L`, the local distance to acceptance of the fixed-width balanced weighted-binary verifier
at `z`, `R` is at least that of the factorial-arity verifier minus `1 / L`. -/
theorem bundledPhysicalGeneralFullBalanced_binaryLocalDistToAccept_sub_leTiled (w L : ℕ)
    (hL : 0 < L)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {f K l n h bundleBits assignmentDegree constraintDegree degreeBound
      inputRepeat proofRepeat : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hl : 0 < l)
    (hK : 0 < K)
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (hcard : Fintype.card (bundledProofAlphabet F l (n + 1)) ≤ 2 ^ bundleBits)
    (hbits : 2 ≤ 2 ^ bundleBits)
    (hA : 0 < bundleBits)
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
          (bundledPhysicalGeneralSymbolQueryVerifierTiled w
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
            (degreeBound := degreeBound) basis hh4 hl hK inputPoint hcard hbits shiftHeight
            nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment
            constraint)
          (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          hK hProofLen hInput hProof)
        hA () z R - 1 / (L : ℝ) ≤
      binaryLocalDistToAccept
        (exactWeightedMixedQueryVerifier
          (bundledPhysicalGeneralBalancedSymbolQueryVerifierTiled w L
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
            (degreeBound := degreeBound) basis hh4 hl hK inputPoint hcard hbits shiftHeight
            nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment
            constraint)
          (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
          hK hProofLen hInput hProof)
        hA () z R := by
  classical
  let : DecidableEq (bundledPhysicalGeneralFullQuerySlotTiled w F h) :=
    Classical.decEq _
  obtain ⟨E, Wb, hfacEq, hbalEq⟩ :=
    bundledPhysicalGeneralFull_binaryLocalDistToAccept_blockwiseTiled w L
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
      basis hh4 hl hK inputPoint hcard hbits hA hProofLen hInput hProof shiftHeight nodes
      direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint z R
  rw [hfacEq, hbalEq]
  exact bundledPhysicalGeneralFullBalanced_blockwise_sub_leTiled w L hL E Wb
    (Nat.mul_pos (by omega) (by omega))

/-! ### 4. Averaging the pointwise `1 / L` loss -/

/-- If `u x - c ≤ v x` for every `x`, then `avg u - c ≤ avg v`.  The same statement as
`PCP.BGHSV04.avg_sub_const_le_avg_of_sub_le`. -/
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

For `0 < L`: if the average over random strings of the local distance of the fixed-width
factorial-arity general-`m` weighted-binary verifier is at least `threshold`, then the
corresponding average for the balanced verifier is at least `threshold - 1 / L`.  The threshold
is arbitrary. -/
theorem generalBalancedTiled_avg_sub_le_of_avg_le (w L : ℕ) (hL : 0 < L)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {f K l n h bundleBits assignmentDegree constraintDegree degreeBound
      inputRepeat proofRepeat : ℕ}
    {threshold : ℝ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hl : 0 < l)
    (hK : 0 < K)
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (hcard : Fintype.card (bundledProofAlphabet F l (n + 1)) ≤ 2 ^ bundleBits)
    (hbits : 2 ≤ 2 ^ bundleBits)
    (hA : 0 < bundleBits)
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
            (bundledPhysicalGeneralSymbolQueryVerifierTiled w
              (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
              (degreeBound := degreeBound) basis hh4 hl hK inputPoint hcard hbits shiftHeight
              nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment
              constraint)
            (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
            hK hProofLen hInput hProof)
          hA () z R)) :
    threshold - 1 / (L : ℝ) ≤
      Probability.avg (fun R : GeneralTestRandom F Y l n h pivot =>
        binaryLocalDistToAccept
          (exactWeightedMixedQueryVerifier
            (bundledPhysicalGeneralBalancedSymbolQueryVerifierTiled w L
              (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
              (degreeBound := degreeBound) basis hh4 hl hK inputPoint hcard hbits shiftHeight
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
      bundledPhysicalGeneralFullBalanced_binaryLocalDistToAccept_sub_leTiled w L hL
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound) (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)
        basis hh4 hl hK inputPoint hcard hbits hA hProofLen hInput hProof shiftHeight nodes
        direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint z R)
  exact (sub_le_sub_right hfac (1 / (L : ℝ))).trans hstep

end

end
end PCP.BGHSV04
