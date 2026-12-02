import PCP.BGHSV04.Binary.BareCarrier
import PCP.BGHSV04.General.Balanced.RobustnessTiled

/-!
# The `1 / L` cost of balanced repetition for the tiled dummy-free verifier

The binary general-`m` verifier of the §8.3 construction (Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan,
*Robust PCPs of Proximity*) brings its queries to a uniform arity either by factorial repetition or
by the balanced repetition with parameter `L`. This file shows that the balanced form loses at most
`1 / L` in local distance to acceptance, pointwise and on average, for the verifier that combines
two modifications:

* fixed-width input queries (`bundledPhysicalGeneralFullQuerySlotTiled`, of the same size
  `(7|F| + h) + w` on every line, `bundledPhysicalGeneralFullQuerySlotTiled_card`); and
* the dummy-free binary verifier of `PCP.BGHSV04.Binary.BareCarrier`, without the dummy-padded
  exact weighting, in which the input and proof masses `|I|/queryCount` and `|P|/queryCount` are
  complementary.

The two are independent. `BareBlock.bare_binaryLocalDistToAccept_eq_distanceToCode_slotCode`
holds for any base verifier that queries along a slot map and accepts exactly the views of one
accepting local view (hypotheses `hq`, `hacc`); the tiled verifiers satisfy both by
`rfl`/`Iff.rfl`. The quantitative step `bundledPhysicalGeneralFullBalanced_blockwise_sub_leTiled`
is stated for an arbitrary block width `Cw` and is applied at
`Cw = bundleBits + eccBlockLength bundleBits`.
-/

namespace PCP.BGHSV04
section

open PCP
open PCP.MRLowDegree
open PCP.RobustLTC

noncomputable section

/-! ### 1. The blockwise decomposition for the factorial and balanced slot maps -/

set_option maxHeartbeats 1600000 in
/-- **Blockwise decomposition of the tiled dummy-free binary verifier.**  There are block data
`E`, `Wb` on the tiled slot type such that the binary local distance to acceptance of both the
factorial and the balanced tiled verifier is the distance of the slot word `Wb` to the slot code
`E`, pulled back along the respective slot map. The data `E`, `Wb` do not depend on the slot map,
which is what the `1 / L` comparison needs.

Compare `bundledPhysicalGeneralFullBase_binaryLocalDistToAccept_blockwiseRep` (repeated input
queries) and `bundledPhysicalGeneralFull_binaryLocalDistToAccept_blockwiseTiled` (with the
`exactWeightedMixedQueryVerifier` layer). -/
theorem bundledPhysicalGeneralFullBase_binaryLocalDistToAccept_blockwiseTiled (w L : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {f K l n h bundleBits assignmentDegree constraintDegree degreeBound : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hl : 0 < l) (hK : 0 < K)
    (inputPoint : Fin K → (Fin (n + 1) → F))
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
    ∃ (E : {lv : bundledPhysicalGeneralFullQuerySlotTiled w F h → Fin (2 ^ bundleBits) //
            bundledPhysicalGeneralFullAcceptsTiled w basis hh4 hl hK inputPoint hbits shiftHeight
              assignmentDegree constraintDegree degreeBound nodes direction pivot nextLayer
              edgeFlag edgeNudge edgeRule₀ edgeRule₁ R lv} →
            bundledPhysicalGeneralFullQuerySlotTiled w F h →
            Finset (Fin (bundleBits + eccBlockLength bundleBits) → Fin 2))
        (Wb : bundledPhysicalGeneralFullQuerySlotTiled w F h →
            (Fin (bundleBits + eccBlockLength bundleBits) → Fin 2)),
      binaryLocalDistToAccept
          (bundledPhysicalGeneralSymbolQueryVerifierTiled w
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
            (degreeBound := degreeBound) basis hh4 hl hK inputPoint hcard hbits shiftHeight
            nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment
            constraint)
          hA () z R =
        distanceToCode
          (BlockSlot.slotCode E (bundledPhysicalGeneralFullFactorialSlotTiled w F h))
          (BlockSlot.slotWord Wb (bundledPhysicalGeneralFullFactorialSlotTiled w F h)) ∧
      binaryLocalDistToAccept
          (bundledPhysicalGeneralBalancedSymbolQueryVerifierTiled w L
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
            (degreeBound := degreeBound) basis hh4 hl hK inputPoint hcard hbits shiftHeight
            nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment
            constraint)
          hA () z R =
        distanceToCode
          (BlockSlot.slotCode E (bundledPhysicalGeneralFullBalancedSlotTiled w L F h))
          (BlockSlot.slotWord Wb (bundledPhysicalGeneralFullBalancedSlotTiled w L F h)) := by
  classical
  refine ⟨BareBlock.blockSet hA hbits
      (bundledPhysicalGeneralFullQueryPositionTiled w hK direction pivot nodes inputPoint R)
      (bundledPhysicalGeneralFullAcceptsTiled w basis hh4 hl hK inputPoint hbits shiftHeight
        assignmentDegree constraintDegree degreeBound nodes direction pivot nextLayer edgeFlag
        edgeNudge edgeRule₀ edgeRule₁ R),
    BareBlock.observedBlock
      (bundledPhysicalGeneralFullQueryPositionTiled w hK direction pivot nodes inputPoint R) z,
    ?_, ?_⟩
  · exact BareBlock.bare_binaryLocalDistToAccept_eq_distanceToCode_slotCode hbits hA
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
  · exact BareBlock.bare_binaryLocalDistToAccept_eq_distanceToCode_slotCode hbits hA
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

/-! ### 2. The pointwise `1 / L` comparison -/

set_option maxHeartbeats 1600000 in
/-- **The `1 / L` cost of balanced repetition, pointwise.**  On every random string `R`, the
binary local distance to acceptance of the balanced tiled dummy-free verifier is at least that of
the factorial one minus `1 / L`. -/
theorem bundledPhysicalGeneralFullBaseBalanced_binaryLocalDistToAccept_sub_leTiled (w L : ℕ)
    (hL : 0 < L)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {f K l n h bundleBits assignmentDegree constraintDegree degreeBound : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hl : 0 < l) (hK : 0 < K)
    (inputPoint : Fin K → (Fin (n + 1) → F))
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
        (bundledPhysicalGeneralSymbolQueryVerifierTiled w
          (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
          (degreeBound := degreeBound) basis hh4 hl hK inputPoint hcard hbits shiftHeight
          nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment
          constraint)
        hA () z R - 1 / (L : ℝ) ≤
      binaryLocalDistToAccept
        (bundledPhysicalGeneralBalancedSymbolQueryVerifierTiled w L
          (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
          (degreeBound := degreeBound) basis hh4 hl hK inputPoint hcard hbits shiftHeight
          nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment
          constraint)
        hA () z R := by
  classical
  let : DecidableEq (bundledPhysicalGeneralFullQuerySlotTiled w F h) := Classical.decEq _
  obtain ⟨E, Wb, hfacEq, hbalEq⟩ :=
    bundledPhysicalGeneralFullBase_binaryLocalDistToAccept_blockwiseTiled w L
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound)
      basis hh4 hl hK inputPoint hcard hbits hA shiftHeight nodes
      direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint z R
  rw [hfacEq, hbalEq]
  exact bundledPhysicalGeneralFullBalanced_blockwise_sub_leTiled w L hL E Wb (by omega)

/-! ### 3. Averaging the pointwise `1 / L` loss -/

set_option maxHeartbeats 1600000 in
/-- **The `1 / L` cost of balanced repetition, on average.**  If the average over random strings
of the factorial tiled dummy-free binary local distance is at least `threshold`, then the average of
the balanced one is at least `threshold - 1 / L`. -/
theorem generalBaseBalancedTiled_avg_sub_le_of_avg_le (w L : ℕ) (hL : 0 < L)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {f K l n h bundleBits assignmentDegree constraintDegree degreeBound : ℕ}
    {threshold : ℝ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hl : 0 < l) (hK : 0 < K)
    (inputPoint : Fin K → (Fin (n + 1) → F))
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
          (bundledPhysicalGeneralSymbolQueryVerifierTiled w
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
            (degreeBound := degreeBound) basis hh4 hl hK inputPoint hcard hbits shiftHeight
            nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment
            constraint)
          hA () z R)) :
    threshold - 1 / (L : ℝ) ≤
      Probability.avg (fun R : GeneralTestRandom F Y l n h pivot =>
        binaryLocalDistToAccept
          (bundledPhysicalGeneralBalancedSymbolQueryVerifierTiled w L
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
            (degreeBound := degreeBound) basis hh4 hl hK inputPoint hcard hbits shiftHeight
            nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment
            constraint)
          hA () z R) := by
  classical
  let := hne
  have hstep := avg_sub_const_le_avg_of_sub_le_general
    (c := 1 / (L : ℝ))
    (fun R : GeneralTestRandom F Y l n h pivot =>
      bundledPhysicalGeneralFullBaseBalanced_binaryLocalDistToAccept_sub_leTiled w L hL
        (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
        (degreeBound := degreeBound)
        basis hh4 hl hK inputPoint hcard hbits hA shiftHeight nodes
        direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint z R)
  exact (sub_le_sub_right hfac (1 / (L : ℝ))).trans hstep

end

end
end PCP.BGHSV04
