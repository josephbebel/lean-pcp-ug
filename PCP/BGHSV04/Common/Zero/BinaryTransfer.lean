import PCP.BGHSV04.Common.CaseSplit
import PCP.BGHSV04.Common.WeightedFullWord
import PCP.BGHSV04.Robustness.TailDistance
import PCP.BGHSV04.Common.LayerAverage
import PCP.BGHSV04.Common.Zero.FieldTransport

/-!
# Binary transfer of the zero-propagation distance

This file transfers the zero-propagation distance of one random line from field symbols to binary
answer symbols (`zeroPropagationMass_le_carrier_mul_shortDistance_of_valid`), for the zero
alternative of Lemma 8.8 of Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan (*Robust PCPs of Proximity*).
If the binary word decodes to the field view on the algebraic slot, the unnormalized
zero-propagation distance is at most the unnormalized distance of the binary word from the words
`shortQueryAccepts` accepts. The average over random lines is taken in
`commonTwoIndex_zeroAlternative_weightedDistance_lower_refactored`.
-/

namespace PCP.BGHSV04
section

open PCP.RobustLTC
open PCP.MRLowDegree
open PCP.BGHSV04.TwoIndex
open PCP.BGHSV04.TwoIndex.StraightLineBridge
open PCP.BGHSV04.TwoIndex.FanoutCircuit
open PCP.BGHSV04.TwoIndex.FanoutPadding
open PCP.BGHSV04.TwoIndex.FanoutRoute

noncomputable section

set_option maxHeartbeats 7000000 in
/-- If `localWord` decodes to `fieldView` on every algebraic query, then
`|Z| · dist(zero-propagation part of fieldView, zero-propagation code)` is at most
`|algebraic slot ⊕ proximity slot| · dist(localWord, words accepted by shortQueryAccepts)`, where
`Z` is the zero-propagation query index. -/
theorem zeroPropagationMass_le_carrier_mul_shortDistance_of_valid
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {l H K f answerBits : ℕ} {assignmentDegree constraintDegree degreeBound : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (hbits : 2 ≤ 2 ^ answerBits)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin 1 → F)) → F → F → F → F)
    (hl : 0 < l)
    (nodes : Fin H → F)
    (r : AlgebraicTestRandom F Y l 0 H pivot)
    [DecidableEq (algebraicQuerySlot F l 0 H)]
    [Fintype (proximityQuerySlot direction pivot r.lowLine assignmentPoint)]
    [DecidableEq (proximityQuerySlot direction pivot r.lowLine assignmentPoint)]
    (fieldView : algebraicQuerySlot F l 0 H → F)
    (localWord : (algebraicQuerySlot F l 0 H ⊕
        proximityQuerySlot direction pivot r.lowLine assignmentPoint) →
      Fin (2 ^ answerBits))
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (hdecode : ∀ q, fieldSymbolDecode (F := F) (localWord (Sum.inl q)) =
      some (fieldView q)) :
    (Fintype.card (zeroPropagationQueryIndex F H) : ℝ) *
        distanceToCode
          {view : zeroPropagationQueryIndex F H → F |
            algebraicZeroPropagationAccepts constraintDegree nodes view}
          (fun q => fieldView (Sum.inr (Sum.inr (Sum.inl q)))) ≤
      (Fintype.card (algebraicQuerySlot F l 0 H ⊕
          proximityQuerySlot direction pivot r.lowLine assignmentPoint) : ℝ) *
        distanceToCode
          {view : (algebraicQuerySlot F l 0 H ⊕
              proximityQuerySlot direction pivot r.lowLine assignmentPoint) →
              Fin (2 ^ answerBits) |
            shortQueryAccepts basis hh4 assignmentPoint hbits assignmentDegree
              constraintDegree degreeBound nodes direction pivot edgeRule₀ edgeRule₁ r view}
          localWord := by
  let : Fintype (algebraicQuerySlot F l 0 H ⊕
      proximityQuerySlot direction pivot r.lowLine assignmentPoint) := inferInstance
  let : DecidableEq (algebraicQuerySlot F l 0 H ⊕
      proximityQuerySlot direction pivot r.lowLine assignmentPoint) := inferInstance
  let : Nonempty (algebraicQuerySlot F l 0 H) :=
    ⟨Sum.inl (Sum.inl (⟨0, hl⟩, 0))⟩
  let : Nonempty (proximityQuerySlot direction pivot r.lowLine assignmentPoint) :=
    ⟨Sum.inl 0⟩
  let : Nonempty (lowDegreeQuerySlot F l 1) :=
    ⟨Sum.inl (⟨0, hl⟩, 0)⟩
  let : Nonempty (edgeQuerySlot F l) := ⟨(⟨0, hl⟩, 0, 0)⟩
  let : Nonempty (zeroPropagationQueryIndex F H) := ⟨Sum.inl (0, 0)⟩
  let : Nonempty (identityQuerySlot F l) := ⟨(⟨0, hl⟩, 0, 0)⟩
  let : Nonempty (edgeQuerySlot F l ⊕ zeroPropagationQueryIndex F H ⊕
      identityQuerySlot F l) := ⟨Sum.inl (⟨0, hl⟩, 0, 0)⟩
  have haccepted : ∃ localView :
      (algebraicQuerySlot F l 0 H ⊕
        proximityQuerySlot direction pivot r.lowLine assignmentPoint) →
        Fin (2 ^ answerBits),
      shortQueryAccepts basis hh4 assignmentPoint hbits assignmentDegree constraintDegree
        degreeBound nodes direction pivot edgeRule₀ edgeRule₁ r localView := by
    rcases shortQueryAccepts_nonempty basis hh4 assignmentPoint hbits assignmentDegree
        constraintDegree degreeBound nodes direction pivot edgeRule₀ edgeRule₁ r hcard with
      ⟨localView, hlocal, _⟩
    exact ⟨localView, hlocal⟩
  have hfieldCode :
      ({view : algebraicQuerySlot F l 0 H → F |
        algebraicTestFieldAccepts pivot assignmentDegree constraintDegree nodes
          edgeRule₀ edgeRule₁ r view}).Nonempty := by
    rcases algebraicTestFieldAccepts_nonempty pivot assignmentDegree constraintDegree
        nodes edgeRule₀ edgeRule₁ r with ⟨view, hview⟩
    exact ⟨view, hview⟩
  have htailCode :
      ({view : edgeQuerySlot F l ⊕ zeroPropagationQueryIndex F H ⊕
          identityQuerySlot F l → F |
        algebraicTailAccepts pivot constraintDegree nodes edgeRule₀ edgeRule₁ r view}).Nonempty := by
    rcases algebraicTestFieldAccepts_nonempty pivot assignmentDegree constraintDegree
        nodes edgeRule₀ edgeRule₁ r with ⟨view, hview⟩
    exact ⟨fun q => view (Sum.inr q), hview.2.2⟩
  have hfieldSplit := algebraicTestFieldDistance_ge_lowDegree_add_tail
    pivot assignmentDegree constraintDegree nodes edgeRule₀ edgeRule₁ r fieldView hfieldCode
  have hfieldDecidableEq :
      (instDecidableEqSum : DecidableEq (algebraicQuerySlot F l 0 H)) =
        (inferInstance : DecidableEq (algebraicQuerySlot F l 0 H)) :=
    Subsingleton.elim _ _
  rw [hfieldDecidableEq] at hfieldSplit
  have htailSplit := algebraicTailDistance_ge_edge_add_zero_add_identity
    pivot constraintDegree nodes edgeRule₀ edgeRule₁ r
    (fun q => fieldView (Sum.inr q)) htailCode
  have hlowNonneg : 0 ≤
          (Fintype.card (lowDegreeQuerySlot F l 1) : ℝ) *
        distanceToCode
          {view : lowDegreeQuerySlot F l 1 → F |
            algebraicLowDegreeAccepts assignmentDegree constraintDegree view}
          (fun q => fieldView (Sum.inl q)) := by
    exact mul_nonneg (Nat.cast_nonneg _) (distanceToCode_nonneg _ _)
  have hedgeNonneg : 0 ≤
      (Fintype.card (edgeQuerySlot F l) : ℝ) *
        distanceToCode
          {view : edgeQuerySlot F l → F |
            algebraicEdgeAccepts pivot edgeRule₀ edgeRule₁ r view}
          (fun q => fieldView (Sum.inr (Sum.inl q))) := by
    exact mul_nonneg (Nat.cast_nonneg _) (distanceToCode_nonneg _ _)
  have hidNonneg : 0 ≤
      (Fintype.card (identityQuerySlot F l) : ℝ) *
        distanceToCode
          {view : identityQuerySlot F l → F |
            algebraicIdentityAccepts view}
          (fun q => fieldView (Sum.inr (Sum.inr (Sum.inr q)))) := by
    exact mul_nonneg (Nat.cast_nonneg _) (distanceToCode_nonneg _ _)
  have hzeroField :
      (Fintype.card (zeroPropagationQueryIndex F H) : ℝ) *
          distanceToCode
            {view : zeroPropagationQueryIndex F H → F |
              algebraicZeroPropagationAccepts constraintDegree nodes view}
            (fun q => fieldView (Sum.inr (Sum.inr (Sum.inl q)))) ≤
        (Fintype.card (algebraicQuerySlot F l 0 H) : ℝ) *
          distanceToCode
            {view : algebraicQuerySlot F l 0 H → F |
              algebraicTestFieldAccepts pivot assignmentDegree constraintDegree nodes
                edgeRule₀ edgeRule₁ r view} fieldView := by
    calc
      _ ≤
          (Fintype.card (edgeQuerySlot F l) : ℝ) *
              distanceToCode
                {view : edgeQuerySlot F l → F |
                  algebraicEdgeAccepts pivot edgeRule₀ edgeRule₁ r view}
                (fun q => fieldView (Sum.inr (Sum.inl q))) +
            (Fintype.card (zeroPropagationQueryIndex F H) : ℝ) *
              distanceToCode
                {view : zeroPropagationQueryIndex F H → F |
                  algebraicZeroPropagationAccepts constraintDegree nodes view}
                (fun q => fieldView (Sum.inr (Sum.inr (Sum.inl q)))) +
            (Fintype.card (identityQuerySlot F l) : ℝ) *
              distanceToCode
                {view : identityQuerySlot F l → F |
                  algebraicIdentityAccepts view}
                (fun q => fieldView (Sum.inr (Sum.inr (Sum.inr q)))) := by
        linarith
      _ ≤ (Fintype.card (edgeQuerySlot F l ⊕ zeroPropagationQueryIndex F H ⊕
            identityQuerySlot F l) : ℝ) *
          distanceToCode
            {view : edgeQuerySlot F l ⊕ zeroPropagationQueryIndex F H ⊕
                identityQuerySlot F l → F |
              algebraicTailAccepts pivot constraintDegree nodes edgeRule₀ edgeRule₁ r view}
            (fun q => fieldView (Sum.inr q)) := htailSplit
      _ ≤ _ := by
        have hfieldSplit' :
            (Fintype.card (lowDegreeQuerySlot F l 1) : ℝ) *
                distanceToCode
                  {view : lowDegreeQuerySlot F l 1 → F |
                    algebraicLowDegreeAccepts assignmentDegree constraintDegree view}
                  (fun q => fieldView (Sum.inl q)) +
              (Fintype.card (edgeQuerySlot F l ⊕ zeroPropagationQueryIndex F H ⊕
                identityQuerySlot F l) : ℝ) *
                distanceToCode
                  {view : edgeQuerySlot F l ⊕ zeroPropagationQueryIndex F H ⊕
                      identityQuerySlot F l → F |
                    algebraicTailAccepts pivot constraintDegree nodes edgeRule₀ edgeRule₁ r view}
                  (fun q => fieldView (Sum.inr q)) ≤
            (Fintype.card (algebraicQuerySlot F l 0 H) : ℝ) *
              distanceToCode
                {view : algebraicQuerySlot F l 0 H → F |
                  algebraicTestFieldAccepts pivot assignmentDegree constraintDegree nodes
                    edgeRule₀ edgeRule₁ r view} fieldView := by
          simpa only [Nat.zero_add] using hfieldSplit
        exact (le_add_of_nonneg_left hlowNonneg).trans hfieldSplit'
  have hshort := shortQueryDistanceToAccept_ge_weighted_fieldDistance_of_valid
    basis hh4 assignmentPoint hbits assignmentDegree constraintDegree degreeBound nodes direction
    pivot edgeRule₀ edgeRule₁ r localWord haccepted hcard fieldView hdecode
  have hfullPos : (0 : ℝ) <
      (Fintype.card (algebraicQuerySlot F l 0 H ⊕
        proximityQuerySlot direction pivot r.lowLine assignmentPoint) : ℝ) := by
    have hfullPosNat : 0 < Fintype.card (algebraicQuerySlot F l 0 H ⊕
        proximityQuerySlot direction pivot r.lowLine assignmentPoint) :=
      Fintype.card_pos
    exact_mod_cast hfullPosNat
  calc
    (Fintype.card (zeroPropagationQueryIndex F H) : ℝ) *
        distanceToCode
          {view : zeroPropagationQueryIndex F H → F |
            algebraicZeroPropagationAccepts constraintDegree nodes view}
          (fun q => fieldView (Sum.inr (Sum.inr (Sum.inl q)))) ≤
      (Fintype.card (algebraicQuerySlot F l 0 H) : ℝ) *
        distanceToCode
          {view : algebraicQuerySlot F l 0 H → F |
            algebraicTestFieldAccepts pivot assignmentDegree constraintDegree nodes
              edgeRule₀ edgeRule₁ r view} fieldView := hzeroField
    _ = (Fintype.card (algebraicQuerySlot F l 0 H ⊕
        proximityQuerySlot direction pivot r.lowLine assignmentPoint) : ℝ) *
        ((Fintype.card (algebraicQuerySlot F l 0 H) : ℝ) /
          (Fintype.card (algebraicQuerySlot F l 0 H ⊕
            proximityQuerySlot direction pivot r.lowLine assignmentPoint) : ℝ) *
          distanceToCode
            {view : algebraicQuerySlot F l 0 H → F |
              algebraicTestFieldAccepts pivot assignmentDegree constraintDegree nodes
                edgeRule₀ edgeRule₁ r view} fieldView) := by
      field_simp [ne_of_gt hfullPos]
    _ ≤ (Fintype.card (algebraicQuerySlot F l 0 H ⊕
        proximityQuerySlot direction pivot r.lowLine assignmentPoint) : ℝ) *
        distanceToCode
          {view : (algebraicQuerySlot F l 0 H ⊕
              proximityQuerySlot direction pivot r.lowLine assignmentPoint) →
              Fin (2 ^ answerBits) |
            shortQueryAccepts basis hh4 assignmentPoint hbits assignmentDegree
              constraintDegree degreeBound nodes direction pivot edgeRule₀ edgeRule₁ r view}
          localWord :=
      mul_le_mul_of_nonneg_left hshort (le_of_lt hfullPos)


end
end
end PCP.BGHSV04
