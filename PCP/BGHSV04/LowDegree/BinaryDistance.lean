import PCP.BGHSV04.LowDegree.TransferScaling
import PCP.BGHSV04.Verifier.LocalDistance

/-!
# From the field-valued low-degree distance to the binary local distance

For the ambient-dimension-one verifier of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan, *Robust
PCPs of Proximity*, this file bounds the distance of the low-degree part of the field-valued local
view by the distance of the binary local word
(`lowDegreeMass_le_carrier_mul_shortDistance_of_valid`).
The only assumption about the local word is that its algebraic symbols decode to the field view
(`hdecode`); the equations for the canonical proof positions are not needed here.
-/

namespace PCP.BGHSV04
section

open PCP.RobustLTC

noncomputable section

set_option maxHeartbeats 5000000 in
/-- If every algebraic symbol of the binary local word decodes to the corresponding entry of
`fieldView`, then `|lowDegreeQuerySlot F l 1|` times the distance of the low-degree part of
`fieldView` from `algebraicLowDegreeAccepts` is at most `|algebraicQuerySlot F l 0 H| + 2|F|` times
the distance of the local word from the accepting set `shortQueryAccepts`. -/
theorem lowDegreeMass_le_carrier_mul_shortDistance_of_valid
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {l H K f answerBits : ℕ} {assignmentDegree constraintDegree degreeBound : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (hinj : Function.Injective assignmentPoint)
    (hbits : 2 ≤ 2 ^ answerBits)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin 1 → F)) → F → F → F → F)
    (hl : 0 < l)
    (nodes : Fin H → F)
    (r : AlgebraicTestRandom F Y l 0 H pivot)
    (fieldView : algebraicQuerySlot F l 0 H → F)
    (localWord : (algebraicQuerySlot F l 0 H ⊕
        proximityQuerySlot (F := F) (Y := Y) (K := K)
          direction pivot r.lowLine assignmentPoint) →
      Fin (2 ^ answerBits))
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (hdecode : ∀ q, fieldSymbolDecode (F := F) (localWord (Sum.inl q)) =
      some (fieldView q))
    [Fintype (proximityQuerySlot direction pivot r.lowLine assignmentPoint)]
    [instCarrierDecidableEq : DecidableEq (algebraicQuerySlot F l 0 H ⊕
      proximityQuerySlot (F := F) (Y := Y) (K := K)
        direction pivot r.lowLine assignmentPoint)]
    [DecidableEq (proximityQuerySlot direction pivot r.lowLine assignmentPoint)]
    [Nonempty (algebraicQuerySlot F l 0 H)]
    [Nonempty (proximityQuerySlot direction pivot r.lowLine assignmentPoint)] :
    (Fintype.card (lowDegreeQuerySlot F l 1) : ℝ) *
        distanceToCode
          {view : lowDegreeQuerySlot F l 1 → F |
            algebraicLowDegreeAccepts assignmentDegree constraintDegree view}
          (fun q => fieldView (Sum.inl q)) ≤
      ((Fintype.card (algebraicQuerySlot F l 0 H) + 2 * Fintype.card F : ℕ) : ℝ) *
        distanceToCode
          {view : (algebraicQuerySlot F l 0 H ⊕
              proximityQuerySlot (F := F) (Y := Y) (K := K)
                direction pivot r.lowLine assignmentPoint) →
              Fin (2 ^ answerBits) |
            shortQueryAccepts (Y := Y) (K := K) (l := l) (n := 0) (H := H)
              basis hh4 assignmentPoint hbits assignmentDegree constraintDegree
              degreeBound nodes direction pivot edgeRule₀ edgeRule₁ r view}
          localWord := by
  let : DecidableEq (algebraicQuerySlot F l 0 H) := instDecidableEqSum
  let : DecidableEq (edgeQuerySlot F l ⊕ zeroPropagationQueryIndex F H ⊕
      identityQuerySlot F l) := instDecidableEqSum
  let : Nonempty (lowDegreeQuerySlot F l 1) := by
    exact ⟨Sum.inl (⟨⟨0, hl⟩, 0⟩)⟩
  let : Nonempty (edgeQuerySlot F l ⊕ zeroPropagationQueryIndex F H ⊕
      identityQuerySlot F l) := by
    exact ⟨Sum.inl (⟨⟨0, hl⟩, ⟨0, 0⟩⟩)⟩
  have haccepted : ∃ localView :
      (algebraicQuerySlot F l 0 H ⊕
        proximityQuerySlot (F := F) (Y := Y) (K := K)
          direction pivot r.lowLine assignmentPoint) →
        Fin (2 ^ answerBits),
      shortQueryAccepts basis hh4 assignmentPoint hbits assignmentDegree constraintDegree
        degreeBound nodes direction pivot edgeRule₀ edgeRule₁ r localView := by
    rcases shortQueryAccepts_nonempty basis hh4 assignmentPoint hbits assignmentDegree
        constraintDegree degreeBound nodes direction pivot edgeRule₀ edgeRule₁ r hcard with
      ⟨localView, hlocal, _⟩
    exact ⟨localView, hlocal⟩
  have hfieldCode :
      ({view : algebraicQuerySlot F l 0 H → F |
        algebraicTestFieldAccepts pivot assignmentDegree constraintDegree
          nodes edgeRule₀ edgeRule₁ r view}).Nonempty := by
    rcases algebraicTestFieldAccepts_nonempty pivot assignmentDegree constraintDegree
        nodes edgeRule₀ edgeRule₁ r with ⟨view, hview⟩
    exact ⟨view, hview⟩
  have hsplit := algebraicTestFieldDistance_ge_lowDegree_add_tail
    pivot assignmentDegree constraintDegree nodes edgeRule₀ edgeRule₁ r fieldView hfieldCode
  have htail : 0 ≤
      (Fintype.card (edgeQuerySlot F l ⊕ zeroPropagationQueryIndex F H ⊕
        identityQuerySlot F l) : ℝ) *
        distanceToCode
          {view : edgeQuerySlot F l ⊕ zeroPropagationQueryIndex F H ⊕
              identityQuerySlot F l → F |
            algebraicTailAccepts pivot constraintDegree nodes edgeRule₀ edgeRule₁ r view}
          (fun q => fieldView (Sum.inr q)) := by
    exact mul_nonneg (Nat.cast_nonneg _) (distanceToCode_nonneg _ _)
  have hfield := (le_add_of_nonneg_right htail).trans hsplit
  have hbinary := shortQueryDistanceToAccept_ge_weighted_fieldDistance_of_valid
    basis hh4 assignmentPoint hbits assignmentDegree constraintDegree degreeBound nodes direction pivot
      edgeRule₀ edgeRule₁ r localWord haccepted hcard fieldView hdecode
  have hcarrierDecidableEq_eq :
      (instDecidableEqSum : DecidableEq
        (algebraicQuerySlot F l 0 H ⊕
          proximityQuerySlot (F := F) (Y := Y) (K := K)
            direction pivot r.lowLine assignmentPoint)) =
        instCarrierDecidableEq :=
    Subsingleton.elim _ _
  have hbinary' :
      (Fintype.card (algebraicQuerySlot F l 0 H) : ℝ) /
          (Fintype.card (algebraicQuerySlot F l 0 H ⊕
            proximityQuerySlot (F := F) (Y := Y) (K := K)
              direction pivot r.lowLine assignmentPoint) : ℝ) *
        distanceToCode
          {view : algebraicQuerySlot F l 0 H → F |
            algebraicTestFieldAccepts pivot assignmentDegree constraintDegree nodes
              edgeRule₀ edgeRule₁ r view}
          fieldView ≤
      distanceToCode
        ({view : algebraicQuerySlot F l 0 H ⊕
            proximityQuerySlot (F := F) (Y := Y) (K := K)
              direction pivot r.lowLine assignmentPoint →
          Fin (2 ^ answerBits) |
          shortQueryAccepts (Y := Y) (K := K) (l := l) (n := 0) (H := H)
            basis hh4 assignmentPoint hbits assignmentDegree constraintDegree
            degreeBound nodes direction pivot edgeRule₀ edgeRule₁ r view})
        localWord := by
    rw [← hcarrierDecidableEq_eq]
    exact hbinary
  have hcardTnat := shortQuerySlotOfRandom_card_le assignmentPoint hinj
    direction pivot r
  have hcardT :
      (Fintype.card (algebraicQuerySlot F l 0 H ⊕
        proximityQuerySlot (F := F) (Y := Y) (K := K)
          direction pivot r.lowLine assignmentPoint) : ℝ) ≤
        (Fintype.card (algebraicQuerySlot F l 0 H) : ℝ) + 2 * (Fintype.card F : ℝ) := by
    have hcardTnat' :
        Nat.card (algebraicQuerySlot F l 0 H ⊕
          proximityQuerySlot (F := F) (Y := Y) (K := K)
            direction pivot r.lowLine assignmentPoint) ≤
          Fintype.card (algebraicQuerySlot F l 0 H) + 2 * Fintype.card F := by
      simpa only [shortQuerySlotOfRandom, shortQuerySlot] using hcardTnat
    have hcardTnat'' :
        Fintype.card (algebraicQuerySlot F l 0 H ⊕
          proximityQuerySlot (F := F) (Y := Y) (K := K)
            direction pivot r.lowLine assignmentPoint) ≤
          Fintype.card (algebraicQuerySlot F l 0 H) + 2 * Fintype.card F := by
      simpa only [Nat.card_eq_fintype_card] using hcardTnat'
    exact_mod_cast hcardTnat''
  have hTpos :
      (0 : ℝ) <
        (Fintype.card (algebraicQuerySlot F l 0 H ⊕
          proximityQuerySlot (F := F) (Y := Y) (K := K)
            direction pivot r.lowLine assignmentPoint) : ℝ) := by
    exact_mod_cast (Fintype.card_pos :
      0 < Fintype.card (algebraicQuerySlot F l 0 H ⊕
        proximityQuerySlot (F := F) (Y := Y) (K := K)
          direction pivot r.lowLine assignmentPoint))
  have hbound := lowDegreeMass_le_carrier_mul_shortDistance
    (lowCard := Fintype.card (lowDegreeQuerySlot F l 1))
    (algebraicCard := Fintype.card (algebraicQuerySlot F l 0 H))
    (localCard := Fintype.card
      (algebraicQuerySlot F l 0 H ⊕
        proximityQuerySlot (F := F) (Y := Y) (K := K)
          direction pivot r.lowLine assignmentPoint))
      (carrierBound := Fintype.card (algebraicQuerySlot F l 0 H) + 2 * Fintype.card F)
    hfield hbinary' hTpos hcardT (distanceToCode_nonneg _ _)
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hbound

end

end
end PCP.BGHSV04
