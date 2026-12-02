import PCP.BGHSV04.Common.Identity.Alternative
import PCP.BGHSV04.Verifier.LocalDistance

/-!
# Binary transfer of the identity-test distance

This file transfers the identity-test distance of the terminal Claim 8.2 case (Ben-Sasson–
Goldreich–Harsha–Sudan–Vadhan, *Robust PCPs of Proximity*) from field symbols to binary answer
symbols, for one random line (`identityAlternative_valid_shortQueryDistance_ge`). The identity-test
distance is bounded by the distance of the whole algebraic field view, and that in turn by the
distance of the binary short-query word, using that the word decodes back to the field view on
the algebraic slot. The average over lines is taken in
`commonTwoIndex_terminalAlternative_weightedDistance_lower`.
-/

namespace PCP.BGHSV04
section

open PCP.RobustLTC

noncomputable section

set_option maxHeartbeats 5000000 in
/-- If the proof word encodes the bundled field oracle of `assignment` and `constraint`, then for
every random line `r`, `|identity slot| · dist(identity view, identity code)` is at most
`(|A| + 2|F|) · dist(short-query word, words accepted by shortQueryAccepts)`, where `A` is the
algebraic query slot. -/
theorem identityAlternative_valid_shortQueryDistance_ge
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] [Nonempty Y]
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
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (nodes : Fin H → F)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin 1 → F) → (Fin 1 → F))
    (r : AlgebraicTestRandom F Y l 0 H pivot)
    (input : Fin K → Fin (2 ^ answerBits))
    (proofLocal : Fin (proofOracleLength F l 1) → Fin (2 ^ answerBits))
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (hencode : ∀ x s,
      fieldSymbolEncode hcard (bundledFieldOracle assignment constraint x s) =
        proofLocal (proofOraclePosition x s))
    [Fintype (proximityQuerySlot direction pivot r.lowLine assignmentPoint)]
    [DecidableEq (proximityQuerySlot direction pivot r.lowLine assignmentPoint)]
    [DecidableEq (algebraicQuerySlot F l 0 H)]
    [Nonempty (algebraicQuerySlot F l 0 H)]
    [Nonempty (proximityQuerySlot direction pivot r.lowLine assignmentPoint)] :
    (Fintype.card (identityQuerySlot F l) : ℝ) *
        distanceToCode
          {view : identityQuerySlot F l → F | algebraicIdentityAccepts view}
          (fun q => algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
            gamma₀ gamma₁ r (Sum.inr (Sum.inr (Sum.inr q)))) ≤
      ((Fintype.card (algebraicQuerySlot F l 0 H) + 2 * Fintype.card F : ℕ) : ℝ) *
        distanceToCode
          {view : (algebraicQuerySlot F l 0 H ⊕
              proximityQuerySlot direction pivot r.lowLine assignmentPoint) →
              Fin (2 ^ answerBits) |
            shortQueryAccepts basis hh4 assignmentPoint hbits assignmentDegree constraintDegree
              degreeBound nodes direction pivot edgeRule₀ edgeRule₁ r view}
          (fun q => combineProof input proofLocal
            (Fin.cast (by simp)
              (shortQueryPositionOfRandom (F := F) (Y := Y) (K := K)
                (l := l) (n := 0) (H := H) hl assignmentPoint direction pivot nodes nextLayer
                gamma₀ gamma₁ r q))) := by
  classical
  let fieldView : algebraicQuerySlot F l 0 H → F := fun q =>
    algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
      gamma₀ gamma₁ r q
  let localWord : shortQuerySlotOfRandom assignmentPoint direction pivot r →
      Fin (2 ^ answerBits) := fun q =>
    combineProof input proofLocal
      (Fin.cast (by simp)
        (shortQueryPositionOfRandom (F := F) (Y := Y) (K := K)
          (l := l) (n := 0) (H := H) hl assignmentPoint direction pivot nodes nextLayer
          gamma₀ gamma₁ r q))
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
  have hdecode : ∀ q, fieldSymbolDecode (F := F) (localWord (Sum.inl q)) =
      some (fieldView q) := by
    intro q
    have hcanonical := shortQueryCanonicalReadback_algebraic_of_unbundled
      hcard hl assignmentPoint direction pivot nodes nextLayer gamma₀ gamma₁
      assignment constraint input proofLocal hencode r q
    simpa [localWord, fieldView, combineProof, shortQueryPositionOfRandom] using hcanonical
  have hshort := shortQueryDistanceToAccept_ge_weighted_fieldDistance_of_valid
    basis hh4 assignmentPoint hbits assignmentDegree constraintDegree degreeBound nodes direction pivot
      edgeRule₀ edgeRule₁ r localWord haccepted hcard fieldView hdecode
  have hfieldCode :
      ({view : algebraicQuerySlot F l 0 H → F |
        algebraicTestFieldAccepts pivot assignmentDegree constraintDegree nodes edgeRule₀ edgeRule₁ r view}).Nonempty := by
    rcases algebraicTestFieldAccepts_nonempty pivot assignmentDegree constraintDegree nodes
        edgeRule₀ edgeRule₁ r with ⟨view, hview⟩
    exact ⟨view, hview⟩
  have hfield := algebraicTestFieldDistance_ge_identityTail
    hl pivot assignmentDegree constraintDegree nodes edgeRule₀ edgeRule₁ r fieldView hfieldCode
  have hIfield :
      (Fintype.card (identityQuerySlot F l) : ℝ) *
          distanceToCode
            {view : identityQuerySlot F l → F | algebraicIdentityAccepts view}
            (fun q => fieldView (Sum.inr (Sum.inr (Sum.inr q)))) ≤
        (Fintype.card (algebraicQuerySlot F l 0 H) : ℝ) *
          distanceToCode
            {view : algebraicQuerySlot F l 0 H → F |
              algebraicTestFieldAccepts pivot assignmentDegree constraintDegree nodes edgeRule₀ edgeRule₁ r view}
            fieldView := by
    simpa only [fieldView] using hfield
  let : Fintype (algebraicQuerySlot F l 0 H ⊕
      proximityQuerySlot direction pivot r.lowLine assignmentPoint) := inferInstance
  let : DecidableEq (algebraicQuerySlot F l 0 H ⊕
      proximityQuerySlot direction pivot r.lowLine assignmentPoint) := inferInstance
  have hTpos :
      (0 : ℝ) < (Fintype.card (algebraicQuerySlot F l 0 H ⊕
        proximityQuerySlot direction pivot r.lowLine assignmentPoint) : ℝ) := by
    exact_mod_cast (Fintype.card_pos :
      0 < Fintype.card (algebraicQuerySlot F l 0 H ⊕
        proximityQuerySlot direction pivot r.lowLine assignmentPoint))
  have hTle :
      (Fintype.card (algebraicQuerySlot F l 0 H ⊕
        proximityQuerySlot direction pivot r.lowLine assignmentPoint) : ℝ) ≤
        (Fintype.card (algebraicQuerySlot F l 0 H) : ℝ) + 2 * (Fintype.card F : ℝ) := by
    have hTleNat :
        Nat.card (algebraicQuerySlot F l 0 H ⊕
          proximityQuerySlot direction pivot r.lowLine assignmentPoint) ≤
          Fintype.card (algebraicQuerySlot F l 0 H) + 2 * Fintype.card F := by
      change Nat.card (shortQuerySlotOfRandom assignmentPoint direction pivot r) ≤ _
      exact
        (shortQuerySlotOfRandom_card_le assignmentPoint hinj direction pivot r)
    have hTleNatR :
        (Nat.card (algebraicQuerySlot F l 0 H ⊕
          proximityQuerySlot direction pivot r.lowLine assignmentPoint) : ℝ) ≤
          (Fintype.card (algebraicQuerySlot F l 0 H) : ℝ) + 2 * (Fintype.card F : ℝ) := by
      exact_mod_cast hTleNat
    simpa only [Nat.card_eq_fintype_card] using hTleNatR
  have hfieldToLocal :
      (Fintype.card (identityQuerySlot F l) : ℝ) /
          (Fintype.card (algebraicQuerySlot F l 0 H ⊕
            proximityQuerySlot direction pivot r.lowLine assignmentPoint) : ℝ) *
          distanceToCode
            {view : identityQuerySlot F l → F | algebraicIdentityAccepts view}
            (fun q => fieldView (Sum.inr (Sum.inr (Sum.inr q)))) ≤
        distanceToCode
          {view : (algebraicQuerySlot F l 0 H ⊕
              proximityQuerySlot direction pivot r.lowLine assignmentPoint) →
              Fin (2 ^ answerBits) |
            shortQueryAccepts basis hh4 assignmentPoint hbits assignmentDegree constraintDegree
              degreeBound nodes direction pivot edgeRule₀ edgeRule₁ r view}
          localWord := by
    calc
      _ = (1 / (Fintype.card (algebraicQuerySlot F l 0 H ⊕
          proximityQuerySlot direction pivot r.lowLine assignmentPoint) : ℝ)) *
          ((Fintype.card (identityQuerySlot F l) : ℝ) *
            distanceToCode
              {view : identityQuerySlot F l → F | algebraicIdentityAccepts view}
              (fun q => fieldView (Sum.inr (Sum.inr (Sum.inr q))))) := by ring
      _ ≤ (1 / (Fintype.card (algebraicQuerySlot F l 0 H ⊕
          proximityQuerySlot direction pivot r.lowLine assignmentPoint) : ℝ)) *
          ((Fintype.card (algebraicQuerySlot F l 0 H) : ℝ) *
            distanceToCode
              {view : algebraicQuerySlot F l 0 H → F |
                algebraicTestFieldAccepts pivot assignmentDegree constraintDegree nodes edgeRule₀ edgeRule₁ r view}
              fieldView) := by
        exact mul_le_mul_of_nonneg_left hIfield
          (div_nonneg (by positivity) (le_of_lt hTpos))
      _ = (Fintype.card (algebraicQuerySlot F l 0 H) : ℝ) /
            (Fintype.card (algebraicQuerySlot F l 0 H ⊕
              proximityQuerySlot direction pivot r.lowLine assignmentPoint) : ℝ) *
          distanceToCode
            {view : algebraicQuerySlot F l 0 H → F |
              algebraicTestFieldAccepts pivot assignmentDegree constraintDegree nodes edgeRule₀ edgeRule₁ r view}
            fieldView := by ring
      _ ≤ distanceToCode
          {view : (algebraicQuerySlot F l 0 H ⊕
              proximityQuerySlot direction pivot r.lowLine assignmentPoint) →
              Fin (2 ^ answerBits) |
            shortQueryAccepts basis hh4 assignmentPoint hbits assignmentDegree constraintDegree
              degreeBound nodes direction pivot edgeRule₀ edgeRule₁ r view}
          localWord := hshort
  have hlocalScaled :
      (Fintype.card (identityQuerySlot F l) : ℝ) *
          distanceToCode
            {view : identityQuerySlot F l → F | algebraicIdentityAccepts view}
            (fun q => fieldView (Sum.inr (Sum.inr (Sum.inr q)))) ≤
        (Fintype.card (algebraicQuerySlot F l 0 H ⊕
          proximityQuerySlot direction pivot r.lowLine assignmentPoint) : ℝ) *
          distanceToCode
            {view : (algebraicQuerySlot F l 0 H ⊕
                proximityQuerySlot direction pivot r.lowLine assignmentPoint) →
                Fin (2 ^ answerBits) |
              shortQueryAccepts basis hh4 assignmentPoint hbits assignmentDegree constraintDegree
                degreeBound nodes direction pivot edgeRule₀ edgeRule₁ r view}
            localWord := by
    calc
      _ = (Fintype.card (algebraicQuerySlot F l 0 H ⊕
          proximityQuerySlot direction pivot r.lowLine assignmentPoint) : ℝ) *
          ((Fintype.card (identityQuerySlot F l) : ℝ) /
            (Fintype.card (algebraicQuerySlot F l 0 H ⊕
              proximityQuerySlot direction pivot r.lowLine assignmentPoint) : ℝ) *
            distanceToCode
              {view : identityQuerySlot F l → F | algebraicIdentityAccepts view}
              (fun q => fieldView (Sum.inr (Sum.inr (Sum.inr q))))) := by
        field_simp [ne_of_gt hTpos]
      _ ≤ _ := mul_le_mul_of_nonneg_left hfieldToLocal (le_of_lt hTpos)
  have hlocalNonneg : 0 ≤ distanceToCode
      {view : (algebraicQuerySlot F l 0 H ⊕
          proximityQuerySlot direction pivot r.lowLine assignmentPoint) →
          Fin (2 ^ answerBits) |
        shortQueryAccepts basis hh4 assignmentPoint hbits assignmentDegree constraintDegree
          degreeBound nodes direction pivot edgeRule₀ edgeRule₁ r view}
      localWord := distanceToCode_nonneg _ _
  have hM :
      (Fintype.card (algebraicQuerySlot F l 0 H) : ℝ) + 2 * (Fintype.card F : ℝ) =
        ((Fintype.card (algebraicQuerySlot F l 0 H) + 2 * Fintype.card F : ℕ) : ℝ) := by
    norm_num
  calc
    _ ≤ (Fintype.card (algebraicQuerySlot F l 0 H ⊕
        proximityQuerySlot direction pivot r.lowLine assignmentPoint) : ℝ) *
        distanceToCode
          {view : (algebraicQuerySlot F l 0 H ⊕
              proximityQuerySlot direction pivot r.lowLine assignmentPoint) →
              Fin (2 ^ answerBits) |
            shortQueryAccepts basis hh4 assignmentPoint hbits assignmentDegree constraintDegree
              degreeBound nodes direction pivot edgeRule₀ edgeRule₁ r view}
          localWord := hlocalScaled
    _ ≤ ((Fintype.card (algebraicQuerySlot F l 0 H) + 2 * Fintype.card F : ℕ) : ℝ) *
        distanceToCode
          {view : (algebraicQuerySlot F l 0 H ⊕
              proximityQuerySlot direction pivot r.lowLine assignmentPoint) →
              Fin (2 ^ answerBits) |
            shortQueryAccepts basis hh4 assignmentPoint hbits assignmentDegree constraintDegree
              degreeBound nodes direction pivot edgeRule₀ edgeRule₁ r view}
          localWord := by
      rw [← hM]
      exact mul_le_mul_of_nonneg_right hTle hlocalNonneg
    _ = _ := by
      simp [localWord, combineProof, shortQueryPositionOfRandom]
      exact Or.inl rfl

end

end
end PCP.BGHSV04
