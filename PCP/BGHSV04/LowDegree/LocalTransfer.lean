import PCP.BGHSV04.LowDegree.FarAlternative
import PCP.BGHSV04.Verifier.LocalDistance

/-!
# The low-degree alternative at a fixed random string

One step of the robustness analysis of the ambient-dimension-one verifier of Ben-Sasson, Goldreich,
Harsha, Sudan and Vadhan, *Robust PCPs of Proximity*: when the proof's field symbols are the
encodings of the bundled field oracle (`hencode`), the distance of the low-degree part of the field
view from acceptance is bounded by the distance of the whole binary local view from acceptance by
the short test (`lowDegreeAlternative_valid_shortQueryDistance_ge`).  The statement is for one
random string; the average over random strings is
`lowDegreeAlternative_valid_shortQueryDistance_avg_ge`.
-/

namespace PCP.BGHSV04
section

open PCP.RobustLTC

noncomputable section

set_option maxHeartbeats 5000000 in
/-- At a fixed random string `r`, if every proof symbol is the encoding of the corresponding value
of the bundled field oracle, then `|lowDegreeQuerySlot F l 1|` times the distance of the low-degree
part of `algebraicTestFieldView` from `algebraicLowDegreeAccepts` is at most
`|algebraicQuerySlot F l 0 h| + 2|F|` times the distance of the binary local view (input and proof)
from `shortQueryAccepts`. -/
theorem lowDegreeAlternative_valid_shortQueryDistance_ge
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] [Nonempty Y]
    [Algebra (ZMod 2) F]
    {l h K f answerBits : ℕ} {assignmentDegree constraintDegree degreeBound : ℕ}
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
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin 1 → F) → (Fin 1 → F))
    (r : AlgebraicTestRandom F Y l 0 h pivot)
    (input : Fin K → Fin (2 ^ answerBits))
    (proofLocal : Fin (proofOracleLength F l 1) → Fin (2 ^ answerBits))
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (hencode : ∀ x s,
      fieldSymbolEncode hcard (bundledFieldOracle assignment constraint x s) =
        proofLocal (proofOraclePosition x s))
    [Fintype (proximityQuerySlot direction pivot r.lowLine assignmentPoint)]
    [instCarrierDecidableEq : DecidableEq (algebraicQuerySlot F l 0 h ⊕
      proximityQuerySlot direction pivot r.lowLine assignmentPoint)]
    [DecidableEq (proximityQuerySlot direction pivot r.lowLine assignmentPoint)]
    [Nonempty (algebraicQuerySlot F l 0 h)]
    [Nonempty (proximityQuerySlot direction pivot r.lowLine assignmentPoint)] :
    (Fintype.card (lowDegreeQuerySlot F l 1) : ℝ) *
        distanceToCode
          {view : lowDegreeQuerySlot F l 1 → F |
            algebraicLowDegreeAccepts assignmentDegree constraintDegree view}
          (fun q => algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
            gamma₀ gamma₁ r (Sum.inl q)) ≤
      ((Fintype.card (algebraicQuerySlot F l 0 h) + 2 * Fintype.card F : ℕ) : ℝ) *
        distanceToCode
          {view : (algebraicQuerySlot F l 0 h ⊕
              proximityQuerySlot direction pivot r.lowLine assignmentPoint) →
              Fin (2 ^ answerBits) |
            shortQueryAccepts basis hh4 assignmentPoint hbits assignmentDegree constraintDegree
              degreeBound nodes direction pivot edgeRule₀ edgeRule₁ r view}
          (fun q => combineProof input proofLocal
            (shortQueryPositionOfRandom (K := K) (l := l) (n := 0) (H := h) hl assignmentPoint direction pivot nodes nextLayer
              gamma₀ gamma₁ r q)) := by
  classical
  let : DecidableEq (algebraicQuerySlot F l 0 h) := instDecidableEqSum
  let : DecidableEq (edgeQuerySlot F l ⊕ zeroPropagationQueryIndex F h ⊕
      identityQuerySlot F l) := instDecidableEqSum
  let : Nonempty (lowDegreeQuerySlot F l 1) :=
    ⟨Sum.inl (⟨0, hl⟩, 0)⟩
  let : Nonempty (edgeQuerySlot F l ⊕ zeroPropagationQueryIndex F h ⊕
      identityQuerySlot F l) :=
    ⟨Sum.inl (⟨0, hl⟩, 0, 0)⟩
  let fieldView : algebraicQuerySlot F l 0 h → F := fun q =>
    algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
      gamma₀ gamma₁ r q
  let localWord : (algebraicQuerySlot F l 0 h ⊕
              proximityQuerySlot direction pivot r.lowLine assignmentPoint) →
      Fin (2 ^ answerBits) := fun q =>
    combineProof input proofLocal
      (shortQueryPositionOfRandom (K := K) (l := l) (n := 0) (H := h) hl assignmentPoint direction pivot nodes nextLayer
        gamma₀ gamma₁ r q)
  have haccepted : ∃ localView :
      (algebraicQuerySlot F l 0 h ⊕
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
      ({view : algebraicQuerySlot F l 0 h → F |
        algebraicTestFieldAccepts pivot assignmentDegree constraintDegree nodes
          edgeRule₀ edgeRule₁ r view}).Nonempty := by
    rcases algebraicTestFieldAccepts_nonempty pivot assignmentDegree constraintDegree nodes
        edgeRule₀ edgeRule₁ r with ⟨view, hview⟩
    exact ⟨view, hview⟩
  have hsplit := algebraicTestFieldDistance_ge_lowDegree_add_tail
    pivot assignmentDegree constraintDegree nodes edgeRule₀ edgeRule₁ r fieldView hfieldCode
  have htail : 0 ≤
      (Fintype.card (edgeQuerySlot F l ⊕ zeroPropagationQueryIndex F h ⊕
        identityQuerySlot F l) : ℝ) *
        distanceToCode
          {view : edgeQuerySlot F l ⊕ zeroPropagationQueryIndex F h ⊕
              identityQuerySlot F l → F |
            algebraicTailAccepts pivot constraintDegree nodes edgeRule₀ edgeRule₁ r view}
          (fun q => fieldView (Sum.inr q)) := by
    exact mul_nonneg (Nat.cast_nonneg _) (distanceToCode_nonneg _ _)
  have hlowfield :
      (Fintype.card (lowDegreeQuerySlot F l 1) : ℝ) *
          distanceToCode
            {view : lowDegreeQuerySlot F l 1 → F |
              algebraicLowDegreeAccepts assignmentDegree constraintDegree view}
            (fun q => fieldView (Sum.inl q)) ≤
        (Fintype.card (algebraicQuerySlot F l 0 h) : ℝ) *
          distanceToCode
            {view : algebraicQuerySlot F l 0 h → F |
              algebraicTestFieldAccepts pivot assignmentDegree constraintDegree nodes
                edgeRule₀ edgeRule₁ r view}
            fieldView := by
    exact (le_add_of_nonneg_right htail).trans hsplit
  have hcardTnat := shortQuerySlotOfRandom_card_le assignmentPoint hinj
    direction pivot r
  have hcardT :
      (Fintype.card (algebraicQuerySlot F l 0 h ⊕
        proximityQuerySlot direction pivot r.lowLine assignmentPoint) : ℝ) ≤
        (Fintype.card (algebraicQuerySlot F l 0 h) : ℝ) + 2 * (Fintype.card F : ℝ) := by
    have hcardTnat' :
        Nat.card (algebraicQuerySlot F l 0 h ⊕
          proximityQuerySlot direction pivot r.lowLine assignmentPoint) ≤
          Fintype.card (algebraicQuerySlot F l 0 h) + 2 * Fintype.card F := by
      simpa only [shortQuerySlotOfRandom, shortQuerySlot] using hcardTnat
    have hcardTnat'' :
        Fintype.card (algebraicQuerySlot F l 0 h ⊕
          proximityQuerySlot direction pivot r.lowLine assignmentPoint) ≤
          Fintype.card (algebraicQuerySlot F l 0 h) + 2 * Fintype.card F := by
      simpa only [Nat.card_eq_fintype_card] using hcardTnat'
    exact_mod_cast hcardTnat''
  have hTpos :
      (0 : ℝ) < (Fintype.card (algebraicQuerySlot F l 0 h ⊕
        proximityQuerySlot direction pivot r.lowLine assignmentPoint) : ℝ) := by
    exact_mod_cast (Fintype.card_pos :
      0 < Fintype.card (algebraicQuerySlot F l 0 h ⊕
        proximityQuerySlot direction pivot r.lowLine assignmentPoint))
  have hcarrierDecidableEq_eq :
      (instDecidableEqSum : DecidableEq
        (algebraicQuerySlot F l 0 h ⊕
          proximityQuerySlot direction pivot r.lowLine assignmentPoint)) =
        instCarrierDecidableEq :=
    Subsingleton.elim _ _
  have hmul :
      (Fintype.card (algebraicQuerySlot F l 0 h) : ℝ) *
          distanceToCode
            {view : algebraicQuerySlot F l 0 h → F |
              algebraicTestFieldAccepts pivot assignmentDegree constraintDegree nodes
                edgeRule₀ edgeRule₁ r view}
            fieldView ≤
        (Fintype.card (algebraicQuerySlot F l 0 h ⊕
          proximityQuerySlot direction pivot r.lowLine assignmentPoint) : ℝ) *
          distanceToCode
            {view : (algebraicQuerySlot F l 0 h ⊕
              proximityQuerySlot direction pivot r.lowLine assignmentPoint) →
                Fin (2 ^ answerBits) |
              shortQueryAccepts basis hh4 assignmentPoint hbits assignmentDegree constraintDegree
                degreeBound nodes direction pivot edgeRule₀ edgeRule₁ r view}
            localWord := by
    calc
      _ = (Fintype.card (algebraicQuerySlot F l 0 h ⊕
          proximityQuerySlot direction pivot r.lowLine assignmentPoint) : ℝ) *
          ((Fintype.card (algebraicQuerySlot F l 0 h) : ℝ) /
            (Fintype.card (algebraicQuerySlot F l 0 h ⊕
              proximityQuerySlot direction pivot r.lowLine assignmentPoint) : ℝ) *
            distanceToCode
              {view : algebraicQuerySlot F l 0 h → F |
                algebraicTestFieldAccepts pivot assignmentDegree constraintDegree nodes
                  edgeRule₀ edgeRule₁ r view}
              fieldView) := by
        field_simp [ne_of_gt hTpos]
      _ ≤ (Fintype.card (algebraicQuerySlot F l 0 h ⊕
          proximityQuerySlot direction pivot r.lowLine assignmentPoint) : ℝ) *
          distanceToCode
            {view : (algebraicQuerySlot F l 0 h ⊕
              proximityQuerySlot direction pivot r.lowLine assignmentPoint) →
                Fin (2 ^ answerBits) |
              shortQueryAccepts basis hh4 assignmentPoint hbits assignmentDegree constraintDegree
                degreeBound nodes direction pivot edgeRule₀ edgeRule₁ r view}
            localWord := by
        rw [← hcarrierDecidableEq_eq]
        exact mul_le_mul_of_nonneg_left hshort (le_of_lt hTpos)
  have htotal :
      (Fintype.card (lowDegreeQuerySlot F l 1) : ℝ) *
          distanceToCode
            {view : lowDegreeQuerySlot F l 1 → F |
              algebraicLowDegreeAccepts assignmentDegree constraintDegree view}
            (fun q => fieldView (Sum.inl q)) ≤
        ((Fintype.card (algebraicQuerySlot F l 0 h) + 2 * Fintype.card F : ℕ) : ℝ) *
          distanceToCode
            {view : (algebraicQuerySlot F l 0 h ⊕
              proximityQuerySlot direction pivot r.lowLine assignmentPoint) →
                Fin (2 ^ answerBits) |
              shortQueryAccepts basis hh4 assignmentPoint hbits assignmentDegree constraintDegree
                degreeBound nodes direction pivot edgeRule₀ edgeRule₁ r view}
            localWord := by
    refine hlowfield.trans (hmul.trans (mul_le_mul_of_nonneg_right ?_ (distanceToCode_nonneg _ _)))
    exact_mod_cast hcardT
  simpa [fieldView, localWord, combineProof, shortQueryPositionOfRandom] using htotal

end

end
end PCP.BGHSV04
