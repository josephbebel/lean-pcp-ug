import PCP.BGHSV04.LowDegree.FarAlternative
import PCP.BGHSV04.LowDegree.BinaryDistance
import PCP.BGHSV04.Verifier.LocalDistance
import PCP.BGHSV04.Common.RepeatedDistance

/-!
# The low-degree alternative, averaged over the random string

For the ambient-dimension-one verifier of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan, *Robust
PCPs of Proximity*, this file treats the low-degree alternative of the soundness analysis when the
proof's field symbols are valid encodings of the bundled field oracle.  It averages the low-degree
field distance over random strings projected by `project`, applies
`lowDegreeAlternative_valid_shortQueryDistance_ge` at each random string, and multiplies by the
bound `|algebraicQuerySlot| + 2|F|` on the size of the local view
(`lowDegreeAlternative_valid_shortQueryDistance_avg_ge`).
-/

namespace PCP.BGHSV04
section

open PCP.RobustLTC

noncomputable section

set_option maxHeartbeats 12000000 in
/-- **The low-degree alternative gives binary distance.**  If some assignment table or some
constraint table is `8ε`-far from polynomials of the corresponding degree, and every proof symbol is
the encoding of the bundled field oracle, then `|F| · 8ε` is at most
`|algebraicQuerySlot F l 0 h| + 2|F|` times the average, over random strings `R` (projected by
`project`, which preserves the low-degree line), of the distance of the binary local view from
`shortQueryAccepts`. -/
theorem lowDegreeAlternative_valid_shortQueryDistance_avg_ge
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] [Nonempty Y]
    [Algebra (ZMod 2) F]
    {L l H h K f answerBits : ℕ} {assignmentDegree constraintDegree degreeBound : ℕ}
    {ε : ℝ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (hinj : Function.Injective assignmentPoint)
    (hbits : 2 ≤ 2 ^ answerBits)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin 1 → F)) → F → F → F → F)
    (hL : 0 < L)
    (hl : 0 < l)
    (hdir : ∀ line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot,
      direction line.1 (pivot line.1) ≠ 0)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin 1 → F) → (Fin 1 → F))
    (r₀ : AlgebraicTestRandom F Y l 0 h pivot)
    (project : AlgebraicTestRandom F Y L 0 H pivot →
      AlgebraicTestRandom F Y l 0 h pivot)
    (hproject : ∀ R, (project R).lowLine = R.lowLine)
    (input : Fin K → Fin (2 ^ answerBits))
    (proofLocal : Fin (proofOracleLength F l 1) → Fin (2 ^ answerBits))
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (hencode : ∀ x s,
      fieldSymbolEncode hcard (bundledFieldOracle assignment constraint x s) =
        proofLocal (proofOraclePosition x s))
    (hbranch :
      (∃ i,
        (8 * ε : ℝ) ≤
          distanceToCode
            {v : (Fin 1 → F) → F |
              ∃ Q : MvPolynomial (Fin 1) F,
                Q.totalDegree ≤ assignmentDegree ∧
                  v = fun x => MvPolynomial.eval x Q} (assignment i)) ∨
      (∃ i j b,
        (8 * ε : ℝ) ≤
          distanceToCode
            {v : (Fin 1 → F) → F |
              ∃ Q : MvPolynomial (Fin 1) F,
                Q.totalDegree ≤ constraintDegree ∧
                  v = fun x => MvPolynomial.eval x Q} (constraint i j b))) :
    let shortDistance : AlgebraicTestRandom F Y L 0 H pivot → ℝ := fun R =>
      let r' := project R
      letI : Fintype (proximityQuerySlot direction pivot r'.lowLine assignmentPoint) :=
        shortProximityQueryFintype direction pivot r'.lowLine assignmentPoint hinj
      letI : DecidableEq (algebraicQuerySlot F l 0 h) := instDecidableEqSum
      letI : DecidableEq (proximityQuerySlot direction pivot r'.lowLine assignmentPoint) :=
        shortProximityQueryDecidableEq direction pivot r'.lowLine assignmentPoint
      letI : Fintype (algebraicQuerySlot F l 0 h ⊕
        proximityQuerySlot direction pivot r'.lowLine assignmentPoint) := inferInstance
      letI : DecidableEq (algebraicQuerySlot F l 0 h ⊕
        proximityQuerySlot direction pivot r'.lowLine assignmentPoint) := inferInstance
      letI : Nonempty (algebraicQuerySlot F l 0 h) :=
        ⟨Sum.inl (Sum.inl (⟨0, hl⟩, 0))⟩
      letI : Nonempty (proximityQuerySlot direction pivot r'.lowLine assignmentPoint) :=
        ⟨Sum.inl 0⟩
      distanceToCode
        {view : algebraicQuerySlot F l 0 h ⊕
            proximityQuerySlot direction pivot r'.lowLine assignmentPoint →
            Fin (2 ^ answerBits) |
          shortQueryAccepts basis hh4 assignmentPoint hbits assignmentDegree constraintDegree
            degreeBound nodes direction pivot edgeRule₀ edgeRule₁ r' view}
        (fun q => combineProof input proofLocal
          (shortQueryPositionOfRandom hl assignmentPoint direction pivot nodes nextLayer
            gamma₀ gamma₁ r' q))
    (Fintype.card F : ℝ) * (8 * ε) ≤
      ((Fintype.card (algebraicQuerySlot F l 0 h) + 2 * Fintype.card F : ℕ) : ℝ) *
        Probability.avg shortDistance := by
  classical
  let lowDistance : AlgebraicTestRandom F Y L 0 H pivot → ℝ := fun R =>
    distanceToCode
      {view : lowDegreeQuerySlot F l 1 → F |
        algebraicLowDegreeAccepts assignmentDegree constraintDegree view}
      (fun q : lowDegreeQuerySlot F l 1 =>
        algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
          gamma₀ gamma₁ (project R) (Sum.inl q))
  have hlow : (Fintype.card F : ℝ) * (8 * ε) ≤
      (Fintype.card (lowDegreeQuerySlot F l 1) : ℝ) * Probability.avg lowDistance := by
    simpa [lowDistance] using
      (lowDegreeAlternative_projected_lowDegreeFieldDistance_avg_ge
        hL hl direction pivot hdir assignment constraint nodes nextLayer gamma₀ gamma₁ r₀
          project hproject hbranch)
  let shortDistance : AlgebraicTestRandom F Y L 0 H pivot → ℝ := fun R =>
    let r' := project R
    letI : Fintype (proximityQuerySlot direction pivot r'.lowLine assignmentPoint) :=
      shortProximityQueryFintype direction pivot r'.lowLine assignmentPoint hinj
    letI : DecidableEq (algebraicQuerySlot F l 0 h) := instDecidableEqSum
    letI : DecidableEq (proximityQuerySlot direction pivot r'.lowLine assignmentPoint) :=
      shortProximityQueryDecidableEq direction pivot r'.lowLine assignmentPoint
    letI : Fintype (algebraicQuerySlot F l 0 h ⊕
      proximityQuerySlot direction pivot r'.lowLine assignmentPoint) := inferInstance
    letI : DecidableEq (algebraicQuerySlot F l 0 h ⊕
      proximityQuerySlot direction pivot r'.lowLine assignmentPoint) := inferInstance
    letI : Nonempty (algebraicQuerySlot F l 0 h) :=
      ⟨Sum.inl (Sum.inl (⟨0, hl⟩, 0))⟩
    letI : Nonempty (proximityQuerySlot direction pivot r'.lowLine assignmentPoint) :=
      ⟨Sum.inl 0⟩
    distanceToCode
      {view : (algebraicQuerySlot F l 0 h ⊕
            proximityQuerySlot direction pivot r'.lowLine assignmentPoint) →
          Fin (2 ^ answerBits) |
        shortQueryAccepts basis hh4 assignmentPoint hbits assignmentDegree constraintDegree
          degreeBound nodes direction pivot edgeRule₀ edgeRule₁ r' view}
      (fun q => combineProof input proofLocal
        (shortQueryPositionOfRandom hl assignmentPoint direction pivot nodes nextLayer
          gamma₀ gamma₁ r' q))
  have hpoint : ∀ R : AlgebraicTestRandom F Y L 0 H pivot,
      (Fintype.card (lowDegreeQuerySlot F l 1) : ℝ) * lowDistance R ≤
        ((Fintype.card (algebraicQuerySlot F l 0 h) + 2 * Fintype.card F : ℕ) : ℝ) *
          shortDistance R := by
    intro R
    let r' := project R
    let : Fintype (proximityQuerySlot direction pivot r'.lowLine assignmentPoint) :=
      shortProximityQueryFintype direction pivot r'.lowLine assignmentPoint hinj
    let : DecidableEq (algebraicQuerySlot F l 0 h) := instDecidableEqSum
    let : DecidableEq (proximityQuerySlot direction pivot r'.lowLine assignmentPoint) :=
      shortProximityQueryDecidableEq direction pivot r'.lowLine assignmentPoint
    let : Fintype (algebraicQuerySlot F l 0 h ⊕
      proximityQuerySlot direction pivot r'.lowLine assignmentPoint) := inferInstance
    let : DecidableEq (algebraicQuerySlot F l 0 h ⊕
      proximityQuerySlot direction pivot r'.lowLine assignmentPoint) := inferInstance
    let : Nonempty (algebraicQuerySlot F l 0 h) :=
      ⟨Sum.inl (Sum.inl (⟨0, hl⟩, 0))⟩
    let : Nonempty (proximityQuerySlot direction pivot r'.lowLine assignmentPoint) :=
      ⟨Sum.inl 0⟩
    let fieldView : algebraicQuerySlot F l 0 h → F := fun q =>
      algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
        gamma₀ gamma₁ r' q
    let localWord : (algebraicQuerySlot F l 0 h ⊕
            proximityQuerySlot direction pivot r'.lowLine assignmentPoint) →
        Fin (2 ^ answerBits) := fun q =>
      combineProof input proofLocal
        (shortQueryPositionOfRandom hl assignmentPoint direction pivot nodes nextLayer
          gamma₀ gamma₁ r' q)
    have haccepted : ∃ localView :
        (algebraicQuerySlot F l 0 h ⊕
          proximityQuerySlot direction pivot r'.lowLine assignmentPoint) →
          Fin (2 ^ answerBits),
        shortQueryAccepts basis hh4 assignmentPoint hbits assignmentDegree constraintDegree
          degreeBound nodes direction pivot edgeRule₀ edgeRule₁ r' localView := by
      rcases shortQueryAccepts_nonempty basis hh4 assignmentPoint hbits assignmentDegree
          constraintDegree degreeBound nodes direction pivot edgeRule₀ edgeRule₁ r' hcard with
        ⟨localView, hlocal, _⟩
      exact ⟨localView, hlocal⟩
    have hdecode : ∀ q, fieldSymbolDecode (F := F) (localWord (Sum.inl q)) =
        some (fieldView q) := by
      intro q
      have hcanonical := shortQueryCanonicalReadback_algebraic_of_unbundled
        hcard hl assignmentPoint direction pivot nodes nextLayer gamma₀ gamma₁
          assignment constraint input proofLocal hencode r' q
      simpa [localWord, fieldView, combineProof, shortQueryPositionOfRandom] using hcanonical
    have hshort := shortQueryDistanceToAccept_ge_weighted_fieldDistance_of_valid
      basis hh4 assignmentPoint hbits assignmentDegree constraintDegree degreeBound nodes direction
        pivot edgeRule₀ edgeRule₁ r' localWord haccepted hcard fieldView hdecode
    have hfieldCode :
        ({view : algebraicQuerySlot F l 0 h → F |
          algebraicTestFieldAccepts pivot assignmentDegree constraintDegree nodes
            edgeRule₀ edgeRule₁ r' view}).Nonempty := by
      rcases algebraicTestFieldAccepts_nonempty pivot assignmentDegree constraintDegree nodes
          edgeRule₀ edgeRule₁ r' with ⟨view, hview⟩
      exact ⟨view, hview⟩
    let : Nonempty (lowDegreeQuerySlot F l 1) :=
      ⟨Sum.inl (⟨0, hl⟩, 0)⟩
    let : Nonempty (edgeQuerySlot F l ⊕ zeroPropagationQueryIndex F h ⊕
        identityQuerySlot F l) :=
      ⟨Sum.inl (⟨0, hl⟩, 0, 0)⟩
    have hsplit := algebraicTestFieldDistance_ge_lowDegree_add_tail
      pivot assignmentDegree constraintDegree nodes edgeRule₀ edgeRule₁ r' fieldView hfieldCode
    have htail : 0 ≤
        (Fintype.card (edgeQuerySlot F l ⊕ zeroPropagationQueryIndex F h ⊕
          identityQuerySlot F l) : ℝ) *
          distanceToCode
            {view : edgeQuerySlot F l ⊕ zeroPropagationQueryIndex F h ⊕
                identityQuerySlot F l → F |
              algebraicTailAccepts pivot constraintDegree nodes edgeRule₀ edgeRule₁ r' view}
            (fun q => fieldView (Sum.inr q)) := by
      exact mul_nonneg (Nat.cast_nonneg _)
        (distanceToCode_nonneg _ _)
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
                  edgeRule₀ edgeRule₁ r' view}
              fieldView := by
      exact (le_add_of_nonneg_right htail).trans hsplit
    have hcardTnat := shortQuerySlotOfRandom_card_le assignmentPoint hinj
      direction pivot r'
    have hcardT :
        (Fintype.card (algebraicQuerySlot F l 0 h ⊕
          proximityQuerySlot direction pivot r'.lowLine assignmentPoint) : ℝ) ≤
          (Fintype.card (algebraicQuerySlot F l 0 h) : ℝ) +
            2 * (Fintype.card F : ℝ) := by
      have hcardTnat' :
          Nat.card (algebraicQuerySlot F l 0 h ⊕
            proximityQuerySlot direction pivot r'.lowLine assignmentPoint) ≤
            Fintype.card (algebraicQuerySlot F l 0 h) + 2 * Fintype.card F := by
        simpa only [shortQuerySlotOfRandom, shortQuerySlot] using hcardTnat
      have hcardTnat'' :
          Fintype.card (algebraicQuerySlot F l 0 h ⊕
            proximityQuerySlot direction pivot r'.lowLine assignmentPoint) ≤
            Fintype.card (algebraicQuerySlot F l 0 h) + 2 * Fintype.card F := by
        simpa only [Nat.card_eq_fintype_card] using hcardTnat'
      exact_mod_cast hcardTnat''
    have hTpos :
        (0 : ℝ) < (Fintype.card (algebraicQuerySlot F l 0 h ⊕
          proximityQuerySlot direction pivot r'.lowLine assignmentPoint) : ℝ) := by
      exact_mod_cast (Fintype.card_pos :
        0 < Fintype.card (algebraicQuerySlot F l 0 h ⊕
          proximityQuerySlot direction pivot r'.lowLine assignmentPoint))
    have hmul :
        (Fintype.card (algebraicQuerySlot F l 0 h) : ℝ) *
            distanceToCode
              {view : algebraicQuerySlot F l 0 h → F |
                algebraicTestFieldAccepts pivot assignmentDegree constraintDegree nodes
                  edgeRule₀ edgeRule₁ r' view}
              fieldView ≤
          (Fintype.card (algebraicQuerySlot F l 0 h ⊕
            proximityQuerySlot direction pivot r'.lowLine assignmentPoint) : ℝ) *
            distanceToCode
              {view : (algebraicQuerySlot F l 0 h ⊕
            proximityQuerySlot direction pivot r'.lowLine assignmentPoint) →
                  Fin (2 ^ answerBits) |
                shortQueryAccepts basis hh4 assignmentPoint hbits assignmentDegree
                  constraintDegree degreeBound nodes direction pivot edgeRule₀ edgeRule₁ r' view}
              localWord := by
      calc
        _ = (Fintype.card (algebraicQuerySlot F l 0 h ⊕
            proximityQuerySlot direction pivot r'.lowLine assignmentPoint) : ℝ) *
            ((Fintype.card (algebraicQuerySlot F l 0 h) : ℝ) /
              (Fintype.card (algebraicQuerySlot F l 0 h ⊕
                proximityQuerySlot direction pivot r'.lowLine assignmentPoint) : ℝ) *
              distanceToCode
                {view : algebraicQuerySlot F l 0 h → F |
                  algebraicTestFieldAccepts pivot assignmentDegree constraintDegree nodes
                    edgeRule₀ edgeRule₁ r' view}
                fieldView) := by
          field_simp [ne_of_gt hTpos]
        _ ≤ (Fintype.card (algebraicQuerySlot F l 0 h ⊕
            proximityQuerySlot direction pivot r'.lowLine assignmentPoint) : ℝ) *
            distanceToCode
              {view : (algebraicQuerySlot F l 0 h ⊕
            proximityQuerySlot direction pivot r'.lowLine assignmentPoint) →
                  Fin (2 ^ answerBits) |
                shortQueryAccepts basis hh4 assignmentPoint hbits assignmentDegree
                  constraintDegree degreeBound nodes direction pivot edgeRule₀ edgeRule₁ r' view}
              localWord := by
          exact mul_le_mul_of_nonneg_left hshort (le_of_lt hTpos)
    have hshortNonneg : 0 ≤
        distanceToCode
          {view : (algebraicQuerySlot F l 0 h ⊕
            proximityQuerySlot direction pivot r'.lowLine assignmentPoint) →
              Fin (2 ^ answerBits) |
            shortQueryAccepts basis hh4 assignmentPoint hbits assignmentDegree
              constraintDegree degreeBound nodes direction pivot edgeRule₀ edgeRule₁ r' view}
          localWord := distanceToCode_nonneg _ _
    have hscaled := mul_le_mul_of_nonneg_right hcardT hshortNonneg
    have hscaled' :
        (Fintype.card (algebraicQuerySlot F l 0 h ⊕
          proximityQuerySlot direction pivot r'.lowLine assignmentPoint) : ℝ) *
            distanceToCode
              {view : (algebraicQuerySlot F l 0 h ⊕
                proximityQuerySlot direction pivot r'.lowLine assignmentPoint) →
                  Fin (2 ^ answerBits) |
                shortQueryAccepts basis hh4 assignmentPoint hbits assignmentDegree
                  constraintDegree degreeBound nodes direction pivot edgeRule₀ edgeRule₁ r' view}
              localWord ≤
          ((Fintype.card (algebraicQuerySlot F l 0 h) + 2 * Fintype.card F : ℕ) : ℝ) *
            distanceToCode
              {view : (algebraicQuerySlot F l 0 h ⊕
                proximityQuerySlot direction pivot r'.lowLine assignmentPoint) →
                  Fin (2 ^ answerBits) |
                shortQueryAccepts basis hh4 assignmentPoint hbits assignmentDegree
                  constraintDegree degreeBound nodes direction pivot edgeRule₀ edgeRule₁ r' view}
              localWord := by
      push_cast
      exact hscaled
    have htotal :
        (Fintype.card (lowDegreeQuerySlot F l 1) : ℝ) * lowDistance R ≤
          (Fintype.card (algebraicQuerySlot F l 0 h) : ℝ) *
              distanceToCode
                {view : algebraicQuerySlot F l 0 h → F |
                  algebraicTestFieldAccepts pivot assignmentDegree constraintDegree nodes
                    edgeRule₀ edgeRule₁ r' view}
                fieldView := by
      simpa [lowDistance, fieldView] using hlowfield
    exact htotal.trans (hmul.trans hscaled')
  dsimp
  calc
    (Fintype.card F : ℝ) * (8 * ε) ≤
        (Fintype.card (lowDegreeQuerySlot F l 1) : ℝ) * Probability.avg lowDistance := hlow
    _ = Probability.avg (fun R =>
        (Fintype.card (lowDegreeQuerySlot F l 1) : ℝ) * lowDistance R) := by
      rw [Probability.avg_mul_left]
    _ ≤ Probability.avg (fun R =>
        ((Fintype.card (algebraicQuerySlot F l 0 h) + 2 * Fintype.card F : ℕ) : ℝ) *
          shortDistance R) := Probability.avg_le_avg hpoint
    _ = ((Fintype.card (algebraicQuerySlot F l 0 h) + 2 * Fintype.card F : ℕ) : ℝ) *
        Probability.avg shortDistance := by
      rw [Probability.avg_mul_left]

end

end
end PCP.BGHSV04
