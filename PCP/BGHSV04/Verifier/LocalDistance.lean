import PCP.BGHSV04.Verifier.CarrierDistance

/-!
# Distance to the local acceptance set of one verifier run

The local acceptance predicate `shortQueryAccepts` of one run of the verifier is a conjunction:
the algebraic-test slots must satisfy `algebraicTestBinaryAccepts` and the proximity slots
`structuredProximityAccepts`, on the disjoint union of the two query sets. This file applies the
product-code identity `distanceToCode_sum_eq_weighted` to that predicate. When some local view is
accepted, the distance of a proof to the accepting set is the size-weighted average of its
distances on the two parts (`shortQueryDistanceToAccept_eq_weighted`). Two lower bounds follow:
one in terms of the decoded field-valued view when every algebraic symbol decodes, and a bound
`1 / (number of slots)` when some algebraic symbol does not decode to a field element.

The nonemptiness hypothesis is needed because `distanceToCode` is `0` on the empty code.
-/

namespace PCP.BGHSV04
section

open PCP.RobustLTC

noncomputable section

/-- If some local view is accepted, the distance of `proof` to the set of accepted views of one
run is the weighted average `|A|/(|A|+|B|) · dist_A + |B|/(|A|+|B|) · dist_B` of its distances to
the accepting sets of the algebraic part `A` and the proximity part `B`. -/
theorem shortQueryDistanceToAccept_eq_weighted
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {f H K l n answerBits : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (assignmentPoint : Fin K → (Fin (n + 1) → F))
    (hbits : 2 ≤ 2 ^ answerBits)
    (assignmentDegree constraintDegree degreeBound : ℕ)
    (nodes : Fin H → F)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (r : AlgebraicTestRandom F Y l n H pivot)
    [Fintype (algebraicQuerySlot F l n H)]
    [DecidableEq (algebraicQuerySlot F l n H)]
    [Fintype (proximityQuerySlot direction pivot r.lowLine assignmentPoint)]
    [DecidableEq (proximityQuerySlot direction pivot r.lowLine assignmentPoint)]
    [Nonempty (algebraicQuerySlot F l n H)]
    [Nonempty (proximityQuerySlot direction pivot r.lowLine assignmentPoint)]
    (proof : (algebraicQuerySlot F l n H ⊕
        proximityQuerySlot direction pivot r.lowLine assignmentPoint) →
      Fin (2 ^ answerBits))
    (haccepted : ∃ localView : (algebraicQuerySlot F l n H ⊕
        proximityQuerySlot direction pivot r.lowLine assignmentPoint) →
      Fin (2 ^ answerBits),
      shortQueryAccepts basis hh4 assignmentPoint hbits assignmentDegree constraintDegree
        degreeBound nodes direction pivot edgeRule₀ edgeRule₁ r localView) :
    distanceToCode
        {view : (algebraicQuerySlot F l n H ⊕
            proximityQuerySlot direction pivot r.lowLine assignmentPoint) →
          Fin (2 ^ answerBits) |
          shortQueryAccepts basis hh4 assignmentPoint hbits assignmentDegree constraintDegree
            degreeBound nodes direction pivot edgeRule₀ edgeRule₁ r view}
        proof =
      (Fintype.card (algebraicQuerySlot F l n H) : ℝ) /
          (Fintype.card (algebraicQuerySlot F l n H ⊕
            proximityQuerySlot direction pivot r.lowLine assignmentPoint) : ℝ) *
        distanceToCode
          {view : algebraicQuerySlot F l n H → Fin (2 ^ answerBits) |
            algebraicTestBinaryAccepts pivot assignmentDegree constraintDegree nodes
              edgeRule₀ edgeRule₁ r view}
          (fun q => proof (Sum.inl q)) +
      (Fintype.card (proximityQuerySlot direction pivot r.lowLine assignmentPoint) : ℝ) /
          (Fintype.card (algebraicQuerySlot F l n H ⊕
            proximityQuerySlot direction pivot r.lowLine assignmentPoint) : ℝ) *
        distanceToCode
          {view : proximityQuerySlot direction pivot r.lowLine assignmentPoint →
              Fin (2 ^ answerBits) |
            structuredProximityAccepts basis hh4 assignmentPoint hbits degreeBound
              direction pivot r.lowLine view}
          (fun q => proof (Sum.inr q)) := by
  rcases haccepted with ⟨localView, hlocal⟩
  change
    algebraicTestBinaryAccepts pivot assignmentDegree constraintDegree nodes
      edgeRule₀ edgeRule₁ r
        (fun q => localView (Sum.inl q)) ∧
      structuredProximityAccepts basis hh4 assignmentPoint hbits degreeBound
        direction pivot r.lowLine (fun q => localView (Sum.inr q)) at hlocal
  let CA : Set (algebraicQuerySlot F l n H → Fin (2 ^ answerBits)) :=
    {view | algebraicTestBinaryAccepts pivot assignmentDegree constraintDegree nodes
      edgeRule₀ edgeRule₁ r view}
  let CB : Set (proximityQuerySlot direction pivot r.lowLine assignmentPoint →
      Fin (2 ^ answerBits)) :=
    {view | structuredProximityAccepts basis hh4 assignmentPoint hbits degreeBound
      direction pivot r.lowLine view}
  have hCA : CA.Nonempty := by
    refine ⟨fun q => localView (Sum.inl q), ?_⟩
    exact hlocal.1
  have hCB : CB.Nonempty := by
    refine ⟨fun q => localView (Sum.inr q), ?_⟩
    exact hlocal.2
  have h := distanceToCode_sum_eq_weighted
    (A := algebraicQuerySlot F l n H)
    (B := proximityQuerySlot direction pivot r.lowLine assignmentPoint)
    (Alphabet := Fin (2 ^ answerBits))
    CA CB hCA hCB proof
  simpa [CA, CB, sumCode, shortQueryAccepts, shortQuerySlotOfRandom, shortQuerySlot] using h

/-- If some local view is accepted and every algebraic symbol of `proof` decodes to the field
element `decoded q`, then the distance of `proof` to the accepted views is at least
`|A|/(|A|+|B|)` times the distance of `decoded` to the field-valued accepting set of the
algebraic test. -/
theorem shortQueryDistanceToAccept_ge_weighted_fieldDistance_of_valid
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {f H K l n answerBits : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (assignmentPoint : Fin K → (Fin (n + 1) → F))
    (hbits : 2 ≤ 2 ^ answerBits)
    (assignmentDegree constraintDegree degreeBound : ℕ)
    (nodes : Fin H → F)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (r : AlgebraicTestRandom F Y l n H pivot)
    [Fintype (algebraicQuerySlot F l n H)]
    [DecidableEq (algebraicQuerySlot F l n H)]
    [Fintype (proximityQuerySlot direction pivot r.lowLine assignmentPoint)]
    [DecidableEq (proximityQuerySlot direction pivot r.lowLine assignmentPoint)]
    [Nonempty (algebraicQuerySlot F l n H)]
    [Nonempty (proximityQuerySlot direction pivot r.lowLine assignmentPoint)]
    (proof : (algebraicQuerySlot F l n H ⊕
        proximityQuerySlot direction pivot r.lowLine assignmentPoint) →
      Fin (2 ^ answerBits))
    (haccepted : ∃ localView : (algebraicQuerySlot F l n H ⊕
        proximityQuerySlot direction pivot r.lowLine assignmentPoint) →
      Fin (2 ^ answerBits),
      shortQueryAccepts basis hh4 assignmentPoint hbits assignmentDegree constraintDegree
        degreeBound nodes direction pivot edgeRule₀ edgeRule₁ r localView)
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (decoded : algebraicQuerySlot F l n H → F)
    (hdecode : ∀ q, fieldSymbolDecode (F := F) (proof (Sum.inl q)) = some (decoded q)) :
    (Fintype.card (algebraicQuerySlot F l n H) : ℝ) /
          (Fintype.card (algebraicQuerySlot F l n H ⊕
            proximityQuerySlot direction pivot r.lowLine assignmentPoint) : ℝ) *
        distanceToCode
          {view : algebraicQuerySlot F l n H → F |
            algebraicTestFieldAccepts pivot assignmentDegree constraintDegree nodes
              edgeRule₀ edgeRule₁ r view}
          decoded ≤
      distanceToCode
        {view : (algebraicQuerySlot F l n H ⊕
            proximityQuerySlot direction pivot r.lowLine assignmentPoint) →
          Fin (2 ^ answerBits) |
          shortQueryAccepts basis hh4 assignmentPoint hbits assignmentDegree constraintDegree
            degreeBound nodes direction pivot edgeRule₀ edgeRule₁ r view}
        proof := by
  rcases haccepted with ⟨localView, hlocal⟩
  change
    algebraicTestBinaryAccepts pivot assignmentDegree constraintDegree nodes
      edgeRule₀ edgeRule₁ r
        (fun q => localView (Sum.inl q)) ∧
      structuredProximityAccepts basis hh4 assignmentPoint hbits degreeBound
        direction pivot r.lowLine (fun q => localView (Sum.inr q)) at hlocal
  let CA : Set (algebraicQuerySlot F l n H → Fin (2 ^ answerBits)) :=
    {view | algebraicTestBinaryAccepts pivot assignmentDegree constraintDegree nodes
      edgeRule₀ edgeRule₁ r view}
  let CB : Set (proximityQuerySlot direction pivot r.lowLine assignmentPoint →
      Fin (2 ^ answerBits)) :=
    {view | structuredProximityAccepts basis hh4 assignmentPoint hbits degreeBound
      direction pivot r.lowLine view}
  have hCA : CA.Nonempty := by
    refine ⟨fun q => localView (Sum.inl q), ?_⟩
    exact hlocal.1
  have hCB : CB.Nonempty := by
    refine ⟨fun q => localView (Sum.inr q), ?_⟩
    exact hlocal.2
  have hfield :
      distanceToCode
          {view : algebraicQuerySlot F l n H → F |
            algebraicTestFieldAccepts pivot assignmentDegree constraintDegree nodes
              edgeRule₀ edgeRule₁ r view}
          decoded ≤
        distanceToCode CA (fun q => proof (Sum.inl q)) := by
    simpa [CA] using
      (algebraicTestBinaryDistance_ge_fieldDistance_of_valid
        pivot assignmentDegree constraintDegree nodes edgeRule₀ edgeRule₁ r hcard
        (fun q => proof (Sum.inl q)) decoded hdecode (by simpa [CA] using hCA))
  have hweighted :
      distanceToCode
          {view : (algebraicQuerySlot F l n H ⊕
              proximityQuerySlot direction pivot r.lowLine assignmentPoint) →
            Fin (2 ^ answerBits) |
            shortQueryAccepts basis hh4 assignmentPoint hbits assignmentDegree constraintDegree
              degreeBound nodes direction pivot edgeRule₀ edgeRule₁ r view}
          proof =
        (Fintype.card (algebraicQuerySlot F l n H) : ℝ) /
            (Fintype.card (algebraicQuerySlot F l n H ⊕
              proximityQuerySlot direction pivot r.lowLine assignmentPoint) : ℝ) *
          distanceToCode CA (fun q => proof (Sum.inl q)) +
        (Fintype.card (proximityQuerySlot direction pivot r.lowLine assignmentPoint) : ℝ) /
            (Fintype.card (algebraicQuerySlot F l n H ⊕
              proximityQuerySlot direction pivot r.lowLine assignmentPoint) : ℝ) *
          distanceToCode CB (fun q => proof (Sum.inr q)) := by
    simpa [CA, CB] using
      (shortQueryDistanceToAccept_eq_weighted basis hh4 assignmentPoint hbits
        assignmentDegree constraintDegree degreeBound nodes direction pivot edgeRule₀ edgeRule₁ r
        proof ⟨localView, hlocal⟩)
  have hCBnonneg :
      0 ≤ distanceToCode CB (fun q => proof (Sum.inr q)) :=
    distanceToCode_nonneg _ _
  calc
    (Fintype.card (algebraicQuerySlot F l n H) : ℝ) /
          (Fintype.card (algebraicQuerySlot F l n H ⊕
            proximityQuerySlot direction pivot r.lowLine assignmentPoint) : ℝ) *
        distanceToCode
          {view : algebraicQuerySlot F l n H → F |
            algebraicTestFieldAccepts pivot assignmentDegree constraintDegree nodes
              edgeRule₀ edgeRule₁ r view}
          decoded ≤
        (Fintype.card (algebraicQuerySlot F l n H) : ℝ) /
            (Fintype.card (algebraicQuerySlot F l n H ⊕
              proximityQuerySlot direction pivot r.lowLine assignmentPoint) : ℝ) *
          distanceToCode CA (fun q => proof (Sum.inl q)) := by
      exact mul_le_mul_of_nonneg_left hfield (by positivity)
    _ ≤
        (Fintype.card (algebraicQuerySlot F l n H) : ℝ) /
            (Fintype.card (algebraicQuerySlot F l n H ⊕
              proximityQuerySlot direction pivot r.lowLine assignmentPoint) : ℝ) *
          distanceToCode CA (fun q => proof (Sum.inl q)) +
        (Fintype.card (proximityQuerySlot direction pivot r.lowLine assignmentPoint) : ℝ) /
            (Fintype.card (algebraicQuerySlot F l n H ⊕
              proximityQuerySlot direction pivot r.lowLine assignmentPoint) : ℝ) *
          distanceToCode CB (fun q => proof (Sum.inr q)) := by
      exact le_add_of_nonneg_right (mul_nonneg (by positivity) hCBnonneg)
    _ = distanceToCode
        {view : (algebraicQuerySlot F l n H ⊕
            proximityQuerySlot direction pivot r.lowLine assignmentPoint) →
          Fin (2 ^ answerBits) |
          shortQueryAccepts basis hh4 assignmentPoint hbits assignmentDegree constraintDegree
            degreeBound nodes direction pivot edgeRule₀ edgeRule₁ r view}
        proof := hweighted.symm

/-- If some local view is accepted and the algebraic symbol of `proof` at slot `q` does not decode
to a field element, then `proof` is at distance at least `1 / (|A| + |B|)` from the accepted
views. -/
theorem shortQueryDistanceToAccept_ge_inv_card_of_invalid
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {f H K l n answerBits : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (assignmentPoint : Fin K → (Fin (n + 1) → F))
    (hbits : 2 ≤ 2 ^ answerBits)
    (assignmentDegree constraintDegree degreeBound : ℕ)
    (nodes : Fin H → F)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (r : AlgebraicTestRandom F Y l n H pivot)
    [Fintype (algebraicQuerySlot F l n H)]
    [DecidableEq (algebraicQuerySlot F l n H)]
    [Fintype (proximityQuerySlot direction pivot r.lowLine assignmentPoint)]
    [DecidableEq (proximityQuerySlot direction pivot r.lowLine assignmentPoint)]
    [Nonempty (algebraicQuerySlot F l n H)]
    [Nonempty (proximityQuerySlot direction pivot r.lowLine assignmentPoint)]
    (proof : (algebraicQuerySlot F l n H ⊕
        proximityQuerySlot direction pivot r.lowLine assignmentPoint) →
      Fin (2 ^ answerBits))
    (haccepted : ∃ localView : (algebraicQuerySlot F l n H ⊕
        proximityQuerySlot direction pivot r.lowLine assignmentPoint) →
      Fin (2 ^ answerBits),
      shortQueryAccepts basis hh4 assignmentPoint hbits assignmentDegree constraintDegree
        degreeBound nodes direction pivot edgeRule₀ edgeRule₁ r localView)
    (q : algebraicQuerySlot F l n H)
    (hdecode : fieldSymbolDecode (F := F) (proof (Sum.inl q)) = none) :
    1 / (Fintype.card (algebraicQuerySlot F l n H ⊕
        proximityQuerySlot direction pivot r.lowLine assignmentPoint) : ℝ) ≤
      distanceToCode
        {view : (algebraicQuerySlot F l n H ⊕
            proximityQuerySlot direction pivot r.lowLine assignmentPoint) →
          Fin (2 ^ answerBits) |
          shortQueryAccepts basis hh4 assignmentPoint hbits assignmentDegree constraintDegree
            degreeBound nodes direction pivot edgeRule₀ edgeRule₁ r view}
        proof := by
  rcases haccepted with ⟨localView, hlocal⟩
  change
            algebraicTestBinaryAccepts pivot assignmentDegree constraintDegree nodes
      edgeRule₀ edgeRule₁ r
        (fun q => localView (Sum.inl q)) ∧
      structuredProximityAccepts basis hh4 assignmentPoint hbits degreeBound
        direction pivot r.lowLine (fun q => localView (Sum.inr q)) at hlocal
  let CA : Set (algebraicQuerySlot F l n H → Fin (2 ^ answerBits)) :=
    {view | algebraicTestBinaryAccepts pivot assignmentDegree constraintDegree nodes
      edgeRule₀ edgeRule₁ r view}
  let CB : Set (proximityQuerySlot direction pivot r.lowLine assignmentPoint →
      Fin (2 ^ answerBits)) :=
    {view | structuredProximityAccepts basis hh4 assignmentPoint hbits degreeBound
      direction pivot r.lowLine view}
  have hCA : CA.Nonempty := by
    refine ⟨fun q => localView (Sum.inl q), ?_⟩
    exact hlocal.1
  have hbad :
      1 / (Fintype.card (algebraicQuerySlot F l n H) : ℝ) ≤
        distanceToCode CA (fun q => proof (Sum.inl q)) := by
    simpa [CA] using
      (algebraicTestBinaryDistance_ge_inv_card_of_invalid
        pivot assignmentDegree constraintDegree nodes edgeRule₀ edgeRule₁ r
        (fun q => proof (Sum.inl q)) q hdecode (by simpa [CA] using hCA))
  have hweighted :
      distanceToCode
          {view : (algebraicQuerySlot F l n H ⊕
              proximityQuerySlot direction pivot r.lowLine assignmentPoint) →
            Fin (2 ^ answerBits) |
            shortQueryAccepts basis hh4 assignmentPoint hbits assignmentDegree constraintDegree
              degreeBound nodes direction pivot edgeRule₀ edgeRule₁ r view}
          proof =
        (Fintype.card (algebraicQuerySlot F l n H) : ℝ) /
            (Fintype.card (algebraicQuerySlot F l n H ⊕
              proximityQuerySlot direction pivot r.lowLine assignmentPoint) : ℝ) *
          distanceToCode CA (fun q => proof (Sum.inl q)) +
        (Fintype.card (proximityQuerySlot direction pivot r.lowLine assignmentPoint) : ℝ) /
            (Fintype.card (algebraicQuerySlot F l n H ⊕
              proximityQuerySlot direction pivot r.lowLine assignmentPoint) : ℝ) *
          distanceToCode CB (fun q => proof (Sum.inr q)) := by
    simpa [CA, CB] using
      (shortQueryDistanceToAccept_eq_weighted basis hh4 assignmentPoint hbits
        assignmentDegree constraintDegree degreeBound nodes direction pivot edgeRule₀ edgeRule₁ r
        proof ⟨localView, hlocal⟩)
  have hApos :
      (0 : ℝ) < (Fintype.card (algebraicQuerySlot F l n H) : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (algebraicQuerySlot F l n H))
  have hfullpos :
      (0 : ℝ) < (Fintype.card (algebraicQuerySlot F l n H ⊕
        proximityQuerySlot direction pivot r.lowLine assignmentPoint) : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (algebraicQuerySlot F l n H ⊕
      proximityQuerySlot direction pivot r.lowLine assignmentPoint))
  have hcoef :
      1 / (Fintype.card (algebraicQuerySlot F l n H ⊕
          proximityQuerySlot direction pivot r.lowLine assignmentPoint) : ℝ) =
        (Fintype.card (algebraicQuerySlot F l n H) : ℝ) /
            (Fintype.card (algebraicQuerySlot F l n H ⊕
              proximityQuerySlot direction pivot r.lowLine assignmentPoint) : ℝ) *
          (1 / (Fintype.card (algebraicQuerySlot F l n H) : ℝ)) := by
    field_simp [ne_of_gt hApos, ne_of_gt hfullpos]
  have hCBnonneg :
      0 ≤ distanceToCode CB (fun q => proof (Sum.inr q)) :=
    distanceToCode_nonneg _ _
  calc
    1 / (Fintype.card (algebraicQuerySlot F l n H ⊕
        proximityQuerySlot direction pivot r.lowLine assignmentPoint) : ℝ) =
        (Fintype.card (algebraicQuerySlot F l n H) : ℝ) /
            (Fintype.card (algebraicQuerySlot F l n H ⊕
              proximityQuerySlot direction pivot r.lowLine assignmentPoint) : ℝ) *
          (1 / (Fintype.card (algebraicQuerySlot F l n H) : ℝ)) := hcoef
    _ ≤
        (Fintype.card (algebraicQuerySlot F l n H) : ℝ) /
            (Fintype.card (algebraicQuerySlot F l n H ⊕
              proximityQuerySlot direction pivot r.lowLine assignmentPoint) : ℝ) *
          distanceToCode CA (fun q => proof (Sum.inl q)) := by
      exact mul_le_mul_of_nonneg_left hbad (by positivity)
    _ ≤
        (Fintype.card (algebraicQuerySlot F l n H) : ℝ) /
            (Fintype.card (algebraicQuerySlot F l n H ⊕
              proximityQuerySlot direction pivot r.lowLine assignmentPoint) : ℝ) *
          distanceToCode CA (fun q => proof (Sum.inl q)) +
        (Fintype.card (proximityQuerySlot direction pivot r.lowLine assignmentPoint) : ℝ) /
            (Fintype.card (algebraicQuerySlot F l n H ⊕
              proximityQuerySlot direction pivot r.lowLine assignmentPoint) : ℝ) *
          distanceToCode CB (fun q => proof (Sum.inr q)) := by
      exact le_add_of_nonneg_right (mul_nonneg (by positivity) hCBnonneg)
    _ = distanceToCode
        {view : (algebraicQuerySlot F l n H ⊕
            proximityQuerySlot direction pivot r.lowLine assignmentPoint) →
          Fin (2 ^ answerBits) |
          shortQueryAccepts basis hh4 assignmentPoint hbits assignmentDegree constraintDegree
            degreeBound nodes direction pivot edgeRule₀ edgeRule₁ r view}
        proof := hweighted.symm

end
end
end PCP.BGHSV04
