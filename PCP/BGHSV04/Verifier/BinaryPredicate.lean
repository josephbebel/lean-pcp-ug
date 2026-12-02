import PCP.BGHSV04.Verifier.CommonView
import PCP.BGHSV04.Verifier.TestPredicates
import PCP.BGHSV04.Verifier.FieldEncoding
import PCP.RobustLTC.CBound

/-!
# Binary local predicates for the four algebraic tests

The proof oracle stores field symbols as binary strings, so the field-valued predicates of the
four algebraic tests (Low-Degree, Edge Consistency, Zero Propagation and Identity) apply only after
decoding. This file defines the field predicate `algebraicTestFieldAccepts` on the common query
slots, and the binary predicate `algebraicTestBinaryAccepts`, which requires every binary answer
to decode to a field view satisfying it. It then compares distances to the two accepting sets:
an undecodable symbol already costs one coordinate, and a fully decodable view is at least as far
from the binary accepting set as its decoding is from the field accepting set. It does not assert
completeness or soundness of the predicates.
-/

namespace PCP.BGHSV04
section

open PCP.RobustLTC

noncomputable section

/-- The field-valued local predicate of the four algebraic tests on a common view: the
assignment and constraint lines pass the low-degree test, every edge-consistency query is
satisfied, the zero-propagation check holds, and both components of the identity query are `0`. -/
def algebraicTestFieldAccepts
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h : ℕ}
    (pivot : Y → Fin (n + 1))
    (assignmentDegree constraintDegree : ℕ) (nodes : Fin h → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (r : AlgebraicTestRandom F Y l n h pivot)
    (view : algebraicQuerySlot F l n h → F) : Prop :=
  (∀ i : Fin l,
    lowDegreeLineAccepts assignmentDegree
      (fun t : F => view (Sum.inl (Sum.inl (i, t))))) ∧
  (∀ i : Fin l, ∀ j : Fin (n + 2), ∀ b : Fin 2,
    lowDegreeLineAccepts constraintDegree
      (fun t : F => view (Sum.inl (Sum.inr (i, j, b, t))))) ∧
  (∀ i : Fin l, ∀ t : F,
    edgeConsistencyAccepts edgeRule₀ edgeRule₁
      (fun k : Fin 5 => view (Sum.inr (Sum.inl (i, k, t))))
      (i, lastCoordinateFiberPoint r.edgeFiber t)) ∧
  (PCP.BGHSV04.zeroPropagationQueryAccepts constraintDegree nodes
    (fun t : F =>
      view (Sum.inr (Sum.inr (Sum.inl (Sum.inl ((1 : Fin 2), t))))))
    (fun t : F =>
      view (Sum.inr (Sum.inr (Sum.inl (Sum.inl ((0 : Fin 2), t))))))
    (fun k : Fin h =>
      view (Sum.inr (Sum.inr (Sum.inl (Sum.inr k)))))) ∧
  (∀ i : Fin l, ∀ t : F,
    view (Sum.inr (Sum.inr (Sum.inr (i, (0 : Fin 2), t)))) = 0 ∧
    view (Sum.inr (Sum.inr (Sum.inr (i, (1 : Fin 2), t)))) = 0)

/-- The binary local predicate: every binary symbol of the view decodes to a field element, and
the decoded view satisfies `algebraicTestFieldAccepts`. -/
def algebraicTestBinaryAccepts
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h answerBits : ℕ}
    (pivot : Y → Fin (n + 1))
    (assignmentDegree constraintDegree : ℕ) (nodes : Fin h → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (r : AlgebraicTestRandom F Y l n h pivot)
    (view : algebraicQuerySlot F l n h → Fin (2 ^ answerBits)) : Prop :=
  ∃ fieldView : algebraicQuerySlot F l n h → F,
    (∀ q, fieldSymbolDecode (view q) = some (fieldView q)) ∧
      algebraicTestFieldAccepts pivot assignmentDegree constraintDegree nodes
        edgeRule₀ edgeRule₁ r fieldView

theorem algebraicTestBinaryAccepts_of_fieldView
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h answerBits : ℕ}
    (pivot : Y → Fin (n + 1))
    (assignmentDegree constraintDegree : ℕ) (nodes : Fin h → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (r : AlgebraicTestRandom F Y l n h pivot)
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (fieldView : algebraicQuerySlot F l n h → F)
    (hfield : algebraicTestFieldAccepts pivot assignmentDegree constraintDegree nodes
      edgeRule₀ edgeRule₁ r fieldView) :
    algebraicTestBinaryAccepts pivot assignmentDegree constraintDegree nodes
      edgeRule₀ edgeRule₁ r (fun q => fieldSymbolEncode hcard (fieldView q)) := by
  refine ⟨fieldView, ?_, hfield⟩
  intro q
  exact fieldSymbolDecode_encode hcard (fieldView q)

/-- A view with an undecodable symbol is at relative distance at least `1 / |slots|` from the
binary accepting set. -/
theorem algebraicTestBinaryDistance_ge_inv_card_of_invalid
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h answerBits : ℕ}
    (pivot : Y → Fin (n + 1))
    (assignmentDegree constraintDegree : ℕ)
    (nodes : Fin h → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (r : AlgebraicTestRandom F Y l n h pivot)
    [Fintype (algebraicQuerySlot F l n h)]
    [DecidableEq (algebraicQuerySlot F l n h)]
    [Nonempty (algebraicQuerySlot F l n h)]
    (view : algebraicQuerySlot F l n h → Fin (2 ^ answerBits))
    (q : algebraicQuerySlot F l n h)
    (hdecode : fieldSymbolDecode (F := F) (view q) = none)
    (hC : ({view : algebraicQuerySlot F l n h → Fin (2 ^ answerBits) |
      algebraicTestBinaryAccepts pivot assignmentDegree constraintDegree nodes
        edgeRule₀ edgeRule₁ r view}).Nonempty) :
    1 / (Fintype.card (algebraicQuerySlot F l n h) : ℝ) ≤
      distanceToCode
        {view : algebraicQuerySlot F l n h → Fin (2 ^ answerBits) |
          algebraicTestBinaryAccepts pivot assignmentDegree constraintDegree nodes
            edgeRule₀ edgeRule₁ r view}
        view := by
  apply CBound.distanceToCode_ge_inv_card_of_not_mem hC
  intro hmem
  change algebraicTestBinaryAccepts pivot assignmentDegree constraintDegree nodes
    edgeRule₀ edgeRule₁ r view at hmem
  rcases hmem with ⟨fieldView, hfield, _⟩
  have hq := hfield q
  rw [hdecode] at hq
  cases hq

/-- If every symbol of a view decodes, the binary view is at least as far from the binary accepting
set as its decoding is from the field accepting set. -/
theorem algebraicTestBinaryDistance_ge_fieldDistance_of_valid
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h answerBits : ℕ}
    (pivot : Y → Fin (n + 1))
    (assignmentDegree constraintDegree : ℕ)
    (nodes : Fin h → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (r : AlgebraicTestRandom F Y l n h pivot)
    [Fintype (algebraicQuerySlot F l n h)]
    [DecidableEq (algebraicQuerySlot F l n h)]
    [Nonempty (algebraicQuerySlot F l n h)]
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (view : algebraicQuerySlot F l n h → Fin (2 ^ answerBits))
    (decoded : algebraicQuerySlot F l n h → F)
    (hdecode : ∀ q, fieldSymbolDecode (F := F) (view q) = some (decoded q))
    (hC : ({view : algebraicQuerySlot F l n h → Fin (2 ^ answerBits) |
      algebraicTestBinaryAccepts pivot assignmentDegree constraintDegree nodes
        edgeRule₀ edgeRule₁ r view}).Nonempty) :
    distanceToCode
        {view : algebraicQuerySlot F l n h → F |
          algebraicTestFieldAccepts pivot assignmentDegree constraintDegree nodes
            edgeRule₀ edgeRule₁ r view}
        decoded ≤
      distanceToCode
        {view : algebraicQuerySlot F l n h → Fin (2 ^ answerBits) |
          algebraicTestBinaryAccepts pivot assignmentDegree constraintDegree nodes
            edgeRule₀ edgeRule₁ r view}
        view := by
  obtain ⟨c, hc, hmin⟩ := PCP.RobustLTC.Proximity.exists_closest_word
    (C := {view : algebraicQuerySlot F l n h → Fin (2 ^ answerBits) |
      algebraicTestBinaryAccepts pivot assignmentDegree constraintDegree nodes
        edgeRule₀ edgeRule₁ r view}) (r := view) hC
  rcases hc with ⟨fieldView, hcdecode, hfield⟩
  have hfield_le := distanceToCode_le (C := {view : algebraicQuerySlot F l n h → F |
      algebraicTestFieldAccepts pivot assignmentDegree constraintDegree nodes
        edgeRule₀ edgeRule₁ r view}) (r := decoded) (c := fieldView) hfield
  have hview_encode :
      (fun q => fieldSymbolEncode hcard (decoded q)) = view := by
    funext q
    exact fieldSymbolEncode_decode_of_some hcard (hdecode q)
  have hc_encode :
      (fun q => fieldSymbolEncode hcard (fieldView q)) = c := by
    funext q
    exact fieldSymbolEncode_decode_of_some hcard (hcdecode q)
  have hham :
      hammingDistance decoded fieldView = hammingDistance view c := by
    unfold hammingDistance
    apply congrArg Finset.card
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← congrFun hview_encode q, ← congrFun hc_encode q]
    exact (fieldSymbolEncode_injective hcard).ne_iff.symm
  rw [hmin]
  exact hfield_le.trans (by
    unfold relativeDistance
    rw [hham])

/-- Case split for a fixed random string: either some symbol is undecodable and the distance is at
least `1 / |slots|`, or the view decodes and its distance dominates the field distance of the
decoding. -/
theorem algebraicTestBinaryDistance_ge_invalid_or_field
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h answerBits : ℕ}
    (pivot : Y → Fin (n + 1))
    (assignmentDegree constraintDegree : ℕ)
    (nodes : Fin h → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (r : AlgebraicTestRandom F Y l n h pivot)
    [Fintype (algebraicQuerySlot F l n h)]
    [DecidableEq (algebraicQuerySlot F l n h)]
    [Nonempty (algebraicQuerySlot F l n h)]
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (view : algebraicQuerySlot F l n h → Fin (2 ^ answerBits))
    (hC : ({view : algebraicQuerySlot F l n h → Fin (2 ^ answerBits) |
      algebraicTestBinaryAccepts pivot assignmentDegree constraintDegree nodes
        edgeRule₀ edgeRule₁ r view}).Nonempty) :
    (∃ q, fieldSymbolDecode (F := F) (view q) = none ∧
      1 / (Fintype.card (algebraicQuerySlot F l n h) : ℝ) ≤
        distanceToCode
          {view : algebraicQuerySlot F l n h → Fin (2 ^ answerBits) |
            algebraicTestBinaryAccepts pivot assignmentDegree constraintDegree nodes
              edgeRule₀ edgeRule₁ r view}
          view) ∨
    (∃ decoded : algebraicQuerySlot F l n h → F,
      (∀ q, fieldSymbolDecode (F := F) (view q) = some (decoded q)) ∧
      distanceToCode
          {view : algebraicQuerySlot F l n h → F |
      algebraicTestFieldAccepts pivot assignmentDegree constraintDegree nodes
              edgeRule₀ edgeRule₁ r view}
          decoded ≤
        distanceToCode
          {view : algebraicQuerySlot F l n h → Fin (2 ^ answerBits) |
      algebraicTestBinaryAccepts pivot assignmentDegree constraintDegree nodes
              edgeRule₀ edgeRule₁ r view}
          view) := by
  classical
  by_cases hvalid : ∀ q, ∃ x, fieldSymbolDecode (F := F) (view q) = some x
  · right
    let decoded : algebraicQuerySlot F l n h → F := fun q => Classical.choose (hvalid q)
    have hdecode : ∀ q, fieldSymbolDecode (F := F) (view q) = some (decoded q) := by
      intro q
      exact Classical.choose_spec (hvalid q)
    exact ⟨decoded, hdecode,
      algebraicTestBinaryDistance_ge_fieldDistance_of_valid pivot assignmentDegree
        constraintDegree nodes edgeRule₀ edgeRule₁ r hcard view decoded hdecode hC⟩
  · left
    have hbad : ∃ q, ¬ ∃ x, fieldSymbolDecode (F := F) (view q) = some x := by
      exact Classical.not_forall.mp hvalid
    rcases hbad with ⟨q, hq⟩
    have hnone : fieldSymbolDecode (F := F) (view q) = none := by
      cases hd : fieldSymbolDecode (F := F) (view q) with
      | none => rfl
      | some x => exact (hq ⟨x, hd⟩).elim
    exact ⟨q, hnone,
      algebraicTestBinaryDistance_ge_inv_card_of_invalid pivot assignmentDegree
        constraintDegree nodes edgeRule₀ edgeRule₁ r view q hnone hC⟩

end

end
end PCP.BGHSV04
