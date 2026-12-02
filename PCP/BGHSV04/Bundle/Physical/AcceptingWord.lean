import PCP.BGHSV04.Bundle.Physical.Verifier
import PCP.BGHSV04.Verifier.LocalAcceptingCode

/-!
# An accepting word for the bundled algebraic verifier

Set every assignment coordinate to zero and use the edge rule to fill the
two constraint coordinates at each edge query. The other branches use zero
bundles. The construction works with the shared two-line edge carrier.
-/

namespace PCP.BGHSV04

section

variable {F : Type*} [Field F] {l n : ℕ}

/-- A bundle for the two-line edge carrier with zero assignment coordinates. -/
def bundledPhysicalAcceptingEdgeSymbol
    (edgePoint : Fin l → F → (Fin (n + 1) → F))
    (edgeRule₀ edgeRule₁ : (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (q : Fin 2 × F) : bundledProofAlphabet F l (n + 1) :=
  fun slot => match slot with
  | Sum.inl _ => 0
  | Sum.inr (i, _, b) =>
      if b = 0 then edgeRule₀ (i, edgePoint i q.2) 0 0 0
      else edgeRule₁ (i, edgePoint i q.2) 0 0 0

/-- The edge bundles satisfy the edge rule even when two logical reads share an address. -/
theorem bundledPhysicalAcceptingEdgeSymbol_mem_edgeConsistencyCode
    (edgePoint : Fin l → F → (Fin (n + 1) → F))
    (edgeRule₀ edgeRule₁ : (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (nextLayer : Fin l → Fin l) (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (i : Fin l) (t : F) :
    (fun k => bundledPhysicalAcceptingEdgeSymbol edgePoint edgeRule₀ edgeRule₁
        (bundledPhysicalEdgeSlotIndex edgeFlag edgeNudge i t k)
        (bundledPhysicalAlgebraicEdgeSlot nextLayer i k)) ∈
      edgeConsistencyCode edgeRule₀ edgeRule₁ (i, edgePoint i t) := by
  refine ⟨?_, ?_⟩ <;>
    simp [bundledPhysicalAcceptingEdgeSymbol, bundledPhysicalEdgeSlotIndex,
      bundledPhysicalAlgebraicEdgeSlot, constraintSlot, assignmentSlot]

end

section

variable {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] {l n h : ℕ}

/-- A complete local word on the whole-symbol carrier. -/
def bundledPhysicalAlgebraicAcceptingWord
    (pivot : Y → Fin (n + 1))
    (edgeRule₀ edgeRule₁ : (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (r : AlgebraicTestRandom F Y l n h pivot) :
    bundledPhysicalAlgebraicQuerySlot F h → bundledProofAlphabet F l (n + 1)
  | Sum.inr (Sum.inl q) =>
      bundledPhysicalAcceptingEdgeSymbol (fun _ => lastCoordinateFiberPoint r.edgeFiber)
        edgeRule₀ edgeRule₁ q
  | Sum.inl _ | Sum.inr (Sum.inr _) => fun _ => 0

/-- Encoding the constructed word passes all four tests and the all-component
zero-propagation check. -/
theorem bundledPhysicalAlgebraicAcceptingWord_accepts
    {bundleBits : ℕ} (hcard : Fintype.card (bundledProofAlphabet F l (n + 1)) ≤ 2 ^ bundleBits)
    (pivot : Y → Fin (n + 1)) (assignmentDegree constraintDegree : ℕ) (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l) (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ : (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (r : AlgebraicTestRandom F Y l n h pivot) :
    bundledPhysicalAlgebraicBinaryAccepts pivot assignmentDegree constraintDegree nodes
      nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r
      (fun q => fieldSymbolEncode hcard (bundledPhysicalAlgebraicAcceptingWord pivot edgeRule₀ edgeRule₁ r q)) := by
  let view := bundledPhysicalAlgebraicAcceptingWord pivot edgeRule₀ edgeRule₁ r
  refine ⟨view, fun q => fieldSymbolDecode_encode hcard _, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i
      exact lowDegreeLineAccepts_zero assignmentDegree
    · intro i j b
      exact lowDegreeLineAccepts_zero constraintDegree
    · intro i t
      exact bundledPhysicalAcceptingEdgeSymbol_mem_edgeConsistencyCode
        (fun _ => lastCoordinateFiberPoint r.edgeFiber) edgeRule₀ edgeRule₁
        nextLayer edgeFlag edgeNudge i t
    · have h₀ := zeroPropagationQueryAccepts_zero (F := F) constraintDegree nodes
      simpa [bundledPhysicalAlgebraicFieldView, view, bundledPhysicalAlgebraicAcceptingWord] using h₀
    · intro i t
      exact ⟨rfl, rfl⟩
  · intro i b
    exact zeroPropagationQueryAccepts_zero constraintDegree nodes

/-- Every random tape of the bundled verifier has a local accepting word. -/
theorem bundledPhysicalAlgebraicVerifier_acceptLocal_nonempty
    {bundleBits : ℕ} (hcard : Fintype.card (bundledProofAlphabet F l (n + 1)) ≤ 2 ^ bundleBits)
    (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
    (assignmentDegree constraintDegree : ℕ) (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l) (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ : (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (r : AlgebraicTestRandom F Y l n h pivot) :
    ({w : Fin (bundledPhysicalAlgebraicQueryCount F h) → Fin (2 ^ bundleBits) |
      (bundledPhysicalAlgebraicVerifier hcard direction pivot assignmentDegree
        constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
        assignment constraint).acceptLocal () r w}).Nonempty := by
  let view := bundledPhysicalAlgebraicAcceptingWord pivot edgeRule₀ edgeRule₁ r
  refine ⟨fun j => fieldSymbolEncode hcard
    (view ((Fintype.equivFin (bundledPhysicalAlgebraicQuerySlot F h)).symm j)), ?_⟩
  simpa only [Set.mem_ofPred_eq, bundledPhysicalAlgebraicVerifier, Equiv.symm_apply_apply, view] using
    bundledPhysicalAlgebraicAcceptingWord_accepts hcard pivot assignmentDegree constraintDegree
      nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r

end

end PCP.BGHSV04
