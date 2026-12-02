import PCP.BGHSV05.PhysicalCircuit.ZeroPropagation

/-!
# Line, equality and interpolation circuit

This file conjoins the whole-line low-degree, terminal-zero and node-read circuits of
`PCP.BGHSV05.PhysicalCircuit.Equality` with the interpolation circuit of
`PCP.BGHSV05.PhysicalCircuit.ZeroPropagation`, and bounds its gate count. The last result,
`bundledPhysicalGeneralZeroPropagationAccepts_of_structuredPhysical`, shows that a word accepted by
these clauses passes the zero-propagation predicate `bundledPhysicalGeneralZeroPropagationAccepts`
of the bundled verifier.
-/

namespace PCP.BGHSV05
section

open Codes.Spielman
open Codes.Spielman.SharedBinaryEncoderCircuit
open PCP.BGHSV04

noncomputable section

/-- The conjunction of the whole-line low-degree, terminal-zero, node-read and interpolation
clauses. -/
def structuredPhysicalLineEqualityAndInterpolationAcceptsTiled
    (w : ℕ) {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {f l n h : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hl : 0 < l) (assignmentDegree constraintDegree degreeBound : ℕ)
    (nodes : Fin h → F)
    (view : Fin (Fintype.card (bundledPhysicalGeneralFullQuerySlotTiled w F h)) →
      Fin (2 ^ (Fintype.card (proofOracleSlot l (n + 1)) * f))) : Prop :=
  structuredPhysicalLineAndEqualityAcceptsTiled w basis hl assignmentDegree
      constraintDegree degreeBound nodes view ∧
    structuredPhysicalZeroInterpolationAcceptsTiled w basis view

/-- The conjunction of the line-and-equality circuit and the interpolation circuit. -/
noncomputable def structuredPhysicalLineEqualityAndInterpolationSharedCircuitTiled
    (w : ℕ) (F : Type) [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {f l n h : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hl : 0 < l) (assignmentDegree constraintDegree degreeBound : ℕ)
    (nodes : Fin h → F) :
    SharedBinaryEncoderCircuit
      (Fintype.card (bundledPhysicalGeneralFullQuerySlotTiled w F h) *
        (Fintype.card (proofOracleSlot l (n + 1)) * f)) 1 :=
  compose
    (parallel
      (structuredPhysicalLineAndEqualitySharedCircuitTiled w F basis hl assignmentDegree
        constraintDegree degreeBound nodes)
      (structuredPhysicalZeroInterpolationSharedCircuitTiled w F basis))
    andGateSharedCircuit

/-- When `100 (d + 1) ≤ |F|` for the three degree bounds and `h ≤ |F|`, the circuit accepts the
encoded word iff it satisfies `structuredPhysicalLineEqualityAndInterpolationAcceptsTiled`. -/
theorem structuredPhysicalLineEqualityAndInterpolationSharedCircuitTiled_eval_eq_true_iff
    (w : ℕ) (F : Type) [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {f l n h : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hl : 0 < l) (assignmentDegree constraintDegree degreeBound : ℕ)
    (nodes : Fin h → F)
    (hAssignmentMargin : 100 * (assignmentDegree + 1) ≤ Fintype.card F)
    (hConstraintMargin : 100 * (constraintDegree + 1) ≤ Fintype.card F)
    (hProximityMargin : 100 * (degreeBound + 1) ≤ Fintype.card F)
    (hh : h ≤ Fintype.card F)
    (view : Fin (Fintype.card (bundledPhysicalGeneralFullQuerySlotTiled w F h)) →
      Fin (2 ^ (Fintype.card (proofOracleSlot l (n + 1)) * f))) :
    (structuredPhysicalLineEqualityAndInterpolationSharedCircuitTiled
        w F basis hl assignmentDegree constraintDegree degreeBound nodes).evalOutputs
          (symbolWordBits view) 0 = true ↔
      structuredPhysicalLineEqualityAndInterpolationAcceptsTiled
        w basis hl assignmentDegree constraintDegree degreeBound nodes view := by
  rw [structuredPhysicalLineEqualityAndInterpolationSharedCircuitTiled,
    parallelDecisionAnd_eval_eq_true_iff,
    structuredPhysicalLineAndEqualitySharedCircuitTiled_eval_eq_true_iff
      w F basis hl assignmentDegree constraintDegree degreeBound nodes
      hAssignmentMargin hConstraintMargin hProximityMargin view,
    structuredPhysicalZeroInterpolationSharedCircuitTiled_eval_eq_true_iff
      w F basis hh view]
  rfl

theorem structuredPhysicalLineEqualityAndInterpolationSharedCircuitTiled_size
    (w : ℕ) (F : Type) [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {f l n h : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hl : 0 < l) (assignmentDegree constraintDegree degreeBound : ℕ)
    (nodes : Fin h → F) :
    (structuredPhysicalLineEqualityAndInterpolationSharedCircuitTiled
        (n := n) w F basis hl assignmentDegree constraintDegree degreeBound nodes).size =
      (structuredPhysicalLineAndEqualitySharedCircuitTiled
        (n := n) w F basis hl assignmentDegree constraintDegree degreeBound nodes).size +
        (structuredPhysicalZeroInterpolationSharedCircuitTiled
          (l := l) (n := n) (h := h) w F basis).size + 1 := by
  rw [structuredPhysicalLineEqualityAndInterpolationSharedCircuitTiled,
    compose_size, parallel_size, andGateSharedCircuit_size]

/-- Gate bound for the line, equality and interpolation circuit: the sum of the bounds of its
parts. -/
def structuredPhysicalLineEqualityAndInterpolationCircuitCost
    (F : Type) [Fintype F] (f l n h : ℕ) : ℕ :=
  structuredPhysicalLowDegreeCircuitCost f l n +
    (2 * Fintype.card (Fin l × (F × (Fin 2 × Fin f))) + 1) +
    (3 * Fintype.card
      (Fin l × (Fin (n + 1) × (Fin 2 × (Fin h × Fin f)))) + 1) + 2 +
    (l * ((n + 1) * 2) *
      (f * 2 ^ f * ((f + f) * (f + f)) +
        2 ^ f * (f + 1) ^ 2 * (f * (f + f)) + (3 * (2 ^ f * f) + 1)) +
      l * ((n + 1) * 2) + 1) + 1

/-- The line, equality and interpolation circuit has at most
`structuredPhysicalLineEqualityAndInterpolationCircuitCost F f l n h` gates. -/
theorem structuredPhysicalLineEqualityAndInterpolationSharedCircuitTiled_size_le
    (w : ℕ) (F : Type) [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {f l n h : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hl : 0 < l) (assignmentDegree constraintDegree degreeBound : ℕ)
    (nodes : Fin h → F) :
    (structuredPhysicalLineEqualityAndInterpolationSharedCircuitTiled
      (n := n) w F basis hl assignmentDegree constraintDegree degreeBound nodes).size ≤
      structuredPhysicalLineEqualityAndInterpolationCircuitCost F f l n h := by
  have hLineEquality := structuredPhysicalLineAndEqualitySharedCircuitTiled_size_le
    w F (n := n) (h := h) basis hl assignmentDegree constraintDegree degreeBound nodes
  have hInterpolation := structuredPhysicalZeroInterpolationSharedCircuitTiled_size_le
    w F (l := l) (n := n) (h := h) basis
  rw [structuredPhysicalLineEqualityAndInterpolationSharedCircuitTiled_size
    w F basis hl assignmentDegree constraintDegree degreeBound nodes]
  unfold structuredPhysicalLineEqualityAndInterpolationCircuitCost
  omega

/-- If the encoded word satisfies the line, equality and interpolation clauses, then the bundle
symbols at the zero-propagation queries satisfy all four conjuncts of the zero-propagation
predicate `bundledPhysicalGeneralZeroPropagationAccepts`. -/
theorem bundledPhysicalGeneralZeroPropagationAccepts_of_structuredPhysical
    (w : ℕ) (F : Type) [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {f l n h : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hl : 0 < l) (assignmentDegree constraintDegree degreeBound : ℕ)
    (nodes : Fin h → F)
    (view : Fin (Fintype.card (bundledPhysicalGeneralFullQuerySlotTiled w F h)) →
      Fin (2 ^ (Fintype.card (proofOracleSlot l (n + 1)) * f)))
    (haccept :
      structuredPhysicalLineEqualityAndInterpolationAcceptsTiled
        w basis hl assignmentDegree constraintDegree degreeBound nodes view) :
    bundledPhysicalGeneralZeroPropagationAccepts constraintDegree nodes
      (fun q =>
        (bundleBasisSymbolEquiv (proofOracleSlot l (n + 1)) basis).symm
          (view (Fintype.equivFin _
            (Sum.inl (Sum.inr (Sum.inr (Sum.inl q))))))) := by
  intro i c bit
  rcases haccept with ⟨⟨hlow, _, hnode⟩, hinterp⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [structuredPhysicalLowDegreeAcceptsTiled,
      structuredFullZeroLineSlotFin, bundledPhysicalZeroStage] using
        hlow.2.2.1 i c bit (1 : Fin 2)
  · simpa [structuredPhysicalLowDegreeAcceptsTiled,
      structuredFullZeroLineSlotFin, bundledPhysicalZeroStage] using
        hlow.2.2.1 i c bit (0 : Fin 2)
  · simpa [structuredPhysicalZeroInterpolationAcceptsTiled,
      structuredZeroCurrentValueTiled, structuredZeroNodeValueTiled,
      structuredFullZeroLineSlotFin] using hinterp i c bit
  · simpa [structuredPhysicalZeroNodeReadAcceptsTiled,
      structuredFullZeroLineSlotFin] using hnode i c bit

end

end
end PCP.BGHSV05
