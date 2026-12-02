import PCP.BGHSV05.PhysicalCircuit.Binary
import PCP.BGHSV05.Circuit.SharedPresentation

/-!
# Circuit presentation of the binary balanced local verifier

This file converts the shared Boolean circuit `structuredPhysicalFullBinaryLocalSharedCircuitTiled`
into a `CircuitPresentation`: one straight-line circuit per randomness `R`, accepting exactly the
binary answers that satisfy `binaryAcceptLocal` for the Spielman-code binary lift of the relabeled
balanced Main-Construct verifier.
-/

namespace PCP.BGHSV05
section

open PCP.BGHSV04 Codes.Spielman

noncomputable section

/-- The local predicate `binaryAcceptLocal` of the binary balanced Main-Construct verifier has a
`CircuitPresentation` with at most `max queryCount (3 + 7 · gateCost)` gates, where
`gateCost = structuredPhysicalFullBinaryLocalCircuitCost`. The hypotheses on `|F|` are those of
`structuredPhysicalFullBinaryLocalSharedCircuitTiled_eval_eq_true_iff`, with the direction
condition required for every randomness. -/
theorem exists_structuredPhysicalFullBinaryLocalCircuitPresentationTiled
    (w L : ℕ) {F Y : Type} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] [Fintype Y]
    {K f l n h assignmentDegree constraintDegree degreeBound : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hl : 0 < l) (hK : 0 < K) (hL : 0 < L)
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (hbits : 2 ≤ 2 ^ (Fintype.card (proofOracleSlot l (n + 1)) * f))
    (hA : 0 < Fintype.card (proofOracleSlot l (n + 1)) * f)
    (shiftHeight : ℕ)
    (nodes : Fin h → F)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (psi1 : MvPolynomial (Fin 4) F)
    (gatePolynomial : Fin l → MvPolynomial (Fin (n + 1)) F)
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (hAssignmentMargin : 100 * (assignmentDegree + 1) ≤ Fintype.card F)
    (hConstraintMargin : 100 * (constraintDegree + 1) ≤ Fintype.card F)
    (hProximityMargin : 100 * (degreeBound + 1) ≤ Fintype.card F)
    (hh : h ≤ Fintype.card F)
    (hdir : ∀ R : GeneralTestRandom F Y l n h pivot,
      direction R.1.lowLine.fst (pivot R.1.lowLine.fst) ≠ 0) :
    let symbolVerifier :=
      relabelProofQueryVerifier
        (bundledPhysicalGeneralFullBalancedQueryVerifierTiled w L
          (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
          (degreeBound := degreeBound) basis hh4 hl hK inputPoint
          (bundleBasisSymbol_card (proofOracleSlot l (n + 1)) basis).le hbits shiftHeight nodes
          direction pivot nextLayer edgeFlag edgeNudge
          (structuredEdgeRule₀ basis hh4) (structuredEdgeRule₁ psi1 gatePolynomial)
          assignment constraint)
        (structuredToLegacyBundleEquiv (proofOracleSlot l (n + 1)) basis)
    let mixedVerifier := symbolQueryLift symbolVerifier hbits
    let queryCount := binaryQueryCount
      (Fintype.card (proofOracleSlot l (n + 1)) * f)
      (balancedQueryCount (bundledPhysicalGeneralFullQueryCountTiled w F h) L)
    let gateCost := structuredPhysicalFullBinaryLocalCircuitCost w L
      (l := l) (n := n) (h := h) basis hh4 psi1
    Nonempty (CircuitPresentation
      (Unit × GeneralTestRandom F Y l n h pivot) queryCount
      (max queryCount (3 + 7 * gateCost))
      (fun p answers => binaryAcceptLocal mixedVerifier hA p.1 p.2 answers)) := by
  dsimp only
  let C : Unit × GeneralTestRandom F Y l n h pivot →
      SharedBinaryEncoderCircuit
        (binaryQueryCount (Fintype.card (proofOracleSlot l (n + 1)) * f)
          (balancedQueryCount (bundledPhysicalGeneralFullQueryCountTiled w F h) L)) 1 :=
    fun p => structuredPhysicalFullBinaryLocalSharedCircuitTiled w L
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hl hK hL inputPoint hbits hA shiftHeight
      nodes direction pivot nextLayer edgeFlag edgeNudge psi1 gatePolynomial assignment
      constraint p.2
  have hQ : 0 < binaryQueryCount
      (Fintype.card (proofOracleSlot l (n + 1)) * f)
      (balancedQueryCount (bundledPhysicalGeneralFullQueryCountTiled w F h) L) := by
    unfold binaryQueryCount balancedQueryCount
    exact Nat.mul_pos
      (Nat.mul_pos (bundledPhysicalGeneralFullQueryCountTiled_pos w F h) hL)
      (Nat.add_pos_left hA _)
  refine exists_circuitPresentation_of_sharedCircuit hQ C ?_ ?_
  · intro p
    exact structuredPhysicalFullBinaryLocalSharedCircuitTiled_size_le_cost
      w L basis hh4 hl hK hL inputPoint hbits hA shiftHeight nodes direction pivot
      nextLayer edgeFlag edgeNudge psi1 gatePolynomial assignment constraint p.2
  · rintro ⟨⟨⟩, R⟩ answers
    have hdec : ∀ z : Fin 2, eccFinTwoToBool z = decide (z = 1) := by decide
    simpa only [hdec] using
      (structuredPhysicalFullBinaryLocalSharedCircuitTiled_eval_eq_true_iff
        w L basis hh4 hl hK hL inputPoint hbits hA shiftHeight nodes direction pivot
        nextLayer edgeFlag edgeNudge psi1 gatePolynomial assignment constraint R
        hAssignmentMargin hConstraintMargin hProximityMargin hh (hdir R) answers).symm

end

end
end PCP.BGHSV05
