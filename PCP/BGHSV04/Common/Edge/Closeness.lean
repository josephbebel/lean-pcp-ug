import PCP.BGHSV04.Common.CaseSplit
import PCP.BGHSV04.Structured.NeighborAffine

/-!
# Lemma 8.8, edge alternative: closeness on the queried points

The edge test of the common two-index verifier reads the two first-row constraint tables of a
layer `i`, the assignment table of `i`, and the assignment table of the successor layer at two
points `x` and `γ₁ x`. This file turns relative-distance bounds `≤ τ` on these tables into bounds
`≤ τ` on the probability of each of the five mismatch events. The event at `γ₁ x` has the same
probability as the one at `x` because `structuredNeighborOneAt` is a bijection
(`relativeDistance_comp_structuredNeighborOneAt`).
-/

namespace PCP.BGHSV04
section

open PCP.MRLowDegree
open PCP.RobustLTC

noncomputable section

/-- If the successor-layer assignment table is `τ`-close to its polynomial, then the mismatch
events at `x` and at `structuredNeighborOneAt … x` both have probability at most `τ`. -/
theorem commonTwoIndex_successorAssignment_events_le_of_relativeDistance
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F]
    {f h l : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hhf : h ≤ f) (hm : 0 < 1) (hhh : 0 < h) (hl : 0 < l)
    (assignment : Fin l → (Fin 1 → F) → F)
    (A : Fin l → MvPolynomial (Fin 1) F)
    (i : Fin l) (τ : ℝ)
    (hclose : relativeDistance (assignment (wrappedDeBruijnLayerSuccessor hl i))
        (fun x => MvPolynomial.eval x
          (A (wrappedDeBruijnLayerSuccessor hl i))) ≤ τ) :
    Probability.eventProb (fun x : Fin 1 → F =>
        assignment (wrappedDeBruijnLayerSuccessor hl i) x ≠
          MvPolynomial.eval x (A (wrappedDeBruijnLayerSuccessor hl i))) ≤ τ ∧
      Probability.eventProb (fun x : Fin 1 → F =>
        assignment (wrappedDeBruijnLayerSuccessor hl i)
            (structuredNeighborOneAt basis hhf hm hhh i.1 x) ≠
          MvPolynomial.eval
            (structuredNeighborOneAt basis hhf hm hhh i.1 x)
            (A (wrappedDeBruijnLayerSuccessor hl i))) ≤ τ := by
  have hrel (r s : (Fin 1 → F) → F) :
      relativeDistance r s = Probability.eventProb (fun x => r x ≠ s x) := by
    unfold relativeDistance hammingDistance
    rw [Probability.eventProb_eq_filter_card_div]
    simp
  constructor
  · rw [← hrel]
    exact hclose
  · have htransport := relativeDistance_comp_structuredNeighborOneAt
      basis hhf hm hhh i.1
      (assignment (wrappedDeBruijnLayerSuccessor hl i))
      (fun x => MvPolynomial.eval x
        (A (wrappedDeBruijnLayerSuccessor hl i)))
    calc
      Probability.eventProb (fun x : Fin 1 → F =>
          assignment (wrappedDeBruijnLayerSuccessor hl i)
              (structuredNeighborOneAt basis hhf hm hhh i.1 x) ≠
            MvPolynomial.eval
              (structuredNeighborOneAt basis hhf hm hhh i.1 x)
              (A (wrappedDeBruijnLayerSuccessor hl i))) =
          relativeDistance
            (fun x => assignment (wrappedDeBruijnLayerSuccessor hl i)
              (structuredNeighborOneAt basis hhf hm hhh i.1 x))
            (fun x => MvPolynomial.eval
              (structuredNeighborOneAt basis hhf hm hhh i.1 x)
              (A (wrappedDeBruijnLayerSuccessor hl i))) := by
                rw [hrel]
      _ = relativeDistance (assignment (wrappedDeBruijnLayerSuccessor hl i))
          (fun x => MvPolynomial.eval x
            (A (wrappedDeBruijnLayerSuccessor hl i))) := htransport
      _ ≤ τ := hclose

/-- If the two first-row constraint tables of layer `i` and the assignment tables of `i` and its
successor are `τ`-close to their polynomials, then each of the five mismatch events read by the
edge test (the two constraint entries, the assignment at `i`, and the successor assignment at `x`
and at its structured neighbour) has probability at most `τ`. -/
theorem commonTwoIndex_edge_closeness_events_le
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F]
    {f h l : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hhf : h ≤ f) (hhh : 0 < h) (hl : 0 < l)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (A : Fin l → MvPolynomial (Fin 1) F)
    (P : Fin l → Fin (1 + 1) → Fin 2 → MvPolynomial (Fin 1) F)
    (i : Fin l) (τ : ℝ)
    (hP₀ : relativeDistance (constraint i 0 0)
        (fun x => MvPolynomial.eval x (P i 0 0)) ≤ τ)
    (hP₁ : relativeDistance (constraint i 0 1)
        (fun x => MvPolynomial.eval x (P i 0 1)) ≤ τ)
    (hA : relativeDistance (assignment i)
        (fun x => MvPolynomial.eval x (A i)) ≤ τ)
    (hAnext : relativeDistance
        (assignment (wrappedDeBruijnLayerSuccessor hl i))
        (fun x => MvPolynomial.eval x
          (A (wrappedDeBruijnLayerSuccessor hl i))) ≤ τ) :
    Probability.eventProb (fun x : Fin 1 → F =>
        bundledFieldOracle assignment constraint x (constraintSlot i 0 0) ≠
          MvPolynomial.eval x (P i 0 0)) ≤ τ ∧
      Probability.eventProb (fun x : Fin 1 → F =>
        bundledFieldOracle assignment constraint x (constraintSlot i 0 1) ≠
          MvPolynomial.eval x (P i 0 1)) ≤ τ ∧
      Probability.eventProb (fun x : Fin 1 → F =>
        bundledFieldOracle assignment constraint x (assignmentSlot i) ≠
          MvPolynomial.eval x (A i)) ≤ τ ∧
      Probability.eventProb (fun x : Fin 1 → F =>
        bundledFieldOracle assignment constraint x
            (assignmentSlot (wrappedDeBruijnLayerSuccessor hl i)) ≠
          MvPolynomial.eval x (A (wrappedDeBruijnLayerSuccessor hl i))) ≤ τ ∧
      Probability.eventProb (fun x : Fin 1 → F =>
        bundledFieldOracle assignment constraint
            (structuredNeighborOneAt basis hhf (Nat.succ_pos 0) hhh i.1 x)
            (assignmentSlot (wrappedDeBruijnLayerSuccessor hl i)) ≠
          MvPolynomial.eval
            (structuredNeighborOneAt basis hhf (Nat.succ_pos 0) hhh i.1 x)
            (A (wrappedDeBruijnLayerSuccessor hl i))) ≤ τ := by
  have hrel (r s : (Fin 1 → F) → F) :
      relativeDistance r s = Probability.eventProb (fun x => r x ≠ s x) := by
    unfold relativeDistance hammingDistance
    rw [Probability.eventProb_eq_filter_card_div]
    simp
  have hP₀' : Probability.eventProb (fun x : Fin 1 → F =>
      constraint i 0 0 x ≠ MvPolynomial.eval x (P i 0 0)) ≤ τ := by
    rw [← hrel]
    exact hP₀
  have hP₁' : Probability.eventProb (fun x : Fin 1 → F =>
      constraint i 0 1 x ≠ MvPolynomial.eval x (P i 0 1)) ≤ τ := by
    rw [← hrel]
    exact hP₁
  have hA' : Probability.eventProb (fun x : Fin 1 → F =>
      assignment i x ≠ MvPolynomial.eval x (A i)) ≤ τ := by
    rw [← hrel]
    exact hA
  have hAnext' : Probability.eventProb (fun x : Fin 1 → F =>
      assignment (wrappedDeBruijnLayerSuccessor hl i) x ≠
        MvPolynomial.eval x (A (wrappedDeBruijnLayerSuccessor hl i))) ≤ τ := by
    rw [← hrel]
    exact hAnext
  obtain ⟨hAnextId, hAnextNeighbor⟩ :=
    commonTwoIndex_successorAssignment_events_le_of_relativeDistance
      basis hhf (Nat.succ_pos 0) hhh hl assignment A i τ hAnext
  exact ⟨by simpa [bundledFieldOracle, constraintSlot] using hP₀',
    by simpa [bundledFieldOracle, constraintSlot] using hP₁',
    by simpa [bundledFieldOracle, assignmentSlot] using hA',
    by simpa [bundledFieldOracle, assignmentSlot] using hAnextId,
    by simpa [bundledFieldOracle, assignmentSlot] using hAnextNeighbor⟩

end

end
end PCP.BGHSV04
