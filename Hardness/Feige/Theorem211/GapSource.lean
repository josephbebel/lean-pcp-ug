import Hardness.Feige.Theorem211.GraphToCNF
import PCP.Dinur.ShortPCP.Seed

/-!
# A constant-gap bounded-occurrence CNF source

`sizedThreeSAT_boundedOccurrence_gap` composes Dinur's constant-alphabet graph source
(`PCP.Dinur.ConstraintGraph.RoutedPrep1.combpcpLemma83_tail_constantGap`) with the truth-table
3CNF conversion `Hardness.Feige.GraphToCNF.encode` and the expander-based occurrence reduction
`Hardness.Feige.BoundedOccurrence.reduce`. All constants are uniform in the input size and the
formula, and the near-linear graph-size bound becomes a clause-count bound with the exact
constant factor `256 d` of the two conversions.

This is the combinatorial content of Feige's Theorem 2.1.1. The output formula is obtained by
choice, so the statement says nothing about running time; see
`Hardness.Feige.exists_fp_boundedOccurrence_source` for the polynomial-time version.
-/

noncomputable section

namespace Hardness.Feige

open PCP.Dinur PCP.Dinur.ConstraintGraph
open PCP.Dinur.ConstraintGraph.RoutedPrep1

/-- There are `d ≥ 2`, `δ > 0`, `A ≥ 1` and `pSize, pGap > 0` such that every sized 3SAT
instance `φ` on `n` has a nonempty 3CNF-B formula `ψ` with at most `d` occurrences per variable
and at most `256 d · A ^ (pGap · (log₂ (log₂ n + 2) + 1) + 1) · n · (log₂ n + 2) ^ pSize` clauses,
which is satisfiable if `φ` is, and in which every assignment leaves at least a `δ` fraction of
the clauses unsatisfied if `φ` is not. -/
theorem sizedThreeSAT_boundedOccurrence_gap :
    ∃ (d : ℕ) (δ A : ℝ) (pSize pGap : ℕ),
      2 ≤ d ∧ 0 < δ ∧ 1 ≤ A ∧ 0 < pSize ∧ 0 < pGap ∧
      ∀ (n : ℕ) (φ : PCP.SizedThreeSAT n), ∃ ψ : CNFB,
        ψ.BoundedOcc d ∧ 0 < ψ.numClauses ∧
        (ψ.numClauses : ℝ) ≤ 256 * d *
          (A ^ (pGap * (Nat.log 2 (Nat.log 2 n + 2) + 1) + 1) *
            ((n : ℝ) * ((Nat.log 2 n : ℝ) + 2) ^ pSize)) ∧
        (PCP.sizedThreeSATSatisfiable φ → ψ.Satisfiable) ∧
        (¬PCP.sizedThreeSATSatisfiable φ → ∀ a, δ ≤ ψ.unsatFrac a) := by
  obtain ⟨E⟩ := exists_edgeExpanderSupply Unit
  obtain ⟨γ, A, pSize, pGap, hγ, _, hA, hpSize, hpGap, hsource⟩ :=
    combpcpLemma83_tail_constantGap
  let d := 1 + 3 * E.d
  let c : ℝ := min 1 E.h / (1 + 3 * E.d)
  have hc : 0 < c := div_pos (lt_min (by norm_num) E.h_pos) (by positivity)
  refine ⟨d, c * (γ / 256), A, pSize, pGap, ?_, mul_pos hc (by positivity),
    hA, hpSize, hpGap, ?_⟩
  · have := E.d_pos
    dsimp [d]
    omega
  intro n φ
  obtain ⟨st, hsat, hgap, hsize⟩ := hsource n φ
  let ψ := BoundedOccurrence.reduce E (GraphToCNF.encode st.graph)
  refine ⟨ψ, BoundedOccurrence.reduce_boundedOcc E _, ?_, ?_, ?_, ?_⟩
  · dsimp [ψ]
    rw [BoundedOccurrence.reduce_numClauses, GraphToCNF.encode_numClauses]
    exact Nat.mul_pos (by omega) (Nat.mul_pos (by decide) st.numEdges_pos)
  · have he : (st.graph.numEdges : ℝ) ≤ st.rsize := by
      change (st.graph.numEdges : ℝ) ≤ (st.graph.size : ℝ)
      exact_mod_cast (Nat.le_add_left st.graph.numEdges (Fintype.card st.V))
    have hcount : (ψ.numClauses : ℝ) = (256 * d : ℝ) * st.graph.numEdges := by
      dsimp [ψ, d]
      rw [BoundedOccurrence.reduce_numClauses, GraphToCNF.encode_numClauses]
      push_cast
      ring
    rw [hcount]
    exact mul_le_mul_of_nonneg_left (he.trans hsize) (by positivity)
  · intro hφ
    exact BoundedOccurrence.reduce_satisfiable E _
      (GraphToCNF.encode_satisfiable st.graph (hsat.mpr hφ))
  · intro hφ a
    apply BoundedOccurrence.reduce_gap E (GraphToCNF.encode st.graph)
    intro b
    have hencode := GraphToCNF.encode_gap st.graph b
    let : DecidableEq st.V := Classical.decEq st.V
    have hnormalize : st.gap = st.graph.UNSAT := by
      unfold PositiveGraphState.gap ConstraintGraph.UNSAT
      congr 1
      ext σ
      simp
    rw [hnormalize] at hgap
    exact (div_le_div_of_nonneg_right (hgap hφ) (by norm_num : (0 : ℝ) ≤ 256)).trans
      hencode

end Hardness.Feige
