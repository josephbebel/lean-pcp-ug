import PCP.Dinur.ConstraintGraph
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Pi

/-!
# The unsat-value of a constraint graph (Dinur, Definition 1.2)

For a constraint graph `G` and an assignment `σ`, the **unsat fraction**
`unsatFracOn G σ` is the fraction of edges (with multiplicity) left unsatisfied;
the **unsat-value** `UNSAT G` is its minimum over all assignments.

We prove the two basic facts used throughout the gap-amplification argument:

* `UNSAT G = 0 ↔ G.Satisfiable` (Dinur: `UNSAT(C) = 0` iff satisfiable);
* `0 < UNSAT G → 1 / |E| ≤ UNSAT G` (the unsat fraction is a multiple of `1/|E|`,
  the quantization used in Proposition 1.4's `1/|G|` gap).

The minimum is taken over the finite assignment space `V → S` (a `Fintype`), so it
is attained; we use `Finset.inf'` over `Finset.univ`.
-/

namespace PCP.Dinur
section
namespace ConstraintGraph

variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]

/-- The fraction of edges (with multiplicity) left unsatisfied by `σ`, in `ℝ`.
When `G` has no edges this is `0` (real division by zero). -/
noncomputable def unsatFracOn (G : ConstraintGraph V S) (σ : Assignment V S) : ℝ :=
  (G.unsatCount σ : ℝ) / (G.numEdges : ℝ)

omit [Fintype V] [DecidableEq V] [Fintype S] in
theorem unsatFracOn_nonneg (G : ConstraintGraph V S) (σ : Assignment V S) :
    0 ≤ G.unsatFracOn σ :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

variable [Nonempty S]

/-- The unsat-value of a constraint graph: the minimum unsat fraction over all
assignments (Dinur's `UNSAT(G)`).  The minimum is attained since the assignment
space `V → S` is a nonempty `Fintype`. -/
noncomputable def UNSAT (G : ConstraintGraph V S) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty G.unsatFracOn

theorem UNSAT_le (G : ConstraintGraph V S) (σ : Assignment V S) :
    G.UNSAT ≤ G.unsatFracOn σ :=
  Finset.inf'_le _ (Finset.mem_univ σ)

theorem UNSAT_nonneg (G : ConstraintGraph V S) : 0 ≤ G.UNSAT :=
  Finset.le_inf' _ _ fun σ _ => G.unsatFracOn_nonneg σ

/-- The unsat-value is attained by some assignment. -/
theorem exists_unsatFracOn_eq_UNSAT (G : ConstraintGraph V S) :
    ∃ σ : Assignment V S, G.unsatFracOn σ = G.UNSAT := by
  obtain ⟨σ, _, hσ⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty G.unsatFracOn
  exact ⟨σ, hσ.symm⟩

/-- Dinur Definition 1.2 / Section 1.1: the unsat-value is zero iff the graph is
satisfiable. -/
theorem UNSAT_eq_zero_iff_satisfiable (G : ConstraintGraph V S) :
    G.UNSAT = 0 ↔ G.Satisfiable := by
  constructor
  · intro h
    obtain ⟨σ, hσ⟩ := G.exists_unsatFracOn_eq_UNSAT
    rw [h] at hσ
    -- `unsatFracOn σ = 0`; conclude `σ` satisfies `G`
    by_cases hE : G.numEdges = 0
    · -- no edges: every assignment satisfies `G` vacuously
      refine ⟨σ, ?_⟩
      have : G.unsatCount σ = 0 := by
        have : Multiset.card G.edges = 0 := hE
        rw [Multiset.card_eq_zero] at this
        simp [unsatCount, unsatEdges, this]
      exact (G.satisfies_iff_unsatCount_eq_zero σ).mpr this
    · refine ⟨σ, (G.satisfies_iff_unsatCount_eq_zero σ).mpr ?_⟩
      have hEpos : (0 : ℝ) < (G.numEdges : ℝ) := by
        have : 0 < G.numEdges := Nat.pos_of_ne_zero hE
        exact_mod_cast this
      unfold unsatFracOn at hσ
      rw [div_eq_zero_iff] at hσ
      rcases hσ with hc | hc
      · exact_mod_cast hc
      · exact absurd hc (ne_of_gt hEpos)
  · rintro ⟨σ, hσ⟩
    have hzero : G.unsatFracOn σ = 0 := by
      unfold unsatFracOn
      rw [(G.satisfies_iff_unsatCount_eq_zero σ).mp hσ]
      simp
    exact le_antisymm (hzero ▸ G.UNSAT_le σ) G.UNSAT_nonneg

/-- The unsat fraction is a multiple of `1/|E|`, so a positive unsat-value is at
least `1/|E|` (Dinur Proposition 1.4's `1/|G|` quantization). -/
theorem one_div_numEdges_le_UNSAT_of_pos (G : ConstraintGraph V S)
    (h : 0 < G.UNSAT) :
    1 / (G.numEdges : ℝ) ≤ G.UNSAT := by
  obtain ⟨σ, hσ⟩ := G.exists_unsatFracOn_eq_UNSAT
  -- the minimizer is positive, so it has ≥ 1 unsatisfied edge and ≥ 1 total edge
  rw [← hσ] at h ⊢
  unfold unsatFracOn at h ⊢
  have hEne : (G.numEdges : ℝ) ≠ 0 := by
    intro h0; rw [h0, div_zero] at h; exact lt_irrefl 0 h
  have hEpos : (0 : ℝ) < (G.numEdges : ℝ) :=
    lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hEne)
  have hcne : (G.unsatCount σ : ℝ) ≠ 0 := by
    intro h0; rw [h0, zero_div] at h; exact lt_irrefl 0 h
  have hc1 : (1 : ℝ) ≤ (G.unsatCount σ : ℝ) := by
    have hne : G.unsatCount σ ≠ 0 := by exact_mod_cast hcne
    have : 1 ≤ G.unsatCount σ := Nat.one_le_iff_ne_zero.mpr hne
    exact_mod_cast this
  gcongr

end ConstraintGraph
end
end PCP.Dinur
