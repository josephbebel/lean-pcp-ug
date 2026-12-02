import PCP.Dinur.Powering.DisjointUnion
import PCP.Dinur.Powering.Honest
import PCP.Dinur.MainStep.Occurrence

/-! # Finite self-looped powering after adding an edge-disjoint expander -/

namespace PCP.Dinur.PoweringData

open ConstraintGraph

variable {V S : Type*} [Fintype V] [DecidableEq V]

/-- The signed spectral witness for the edge-disjoint union. Its eigenvalue bound is
the second graph's bound plus the counted degree of the first graph. -/
theorem signedSpectralGapWitness_disjointUnion [Nonempty V]
    (P Q : PoweringData V S) (h : Disjoint P.toGraph Q.toGraph) {lam : ℝ}
    (W : SignedSpectralGapWitness Q.baseGraph (2 * Q.d) lam) :
    Nonempty (SignedSpectralGapWitness (P.disjointUnion Q h).baseGraph
      (2 * (P.disjointUnion Q h).d) ((2 * P.d : ℕ) + lam)) := by
  change Nonempty (SignedSpectralGapWitness (P.disjointUnion Q h).baseGraph
    (2 * (P.d + Q.d)) ((2 * P.d : ℕ) + lam))
  rw [baseGraph_disjointUnion, Nat.mul_add]
  exact signedSpectralGapWitness_add P.isRegularWithLoops_baseGraph_two_mul
    Q.isRegularWithLoops_baseGraph_two_mul W

variable [Fintype S] [DecidableEq S] [Nonempty S]

/-- A signed spectral witness supplies the eigenvector and gap data for finite self-looped
powering. -/
theorem UNSAT_selfLoopPower_ge_amplified_of_witness [Nonempty V]
    (P : PoweringData V S) (hd : 2 ≤ P.d) {lam : ℝ}
    (W : SignedSpectralGapWitness P.baseGraph (2 * P.d) lam) :
    ∃ β : ℝ, 0 < β ∧ ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
      β * Real.sqrt t * min P.baseGraph.UNSAT (1 / t) ≤ (P.selfLoopPower t).UNSAT := by
  have hlam : lam < 2 * (P.d : ℝ) := by exact_mod_cast W.gap_lt
  exact P.UNSAT_selfLoopPower_ge_amplified_baseGraph_closedOn hd lam W.lam_nonneg hlam
    W.i₀ W.topScale W.top_eigenvector_signed W.gap

/-- The finite self-looped power amplifies the first graph's unsatisfiability after
dilution by its share of the union's edges. -/
theorem UNSAT_selfLoopPower_disjointUnion_ge_amplified [Nonempty V]
    (P Q : PoweringData V S) (h : Disjoint P.toGraph Q.toGraph) (hd : 2 ≤ P.d + Q.d)
    {lam : ℝ} (W : SignedSpectralGapWitness Q.baseGraph (2 * Q.d) lam) :
    ∃ β : ℝ, 0 < β ∧ ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
      β * Real.sqrt t *
        min ((P.baseGraph.numEdges : ℝ) / (P.disjointUnion Q h).baseGraph.numEdges *
          P.baseGraph.UNSAT) (1 / t)
        ≤ ((P.disjointUnion Q h).selfLoopPower t).UNSAT := by
  obtain ⟨Wu⟩ := P.signedSpectralGapWitness_disjointUnion Q h W
  obtain ⟨β, hβ, T, hT⟩ := (P.disjointUnion Q h).UNSAT_selfLoopPower_ge_amplified_of_witness hd Wu
  refine ⟨β, hβ, T, fun t ht => ?_⟩
  have hdil : (P.baseGraph.numEdges : ℝ) / (P.disjointUnion Q h).baseGraph.numEdges *
        P.baseGraph.UNSAT ≤ (P.disjointUnion Q h).baseGraph.UNSAT := by
    rw [baseGraph_disjointUnion]
    exact UNSAT_add_ge_dilute P.baseGraph Q.baseGraph
  exact (mul_le_mul_of_nonneg_left (min_le_min_right _ hdil)
    (mul_nonneg hβ.le (Real.sqrt_nonneg _))).trans (hT t ht)

/-- A satisfiable base graph gives a satisfiable finite self-looped power. -/
theorem UNSAT_selfLoopPower_eq_zero_of_baseGraph_UNSAT_eq_zero
    (P : PoweringData V S) (t : ℕ) (hbase : P.baseGraph.UNSAT = 0) :
    (P.selfLoopPower t).UNSAT = 0 := by
  obtain ⟨σ, hσ⟩ := (UNSAT_eq_zero_iff_satisfiable P.baseGraph).mp hbase
  exact P.UNSAT_selfLoopPower_eq_zero_of_unsat_eq_zero t σ
    ((P.satisfies_baseGraph_iff_rel σ).mp hσ)

/-- Adding edges satisfied by every assignment preserves completeness for the finite
self-looped power. -/
theorem UNSAT_selfLoopPower_disjointUnion_eq_zero
    (P Q : PoweringData V S) (h : Disjoint P.toGraph Q.toGraph) (t : ℕ)
    (hP : P.baseGraph.UNSAT = 0) (hQ : ∀ σ, Q.baseGraph.Satisfies σ) :
    ((P.disjointUnion Q h).selfLoopPower t).UNSAT = 0 := by
  refine (P.disjointUnion Q h).UNSAT_selfLoopPower_eq_zero_of_baseGraph_UNSAT_eq_zero t ?_
  obtain ⟨σ, hσ⟩ := (UNSAT_eq_zero_iff_satisfiable P.baseGraph).mp hP
  rw [baseGraph_disjointUnion]
  exact (UNSAT_eq_zero_iff_satisfiable _).mpr ⟨σ, satisfies_add hσ (hQ σ)⟩

end PCP.Dinur.PoweringData
