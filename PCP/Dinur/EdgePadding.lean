import PCP.Dinur.Unsat
import Mathlib.Tactic

/-!
# Edge-count padding for finite constraint-graph families

The graph verifier samples a uniformly random edge.  For a finite family of
statement-indexed graphs, sampling from the full dependent product of all edge spaces is exact
but uses far more random bits than the almost-linear PCP (Theorem 6 of Moshkovitz–Raz, *Two
Query PCP with Sub-Constant Error*) allows.

This file proves the elementary graph operation used instead: pad any
positive-edge constraint graph to a prescribed larger edge count by duplicating
complete copies of its own edge multiset and then filling the remainder with
copies of one existing edge (`padEdgesTo`).  Satisfiability is unchanged
(`padEdgesTo_satisfiable_iff`), and the `UNSAT` value drops by at most a factor of two
(`UNSAT_le_two_mul_padEdgesTo_UNSAT`).  Thus a finite graph family can be normalized
to one common `Fin edgeCount` random space.
-/

namespace PCP.Dinur
section
namespace ConstraintGraph

variable {V S : Type*}

noncomputable section

/-! ## Multiset duplication -/

/-- Duplicate every element of a multiset exactly `k` times. -/
def replicateMultiset {α : Type*} (k : ℕ) (m : Multiset α) : Multiset α :=
  m.bind (fun a => Multiset.replicate k a)

/-- Duplicating a multiset multiplies its cardinality by the replication factor. -/
theorem replicateMultiset_card {α : Type*} (k : ℕ) (m : Multiset α) :
    Multiset.card (replicateMultiset k m) = k * Multiset.card m := by
  induction m using Multiset.induction with
  | empty =>
      simp [replicateMultiset]
  | cons a m ih =>
      simp [replicateMultiset, Nat.mul_add, Nat.mul_comm, Nat.add_comm]

/-- Filtering after duplication multiplies the filtered cardinality by the same
replication factor. -/
theorem replicateMultiset_filter_card {α : Type*} (k : ℕ) (m : Multiset α)
    (p : α → Prop) [DecidablePred p] :
    Multiset.card ((replicateMultiset k m).filter p) =
      k * Multiset.card (m.filter p) := by
  induction m using Multiset.induction with
  | empty =>
      simp [replicateMultiset]
  | cons a m ih =>
      by_cases ha : p a
      · have hsingle : Multiset.card ((Multiset.replicate k a).filter p) = k := by
          have hfilter : (Multiset.replicate k a).filter p = Multiset.replicate k a := by
            apply Multiset.filter_eq_self.mpr
            intro b hb
            rw [Multiset.eq_of_mem_replicate hb]
            exact ha
          rw [hfilter, Multiset.card_replicate]
        have htail :
            Multiset.card ((m.bind fun a => Multiset.replicate k a).filter p) =
              k * Multiset.card (m.filter p) := by
          simpa [replicateMultiset] using ih
        simp [replicateMultiset, ha, hsingle, htail, Nat.mul_add, Nat.add_comm]
      · have hsingle : Multiset.card ((Multiset.replicate k a).filter p) = 0 := by
          rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
          intro b hb
          rw [Multiset.eq_of_mem_replicate hb]
          exact ha
        have htail :
            Multiset.card ((m.bind fun a => Multiset.replicate k a).filter p) =
              k * Multiset.card (m.filter p) := by
          simpa [replicateMultiset] using ih
        simp [replicateMultiset, ha, hsingle, htail]

/-- Membership in a duplicated multiset forgets to membership in the original
multiset. -/
theorem mem_of_mem_replicateMultiset {α : Type*} {k : ℕ} {m : Multiset α} {a : α}
    (ha : a ∈ replicateMultiset k m) : a ∈ m := by
  rw [replicateMultiset, Multiset.mem_bind] at ha
  obtain ⟨b, hb, hab⟩ := ha
  rw [Multiset.mem_replicate] at hab
  exact hab.2 ▸ hb

/-! ## Padding a positive-edge graph to a target edge count -/

/-- Choose one existing edge from a graph with positive edge count. -/
def witnessEdge (G : ConstraintGraph V S) (hE : 0 < G.numEdges) : ConstraintEdge V S :=
  Classical.choose (Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp hE))

/-- The chosen edge is an edge of the original graph. -/
theorem witnessEdge_mem (G : ConstraintGraph V S) (hE : 0 < G.numEdges) :
    witnessEdge G hE ∈ G.edges :=
  Classical.choose_spec (Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp hE))

/-- Pad a positive-edge graph to exactly `target` edges: `target / G.numEdges` complete copies
of `G.edges`, followed by `target % G.numEdges` copies of one existing edge. The lemmas below
that recover satisfiability of `G` or bound `UNSAT G` assume `G.numEdges ≤ target`. -/
def padEdgesTo (G : ConstraintGraph V S) (target : ℕ) (hE : 0 < G.numEdges) :
    ConstraintGraph V S where
  edges :=
    replicateMultiset (target / G.numEdges) G.edges +
      Multiset.replicate (target % G.numEdges) (witnessEdge G hE)

/-- The padded graph has exactly the requested edge count. -/
theorem padEdgesTo_numEdges (G : ConstraintGraph V S) (target : ℕ)
    (hE : 0 < G.numEdges) :
    (padEdgesTo G target hE).numEdges = target := by
  unfold padEdgesTo numEdges
  rw [Multiset.card_add, replicateMultiset_card, Multiset.card_replicate]
  exact Nat.div_add_mod' target G.numEdges

/-- Every edge of the padded graph came from the original graph. -/
theorem mem_of_mem_padEdgesTo (G : ConstraintGraph V S) (target : ℕ)
    (hE : 0 < G.numEdges) {e : ConstraintEdge V S}
    (he : e ∈ (padEdgesTo G target hE).edges) : e ∈ G.edges := by
  unfold padEdgesTo at he
  rw [Multiset.mem_add] at he
  rcases he with he | he
  · exact mem_of_mem_replicateMultiset he
  · rw [Multiset.mem_replicate] at he
    exact he.2 ▸ witnessEdge_mem G hE

variable [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]

omit [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] in
/-- Assignment-level satisfaction is preserved from the original graph to its
edge-count padding. -/
theorem padEdgesTo_satisfies_of_satisfies (G : ConstraintGraph V S) (target : ℕ)
    (hE : 0 < G.numEdges) {σ : Assignment V S} (hσ : G.Satisfies σ) :
    (padEdgesTo G target hE).Satisfies σ := by
  intro e he
  exact hσ e (mem_of_mem_padEdgesTo G target hE he)

omit [Fintype V] [DecidableEq V] [Fintype S] in
/-- The unsatisfied-edge count in the padded graph contains the complete
duplicated copies of the original unsatisfied edges. -/
theorem padEdgesTo_unsatCount_ge_copies (G : ConstraintGraph V S) (target : ℕ)
    (hE : 0 < G.numEdges) (σ : Assignment V S) :
    (target / G.numEdges) * G.unsatCount σ ≤ (padEdgesTo G target hE).unsatCount σ := by
  unfold unsatCount unsatEdges padEdgesTo
  rw [Multiset.filter_add, Multiset.card_add, replicateMultiset_filter_card]
  exact Nat.le_add_right _ _

omit [Fintype V] [DecidableEq V] [Fintype S] in
/-- If the padded graph is satisfied and the target is at least the original
edge count, then the original graph is satisfied. -/
theorem satisfies_of_padEdgesTo_satisfies (G : ConstraintGraph V S) (target : ℕ)
    (hE : 0 < G.numEdges) (hle : G.numEdges ≤ target) {σ : Assignment V S}
    (hσ : (padEdgesTo G target hE).Satisfies σ) : G.Satisfies σ := by
  rw [satisfies_iff_unsatCount_eq_zero] at hσ ⊢
  have hcopies := padEdgesTo_unsatCount_ge_copies G target hE σ
  rw [hσ] at hcopies
  have hdiv_pos : 0 < target / G.numEdges := Nat.div_pos hle hE
  have hmul_zero : (target / G.numEdges) * G.unsatCount σ = 0 :=
    Nat.eq_zero_of_le_zero hcopies
  rcases (Nat.mul_eq_zero.mp hmul_zero) with hzero | hzero
  · exact False.elim (Nat.ne_of_gt hdiv_pos hzero)
  · exact hzero

omit [Fintype V] [DecidableEq V] [Fintype S] in
/-- Padding to a larger edge count preserves satisfiability exactly. -/
theorem padEdgesTo_satisfiable_iff (G : ConstraintGraph V S) (target : ℕ)
    (hE : 0 < G.numEdges) (hle : G.numEdges ≤ target) :
    (padEdgesTo G target hE).Satisfiable ↔ G.Satisfiable := by
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨σ, satisfies_of_padEdgesTo_satisfies G target hE hle hσ⟩
  · rintro ⟨σ, hσ⟩
    exact ⟨σ, padEdgesTo_satisfies_of_satisfies G target hE hσ⟩

variable [Nonempty S]

omit [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] [Nonempty S] in
/-- When `G.numEdges ≤ target`, the complete copies of `G.edges` make up at least half of the
padded edge multiset: `target / 2 ≤ (target / G.numEdges) * G.numEdges`. -/
theorem half_target_le_div_mul_numEdges (G : ConstraintGraph V S) (target : ℕ)
    (hE : 0 < G.numEdges) (hle : G.numEdges ≤ target) :
    (target : ℝ) / 2 ≤ ((target / G.numEdges) * G.numEdges : ℕ) := by
  have hdiv_pos : 0 < target / G.numEdges := Nat.div_pos hle hE
  have hmod_lt : target % G.numEdges < G.numEdges := Nat.mod_lt target hE
  have hmod_le :
      target % G.numEdges ≤ (target / G.numEdges) * G.numEdges := by
    exact le_trans (Nat.le_of_lt hmod_lt)
      (Nat.le_mul_of_pos_left G.numEdges hdiv_pos)
  have htarget :
      target = (target / G.numEdges) * G.numEdges + target % G.numEdges := by
    rw [Nat.div_add_mod']
  have htarget_le :
      target ≤ 2 * ((target / G.numEdges) * G.numEdges) := by
    calc target
        = (target / G.numEdges) * G.numEdges + target % G.numEdges := htarget
      _ ≤ (target / G.numEdges) * G.numEdges +
            (target / G.numEdges) * G.numEdges := Nat.add_le_add_left hmod_le _
      _ = 2 * ((target / G.numEdges) * G.numEdges) := by omega
  have htarget_le_real :
      (target : ℝ) ≤
        2 * (((target / G.numEdges) * G.numEdges : ℕ) : ℝ) := by
    exact_mod_cast htarget_le
  nlinarith

omit [Fintype V] [DecidableEq V] [Fintype S] [Nonempty S] in
/-- Assignment-level gap loss under edge-count padding: for every assignment,
the padded unsat fraction is at least half the original unsat fraction. -/
theorem unsatFracOn_le_two_mul_padEdgesTo_unsatFracOn
    (G : ConstraintGraph V S) (target : ℕ)
    (hE : 0 < G.numEdges) (hle : G.numEdges ≤ target) (σ : Assignment V S) :
    G.unsatFracOn σ / 2 ≤ (padEdgesTo G target hE).unsatFracOn σ := by
  unfold unsatFracOn
  rw [padEdgesTo_numEdges]
  have hcopies := padEdgesTo_unsatCount_ge_copies G target hE σ
  have hhalf := half_target_le_div_mul_numEdges G target hE hle
  have htarget_pos_nat : 0 < target := lt_of_lt_of_le hE hle
  have htarget_pos : (0 : ℝ) < target := by exact_mod_cast htarget_pos_nat
  have hEpos : (0 : ℝ) < G.numEdges := by exact_mod_cast hE
  have hcopies_real :
      ((target / G.numEdges : ℕ) : ℝ) * (G.unsatCount σ : ℝ) ≤
        ((padEdgesTo G target hE).unsatCount σ : ℝ) := by
    exact_mod_cast hcopies
  calc (G.unsatCount σ : ℝ) / (G.numEdges : ℝ) / 2
      = (G.unsatCount σ : ℝ) / (2 * (G.numEdges : ℝ)) := by ring_nf
    _ ≤ ((target / G.numEdges : ℕ) : ℝ) * (G.unsatCount σ : ℝ) / target := by
        rw [div_le_div_iff₀ (mul_pos (by norm_num) hEpos) htarget_pos]
        have htarget_le :
            (target : ℝ) ≤
              2 * ((target / G.numEdges : ℕ) : ℝ) * (G.numEdges : ℝ) := by
          have hprod :
              (((target / G.numEdges) * G.numEdges : ℕ) : ℝ) =
                ((target / G.numEdges : ℕ) : ℝ) * (G.numEdges : ℝ) := by
            norm_num
          rw [hprod] at hhalf
          nlinarith
        have hu_nonneg : 0 ≤ (G.unsatCount σ : ℝ) := Nat.cast_nonneg _
        nlinarith [mul_le_mul_of_nonneg_left htarget_le hu_nonneg]
    _ ≤ ((padEdgesTo G target hE).unsatCount σ : ℝ) / target := by
        exact div_le_div_of_nonneg_right hcopies_real htarget_pos.le

/-- Padding to a larger edge count loses at most a factor two in the global
`UNSAT` value. -/
theorem UNSAT_le_two_mul_padEdgesTo_UNSAT (G : ConstraintGraph V S) (target : ℕ)
    (hE : 0 < G.numEdges) (hle : G.numEdges ≤ target) :
    G.UNSAT / 2 ≤ (padEdgesTo G target hE).UNSAT := by
  obtain ⟨σ, hσ⟩ := (padEdgesTo G target hE).exists_unsatFracOn_eq_UNSAT
  rw [← hσ]
  exact le_trans (div_le_div_of_nonneg_right (G.UNSAT_le σ) (by norm_num))
    (unsatFracOn_le_two_mul_padEdgesTo_unsatFracOn G target hE hle σ)

end

end ConstraintGraph
end
end PCP.Dinur
