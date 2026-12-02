import Games.Rao.Averages
import Games.Rao.Edge.Induction

/-!
# The coordinate induction for edge-sampled games

This file proves the induction in the proof of Lemma 18 of Rao, *Parallel Repetition in Projection
Games and a Concentration Bound*, from a coordinate-selection hypothesis: if, whenever
`Pr[W_S] ≥ τ` and `|S| < n`, some `j ∉ S` has `Pr[W_j | W_S] ≤ c`, then for each `k ≤ n` some set
of `k` coordinates is won with probability at most `max τ (c^k)`, and hence
`val(G^n) ≤ max τ (c^k)`. The selection hypothesis is supplied by the main lemma in
`Games.Rao.Edge.CoordinateSelection`.
-/

namespace Games.Rao

noncomputable section

section
open Games.EdgeProjectionGame

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
variable [DecidableEq A]

omit [DecidableEq A] in
/-- If fewer than all coordinates have been selected, the outside coordinate set is nonempty. -/
theorem _root_.Games.EdgeProjectionGame.outside_nonempty_of_card_lt {n : ℕ} {S : Finset (Fin n)}
    (hcard : S.card < n) :
    ((Finset.univ : Finset (Fin n)) \ S).Nonempty := by
  have hcard' : S.card < (Finset.univ : Finset (Fin n)).card := by
    simpa [Fintype.card_fin] using hcard
  exact Finset.sdiff_nonempty_of_card_lt_card hcard'

/-- The coordinate-selection hypothesis for a strategy `σ`: for every `S` with `|S| < n`,
`Pr[W_S] ≠ 0` and `Pr[W_S] ≥ τ`, some `j ∉ S` has `Pr[W_j | W_S] ≤ c`. -/
def _root_.Games.EdgeProjectionGame.CoordinateSelectionHypothesis
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (τ c : ℝ) : Prop :=
  ∀ S : Finset (Fin n),
    S.card < n →
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0) →
    τ ≤ G.rawWinsOnProb n σ S →
    ∃ j : Fin n,
      j ∉ S ∧ G.conditionedCoordinateWinProb n σ S hS j ≤ c

/-- `CoordinateSelectionHypothesis` restricted to sets `S` with `|S| < k`. -/
def _root_.Games.EdgeProjectionGame.CoordinateSelectionHypothesisUpTo
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (τ c : ℝ) (k : ℕ) : Prop :=
  ∀ S : Finset (Fin n),
    S.card < k →
    S.card < n →
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0) →
    τ ≤ G.rawWinsOnProb n σ S →
    ∃ j : Fin n,
      j ∉ S ∧ G.conditionedCoordinateWinProb n σ S hS j ≤ c

omit [DecidableEq A] in
/-- Under `CoordinateSelectionHypothesis n σ τ c` with `τ, c ≥ 0`, for every `k ≤ n` there is a set
`S` of exactly `k` coordinates with `Pr[W_S] ≤ max τ (c^k)`. -/
theorem _root_.Games.EdgeProjectionGame.exists_subset_with_small_win_prob_of_selection
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    {τ c : ℝ}
    (hτ0 : 0 ≤ τ)
    (hc0 : 0 ≤ c)
    (hselect : G.CoordinateSelectionHypothesis n σ τ c) :
    ∀ k : ℕ, k ≤ n →
      ∃ S : Finset (Fin n),
        S.card = k ∧ G.rawWinsOnProb n σ S ≤ max τ (c ^ k)
  | 0, _hk => by
      refine ⟨∅, ?_, ?_⟩
      · simp
      · simp
  | k + 1, hk => by
      have hk_le : k ≤ n := Nat.le_of_succ_le hk
      rcases G.exists_subset_with_small_win_prob_of_selection n σ hτ0 hc0 hselect k hk_le with
        ⟨S, hcard, hprob⟩
      have hcard_lt : S.card < n := by
        omega
      by_cases hsmall : G.rawWinsOnProb n σ S ≤ τ
      · rcases outside_nonempty_of_card_lt hcard_lt with ⟨j, hjout⟩
        have hjS : j ∉ S := by
          simpa using hjout
        refine ⟨insert j S, ?_, ?_⟩
        · rw [Finset.card_insert_of_notMem hjS, hcard]
        · calc
            G.rawWinsOnProb n σ (insert j S)
                ≤ G.rawWinsOnProb n σ S :=
                  G.rawWinsOnProb_insert_le n σ S j
            _ ≤ τ := hsmall
            _ ≤ max τ (c ^ (k + 1)) := le_max_left _ _
      · have hτlt : τ < G.rawWinsOnProb n σ S := lt_of_not_ge hsmall
        have hprob_pos : 0 < G.rawWinsOnProb n σ S := lt_of_le_of_lt hτ0 hτlt
        have hS : G.rawWinsOnProbNNReal n σ S ≠ 0 := by
          unfold rawWinsOnProb at hprob_pos
          exact_mod_cast ne_of_gt hprob_pos
        rcases hselect S hcard_lt hS (le_of_lt hτlt) with ⟨j, hjS, hcond⟩
        refine ⟨insert j S, ?_, ?_⟩
        · rw [Finset.card_insert_of_notMem hjS, hcard]
        · have hprob_pow : G.rawWinsOnProb n σ S ≤ c ^ k := by
            rcases (le_max_iff.mp hprob) with hτ | hpow
            · exact False.elim (hsmall hτ)
            · exact hpow
          calc
            G.rawWinsOnProb n σ (insert j S)
                = G.conditionedCoordinateWinProb n σ S hS j *
                    G.rawWinsOnProb n σ S := by
                  rw [G.rawWinsOnProb_insert_eq_conditionedCoordinateWinProb_mul n σ S hS j]
            _ ≤ c * G.rawWinsOnProb n σ S := by
                  exact mul_le_mul_of_nonneg_right hcond
                    (G.rawWinsOnProb_nonneg n σ S)
            _ ≤ c * c ^ k := by
                  exact mul_le_mul_of_nonneg_left hprob_pow hc0
            _ = c ^ (k + 1) := by
                  rw [pow_succ]
                  ring
            _ ≤ max τ (c ^ (k + 1)) := le_max_right _ _

omit [DecidableEq A] in
/-- Under `CoordinateSelectionHypothesisUpTo n σ τ c k` with `τ, c ≥ 0`, for every `t ≤ k` with
`t ≤ n` there is a set `S` of exactly `t` coordinates with `Pr[W_S] ≤ max τ (c^t)`. -/
theorem _root_.Games.EdgeProjectionGame.exists_subset_with_small_win_prob_of_selection_upTo
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    {τ c : ℝ} (k : ℕ)
    (hτ0 : 0 ≤ τ)
    (hc0 : 0 ≤ c)
    (hselect : G.CoordinateSelectionHypothesisUpTo n σ τ c k) :
    ∀ t : ℕ, t ≤ k → t ≤ n →
      ∃ S : Finset (Fin n),
        S.card = t ∧ G.rawWinsOnProb n σ S ≤ max τ (c ^ t)
  | 0, _htk, _htn => by
      refine ⟨∅, ?_, ?_⟩
      · simp
      · simp
  | t + 1, htk, htn => by
      have ht_le_k : t ≤ k := Nat.le_of_succ_le htk
      have ht_le_n : t ≤ n := Nat.le_of_succ_le htn
      rcases G.exists_subset_with_small_win_prob_of_selection_upTo n σ k hτ0 hc0 hselect
          t ht_le_k ht_le_n with
        ⟨S, hcard, hprob⟩
      have hcard_lt_n : S.card < n := by
        omega
      by_cases hsmall : G.rawWinsOnProb n σ S ≤ τ
      · rcases outside_nonempty_of_card_lt hcard_lt_n with ⟨j, hjout⟩
        have hjS : j ∉ S := by
          simpa using hjout
        refine ⟨insert j S, ?_, ?_⟩
        · rw [Finset.card_insert_of_notMem hjS, hcard]
        · calc
            G.rawWinsOnProb n σ (insert j S)
                ≤ G.rawWinsOnProb n σ S :=
                  G.rawWinsOnProb_insert_le n σ S j
            _ ≤ τ := hsmall
            _ ≤ max τ (c ^ (t + 1)) := le_max_left _ _
      · have hτlt : τ < G.rawWinsOnProb n σ S := lt_of_not_ge hsmall
        have hprob_pos : 0 < G.rawWinsOnProb n σ S := lt_of_le_of_lt hτ0 hτlt
        have hS : G.rawWinsOnProbNNReal n σ S ≠ 0 := by
          unfold rawWinsOnProb at hprob_pos
          exact_mod_cast ne_of_gt hprob_pos
        have hcard_lt_k : S.card < k := by
          omega
        rcases hselect S hcard_lt_k hcard_lt_n hS (le_of_lt hτlt) with ⟨j, hjS, hcond⟩
        refine ⟨insert j S, ?_, ?_⟩
        · rw [Finset.card_insert_of_notMem hjS, hcard]
        · have hprob_pow : G.rawWinsOnProb n σ S ≤ c ^ t := by
            rcases (le_max_iff.mp hprob) with hτ | hpow
            · exact False.elim (hsmall hτ)
            · exact hpow
          calc
            G.rawWinsOnProb n σ (insert j S)
                = G.conditionedCoordinateWinProb n σ S hS j *
                    G.rawWinsOnProb n σ S := by
                  rw [G.rawWinsOnProb_insert_eq_conditionedCoordinateWinProb_mul n σ S hS j]
            _ ≤ c * G.rawWinsOnProb n σ S := by
                  exact mul_le_mul_of_nonneg_right hcond
                    (G.rawWinsOnProb_nonneg n σ S)
            _ ≤ c * c ^ t := by
                  exact mul_le_mul_of_nonneg_left hprob_pow hc0
            _ = c ^ (t + 1) := by
                  rw [pow_succ]
                  ring
            _ ≤ max τ (c ^ (t + 1)) := le_max_right _ _

omit [DecidableEq A] in
/-- If `CoordinateSelectionHypothesis n σ τ c` holds for every repeated strategy `σ`, with
`τ, c ≥ 0`, then `val(G^n) ≤ max τ (c^k)` for every `k ≤ n`. -/
theorem _root_.Games.EdgeProjectionGame.parallelRepeat_value_le_max_of_selection
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    (n : ℕ) {τ c : ℝ}
    (hτ0 : 0 ≤ τ)
    (hc0 : 0 ≤ c)
    (hselect :
      ∀ σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B),
        G.CoordinateSelectionHypothesis n σ τ c)
    (k : ℕ) (hk : k ≤ n) :
    (G.parallelRepeat n).value ≤ max τ (c ^ k) := by
  exact G.parallelRepeat_value_le_of_forall_exists_subset_bound n (by
    intro σ
    rcases G.exists_subset_with_small_win_prob_of_selection n σ hτ0 hc0 (hselect σ) k hk with
      ⟨S, _hcard, hprob⟩
    exact ⟨S, hprob⟩)

omit [DecidableEq A] in
/-- If `CoordinateSelectionHypothesisUpTo n σ τ c k` holds for every repeated strategy `σ`, with
`τ, c ≥ 0` and `k ≤ n`, then `val(G^n) ≤ max τ (c^k)`. -/
theorem _root_.Games.EdgeProjectionGame.parallelRepeat_value_le_max_of_selection_upTo
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    (n : ℕ) {τ c : ℝ} (k : ℕ)
    (hτ0 : 0 ≤ τ)
    (hc0 : 0 ≤ c)
    (hselect :
      ∀ σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B),
        G.CoordinateSelectionHypothesisUpTo n σ τ c k)
    (hk : k ≤ n) :
    (G.parallelRepeat n).value ≤ max τ (c ^ k) := by
  exact G.parallelRepeat_value_le_of_forall_exists_subset_bound n (by
    intro σ
    rcases G.exists_subset_with_small_win_prob_of_selection_upTo n σ k hτ0 hc0 (hselect σ)
        k le_rfl hk with
      ⟨S, _hcard, hprob⟩
    exact ⟨S, hprob⟩)

omit [DecidableEq A] in
/-- If `CoordinateSelectionHypothesisUpTo n σ τ c k` holds for every repeated strategy `σ`, with
`τ, c ≥ 0`, `k ≤ n` and `τ ≤ c^k`, then `val(G^n) ≤ c^k`. -/
theorem _root_.Games.EdgeProjectionGame.parallelRepeat_value_le_pow_of_selection_upTo
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    (n : ℕ) {τ c : ℝ} (k : ℕ)
    (hτ0 : 0 ≤ τ)
    (hc0 : 0 ≤ c)
    (hselect :
      ∀ σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B),
        G.CoordinateSelectionHypothesisUpTo n σ τ c k)
    (hk : k ≤ n)
    (hτpow : τ ≤ c ^ k) :
    (G.parallelRepeat n).value ≤ c ^ k := by
  exact le_trans
    (G.parallelRepeat_value_le_max_of_selection_upTo n k hτ0 hc0 hselect hk)
    (max_le hτpow le_rfl)

end

end

end Games.Rao
