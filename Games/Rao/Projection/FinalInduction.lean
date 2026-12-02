import Games.Rao.Projection.CoordinateSelection
import Games.Rao.Projection.Induction

/-!
# The coordinate-selection induction for projection games

This file proves the induction in the proof of Lemma 18 of Rao, *Parallel Repetition in
Projection Games and a Concentration Bound*, with an abstract threshold `τ` and per-step bound
`c`. If every selected set `S` won with probability at least `τ` has a fresh coordinate whose
win probability conditioned on `W_S` is at most `c` (`CoordinateSelectionHypothesis`), then for
each `k ≤ n` some `k`-element set is won with probability at most `max τ (c^k)`: a set already
below `τ` stays below it after adding any coordinate, and otherwise the selected coordinate
multiplies the bound by `c`. Rao's main lemma `mainLemma_projection` supplies the hypothesis with
`c = 1 - ε + 100β`, and the file derives the resulting bounds on `val(G^n)`.
-/

namespace Games.Rao

noncomputable section

section
open Probability Games.ProjectionGame

variable {X Y A B : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable [DecidableEq A]

/-- The coordinate-selection property of a repeated strategy `σ` with threshold `τ` and bound `c`:
every set `S` of fewer than `n` coordinates that `σ` wins with nonzero probability at least `τ`
has a coordinate `j ∉ S` whose win probability conditioned on winning `S` is at most `c`. -/
def _root_.Games.ProjectionGame.CoordinateSelectionHypothesis
    (G : ProjectionGame X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (τ c : ℝ) : Prop :=
  ∀ S : Finset (Fin n),
    S.card < n →
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0) →
    τ ≤ G.rawWinsOnProb n σ S →
    ∃ j : Fin n,
      j ∉ S ∧ G.conditionedCoordinateWinProb n σ S hS j ≤ c

/-- `CoordinateSelectionHypothesis` restricted to selected sets `S` with `|S| < k`. -/
def _root_.Games.ProjectionGame.CoordinateSelectionHypothesisUpTo
    (G : ProjectionGame X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (τ c : ℝ) (k : ℕ) : Prop :=
  ∀ S : Finset (Fin n),
    S.card < k →
    S.card < n →
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0) →
    τ ≤ G.rawWinsOnProb n σ S →
    ∃ j : Fin n,
      j ∉ S ∧ G.conditionedCoordinateWinProb n σ S hS j ≤ c

/-- Rao's main lemma gives `CoordinateSelectionHypothesis n σ τ (1 - ε + 100β)` when
`val(G) ≤ 1 - ε`, `β > 0`, and every set `S` with `|S| < n` satisfies the size condition
`log₂(1/(5β²)) / (2β²) ≤ m` and the threshold condition `2^{-β² m} ≤ τ`, where `m` is the number of
coordinates outside `S`. -/
theorem _root_.Games.ProjectionGame.coordinateSelectionHypothesis_of_mainLemma
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq B]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    {ε β τ : ℝ}
    (hval : G.value ≤ 1 - ε)
    (hβ : 0 < β)
    (hsize :
      ∀ S : Finset (Fin n), S.card < n →
        log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤ (outsideCard S : ℝ))
    (hthreshold :
      ∀ S : Finset (Fin n), S.card < n →
        pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤ τ) :
    G.CoordinateSelectionHypothesis n σ τ (1 - ε + 100 * β) := by
  intro S hcard hS hτprob
  exact G.exists_coordinate_le_of_mainLemma_card_lt n σ S hval hβ hS hcard
    (hsize S hcard)
    (le_trans (hthreshold S hcard) hτprob)

/-- Rao's main lemma gives `CoordinateSelectionHypothesisUpTo n σ τ (1 - ε + 100β) k` when the size
and threshold conditions of `coordinateSelectionHypothesis_of_mainLemma` hold for every set `S`
with `|S| < k`. -/
theorem _root_.Games.ProjectionGame.coordinateSelectionHypothesisUpTo_of_mainLemma
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq B]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    {ε β τ : ℝ} (k : ℕ)
    (hval : G.value ≤ 1 - ε)
    (hβ : 0 < β)
    (hsize :
      ∀ S : Finset (Fin n), S.card < k →
        log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤ (outsideCard S : ℝ))
    (hthreshold :
      ∀ S : Finset (Fin n), S.card < k →
        pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤ τ) :
    G.CoordinateSelectionHypothesisUpTo n σ τ (1 - ε + 100 * β) k := by
  intro S hcardk hcardn hS hτprob
  exact G.exists_coordinate_le_of_mainLemma_card_lt n σ S hval hβ hS hcardn
    (hsize S hcardk)
    (le_trans (hthreshold S hcardk) hτprob)

omit [DecidableEq A] in
/-- The induction: if `0 ≤ τ`, `0 ≤ c` and `σ` has the coordinate-selection property, then for every
`k ≤ n` there is a set of exactly `k` coordinates won with probability at most `max τ (c^k)`. -/
theorem _root_.Games.ProjectionGame.exists_subset_with_small_win_prob_of_selection
    (G : ProjectionGame X Y A B)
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
/-- The induction stopped at `k`: with the selection property only for sets of size below `k`,
for every `t ≤ k` with `t ≤ n` there is a set of exactly `t` coordinates won with probability at
most `max τ (c^t)`. In the large-`n` theorem the main lemma's side conditions hold only before the
stopping time. -/
theorem _root_.Games.ProjectionGame.exists_subset_with_small_win_prob_of_selection_upTo
    (G : ProjectionGame X Y A B)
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

/-- The induction with the selection property supplied by Rao's main lemma: for every `k ≤ n`
there is a set of exactly `k` coordinates won with probability at most
`max τ ((1 - ε + 100β)^k)`. -/
theorem _root_.Games.ProjectionGame.exists_subset_with_small_win_prob_of_mainLemma
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq B]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    {ε β τ : ℝ}
    (hval : G.value ≤ 1 - ε)
    (hβ : 0 < β)
    (hτ0 : 0 ≤ τ)
    (hc0 : 0 ≤ 1 - ε + 100 * β)
    (hsize :
      ∀ S : Finset (Fin n), S.card < n →
        log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤ (outsideCard S : ℝ))
    (hthreshold :
      ∀ S : Finset (Fin n), S.card < n →
        pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤ τ) :
    ∀ k : ℕ, k ≤ n →
      ∃ S : Finset (Fin n),
        S.card = k ∧
          G.rawWinsOnProb n σ S ≤ max τ ((1 - ε + 100 * β) ^ k) := by
  exact G.exists_subset_with_small_win_prob_of_selection n σ hτ0 hc0
    (G.coordinateSelectionHypothesis_of_mainLemma n σ hval hβ hsize hthreshold)

/-- The induction stopped at `k`, with the selection property supplied by Rao's main lemma for
sets of size below `k`. -/
theorem _root_.Games.ProjectionGame.exists_subset_with_small_win_prob_of_mainLemma_upTo
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq B]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    {ε β τ : ℝ} (k : ℕ)
    (hval : G.value ≤ 1 - ε)
    (hβ : 0 < β)
    (hτ0 : 0 ≤ τ)
    (hc0 : 0 ≤ 1 - ε + 100 * β)
    (hsize :
      ∀ S : Finset (Fin n), S.card < k →
        log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤ (outsideCard S : ℝ))
    (hthreshold :
      ∀ S : Finset (Fin n), S.card < k →
        pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤ τ) :
    ∀ t : ℕ, t ≤ k → t ≤ n →
      ∃ S : Finset (Fin n),
        S.card = t ∧
          G.rawWinsOnProb n σ S ≤ max τ ((1 - ε + 100 * β) ^ t) := by
  exact G.exists_subset_with_small_win_prob_of_selection_upTo n σ k hτ0 hc0
    (G.coordinateSelectionHypothesisUpTo_of_mainLemma n σ k hval hβ hsize hthreshold)

omit [DecidableEq A] in
/-- If every repeated strategy has the coordinate-selection property with parameters `τ, c ≥ 0`,
then `val(G^n) ≤ max τ (c^k)` for every `k ≤ n`. -/
theorem _root_.Games.ProjectionGame.parallelRepeat_value_le_max_of_selection
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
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

/-- Under the hypotheses of `coordinateSelectionHypothesis_of_mainLemma` (for every strategy),
`val(G^n) ≤ max τ ((1 - ε + 100β)^k)` for every `k ≤ n`. -/
theorem _root_.Games.ProjectionGame.parallelRepeat_value_le_max_of_mainLemma
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq B]
    (n : ℕ)
    {ε β τ : ℝ}
    (hval : G.value ≤ 1 - ε)
    (hβ : 0 < β)
    (hτ0 : 0 ≤ τ)
    (hc0 : 0 ≤ 1 - ε + 100 * β)
    (hsize :
      ∀ S : Finset (Fin n), S.card < n →
        log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤ (outsideCard S : ℝ))
    (hthreshold :
      ∀ S : Finset (Fin n), S.card < n →
        pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤ τ)
    (k : ℕ) (hk : k ≤ n) :
    (G.parallelRepeat n).value ≤ max τ ((1 - ε + 100 * β) ^ k) := by
  exact G.parallelRepeat_value_le_max_of_selection n hτ0 hc0
    (fun σ => G.coordinateSelectionHypothesis_of_mainLemma n σ hval hβ hsize hthreshold)
    k hk

/-- `parallelRepeat_value_le_max_of_mainLemma` when `τ ≤ (1 - ε + 100β)^k`:
`val(G^n) ≤ (1 - ε + 100β)^k`. -/
theorem _root_.Games.ProjectionGame.parallelRepeat_value_le_pow_of_mainLemma
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq B]
    (n : ℕ)
    {ε β τ : ℝ}
    (hval : G.value ≤ 1 - ε)
    (hβ : 0 < β)
    (hτ0 : 0 ≤ τ)
    (hc0 : 0 ≤ 1 - ε + 100 * β)
    (hsize :
      ∀ S : Finset (Fin n), S.card < n →
        log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤ (outsideCard S : ℝ))
    (hthreshold :
      ∀ S : Finset (Fin n), S.card < n →
        pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤ τ)
    (k : ℕ) (hk : k ≤ n)
    (hτpow : τ ≤ (1 - ε + 100 * β) ^ k) :
    (G.parallelRepeat n).value ≤ (1 - ε + 100 * β) ^ k := by
  exact le_trans
    (G.parallelRepeat_value_le_max_of_mainLemma n hval hβ hτ0 hc0 hsize hthreshold k hk)
    (max_le hτpow le_rfl)

omit [DecidableEq A] in
/-- If every repeated strategy has the coordinate-selection property for sets of size below `k`,
and `k ≤ n`, then `val(G^n) ≤ max τ (c^k)`. -/
theorem _root_.Games.ProjectionGame.parallelRepeat_value_le_max_of_selection_upTo
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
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

/-- If `k ≤ n` and the main lemma's size and threshold conditions hold for every set of size below
`k`, then `val(G^n) ≤ max τ ((1 - ε + 100β)^k)`. -/
theorem _root_.Games.ProjectionGame.parallelRepeat_value_le_max_of_mainLemma_upTo
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq B]
    (n : ℕ) {ε β τ : ℝ} (k : ℕ)
    (hval : G.value ≤ 1 - ε)
    (hβ : 0 < β)
    (hτ0 : 0 ≤ τ)
    (hc0 : 0 ≤ 1 - ε + 100 * β)
    (hsize :
      ∀ S : Finset (Fin n), S.card < k →
        log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤ (outsideCard S : ℝ))
    (hthreshold :
      ∀ S : Finset (Fin n), S.card < k →
        pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤ τ)
    (hk : k ≤ n) :
    (G.parallelRepeat n).value ≤ max τ ((1 - ε + 100 * β) ^ k) := by
  exact G.parallelRepeat_value_le_max_of_selection_upTo n k hτ0 hc0
    (fun σ =>
      G.coordinateSelectionHypothesisUpTo_of_mainLemma n σ k hval hβ hsize hthreshold)
    hk

/-- `parallelRepeat_value_le_max_of_mainLemma_upTo` when `τ ≤ (1 - ε + 100β)^k`:
`val(G^n) ≤ (1 - ε + 100β)^k`. -/
theorem _root_.Games.ProjectionGame.parallelRepeat_value_le_pow_of_mainLemma_upTo
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq B]
    (n : ℕ) {ε β τ : ℝ} (k : ℕ)
    (hval : G.value ≤ 1 - ε)
    (hβ : 0 < β)
    (hτ0 : 0 ≤ τ)
    (hc0 : 0 ≤ 1 - ε + 100 * β)
    (hsize :
      ∀ S : Finset (Fin n), S.card < k →
        log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤ (outsideCard S : ℝ))
    (hthreshold :
      ∀ S : Finset (Fin n), S.card < k →
        pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤ τ)
    (hk : k ≤ n)
    (hτpow : τ ≤ (1 - ε + 100 * β) ^ k) :
    (G.parallelRepeat n).value ≤ (1 - ε + 100 * β) ^ k := by
  exact le_trans
    (G.parallelRepeat_value_le_max_of_mainLemma_upTo n k hval hβ hτ0 hc0 hsize hthreshold hk)
    (max_le hτpow le_rfl)

end

end

end Games.Rao
