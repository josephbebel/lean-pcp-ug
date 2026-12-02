import Games.Projection.Conditioned

/-!
# From a selected coordinate set to the repeated value

Winning all `n` coordinates implies winning any selected set `S` of them, so the win probability
of a strategy in `G^n` is at most its probability of winning `S`. Consequently, if every repeated
strategy has some set `S` it wins with probability at most `c`, then `val(G^n) ≤ c`. This is the
last step after the induction that selects coordinates.
-/

namespace Games.Rao

noncomputable section

section

variable {X Y A B : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- Winning all coordinates is no more likely than winning any selected set of coordinates. -/
theorem _root_.Games.ProjectionGame.rawRepeatWinProb_le_rawWinsOnProb
    (G : ProjectionGame X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) :
    G.rawRepeatWinProb n σ ≤ G.rawWinsOnProb n σ S := by
  rw [← G.rawWinsOnProb_univ_eq_rawRepeatWinProb n σ]
  exact G.rawWinsOnProb_mono n σ (by
    intro i _hi
    simp)

/-- Repeated-game win probability is bounded by the probability of winning any selected set. -/
theorem _root_.Games.ProjectionGame.parallelRepeat_winProb_le_rawWinsOnProb
    (G : ProjectionGame X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) :
    (G.parallelRepeat n).winProb σ ≤ G.rawWinsOnProb n σ S := by
  rw [G.parallelRepeat_winProb_eq_rawRepeatWinProb n σ]
  exact G.rawRepeatWinProb_le_rawWinsOnProb n σ S

/-- If every repeated strategy `σ` admits a coordinate set `S` with `Pr[σ wins S] ≤ c`, then
`val(G^n) ≤ c`. -/
theorem _root_.Games.ProjectionGame.parallelRepeat_value_le_of_forall_exists_subset_bound
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    (n : ℕ) {c : ℝ}
    (h :
      ∀ σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B),
        ∃ S : Finset (Fin n), G.rawWinsOnProb n σ S ≤ c) :
    (G.parallelRepeat n).value ≤ c := by
  exact (G.parallelRepeat n).value_le_of_forall_strategy (by
    intro σ
    rcases h σ with ⟨S, hS⟩
    exact le_trans (G.parallelRepeat_winProb_le_rawWinsOnProb n σ S) hS)

end

end

end Games.Rao
