import Games.Projection.Edge.Conditioned

/-!
# Winning all coordinates is no likelier than winning a subset

For an edge-sampled projection game, the probability that a repeated strategy wins all `n`
coordinates is at most the probability that it wins the coordinates of any set `S`. Consequently,
if every repeated strategy has some set `S` with `Pr[W_S] ≤ c`, then `val(G^n) ≤ c`; this is the
last step of the coordinate induction in `Games.Rao.Edge.FinalInduction`.
-/

namespace Games.Rao

noncomputable section

section

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]

/-- Winning all coordinates is no more likely than winning any selected set of coordinates. -/
theorem _root_.Games.EdgeProjectionGame.rawRepeatWinProb_le_rawWinsOnProb
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) :
    G.rawRepeatWinProb n σ ≤ G.rawWinsOnProb n σ S := by
  rw [← G.rawWinsOnProb_univ_eq_rawRepeatWinProb n σ]
  exact G.rawWinsOnProb_mono n σ (by
    intro i _hi
    simp)

/-- Repeated-game win probability is bounded by the probability of winning any selected set. -/
theorem _root_.Games.EdgeProjectionGame.parallelRepeat_winProb_le_rawWinsOnProb
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) :
    (G.parallelRepeat n).winProb σ ≤ G.rawWinsOnProb n σ S := by
  rw [G.parallelRepeat_winProb_eq_rawRepeatWinProb n σ]
  exact G.rawRepeatWinProb_le_rawWinsOnProb n σ S

/-- If every repeated strategy `σ` has a set `S` with `Pr[W_S] ≤ c`, then `val(G^n) ≤ c`. -/
theorem _root_.Games.EdgeProjectionGame.parallelRepeat_value_le_of_forall_exists_subset_bound
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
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
