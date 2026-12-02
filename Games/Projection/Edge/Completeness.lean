import Probability.FDist.IidEvents
import Games.Projection.Edge.Basic
import Games.Unique.Basic

/-!
# Completeness lower bounds for edge-sampled repeated games

Playing a deterministic single-game strategy independently in every coordinate gives the
standard lower bound `value(G)^n ≤ value(G^n)` for edge-sampled projection games and edge-sampled
unique games.
-/

namespace Games

noncomputable section

namespace EdgeProjectionGame
open Probability

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]

/-- The strategy for `G^n` that applies the single-game strategy `σ` in every coordinate. -/
def coordinatewiseStrategy (σ : Strategy X Y A B) (n : ℕ) :
    Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B) :=
  (fun xs i => σ.1 (xs i), fun ys i => σ.2 (ys i))

theorem exists_strategy_value
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B] :
    ∃ σ : Strategy X Y A B, G.winProb σ = G.value := by
  classical
  unfold value
  have hnonempty :
      ((Finset.univ : Finset (Strategy X Y A B)).image G.winProb).Nonempty := by
    rw [Finset.image_nonempty]
    exact Finset.univ_nonempty
  have hmem :
      ((Finset.univ : Finset (Strategy X Y A B)).image G.winProb).max' hnonempty ∈
        ((Finset.univ : Finset (Strategy X Y A B)).image G.winProb) :=
    Finset.max'_mem _ _
  rcases Finset.mem_image.mp hmem with ⟨σ, _hσ, hσ⟩
  exact ⟨σ, hσ⟩

theorem rawRepeatWins_coordinatewiseStrategy_iff
    (G : EdgeProjectionGame X Y A B E) (σ : Strategy X Y A B) (n : ℕ)
    (es : Fin n → E) :
    G.rawRepeatWins n (coordinatewiseStrategy σ n) es ↔
      ∀ i : Fin n, G.wins (es i) (σ.1 (G.left (es i))) (σ.2 (G.right (es i))) := by
  rw [G.rawRepeatWins_iff]
  simp [coordinatewiseStrategy]

/-- The repeated coordinatewise strategy wins with probability `(G.winProb σ)^n`. -/
theorem parallelRepeat_winProb_coordinatewiseStrategy
    (G : EdgeProjectionGame X Y A B E) (σ : Strategy X Y A B) (n : ℕ) :
    (G.parallelRepeat n).winProb (coordinatewiseStrategy σ n) =
      (G.winProb σ) ^ n := by
  classical
  calc
    (G.parallelRepeat n).winProb (coordinatewiseStrategy σ n)
        = G.rawRepeatWinProb n (coordinatewiseStrategy σ n) := by
          rw [G.parallelRepeat_winProb_eq_rawRepeatWinProb]
    _ =
        (FDist.iid G.q n).prob
          (fun es => ∀ i : Fin n,
            G.wins (es i) (σ.1 (G.left (es i))) (σ.2 (G.right (es i)))) := by
          unfold rawRepeatWinProb
          exact FDist.prob_congr _ (fun es =>
            G.rawRepeatWins_coordinatewiseStrategy_iff σ n es)
    _ = (G.q.prob fun e => G.wins e (σ.1 (G.left e)) (σ.2 (G.right e))) ^ n := by
          rw [FDist.iid_prob_forall (μ := G.q)
            (E := fun e : E => G.wins e (σ.1 (G.left e)) (σ.2 (G.right e)))
            (n := n)]
    _ = (G.winProb σ) ^ n := by
          rfl

/-- Repetition preserves completeness, `value(G)^n ≤ value(G^n)`: play an optimal single-game
strategy independently in every coordinate. -/
theorem value_pow_le_parallelRepeat_value
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B] (n : ℕ) :
    G.value ^ n ≤ (G.parallelRepeat n).value := by
  rcases G.exists_strategy_value with ⟨σ, hσ⟩
  calc
    G.value ^ n = (G.winProb σ) ^ n := by
      rw [hσ]
    _ = (G.parallelRepeat n).winProb (coordinatewiseStrategy σ n) := by
      rw [G.parallelRepeat_winProb_coordinatewiseStrategy]
    _ ≤ (G.parallelRepeat n).value :=
      (G.parallelRepeat n).strategyValue_le_value (coordinatewiseStrategy σ n)

end EdgeProjectionGame

namespace EdgeUniqueGame

variable {X Y S E : Type*}
variable [Fintype X] [Fintype Y] [Fintype S] [Fintype E]

/-- `value(G)^n ≤ value(G^n)` for edge-sampled unique games. -/
theorem value_pow_le_parallelRepeat_value
    (G : EdgeUniqueGame X Y S E) [Nonempty S] (n : ℕ) :
    G.value ^ n ≤ (G.parallelRepeat n).value := by
  simpa [EdgeUniqueGame.value] using
    EdgeProjectionGame.value_pow_le_parallelRepeat_value
      (G := G.toEdgeProjectionGame) n

end EdgeUniqueGame

end

end Games
