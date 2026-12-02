import Probability.FDist.IidEvents
import Games.Projection.RawRepetition
import Games.Unique.Basic

/-!
# Completeness lower bounds for repeated games

Playing a deterministic single-game strategy independently in every coordinate gives the
standard lower bound `value(G)^n ≤ value(G^n)`, for projection games and for unique games.
-/

namespace Games

noncomputable section

namespace ProjectionGame
open Probability

variable {X Y A B : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- The strategy for `G^n` that applies the single-game strategy `σ` in every coordinate. -/
def coordinatewiseStrategy (σ : Strategy X Y A B) (n : ℕ) :
    Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B) :=
  (fun xs i => σ.1 (xs i), fun ys i => σ.2 (ys i))

theorem exists_strategy_value
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B] :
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
    (G : ProjectionGame X Y A B) (σ : Strategy X Y A B) (n : ℕ)
    (q : Fin n → X × Y) :
    G.rawRepeatWins n (coordinatewiseStrategy σ n) q ↔
      ∀ i : Fin n, G.wins (q i).1 (q i).2 (σ.1 (q i).1) (σ.2 (q i).2) := by
  rw [G.rawRepeatWins_iff]
  simp [coordinatewiseStrategy, qx, qy]

/-- The repeated coordinatewise strategy wins with probability `(G.winProb σ)^n`. -/
theorem parallelRepeat_winProb_coordinatewiseStrategy
    (G : ProjectionGame X Y A B) (σ : Strategy X Y A B) (n : ℕ) :
    (G.parallelRepeat n).winProb (coordinatewiseStrategy σ n) =
      (G.winProb σ) ^ n := by
  classical
  calc
    (G.parallelRepeat n).winProb (coordinatewiseStrategy σ n)
        = G.rawRepeatWinProb n (coordinatewiseStrategy σ n) := by
          rw [G.parallelRepeat_winProb_eq_rawRepeatWinProb]
    _ =
        (FDist.iid G.q n).prob
          (fun q => ∀ i : Fin n,
            G.wins (q i).1 (q i).2 (σ.1 (q i).1) (σ.2 (q i).2)) := by
          unfold rawRepeatWinProb
          exact FDist.prob_congr _ (fun q =>
            G.rawRepeatWins_coordinatewiseStrategy_iff σ n q)
    _ = (G.q.prob
          (fun xy => G.wins xy.1 xy.2 (σ.1 xy.1) (σ.2 xy.2))) ^ n := by
          rw [FDist.iid_prob_forall (μ := G.q)
            (E := fun xy : X × Y => G.wins xy.1 xy.2 (σ.1 xy.1) (σ.2 xy.2))
            (n := n)]
    _ = (G.winProb σ) ^ n := by
          rfl

/-- Repetition preserves completeness, `value(G)^n ≤ value(G^n)`: play an optimal single-game
strategy independently in every coordinate. -/
theorem value_pow_le_parallelRepeat_value
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B] (n : ℕ) :
    G.value ^ n ≤ (G.parallelRepeat n).value := by
  rcases G.exists_strategy_value with ⟨σ, hσ⟩
  calc
    G.value ^ n = (G.winProb σ) ^ n := by
      rw [hσ]
    _ = (G.parallelRepeat n).winProb (coordinatewiseStrategy σ n) := by
      rw [G.parallelRepeat_winProb_coordinatewiseStrategy]
    _ ≤ (G.parallelRepeat n).value :=
      (G.parallelRepeat n).strategyValue_le_value (coordinatewiseStrategy σ n)

end ProjectionGame

namespace UniqueGame

variable {X Y S : Type*}
variable [Fintype X] [Fintype Y] [Fintype S]

/-- `value(G)^n ≤ value(G^n)` for unique games. -/
theorem value_pow_le_parallelRepeat_value
    (G : UniqueGame X Y S) [Nonempty S] (n : ℕ) :
    G.value ^ n ≤ (G.parallelRepeat n).value := by
  simpa [UniqueGame.value] using
    ProjectionGame.value_pow_le_parallelRepeat_value (G := G.toProjectionGame) n

end UniqueGame

end

end Games
