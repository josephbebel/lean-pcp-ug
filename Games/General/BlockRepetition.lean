import Probability.FDist.IidBlock
import Probability.FDist.IidEvents
import Games.General.Basic

/-!
# Block repetition for arbitrary games

This file proves the block lower bound `val(G^n)^r ≤ val(G^(r * n))` for arbitrary finite games
(`Game.parallelRepeat_value_pow_le_parallelRepeat_mul_value`), which lets a bound proved for
large `n` be transferred to all `n`.  A strategy for `G^n`, played independently in each of `r`
blocks, is a strategy for `G^(r * n)` after flattening the block and coordinate indices.
-/

namespace Games

noncomputable section

namespace Game
open Probability

variable {X Y A B : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- A value-maximizing deterministic strategy exists for every finite game. -/
theorem exists_strategy_value
    (G : Game X Y A B) [Nonempty A] [Nonempty B] :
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

/-- Play the same `G^n` strategy independently in each of `r` blocks, flattened as a strategy
for `G^(r * n)`. -/
def flattenRepeatedStrategy
    (r n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B)) :
    Strategy (Fin (r * n) → X) (Fin (r * n) → Y)
      (Fin (r * n) → A) (Fin (r * n) → B) :=
  (fun xs k => σ.1 ((finBlockEquiv r n X).symm xs k.divNat) k.modNat,
    fun ys k => σ.2 ((finBlockEquiv r n Y).symm ys k.divNat) k.modNat)

/-- Flattening preserves the all-coordinates win event for the repeated block strategy. -/
theorem rawRepeatWins_flattenRepeatedStrategy_iff
    (G : Game X Y A B) (r n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (qss : Fin r → Fin n → X × Y) :
    G.rawRepeatWins (r * n) (flattenRepeatedStrategy r n σ)
        (finBlockEquiv r n (X × Y) qss) ↔
      ∀ i : Fin r, G.rawRepeatWins n σ (qss i) := by
  have hx :
      (finBlockEquiv r n X).symm (qx (finBlockEquiv r n (X × Y) qss)) =
        fun i => qx (qss i) := by
    funext i j
    simp [qx]
  have hy :
      (finBlockEquiv r n Y).symm (qy (finBlockEquiv r n (X × Y) qss)) =
        fun i => qy (qss i) := by
    funext i j
    simp [qy]
  rw [G.rawRepeatWins_iff]
  constructor
  · intro h i
    rw [G.rawRepeatWins_iff]
    intro j
    have hk := h (finProdFinEquiv (i, j))
    simpa [flattenRepeatedStrategy, rawCoordinateWins, qx, qy, hx, hy] using hk
  · intro h k
    have hi := (G.rawRepeatWins_iff n σ (qss k.divNat)).mp (h k.divNat) k.modNat
    simpa [flattenRepeatedStrategy, rawCoordinateWins, qx, qy, hx, hy] using hi

/-- The flattened block strategy wins with probability equal to the `r`th power of the original
`G^n` strategy's win probability. -/
theorem parallelRepeat_winProb_flattenRepeatedStrategy
    (G : Game X Y A B) (r n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B)) :
    (G.parallelRepeat (r * n)).winProb (flattenRepeatedStrategy r n σ) =
      ((G.parallelRepeat n).winProb σ) ^ r := by
  classical
  calc
    (G.parallelRepeat (r * n)).winProb (flattenRepeatedStrategy r n σ)
        = G.rawRepeatWinProb (r * n) (flattenRepeatedStrategy r n σ) := by
          rw [G.parallelRepeat_winProb_eq_rawRepeatWinProb]
    _ = (FDist.iid G.q (r * n)).prob
          (fun qs => G.rawRepeatWins (r * n) (flattenRepeatedStrategy r n σ) qs) := by
          rfl
    _ = ((FDist.iid (FDist.iid G.q n) r).map (finBlockEquiv r n (X × Y))).prob
          (fun qs => G.rawRepeatWins (r * n) (flattenRepeatedStrategy r n σ) qs) := by
          rw [FDist.iid_iid_flatten]
    _ = (FDist.iid (FDist.iid G.q n) r).prob
          (fun qss =>
            G.rawRepeatWins (r * n) (flattenRepeatedStrategy r n σ)
              (finBlockEquiv r n (X × Y) qss)) := by
          rw [FDist.prob_map_preimage]
    _ = (FDist.iid (FDist.iid G.q n) r).prob
          (fun qss => ∀ i : Fin r, G.rawRepeatWins n σ (qss i)) := by
          exact FDist.prob_congr _ (fun qss =>
            G.rawRepeatWins_flattenRepeatedStrategy_iff r n σ qss)
    _ = ((FDist.iid G.q n).prob fun qs => G.rawRepeatWins n σ qs) ^ r := by
          exact FDist.iid_prob_forall (FDist.iid G.q n)
            (fun qs => G.rawRepeatWins n σ qs) r
    _ = ((G.parallelRepeat n).winProb σ) ^ r := by
          rw [G.parallelRepeat_winProb_eq_rawRepeatWinProb]
          rfl

/-- `val(G^n)^r ≤ val(G^(r * n))`: an optimal strategy for `G^n`, repeated independently across
`r` blocks, is a strategy for `G^(r * n)`. -/
theorem parallelRepeat_value_pow_le_parallelRepeat_mul_value
    (G : Game X Y A B) [Nonempty A] [Nonempty B] (r n : ℕ) :
    (G.parallelRepeat n).value ^ r ≤ (G.parallelRepeat (r * n)).value := by
  classical
  rcases (G.parallelRepeat n).exists_strategy_value with ⟨σ, hσ⟩
  calc
    (G.parallelRepeat n).value ^ r = ((G.parallelRepeat n).winProb σ) ^ r := by
      rw [hσ]
    _ = (G.parallelRepeat (r * n)).winProb (flattenRepeatedStrategy r n σ) := by
      rw [G.parallelRepeat_winProb_flattenRepeatedStrategy r n σ]
    _ ≤ (G.parallelRepeat (r * n)).value :=
      (G.parallelRepeat (r * n)).strategyValue_le_value (flattenRepeatedStrategy r n σ)

end Game

end

end Games
