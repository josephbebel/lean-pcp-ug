import Games.Projection.Edge.BlockRepetition
import Games.Projection.ToEdge

/-!
# Block repetition for projection and unique games

The block lower bound `value(G^n)^r ≤ value(G^(r·n))` for edge-sampled projection games
(`EdgeProjectionGame.parallelRepeat_value_pow_le_parallelRepeat_mul_value`) specializes to
ordinary projection games through their canonical edge presentation `ProjectionGame.toEdge`, and
then to unique games through `UniqueGame.toProjectionGame`.
-/

namespace Games

noncomputable section

namespace ProjectionGame

variable {X Y A B : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- `value(G^n)^r ≤ value(G^(r·n))`: an optimal strategy for `G^n`, played independently on
each of `r` blocks of `n` coordinates, is a strategy for `G^(r·n)`. -/
theorem parallelRepeat_value_pow_le_parallelRepeat_mul_value
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B] (r n : ℕ) :
    (G.parallelRepeat n).value ^ r ≤ (G.parallelRepeat (r * n)).value := by
  simpa using
    EdgeProjectionGame.parallelRepeat_value_pow_le_parallelRepeat_mul_value
      (G := G.toEdge) r n

end ProjectionGame

namespace UniqueGame

variable {X Y S : Type*}
variable [Fintype X] [Fintype Y] [Fintype S]

/-- The block lower bound `value(G^n)^r ≤ value(G^(r·n))` for unique games. -/
theorem parallelRepeat_value_pow_le_parallelRepeat_mul_value
    (G : UniqueGame X Y S) [Nonempty S] (r n : ℕ) :
    (G.parallelRepeat n).value ^ r ≤ (G.parallelRepeat (r * n)).value := by
  simpa [UniqueGame.value] using
    ProjectionGame.parallelRepeat_value_pow_le_parallelRepeat_mul_value
      (G := G.toProjectionGame) r n

end UniqueGame

end

end Games
