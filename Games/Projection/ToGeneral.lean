import Games.General.Basic
import Games.Projection.Basic

/-!
# Projection games as arbitrary-predicate games

This file views a projection game as a game in the general finite two-prover model
(`Games.Game`), with the same question distribution and acceptance predicate, and shows that
winning probabilities and values agree. The parallel-repetition and concentration arguments
themselves work with the projection-game and edge-sampled game modules directly.
-/

namespace Games

noncomputable section

namespace ProjectionGame

variable {X Y A B : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- The underlying arbitrary-predicate game of a projection game. -/
def toGame (G : ProjectionGame X Y A B) : Game X Y A B where
  q := G.q
  accept := fun x y a b => G.wins x y a b

@[simp]
theorem toGame_wins (G : ProjectionGame X Y A B) (x : X) (y : Y) (a : A) (b : B) :
    G.toGame.wins x y a b ↔ G.wins x y a b :=
  Iff.rfl

@[simp]
theorem toGame_winProb (G : ProjectionGame X Y A B) (σ : Strategy X Y A B) :
    G.toGame.winProb σ = G.winProb σ :=
  rfl

@[simp]
theorem toGame_value (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B] :
    G.toGame.value = G.value :=
  rfl

end ProjectionGame

end

end Games
