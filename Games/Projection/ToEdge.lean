import Games.Projection.Edge.Basic

/-!
# Canonical edge presentation of projection games

Every projection game is an edge-sampled projection game whose hidden edge is the question pair
itself (`ProjectionGame.toEdge`).  This file shows that win probabilities and values, of the game
and of its parallel repetitions, are unchanged by this presentation, so results proved for
edge-sampled games (such as Rao's parallel repetition bound) specialize to projection games.
-/

namespace Games

noncomputable section

namespace ProjectionGame

variable {X Y A B : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- The canonical edge-sampled form of a projection game, with hidden edge `E = X × Y`. -/
def toEdge (G : ProjectionGame X Y A B) :
    EdgeProjectionGame X Y A B (X × Y) where
  q := G.q
  left := Prod.fst
  right := Prod.snd
  proj := fun xy b => G.proj xy.1 xy.2 b

@[simp]
theorem toEdge_left (G : ProjectionGame X Y A B) (xy : X × Y) :
    G.toEdge.left xy = xy.1 := rfl

@[simp]
theorem toEdge_right (G : ProjectionGame X Y A B) (xy : X × Y) :
    G.toEdge.right xy = xy.2 := rfl

@[simp]
theorem toEdge_proj (G : ProjectionGame X Y A B) (xy : X × Y) (b : B) :
    G.toEdge.proj xy b = G.proj xy.1 xy.2 b := rfl

@[simp]
theorem toEdge_wins (G : ProjectionGame X Y A B) (xy : X × Y) (a : A) (b : B) :
    G.toEdge.wins xy a b ↔ G.wins xy.1 xy.2 a b :=
  Iff.rfl

@[simp]
theorem toEdge_winProb (G : ProjectionGame X Y A B) (σ : Strategy X Y A B) :
    G.toEdge.winProb σ = G.winProb σ :=
  rfl

@[simp]
theorem toEdge_value (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B] :
    G.toEdge.value = G.value :=
  rfl

/-- Raw repeated wins are unchanged by viewing a projection game as its canonical edge game. -/
@[simp]
theorem toEdge_rawRepeatWins
    (G : ProjectionGame X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (q : Fin n → X × Y) :
    G.toEdge.rawRepeatWins n σ q ↔ G.rawRepeatWins n σ q :=
  Iff.rfl

/-- Parallel-repeated win probability is unchanged by the canonical edge presentation. -/
@[simp]
theorem toEdge_parallelRepeat_winProb
    (G : ProjectionGame X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B)) :
    (G.toEdge.parallelRepeat n).winProb σ = (G.parallelRepeat n).winProb σ := by
  rw [EdgeProjectionGame.parallelRepeat_winProb_eq_rawRepeatWinProb,
    ProjectionGame.parallelRepeat_winProb_eq_rawRepeatWinProb]
  rfl

/-- Parallel-repeated value is unchanged by the canonical edge presentation. -/
@[simp]
theorem toEdge_parallelRepeat_value
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B] (n : ℕ) :
    (G.toEdge.parallelRepeat n).value = (G.parallelRepeat n).value := by
  unfold EdgeProjectionGame.value ProjectionGame.value
  congr
  ext σ
  exact G.toEdge_parallelRepeat_winProb n σ

end ProjectionGame

end

end Games
