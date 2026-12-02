import Games.Projection.RawRepetition

/-!
# Many-wins probabilities for repeated projection games

This file defines, for the `n`-fold repetition of a projection game `G : ProjectionGame X Y A B`,
the set of coordinates a deterministic strategy wins, the probability `rawWinsAtLeastProb` of
winning at least `m` coordinates, and its maximum `rawWinsAtLeastValue` over deterministic
strategies. They are
the objects of the concentration bound (Theorem 7 of Anup Rao, *Parallel Repetition in Projection
Games and a Concentration Bound*) for projection games, proved in
`Games.Rao.Concentration.Projection.Theorem7` and `Games.Rao.Concentration.Projection.ViaGeneral`.
-/

namespace Games.Rao

noncomputable section

open scoped BigOperators

section
open Games.ProjectionGame Probability

variable {X Y A B : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- The set of coordinates `i` that the repeated strategy `σ` wins on the question vector `q`. -/
def _root_.Games.ProjectionGame.rawWonSet
    (G : ProjectionGame X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (q : Fin n → X × Y) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i => G.rawCoordinateWins n σ q i

@[simp]
theorem _root_.Games.ProjectionGame.mem_rawWonSet
    (G : ProjectionGame X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (q : Fin n → X × Y) (i : Fin n) :
    i ∈ G.rawWonSet n σ q ↔ G.rawCoordinateWins n σ q i := by
  simp [rawWonSet]

/-- The probability, over i.i.d. question pairs, that the repeated strategy `σ` wins at least `m`
of the `n` coordinates. -/
def _root_.Games.ProjectionGame.rawWinsAtLeastProb
    (G : ProjectionGame X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (m : ℕ) : ℝ := by
  classical
  exact (FDist.iid G.q n).prob fun q => m ≤ (G.rawWonSet n σ q).card

/-- The best probability, over deterministic repeated strategies, of winning at least `m`
coordinates in the `n`-fold repetition. -/
def _root_.Games.ProjectionGame.rawWinsAtLeastValue
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    (n m : ℕ) : ℝ := by
  classical
  exact
    ((Finset.univ : Finset (Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))).image
        (fun σ => G.rawWinsAtLeastProb n σ m)).max'
      (by
        rw [Finset.image_nonempty]
        exact Finset.univ_nonempty)

/-- `rawWinsAtLeastProb n σ m ≤ rawWinsAtLeastValue n m` for every deterministic strategy `σ`. -/
theorem _root_.Games.ProjectionGame.rawWinsAtLeastProb_le_rawWinsAtLeastValue
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (m : ℕ) :
    G.rawWinsAtLeastProb n σ m ≤ G.rawWinsAtLeastValue n m := by
  classical
  unfold rawWinsAtLeastValue
  exact Finset.le_max'
    ((Finset.univ : Finset (Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))).image
      (fun σ => G.rawWinsAtLeastProb n σ m))
    (G.rawWinsAtLeastProb n σ m)
    (Finset.mem_image.mpr ⟨σ, Finset.mem_univ σ, rfl⟩)

/-- If every deterministic repeated strategy wins at least `m` coordinates with probability at most
`C`, then `rawWinsAtLeastValue n m ≤ C`. -/
theorem _root_.Games.ProjectionGame.rawWinsAtLeastValue_le_of_forall_strategy
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    {n m : ℕ} {C : ℝ}
    (h : ∀ σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B),
      G.rawWinsAtLeastProb n σ m ≤ C) :
    G.rawWinsAtLeastValue n m ≤ C := by
  classical
  unfold rawWinsAtLeastValue
  exact Finset.max'_le
    ((Finset.univ : Finset (Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))).image
      (fun σ => G.rawWinsAtLeastProb n σ m))
    _
    C
    (by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨σ, _hσ, rfl⟩
      exact h σ)

end

end

end Games.Rao
