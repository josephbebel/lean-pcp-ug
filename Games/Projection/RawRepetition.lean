import Games.Projection.Basic

/-!
# Raw repeated-game events

Events on the i.i.d. question vector `Fin n → X × Y` of the repeated projection game `G^n`: that a
repeated strategy wins coordinate `i` (`rawCoordinateWins`) or every coordinate of a set `I`
(`rawWinsOn`), the probability of the latter, and the question law conditioned on it
(`conditionedQuestionsOnWins`).  The parallel repetition proof conditions on these events for
sets of already-won coordinates.
-/

namespace Games

noncomputable section

namespace ProjectionGame
open Probability

variable {X Y A B : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- The repeated strategy wins coordinate `i` on the raw question vector `q`. -/
def rawCoordinateWins
    (G : ProjectionGame X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (q : Fin n → X × Y) (i : Fin n) : Prop :=
  G.wins (qx q i) (qy q i) (σ.1 (qx q) i) (σ.2 (qy q) i)

/-- The repeated strategy wins every coordinate in `I` on the raw question vector `q`. -/
def rawWinsOn
    (G : ProjectionGame X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (q : Fin n → X × Y) : Prop :=
  ∀ i : Fin n, i ∈ I → G.rawCoordinateWins n σ q i

theorem rawWinsOn_of_subset
    (G : ProjectionGame X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    {I J : Finset (Fin n)} (hIJ : I ⊆ J) {q : Fin n → X × Y} :
    G.rawWinsOn n σ J q → G.rawWinsOn n σ I q := by
  intro hJ i hi
  exact hJ i (hIJ hi)

@[simp]
theorem rawWinsOn_empty
    (G : ProjectionGame X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (q : Fin n → X × Y) :
    G.rawWinsOn n σ ∅ q := by
  intro i hi
  simp at hi

theorem rawWinsOn_univ_iff_rawRepeatWins
    (G : ProjectionGame X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (q : Fin n → X × Y) :
    G.rawWinsOn n σ Finset.univ q ↔ G.rawRepeatWins n σ q := by
  rw [rawRepeatWins_iff]
  constructor
  · intro h i
    exact h i (Finset.mem_univ i)
  · intro h i _hi
    exact h i

theorem rawWinsOn_insert_iff
    (G : ProjectionGame X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (i : Fin n) (q : Fin n → X × Y) :
    G.rawWinsOn n σ (insert i I) q ↔
      G.rawCoordinateWins n σ q i ∧ G.rawWinsOn n σ I q := by
  constructor
  · intro h
    constructor
    · exact h i (Finset.mem_insert_self i I)
    · intro j hj
      exact h j (Finset.mem_insert_of_mem hj)
  · intro h j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact h.1
    · exact h.2 j hj

/-- Probability that the raw repeated game wins every coordinate in `I`. -/
@[reducible] def rawWinsOnProbNNReal
    (G : ProjectionGame X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) : NNReal := by
  classical
  exact (FDist.iid G.q n).probNNReal fun q => G.rawWinsOn n σ I q

@[simp]
theorem rawWinsOnProbNNReal_empty
    (G : ProjectionGame X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B)) :
    G.rawWinsOnProbNNReal n σ ∅ = 1 := by
  classical
  unfold rawWinsOnProbNNReal
  simp

/-- Raw repeated question distribution conditioned on winning every coordinate in `I`. -/
def conditionedQuestionsOnWins
    (G : ProjectionGame X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n))
    (hI : G.rawWinsOnProbNNReal n σ I ≠ 0) : FDist (Fin n → X × Y) := by
  classical
  exact (FDist.iid G.q n).cond (fun q => G.rawWinsOn n σ I q) hI

end ProjectionGame

end

end Games
