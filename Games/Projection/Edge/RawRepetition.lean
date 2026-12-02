import Games.Projection.Edge.Basic

/-!
# Raw repeated edge-sampled game events

Events on the i.i.d. hidden edge vector `Fin n → E` of a repeated edge-sampled projection game:
that a repeated strategy wins coordinate `i` (`rawCoordinateWins`) or every coordinate of a set
`I` (`rawWinsOn`), the probability of the latter, and the edge law conditioned on it
(`conditionedEdgesOnWins`).  The parallel repetition proof conditions on these events for sets of
already-won coordinates.
-/

namespace Games

noncomputable section

namespace EdgeProjectionGame
open Probability

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]

/-- The repeated strategy wins coordinate `i` on the raw hidden edge vector `es`. -/
def rawCoordinateWins
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (es : Fin n → E) (i : Fin n) : Prop :=
  G.wins (es i)
    (σ.1 ((G.parallelRepeat n).left es) i)
    (σ.2 ((G.parallelRepeat n).right es) i)

/-- The repeated strategy wins every coordinate in `I` on the raw hidden edge vector `es`. -/
def rawWinsOn
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (es : Fin n → E) : Prop :=
  ∀ i : Fin n, i ∈ I → G.rawCoordinateWins n σ es i

theorem rawWinsOn_of_subset
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    {I J : Finset (Fin n)} (hIJ : I ⊆ J) {es : Fin n → E} :
    G.rawWinsOn n σ J es → G.rawWinsOn n σ I es := by
  intro hJ i hi
  exact hJ i (hIJ hi)

@[simp]
theorem rawWinsOn_empty
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (es : Fin n → E) :
    G.rawWinsOn n σ ∅ es := by
  intro i hi
  simp at hi

theorem rawWinsOn_univ_iff_rawRepeatWins
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (es : Fin n → E) :
    G.rawWinsOn n σ Finset.univ es ↔ G.rawRepeatWins n σ es := by
  rw [rawRepeatWins_iff]
  constructor
  · intro h i
    exact h i (Finset.mem_univ i)
  · intro h i _hi
    exact h i

theorem rawWinsOn_insert_iff
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (i : Fin n) (es : Fin n → E) :
    G.rawWinsOn n σ (insert i I) es ↔
      G.rawCoordinateWins n σ es i ∧ G.rawWinsOn n σ I es := by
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
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) : NNReal := by
  classical
  exact (FDist.iid G.q n).probNNReal fun es => G.rawWinsOn n σ I es

@[simp]
theorem rawWinsOnProbNNReal_empty
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B)) :
    G.rawWinsOnProbNNReal n σ ∅ = 1 := by
  classical
  unfold rawWinsOnProbNNReal
  simp

/-- Raw hidden edge-vector distribution conditioned on winning every coordinate in `I`. -/
def conditionedEdgesOnWins
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n))
    (hI : G.rawWinsOnProbNNReal n σ I ≠ 0) : FDist (Fin n → E) := by
  classical
  exact (FDist.iid G.q n).cond (fun es => G.rawWinsOn n σ I es) hI

end EdgeProjectionGame

end

end Games
