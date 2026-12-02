import Games.Projection.Edge.Conditioned
import Games.Rao.Averages

/-!
# One-step prefix identity for Rao's concentration proof

Lemma 31 of Anup Rao, *Parallel Repetition in Projection Games and a Concentration Bound*, adds one
fresh coordinate at a time to the set of coordinates the strategy is required to win. This file
proves the identity behind that step for edge-sampled projection games: the probability of winning
every coordinate of `S`, times the average over `j ∉ S` of the conditional probability of also
winning `j`, equals the average over `j ∉ S` of the probability of winning every coordinate of
`insert j S`.
-/

namespace Games.Rao

noncomputable section

section
open Games.EdgeProjectionGame

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]

/-- The conditional probability that `σ` wins coordinate `j` given that it wins every coordinate of
`S`, defined as `0` when that event has probability zero. With this convention finite averages of
it need no nonzero hypotheses. -/
def _root_.Games.EdgeProjectionGame.rawConditionalCoordinateWinProbOrZero
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (j : Fin n) : ℝ :=
  if hS : G.rawWinsOnProbNNReal n σ S ≠ 0 then
    G.conditionedCoordinateWinProb n σ S hS j
  else
    0

theorem _root_.Games.EdgeProjectionGame.rawConditionalCoordinateWinProbOrZero_nonneg
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (j : Fin n) :
    0 ≤ G.rawConditionalCoordinateWinProbOrZero n σ S j := by
  classical
  unfold rawConditionalCoordinateWinProbOrZero
  by_cases hS : G.rawWinsOnProbNNReal n σ S ≠ 0
  · simp [hS, G.conditionedCoordinateWinProb_nonneg n σ S hS j]
  · simp [hS]

theorem _root_.Games.EdgeProjectionGame.rawConditionalCoordinateWinProbOrZero_le_one
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (j : Fin n) :
    G.rawConditionalCoordinateWinProbOrZero n σ S j ≤ 1 := by
  classical
  unfold rawConditionalCoordinateWinProbOrZero
  by_cases hS : G.rawWinsOnProbNNReal n σ S ≠ 0
  · simp [hS, G.conditionedCoordinateWinProb_le_one n σ S hS j]
  · simp [hS]

/-- The average over coordinates `j ∉ S` of `rawConditionalCoordinateWinProbOrZero`: the average
conditional probability that `σ` wins a fresh coordinate outside `S`, given that it wins on `S`. -/
def _root_.Games.EdgeProjectionGame.rawNextWinAvg
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) : ℝ :=
  avgOutside S (fun j => G.rawConditionalCoordinateWinProbOrZero n σ S j)

theorem _root_.Games.EdgeProjectionGame.rawNextWinAvg_nonneg
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) :
    0 ≤ G.rawNextWinAvg n σ S := by
  unfold rawNextWinAvg
  exact avgOutside_nonneg S _ (by
    intro j _hj
    exact G.rawConditionalCoordinateWinProbOrZero_nonneg n σ S j)

theorem _root_.Games.EdgeProjectionGame.rawNextWinAvg_le_one
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) :
    G.rawNextWinAvg n σ S ≤ 1 := by
  unfold rawNextWinAvg
  exact avgOutside_le_of_forall_le S _
    (by norm_num : (0 : ℝ) ≤ 1)
    (by
      intro j _hj
      exact G.rawConditionalCoordinateWinProbOrZero_le_one n σ S j)

theorem _root_.Games.EdgeProjectionGame.rawWinsOnProb_insert_eq_rawWinsOnProb_mul_condOrZero
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (j : Fin n) :
    G.rawWinsOnProb n σ (insert j S) =
      G.rawWinsOnProb n σ S *
        G.rawConditionalCoordinateWinProbOrZero n σ S j := by
  classical
  by_cases hS : G.rawWinsOnProbNNReal n σ S ≠ 0
  · unfold rawConditionalCoordinateWinProbOrZero
    simp [hS]
    rw [G.rawWinsOnProb_insert_eq_conditionedCoordinateWinProb_mul n σ S hS j]
    ring
  · have hSzeroNN : G.rawWinsOnProbNNReal n σ S = 0 := not_ne_iff.mp hS
    have hSzero : G.rawWinsOnProb n σ S = 0 := by
      unfold rawWinsOnProb
      exact_mod_cast hSzeroNN
    have hinsert_le : G.rawWinsOnProb n σ (insert j S) ≤ G.rawWinsOnProb n σ S :=
      G.rawWinsOnProb_insert_le n σ S j
    have hinsert_zero : G.rawWinsOnProb n σ (insert j S) = 0 := by
      exact le_antisymm (by simpa [hSzero] using hinsert_le)
        (G.rawWinsOnProb_nonneg n σ (insert j S))
    unfold rawConditionalCoordinateWinProbOrZero
    simp [hS, hSzero, hinsert_zero]

/-- One-step prefix identity: `P[win on S] · rawNextWinAvg S` equals the average over `j ∉ S` of
`P[win on insert j S]`. -/
theorem _root_.Games.EdgeProjectionGame.rawWinsOnProb_mul_rawNextWinAvg_eq_avgOutside_insert
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) :
    G.rawWinsOnProb n σ S * G.rawNextWinAvg n σ S =
      avgOutside S (fun j => G.rawWinsOnProb n σ (insert j S)) := by
  unfold rawNextWinAvg
  rw [← avgOutside_const_mul]
  congr
  funext j
  rw [G.rawWinsOnProb_insert_eq_rawWinsOnProb_mul_condOrZero n σ S j]

end

end

end Games.Rao
