import Probability.FDist.Disintegration
import Probability.FDist.Pi.Update
import Games.Projection.Edge.Conditioned
import Games.Projection.ToEdge
import Games.Unique.Basic

/-!
# Monotonicity of repeated projection-game value

For `0 < n`, `value(G^n) ≤ value(G)`: requiring every repeated coordinate to win can only reduce
the value.  The proof is the standard averaging argument: fix one coordinate `j`, split an i.i.d.
edge vector into the vector with coordinate `j` erased and the `j`th edge, and read the repeated
strategy at coordinate `j` as a shared-randomness strategy for the base game.  The bound is
proved for edge-sampled projection games and transferred to projection games, unique games and
edge-sampled unique games.
-/

namespace Games

noncomputable section

namespace EdgeProjectionGame
open Probability

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]

@[simp]
theorem parallelRepeat_left_update
    (G : EdgeProjectionGame X Y A B E) {n : ℕ} (es : Fin n → E) (j : Fin n) (e : E) :
    (G.parallelRepeat n).left (Function.update es j e) =
      Function.update ((G.parallelRepeat n).left es) j (G.left e) := by
  funext i
  by_cases hij : i = j
  · subst i
    simp
  · simp [Function.update, hij]

@[simp]
theorem parallelRepeat_right_update
    (G : EdgeProjectionGame X Y A B E) {n : ℕ} (es : Fin n → E) (j : Fin n) (e : E) :
    (G.parallelRepeat n).right (Function.update es j e) =
      Function.update ((G.parallelRepeat n).right es) j (G.right e) := by
  funext i
  by_cases hij : i = j
  · subst i
    simp
  · simp [Function.update, hij]

omit [Fintype E] in
theorem update_update_self
    {n : ℕ} (es : Fin n → E) (j : Fin n) (e : E) :
    Function.update (Function.update es j e) j (es j) = es := by
  funext i
  by_cases hij : i = j
  · subst i
    simp
  · simp [Function.update, hij]

/-- The unconditioned probability of winning a fixed coordinate is bounded by the base-game
value.  The repeated strategy induces a randomized base strategy by sampling all non-`j`
coordinates as shared randomness. -/
theorem conditionedCoordinateWinProb_empty_le_value
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (h : G.rawWinsOnProbNNReal n σ ∅ ≠ 0)
    (j : Fin n) :
    G.conditionedCoordinateWinProb n σ ∅ h j ≤ G.value := by
  classical
  let e0 : E := Classical.choice (FDist.nonempty_of_fdist G.q)
  let erased : FDist (Fin n → E) :=
    (FDist.iid G.q n).map fun es => Function.update es j e0
  let sa : (Fin n → E) → X → A :=
    fun es x => σ.1 (Function.update ((G.parallelRepeat n).left es) j x) j
  let sb : (Fin n → E) → Y → B :=
    fun es y => σ.2 (Function.update ((G.parallelRepeat n).right es) j y) j
  have hcoord :
      G.conditionedCoordinateWinProb n σ ∅ h j =
        ∑ es, (erased.p es : ℝ) * G.winProb (sa es, sb es) := by
    unfold conditionedCoordinateWinProb
    rw [G.conditionedEdgesOnWins_empty n σ h]
    let split : (Fin n → E) → (Fin n → E) × E :=
      fun es => (Function.update es j e0, es j)
    let restore : ((Fin n → E) × E) → (Fin n → E) :=
      fun z => Function.update z.1 j z.2
    have hsplit :
        (FDist.iid G.q n).map split = erased.prod G.q := by
      simpa [split, erased] using FDist.iid_map_update_prod G.q n j e0
    calc
      (FDist.iid G.q n).prob (fun es => G.rawCoordinateWins n σ es j)
          =
        ((FDist.iid G.q n).map split).prob
            (fun z => G.rawCoordinateWins n σ (restore z) j) := by
          rw [FDist.prob_map_preimage]
          exact (FDist.iid G.q n).prob_congr (by
            intro es
            rw [show restore (split es) = es by
              simp [restore, split]])
      _ =
        (erased.prod G.q).prob
            (fun z => G.rawCoordinateWins n σ (restore z) j) := by
          rw [hsplit]
      _ =
        ∑ es, (erased.p es : ℝ) * G.winProb (sa es, sb es) := by
          unfold FDist.prod
          rw [FDist.prob_bind]
          refine Finset.sum_congr rfl ?_
          intro es _hes
          congr 1
          rw [FDist.prob_map_preimage]
          unfold winProb
          exact G.q.prob_congr (by
            intro e
            unfold rawCoordinateWins restore
            rw [parallelRepeat_left_update, parallelRepeat_right_update]
            simp [sa, sb])
  rw [hcoord]
  exact G.randomized_strategies_do_not_help erased sa sb

/-- For a fixed repeated strategy, winning all coordinates is no more likely than the base-game
value, provided the repetition count is positive. -/
theorem rawRepeatWinProb_le_value_of_pos
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (hn : 0 < n) :
    G.rawRepeatWinProb n σ ≤ G.value := by
  classical
  let j : Fin n := ⟨0, hn⟩
  have hcoord :
      G.rawWinsOnProb n σ ({j} : Finset (Fin n)) ≤ G.value := by
    have hnonzero : G.rawWinsOnProbNNReal n σ ∅ ≠ 0 := by
      simp
    have hinsert :=
      G.rawWinsOnProb_insert_eq_conditionedCoordinateWinProb_mul n σ ∅ hnonzero j
    have hle := G.conditionedCoordinateWinProb_empty_le_value n σ hnonzero j
    have hsingleton :
        G.rawWinsOnProb n σ ({j} : Finset (Fin n)) =
          G.conditionedCoordinateWinProb n σ ∅ hnonzero j := by
      rw [show ({j} : Finset (Fin n)) = insert j ∅ by simp]
      rw [hinsert]
      simp
    rw [hsingleton]
    exact hle
  calc
    G.rawRepeatWinProb n σ
        = G.rawWinsOnProb n σ Finset.univ := by
          rw [← G.rawWinsOnProb_univ_eq_rawRepeatWinProb n σ]
    _ ≤ G.rawWinsOnProb n σ ({j} : Finset (Fin n)) := by
          exact G.rawWinsOnProb_mono n σ (by intro i _hi; simp)
    _ ≤ G.value := hcoord

/-- Positive parallel repetition cannot increase the deterministic value of an edge-sampled
projection game. -/
theorem parallelRepeat_value_le_value_of_pos
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    (n : ℕ) (hn : 0 < n) :
    (G.parallelRepeat n).value ≤ G.value := by
  classical
  exact (G.parallelRepeat n).value_le_of_forall_strategy (by
    intro σ
    rw [G.parallelRepeat_winProb_eq_rawRepeatWinProb n σ]
    exact G.rawRepeatWinProb_le_value_of_pos n σ hn)

end EdgeProjectionGame

namespace ProjectionGame

variable {X Y A B : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- Positive parallel repetition cannot increase the deterministic value of a projection
game. -/
theorem parallelRepeat_value_le_value_of_pos
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    (n : ℕ) (hn : 0 < n) :
    (G.parallelRepeat n).value ≤ G.value := by
  classical
  simpa using
    EdgeProjectionGame.parallelRepeat_value_le_value_of_pos
      (G := G.toEdge) n hn

end ProjectionGame

namespace UniqueGame

variable {X Y S : Type*}
variable [Fintype X] [Fintype Y] [Fintype S]

/-- Positive parallel repetition cannot increase the deterministic value of a unique game. -/
theorem parallelRepeat_value_le_value_of_pos
    (G : UniqueGame X Y S) [Nonempty S]
    (n : ℕ) (hn : 0 < n) :
    (G.parallelRepeat n).value ≤ G.value := by
  classical
  simpa [UniqueGame.value] using
    ProjectionGame.parallelRepeat_value_le_value_of_pos
      (G := G.toProjectionGame) n hn

end UniqueGame

namespace EdgeUniqueGame

variable {X Y S E : Type*}
variable [Fintype X] [Fintype Y] [Fintype S] [Fintype E]

/-- Positive parallel repetition cannot increase the deterministic value of an edge-sampled unique
game. -/
theorem parallelRepeat_value_le_value_of_pos
    (G : EdgeUniqueGame X Y S E) [Nonempty S]
    (n : ℕ) (hn : 0 < n) :
    (G.parallelRepeat n).value ≤ G.value := by
  classical
  simpa [EdgeUniqueGame.value] using
    EdgeProjectionGame.parallelRepeat_value_le_value_of_pos
      (G := G.toEdgeProjectionGame) n hn

end EdgeUniqueGame

end

end Games
