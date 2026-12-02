import Probability.FDist.Disintegration
import Probability.FDist.Pi.Update
import Games.General.Conditioned

/-!
# Monotonicity of repeated arbitrary-game value

For every `n > 0`, `val(G^n) ≤ val(G)` (`parallelRepeat_value_le_value_of_pos`): requiring every
coordinate to win cannot increase the value.  The proof is the finite shared-randomness averaging
argument: fix one coordinate, sample all other question pairs as public randomness, and read the
repeated strategy at the fixed coordinate as a randomized base-game strategy.
-/

namespace Games

noncomputable section

namespace Game
open Probability

variable {X Y A B : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

omit [Fintype X] [Fintype Y] [Fintype A] [Fintype B] in
@[simp]
theorem qx_update {n : ℕ} (q : Fin n → X × Y) (j : Fin n) (xy : X × Y) :
    qx (Function.update q j xy) = Function.update (qx q) j xy.1 := by
  funext i
  by_cases hij : i = j
  · subst i
    simp [qx]
  · simp [qx, Function.update, hij]

omit [Fintype X] [Fintype Y] [Fintype A] [Fintype B] in
@[simp]
theorem qy_update {n : ℕ} (q : Fin n → X × Y) (j : Fin n) (xy : X × Y) :
    qy (Function.update q j xy) = Function.update (qy q) j xy.2 := by
  funext i
  by_cases hij : i = j
  · subst i
    simp [qy]
  · simp [qy, Function.update, hij]

omit [Fintype X] [Fintype Y] [Fintype A] [Fintype B] in
theorem update_update_self
    {n : ℕ} (q : Fin n → X × Y) (j : Fin n) (xy : X × Y) :
    Function.update (Function.update q j xy) j (q j) = q := by
  funext i
  by_cases hij : i = j
  · subst i
    simp
  · simp [Function.update, hij]

/-- The unconditioned probability of winning a fixed coordinate is bounded by the base-game
value.  The repeated strategy induces a randomized base strategy by sampling all non-`j`
question pairs as shared randomness. -/
theorem conditionedCoordinateWinProb_empty_le_value
    (G : Game X Y A B) [Nonempty A] [Nonempty B]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (h : G.rawWinsOnProbNNReal n σ ∅ ≠ 0)
    (j : Fin n) :
    G.conditionedCoordinateWinProb n σ ∅ h j ≤ G.value := by
  classical
  let xy0 : X × Y := Classical.choice (FDist.nonempty_of_fdist G.q)
  let erased : FDist (Fin n → X × Y) :=
    (FDist.iid G.q n).map fun q => Function.update q j xy0
  let sa : (Fin n → X × Y) → X → A :=
    fun q x => σ.1 (Function.update (qx q) j x) j
  let sb : (Fin n → X × Y) → Y → B :=
    fun q y => σ.2 (Function.update (qy q) j y) j
  have hcoord :
      G.conditionedCoordinateWinProb n σ ∅ h j =
        ∑ q, (erased.p q : ℝ) * G.winProb (sa q, sb q) := by
    unfold conditionedCoordinateWinProb
    rw [G.conditionedQuestionsOnWins_empty n σ h]
    let split : (Fin n → X × Y) → (Fin n → X × Y) × (X × Y) :=
      fun q => (Function.update q j xy0, q j)
    let restore : ((Fin n → X × Y) × (X × Y)) → (Fin n → X × Y) :=
      fun z => Function.update z.1 j z.2
    have hsplit :
        (FDist.iid G.q n).map split = erased.prod G.q := by
      simpa [split, erased] using FDist.iid_map_update_prod G.q n j xy0
    calc
      (FDist.iid G.q n).prob (fun q => G.rawCoordinateWins n σ q j)
          =
        ((FDist.iid G.q n).map split).prob
            (fun z => G.rawCoordinateWins n σ (restore z) j) := by
          rw [FDist.prob_map_preimage]
          exact (FDist.iid G.q n).prob_congr (by
            intro q
            rw [show restore (split q) = q by
              simp [restore, split]])
      _ =
        (erased.prod G.q).prob
            (fun z => G.rawCoordinateWins n σ (restore z) j) := by
          rw [hsplit]
      _ =
        ∑ q, (erased.p q : ℝ) * G.winProb (sa q, sb q) := by
          unfold FDist.prod
          rw [FDist.prob_bind]
          refine Finset.sum_congr rfl ?_
          intro q _hq
          congr 1
          rw [FDist.prob_map_preimage]
          unfold winProb
          exact G.q.prob_congr (by
            intro xy
            unfold rawCoordinateWins restore
            simp [sa, sb])
  rw [hcoord]
  exact G.randomized_strategies_do_not_help erased sa sb

/-- For a fixed repeated strategy, winning all coordinates is no more likely than the base-game
value, provided the repetition count is positive. -/
theorem rawRepeatWinProb_le_value_of_pos
    (G : Game X Y A B) [Nonempty A] [Nonempty B]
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

/-- `val(G^n) ≤ val(G)` for every `n > 0`: parallel repetition cannot increase the deterministic
value of an arbitrary finite two-prover game. -/
theorem parallelRepeat_value_le_value_of_pos
    (G : Game X Y A B) [Nonempty A] [Nonempty B]
    (n : ℕ) (hn : 0 < n) :
    (G.parallelRepeat n).value ≤ G.value := by
  classical
  exact (G.parallelRepeat n).value_le_of_forall_strategy (by
    intro σ
    rw [G.parallelRepeat_winProb_eq_rawRepeatWinProb n σ]
    exact G.rawRepeatWinProb_le_value_of_pos n σ hn)

end Game

end

end Games
