import Mathlib.Data.Fintype.Pi
import Probability.FDist.MapBind
import Games.Strategy.Basic

/-!
# Finite projection games

A two-prover projection game: the verifier samples a question pair `(x, y)` from a finite
distribution, the provers answer `a` and `b`, and the verifier accepts iff `a = proj x y b`. This
is the weighted formulation used in Rao's parallel repetition theorem for projection games.

The file defines the win probability `winProb` of a deterministic strategy and the value `value`
(the maximum over deterministic strategies), shows that shared randomness does not increase the
value (`randomized_strategies_do_not_help`), and defines the `n`-fold parallel repetition
`parallelRepeat`, with its win probability rewritten over raw i.i.d. question pairs
(`parallelRepeat_winProb_eq_rawRepeatWinProb`).
-/

namespace Games
open Probability

open scoped BigOperators

noncomputable section

/-- A finite projection game: questions `(x, y) ∈ X × Y` are drawn from `q`, and answers
`(a, b) ∈ A × B` win iff `a = proj x y b`. -/
structure ProjectionGame
    (X Y A B : Type*) [Fintype X] [Fintype Y] [Fintype A] [Fintype B] where
  q : FDist (X × Y)
  proj : X → Y → B → A

namespace ProjectionGame

variable {X Y A B : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- The projection-game winning predicate. -/
def wins (G : ProjectionGame X Y A B) (x : X) (y : Y) (a : A) (b : B) : Prop :=
  a = G.proj x y b

/-- The probability, over `q`, that the deterministic strategy `σ = (σ.1, σ.2)` wins. -/
def winProb (G : ProjectionGame X Y A B) (σ : Strategy X Y A B) : ℝ := by
  classical
  exact G.q.prob fun xy => G.wins xy.1 xy.2 (σ.1 xy.1) (σ.2 xy.2)

theorem winProb_nonneg (G : ProjectionGame X Y A B) (σ : Strategy X Y A B) :
    0 ≤ G.winProb σ := by
  classical
  exact G.q.prob_nonneg _

theorem winProb_le_one (G : ProjectionGame X Y A B) (σ : Strategy X Y A B) :
    G.winProb σ ≤ 1 := by
  classical
  exact G.q.prob_le_one _

/-- The value of a finite projection game: the maximum of `winProb` over deterministic
strategies. -/
def value (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B] : ℝ := by
  classical
  exact
    ((Finset.univ : Finset (Strategy X Y A B)).image G.winProb).max'
      (by
        rw [Finset.image_nonempty]
        exact Finset.univ_nonempty)

theorem strategyValue_le_value
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    (σ : Strategy X Y A B) :
    G.winProb σ ≤ G.value := by
  classical
  unfold value
  exact Finset.le_max'
    (((Finset.univ : Finset (Strategy X Y A B)).image G.winProb))
    (G.winProb σ)
    (Finset.mem_image.mpr ⟨σ, Finset.mem_univ σ, rfl⟩)

theorem value_le_of_forall_strategy
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    {c : ℝ} (h : ∀ σ : Strategy X Y A B, G.winProb σ ≤ c) :
    G.value ≤ c := by
  classical
  unfold value
  exact Finset.max'_le _ _ _ (by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨σ, _hσ, rfl⟩
    exact h σ)

theorem value_nonneg (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B] :
    0 ≤ G.value := by
  classical
  unfold value
  have hv :
      ((Finset.univ : Finset (Strategy X Y A B)).image G.winProb).max'
          (by
            rw [Finset.image_nonempty]
            exact Finset.univ_nonempty)
        ∈ ((Finset.univ : Finset (Strategy X Y A B)).image G.winProb) :=
    Finset.max'_mem
      (((Finset.univ : Finset (Strategy X Y A B)).image G.winProb))
      (by
        rw [Finset.image_nonempty]
        exact Finset.univ_nonempty)
  rcases Finset.mem_image.mp hv with ⟨σ, _hσ, hσ⟩
  rw [← hσ]
  exact G.winProb_nonneg σ

theorem value_le_one (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B] :
    G.value ≤ 1 := by
  classical
  unfold value
  have hv :
      ((Finset.univ : Finset (Strategy X Y A B)).image G.winProb).max'
          (by
            rw [Finset.image_nonempty]
            exact Finset.univ_nonempty)
        ∈ ((Finset.univ : Finset (Strategy X Y A B)).image G.winProb) :=
    Finset.max'_mem
      (((Finset.univ : Finset (Strategy X Y A B)).image G.winProb))
      (by
        rw [Finset.image_nonempty]
        exact Finset.univ_nonempty)
  rcases Finset.mem_image.mp hv with ⟨σ, _hσ, hσ⟩
  rw [← hσ]
  exact G.winProb_le_one σ

/-- Shared randomness does not improve the value: averaging the win probabilities of the
deterministic strategies `(sa r, sb r)` against any law `ρ` gives at most `G.value`. -/
theorem randomized_strategies_do_not_help
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    {R : Type*} [Fintype R]
    (ρ : FDist R)
    (sa : R → X → A)
    (sb : R → Y → B) :
    (∑ r, (ρ.p r : ℝ) * G.winProb (sa r, sb r)) ≤ G.value := by
  classical
  calc
    (∑ r, (ρ.p r : ℝ) * G.winProb (sa r, sb r))
        ≤ ∑ r, (ρ.p r : ℝ) * G.value := by
          refine Finset.sum_le_sum ?_
          intro r _hr
          exact mul_le_mul_of_nonneg_left (G.strategyValue_le_value (sa r, sb r))
            (NNReal.coe_nonneg (ρ.p r))
    _ = (∑ r, (ρ.p r : ℝ)) * G.value := by
          rw [Finset.sum_mul]
    _ = G.value := by
          have hmass : (∑ r, (ρ.p r : ℝ)) = 1 := by
            exact_mod_cast ρ.mass_one
          simp [hmass]

/-- First coordinates of a raw repeated question vector. -/
def qx {n : ℕ} (q : Fin n → X × Y) : Fin n → X :=
  fun i => (q i).1

/-- Second coordinates of a raw repeated question vector. -/
def qy {n : ℕ} (q : Fin n → X × Y) : Fin n → Y :=
  fun i => (q i).2

/-- The `n`-fold parallel repetition of a projection game: `n` i.i.d. question pairs, each
prover sees its `n` questions, and the answer tuples must satisfy every coordinate's
projection constraint. -/
def parallelRepeat (G : ProjectionGame X Y A B) (n : ℕ) :
    ProjectionGame (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B) :=
  { q := (FDist.iid G.q n).map fun q => (qx q, qy q)
    proj := fun xs ys bs i => G.proj (xs i) (ys i) (bs i) }

@[simp]
theorem parallelRepeat_proj_apply (G : ProjectionGame X Y A B) (n : ℕ)
    (xs : Fin n → X) (ys : Fin n → Y) (bs : Fin n → B) :
    (G.parallelRepeat n).proj xs ys bs = fun i => G.proj (xs i) (ys i) (bs i) := by
  rfl

/-- Probabilities for the repeated question distribution can be computed on raw coordinate pairs. -/
theorem parallelRepeat_q_prob_eq_iid_prob
    (G : ProjectionGame X Y A B) (n : ℕ)
    (E : ((Fin n → X) × (Fin n → Y)) → Prop) [DecidablePred E] :
    (G.parallelRepeat n).q.prob E =
      (FDist.iid G.q n).prob fun q => E (qx q, qy q) := by
  classical
  simpa [parallelRepeat] using
    (FDist.prob_map_preimage (μ := FDist.iid G.q n)
      (f := fun q => (qx q, qy q)) (E := E))

/-- Raw repeated-game win event before mapping question pairs to separate prover views. -/
def rawRepeatWins
    (G : ProjectionGame X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (q : Fin n → X × Y) : Prop :=
  (G.parallelRepeat n).wins (qx q) (qy q) (σ.1 (qx q)) (σ.2 (qy q))

theorem rawRepeatWins_iff
    (G : ProjectionGame X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (q : Fin n → X × Y) :
    G.rawRepeatWins n σ q ↔
      ∀ i : Fin n,
        G.wins (qx q i) (qy q i) (σ.1 (qx q) i) (σ.2 (qy q) i) := by
  constructor
  · intro h i
    exact congrFun h i
  · intro h
    funext i
    exact h i

/-- Win probability of a repeated strategy, computed on raw repeated question pairs. -/
def rawRepeatWinProb
    (G : ProjectionGame X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B)) : ℝ := by
  classical
  exact (FDist.iid G.q n).prob fun q => G.rawRepeatWins n σ q

/-- The mapped repeated-game win probability equals the raw repeated-question formulation. -/
theorem parallelRepeat_winProb_eq_rawRepeatWinProb
    (G : ProjectionGame X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B)) :
    (G.parallelRepeat n).winProb σ = G.rawRepeatWinProb n σ := by
  classical
  unfold rawRepeatWinProb rawRepeatWins
  unfold winProb
  rw [parallelRepeat_q_prob_eq_iid_prob]

end ProjectionGame

end

end Games
