import Mathlib.Data.Fintype.Pi
import Probability.FDist.MapBind
import Games.Strategy.Basic

/-!
# Finite two-prover games

This file is the game model of Anup Rao, *Parallel Repetition in Projection Games and a
Concentration Bound*: a verifier samples questions `(x, y)` from a finite distribution, sends `x`
and `y` to the two provers, receives answers `(a, b)`, and accepts according to an arbitrary
predicate.  It defines winning probability and value, the `n`-fold parallel repetition
`Game.parallelRepeat`, and the events and probabilities about winning a set of coordinates, or at
least `m` coordinates, of the repeated game that the repetition theorems are stated with.

Projection games are developed separately under `Games.Projection`; this general model is the
setting of Rao's Theorem 7.
-/

namespace Games
open Probability

open scoped BigOperators

noncomputable section

/-- A finite two-prover game with arbitrary acceptance predicate: `q` is the verifier's law on
question pairs and `accept x y a b` says whether answers `a`, `b` to questions `x`, `y` win. -/
structure Game
    (X Y A B : Type*) [Fintype X] [Fintype Y] [Fintype A] [Fintype B] where
  q : FDist (X × Y)
  accept : X → Y → A → B → Prop

namespace Game

variable {X Y A B R : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- The winning predicate of a game: answers `a`, `b` to questions `x`, `y` are accepted. -/
def wins (G : Game X Y A B) (x : X) (y : Y) (a : A) (b : B) : Prop :=
  G.accept x y a b

/-- Acceptance probability of a deterministic strategy. -/
def winProb (G : Game X Y A B) (σ : Strategy X Y A B) : ℝ := by
  classical
  exact G.q.prob fun xy => G.wins xy.1 xy.2 (σ.1 xy.1) (σ.2 xy.2)

theorem winProb_nonneg (G : Game X Y A B) (σ : Strategy X Y A B) :
    0 ≤ G.winProb σ := by
  classical
  exact G.q.prob_nonneg _

theorem winProb_le_one (G : Game X Y A B) (σ : Strategy X Y A B) :
    G.winProb σ ≤ 1 := by
  classical
  exact G.q.prob_le_one _

/-- The deterministic value of a finite two-prover game: the maximum of `winProb σ` over all
deterministic strategies `σ`. -/
def value (G : Game X Y A B) [Nonempty A] [Nonempty B] : ℝ := by
  classical
  exact
    ((Finset.univ : Finset (Strategy X Y A B)).image G.winProb).max'
      (by
        rw [Finset.image_nonempty]
        exact Finset.univ_nonempty)

theorem strategyValue_le_value
    (G : Game X Y A B) [Nonempty A] [Nonempty B]
    (σ : Strategy X Y A B) :
    G.winProb σ ≤ G.value := by
  classical
  unfold value
  exact Finset.le_max'
    (((Finset.univ : Finset (Strategy X Y A B)).image G.winProb))
    (G.winProb σ)
    (Finset.mem_image.mpr ⟨σ, Finset.mem_univ σ, rfl⟩)

theorem value_le_of_forall_strategy
    (G : Game X Y A B) [Nonempty A] [Nonempty B]
    {c : ℝ} (h : ∀ σ : Strategy X Y A B, G.winProb σ ≤ c) :
    G.value ≤ c := by
  classical
  unfold value
  exact Finset.max'_le _ _ _ (by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨σ, _hσ, rfl⟩
    exact h σ)

theorem value_nonneg (G : Game X Y A B) [Nonempty A] [Nonempty B] :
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

theorem value_le_one (G : Game X Y A B) [Nonempty A] [Nonempty B] :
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

/-- The value of a finite two-prover game is attained by some deterministic strategy. -/
theorem exists_winProb_eq_value {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] (Gm : Game X Y A B) :
    ∃ σ : Strategy X Y A B, Gm.winProb σ = Gm.value := by
  classical
  have hne : ((Finset.univ : Finset (Strategy X Y A B)).image Gm.winProb).Nonempty := by
    rw [Finset.image_nonempty]; exact Finset.univ_nonempty
  have hmem := Finset.max'_mem _ hne
  obtain ⟨σ, -, hσ⟩ := Finset.mem_image.1 hmem
  exact ⟨σ, hσ⟩

/-- Shared randomness does not improve the value of a finite two-prover game. -/
theorem randomized_strategies_do_not_help
    (G : Game X Y A B) [Nonempty A] [Nonempty B]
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

/-- Parallel repetition of a finite two-prover game: `n` independent question pairs, accepted when
every coordinate is accepted. -/
def parallelRepeat (G : Game X Y A B) (n : ℕ) :
    Game (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B) :=
  { q := (FDist.iid G.q n).map fun q => (qx q, qy q)
    accept := fun xs ys as bs => ∀ i : Fin n, G.accept (xs i) (ys i) (as i) (bs i) }

@[simp]
theorem parallelRepeat_accept_apply (G : Game X Y A B) (n : ℕ)
    (xs : Fin n → X) (ys : Fin n → Y) (as : Fin n → A) (bs : Fin n → B) :
    (G.parallelRepeat n).accept xs ys as bs ↔
      ∀ i : Fin n, G.accept (xs i) (ys i) (as i) (bs i) :=
  Iff.rfl

/-- Probabilities for the repeated question distribution can be computed on raw coordinate pairs. -/
theorem parallelRepeat_q_prob_eq_iid_prob
    (G : Game X Y A B) (n : ℕ)
    (E : ((Fin n → X) × (Fin n → Y)) → Prop) [DecidablePred E] :
    (G.parallelRepeat n).q.prob E =
      (FDist.iid G.q n).prob fun q => E (qx q, qy q) := by
  classical
  simp [parallelRepeat, FDist.prob_map_preimage]

/-- The repeated strategy wins coordinate `i` on the raw question vector `q`. -/
def rawCoordinateWins
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (q : Fin n → X × Y) (i : Fin n) : Prop :=
  G.wins (qx q i) (qy q i) (σ.1 (qx q) i) (σ.2 (qy q) i)

/-- Raw repeated-game win event before mapping question pairs to separate prover views. -/
def rawRepeatWins
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (q : Fin n → X × Y) : Prop :=
  (G.parallelRepeat n).wins (qx q) (qy q) (σ.1 (qx q)) (σ.2 (qy q))

theorem rawRepeatWins_iff
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (q : Fin n → X × Y) :
    G.rawRepeatWins n σ q ↔
      ∀ i : Fin n, G.rawCoordinateWins n σ q i := by
  unfold rawRepeatWins rawCoordinateWins wins parallelRepeat
  rfl

/-- Win probability of a repeated strategy, computed on raw repeated question pairs. -/
def rawRepeatWinProb
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B)) : ℝ := by
  classical
  exact (FDist.iid G.q n).prob fun q => G.rawRepeatWins n σ q

/-- The mapped repeated-game win probability equals the raw repeated-question formulation. -/
theorem parallelRepeat_winProb_eq_rawRepeatWinProb
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B)) :
    (G.parallelRepeat n).winProb σ = G.rawRepeatWinProb n σ := by
  classical
  unfold winProb rawRepeatWinProb
  rw [parallelRepeat_q_prob_eq_iid_prob]
  rfl

/-- The repeated strategy wins every coordinate in `I` on the raw question vector `q`. -/
def rawWinsOn
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (q : Fin n → X × Y) : Prop :=
  ∀ i : Fin n, i ∈ I → G.rawCoordinateWins n σ q i

theorem rawWinsOn_of_subset
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    {I J : Finset (Fin n)} (hIJ : I ⊆ J) {q : Fin n → X × Y} :
    G.rawWinsOn n σ J q → G.rawWinsOn n σ I q := by
  intro hJ i hi
  exact hJ i (hIJ hi)

@[simp]
theorem rawWinsOn_empty
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (q : Fin n → X × Y) :
    G.rawWinsOn n σ ∅ q := by
  intro i hi
  simp at hi

theorem rawWinsOn_univ_iff_rawRepeatWins
    (G : Game X Y A B) (n : ℕ)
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
    (G : Game X Y A B) (n : ℕ)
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

/-- Probability that the raw repeated game wins every coordinate in `I`, as an `NNReal`. -/
@[reducible] def rawWinsOnProbNNReal
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) : NNReal := by
  classical
  exact (FDist.iid G.q n).probNNReal fun q => G.rawWinsOn n σ I q

@[simp]
theorem rawWinsOnProbNNReal_empty
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B)) :
    G.rawWinsOnProbNNReal n σ ∅ = 1 := by
  classical
  unfold rawWinsOnProbNNReal
  simp

/-- Probability that the raw repeated game wins every coordinate in `I`. -/
def rawWinsOnProb
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) : ℝ :=
  G.rawWinsOnProbNNReal n σ I

theorem rawWinsOnProb_nonneg
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) :
    0 ≤ G.rawWinsOnProb n σ I := by
  unfold rawWinsOnProb
  exact_mod_cast (zero_le (a := G.rawWinsOnProbNNReal n σ I))

theorem rawWinsOnProb_le_one
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) :
    G.rawWinsOnProb n σ I ≤ 1 := by
  classical
  unfold rawWinsOnProb rawWinsOnProbNNReal
  exact_mod_cast ((FDist.iid G.q n).probNNReal_le_one fun q => G.rawWinsOn n σ I q)

theorem rawWinsOnProb_eq_iid_prob
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) :
    G.rawWinsOnProb n σ I =
      (by
        classical
        exact (FDist.iid G.q n).prob fun q => G.rawWinsOn n σ I q) := by
  classical
  rfl

/-- Raw repeated question distribution conditioned on winning every coordinate in `I`. -/
def conditionedQuestionsOnWins
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n))
    (hI : G.rawWinsOnProbNNReal n σ I ≠ 0) : FDist (Fin n → X × Y) := by
  classical
  exact (FDist.iid G.q n).cond (fun q => G.rawWinsOn n σ I q) hI

/-- The set of coordinates won by a repeated strategy on a raw question vector. -/
def rawWonSet
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (q : Fin n → X × Y) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i => G.rawCoordinateWins n σ q i

@[simp]
theorem mem_rawWonSet
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (q : Fin n → X × Y) (i : Fin n) :
    i ∈ G.rawWonSet n σ q ↔ G.rawCoordinateWins n σ q i := by
  simp [rawWonSet]

theorem rawWinsOn_iff_subset_rawWonSet
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (q : Fin n → X × Y) :
    G.rawWinsOn n σ I q ↔ I ⊆ G.rawWonSet n σ q := by
  constructor
  · intro h i hi
    exact (G.mem_rawWonSet n σ q i).mpr (h i hi)
  · intro h i hi
    exact (G.mem_rawWonSet n σ q i).mp (h hi)

/-- Probability that a repeated strategy wins at least `m` coordinates. -/
def rawWinsAtLeastProb
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (m : ℕ) : ℝ := by
  classical
  exact (FDist.iid G.q n).prob fun q => m ≤ (G.rawWonSet n σ q).card

theorem rawWinsAtLeastProb_nonneg
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (m : ℕ) :
    0 ≤ G.rawWinsAtLeastProb n σ m := by
  classical
  unfold rawWinsAtLeastProb
  exact (FDist.iid G.q n).prob_nonneg _

theorem rawWinsAtLeastProb_le_one
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (m : ℕ) :
    G.rawWinsAtLeastProb n σ m ≤ 1 := by
  classical
  unfold rawWinsAtLeastProb
  exact (FDist.iid G.q n).prob_le_one _

theorem rawWinsAtLeastProb_eq_zero_of_nat_lt
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    {m : ℕ} (hm : n < m) :
    G.rawWinsAtLeastProb n σ m = 0 := by
  classical
  unfold rawWinsAtLeastProb FDist.prob FDist.probNNReal
  rw [NNReal.coe_sum]
  apply Finset.sum_eq_zero
  intro q _hq
  have hcard : (G.rawWonSet n σ q).card ≤ n := by
    simpa using Finset.card_le_univ (s := G.rawWonSet n σ q)
  have hnot : ¬m ≤ (G.rawWonSet n σ q).card := by
    omega
  simp [hnot]

/-- The best probability, over deterministic repeated strategies, of winning at least `m`
coordinates in the `n`-fold repetition. -/
def rawWinsAtLeastValue
    (G : Game X Y A B) [Nonempty A] [Nonempty B]
    (n m : ℕ) : ℝ := by
  classical
  exact
    ((Finset.univ : Finset (Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))).image
        (fun σ => G.rawWinsAtLeastProb n σ m)).max'
      (by
        rw [Finset.image_nonempty]
        exact Finset.univ_nonempty)

/-- Any fixed repeated strategy is bounded by the many-wins value. -/
theorem rawWinsAtLeastProb_le_rawWinsAtLeastValue
    (G : Game X Y A B) [Nonempty A] [Nonempty B]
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

/-- Bound the many-wins value by proving the same bound for every deterministic repeated
strategy. -/
theorem rawWinsAtLeastValue_le_of_forall_strategy
    (G : Game X Y A B) [Nonempty A] [Nonempty B]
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

variable [Fintype R]

/-- Shared randomness does not improve the optimized finite many-wins probability. -/
theorem randomized_rawWinsAtLeastProb_le_rawWinsAtLeastValue
    (G : Game X Y A B) [Nonempty A] [Nonempty B]
    (ρ : FDist R)
    (n : ℕ)
    (sa : R → (Fin n → X) → (Fin n → A))
    (sb : R → (Fin n → Y) → (Fin n → B))
    (m : ℕ) :
    (∑ r, (ρ.p r : ℝ) * G.rawWinsAtLeastProb n (sa r, sb r) m) ≤
      G.rawWinsAtLeastValue n m := by
  classical
  calc
    (∑ r, (ρ.p r : ℝ) * G.rawWinsAtLeastProb n (sa r, sb r) m)
        ≤ ∑ r, (ρ.p r : ℝ) * G.rawWinsAtLeastValue n m := by
          refine Finset.sum_le_sum ?_
          intro r _hr
          exact mul_le_mul_of_nonneg_left
            (G.rawWinsAtLeastProb_le_rawWinsAtLeastValue n (sa r, sb r) m)
            (NNReal.coe_nonneg (ρ.p r))
    _ = (∑ r, (ρ.p r : ℝ)) * G.rawWinsAtLeastValue n m := by
          rw [Finset.sum_mul]
    _ = G.rawWinsAtLeastValue n m := by
          have hmass : (∑ r, (ρ.p r : ℝ)) = 1 := by
            exact_mod_cast ρ.mass_one
          simp [hmass]

end Game

end

end Games
