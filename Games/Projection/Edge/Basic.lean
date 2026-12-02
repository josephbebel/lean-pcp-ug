import Mathlib.Data.Fintype.Pi
import Probability.FDist.Iid
import Games.Projection.Basic

/-!
# Edge-sampled projection games

A projection game whose verifier samples an edge `e` from a finite set `E`: the first prover is
asked `left e`, the second `right e`, and the answers `(a, b)` win iff `a = proj e b`.  The
provers see only the endpoints, so the edge carries hidden constraint data; this allows several
edges with different projections between the same question pair.

The file defines win probability, value and `n`-fold parallel repetition (`n` i.i.d. edges, with
only the endpoint tuples revealed), and shows that shared randomness does not increase the value.
-/

namespace Games
open Probability

open scoped BigOperators

noncomputable section

/-- A finite edge-sampled projection game: an edge `e` is drawn from `q`, the provers are asked
`left e` and `right e`, and answers `(a, b)` win iff `a = proj e b`. -/
structure EdgeProjectionGame
    (X Y A B E : Type*) [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E] where
  q : FDist E
  left : E → X
  right : E → Y
  proj : E → B → A

namespace EdgeProjectionGame

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]

/-- The edge-sampled projection-game winning predicate. -/
def wins (G : EdgeProjectionGame X Y A B E) (e : E) (a : A) (b : B) : Prop :=
  a = G.proj e b

/-- The probability, over the edge law `q`, that the deterministic strategy `σ` wins. -/
def winProb (G : EdgeProjectionGame X Y A B E) (σ : Strategy X Y A B) : ℝ := by
  classical
  exact G.q.prob fun e => G.wins e (σ.1 (G.left e)) (σ.2 (G.right e))

theorem winProb_nonneg (G : EdgeProjectionGame X Y A B E) (σ : Strategy X Y A B) :
    0 ≤ G.winProb σ := by
  classical
  exact G.q.prob_nonneg _

theorem winProb_le_one (G : EdgeProjectionGame X Y A B E) (σ : Strategy X Y A B) :
    G.winProb σ ≤ 1 := by
  classical
  exact G.q.prob_le_one _

/-- The value of a finite edge-sampled projection game: the maximum of `winProb` over
deterministic strategies. -/
def value (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B] : ℝ := by
  classical
  exact
    ((Finset.univ : Finset (Strategy X Y A B)).image G.winProb).max'
      (by
        rw [Finset.image_nonempty]
        exact Finset.univ_nonempty)

theorem strategyValue_le_value
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    (σ : Strategy X Y A B) :
    G.winProb σ ≤ G.value := by
  classical
  unfold value
  exact Finset.le_max'
    (((Finset.univ : Finset (Strategy X Y A B)).image G.winProb))
    (G.winProb σ)
    (Finset.mem_image.mpr ⟨σ, Finset.mem_univ σ, rfl⟩)

theorem value_le_of_forall_strategy
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    {c : ℝ} (h : ∀ σ : Strategy X Y A B, G.winProb σ ≤ c) :
    G.value ≤ c := by
  classical
  unfold value
  exact Finset.max'_le _ _ _ (by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨σ, _hσ, rfl⟩
    exact h σ)

theorem value_nonneg (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B] :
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

theorem value_le_one (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B] :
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
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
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

/-- Parallel repetition: sample `n` i.i.d. hidden edges and reveal only the endpoint tuples; the
answer tuples must satisfy every coordinate's projection. -/
def parallelRepeat (G : EdgeProjectionGame X Y A B E) (n : ℕ) :
    EdgeProjectionGame
      (Fin n → X) (Fin n → Y)
      (Fin n → A) (Fin n → B)
      (Fin n → E) :=
  { q := FDist.iid G.q n
    left := fun es i => G.left (es i)
    right := fun es i => G.right (es i)
    proj := fun es bs i => G.proj (es i) (bs i) }

@[simp]
theorem parallelRepeat_left_apply (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (es : Fin n → E) :
    (G.parallelRepeat n).left es = fun i => G.left (es i) := rfl

@[simp]
theorem parallelRepeat_right_apply (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (es : Fin n → E) :
    (G.parallelRepeat n).right es = fun i => G.right (es i) := rfl

@[simp]
theorem parallelRepeat_proj_apply (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (es : Fin n → E) (bs : Fin n → B) :
    (G.parallelRepeat n).proj es bs = fun i => G.proj (es i) (bs i) := rfl

/-- The event that a repeated strategy wins every coordinate, as a predicate on the tuple of
hidden edges. -/
def rawRepeatWins
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (es : Fin n → E) : Prop :=
  (G.parallelRepeat n).wins es
    (σ.1 ((G.parallelRepeat n).left es))
    (σ.2 ((G.parallelRepeat n).right es))

theorem rawRepeatWins_iff
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (es : Fin n → E) :
    G.rawRepeatWins n σ es ↔
      ∀ i : Fin n,
        G.wins (es i)
          (σ.1 ((G.parallelRepeat n).left es) i)
          (σ.2 ((G.parallelRepeat n).right es) i) := by
  constructor
  · intro h i
    exact congrFun h i
  · intro h
    funext i
    exact h i

/-- Win probability of a repeated strategy, computed directly on raw hidden edge vectors. -/
def rawRepeatWinProb
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B)) : ℝ := by
  classical
  exact (FDist.iid G.q n).prob fun es => G.rawRepeatWins n σ es

/-- The repeated-game win probability equals `rawRepeatWinProb`, by definition. -/
theorem parallelRepeat_winProb_eq_rawRepeatWinProb
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B)) :
    (G.parallelRepeat n).winProb σ = G.rawRepeatWinProb n σ := by
  rfl

end EdgeProjectionGame

end

end Games
