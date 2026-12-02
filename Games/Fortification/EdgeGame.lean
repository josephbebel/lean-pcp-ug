import Games.General.Basic

/-!
# Hidden-edge games

`Games.Game` has `accept : X → Y → A → B → Prop`: the constraint is a function of the
*question pair*.  That is not general enough for the **concatenated games** of
Bhangale–Saptharishi–Varma–Venkat (BSVV), *On fortification of projection games*
(arXiv:1504.05556), Definition 2.1.  These live on a *multigraph*: the same question pair
`(w, z)` can arise from several underlying edges `(x, y)`, each with its own constraint.

An `EGame` handles this: the verifier samples a hidden `ω` (an edge), shows Alice `left ω` and Bob
`right ω`, and the constraint may depend on all of `ω`.  This is the same shape as
`Games.EdgeProjectionGame`, but with an arbitrary acceptance predicate rather than a
projection.

The file defines the winning probability and value of an `EGame`, proves that shared randomness
does not raise the value (`EGame.randomized_strategies_do_not_help`), and shows that every `Game`
is an `EGame` with `ω = (x, y)` and the same value (`EGame.value_ofGame`).
-/

namespace Games.Fortification

open Games
open scoped BigOperators
open Probability

noncomputable section

variable {Ω X Y A B : Type*}
variable [Fintype Ω] [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- **A hidden-edge two-prover game.**  The verifier samples `ω`, shows Alice `left ω` and Bob
`right ω`, and accepts according to a predicate that may depend on all of `ω`. -/
structure EGame (Ω X Y A B : Type*) [Fintype Ω] [Fintype X] [Fintype Y] [Fintype A]
    [Fintype B] where
  /-- The verifier's law on hidden edges. -/
  q : FDist Ω
  /-- Alice's view of the edge. -/
  left : Ω → X
  /-- Bob's view of the edge. -/
  right : Ω → Y
  /-- The constraint, which may depend on the whole edge. -/
  accept : Ω → A → B → Prop

namespace EGame

variable (E : EGame Ω X Y A B)

/-- Decidability of acceptance is supplied classically, as for `Game`. -/
instance winsDecidable (σ : Strategy X Y A B) :
    DecidablePred fun ω : Ω => E.accept ω (σ.1 (E.left ω)) (σ.2 (E.right ω)) := by
  classical
  exact Classical.decPred _

/-- Acceptance probability of a deterministic strategy. -/
def winProb (σ : Strategy X Y A B) : ℝ :=
  E.q.prob fun ω => E.accept ω (σ.1 (E.left ω)) (σ.2 (E.right ω))

theorem winProb_nonneg (σ : Strategy X Y A B) : 0 ≤ E.winProb σ :=
  E.q.prob_nonneg _

theorem winProb_le_one (σ : Strategy X Y A B) : E.winProb σ ≤ 1 :=
  E.q.prob_le_one _

/-- The deterministic value of a hidden-edge game: the maximum of `winProb σ` over all
deterministic strategies `σ`. -/
def value [Nonempty A] [Nonempty B] : ℝ := by
  classical
  exact
    ((Finset.univ : Finset (Strategy X Y A B)).image E.winProb).max'
      (by
        rw [Finset.image_nonempty]
        exact Finset.univ_nonempty)

variable [Nonempty A] [Nonempty B]

theorem strategyValue_le_value (σ : Strategy X Y A B) : E.winProb σ ≤ E.value := by
  classical
  unfold value
  exact Finset.le_max' _ _ (Finset.mem_image.mpr ⟨σ, Finset.mem_univ σ, rfl⟩)

theorem value_le_of_forall_strategy {c : ℝ} (h : ∀ σ : Strategy X Y A B, E.winProb σ ≤ c) :
    E.value ≤ c := by
  classical
  unfold value
  refine Finset.max'_le _ _ _ ?_
  intro v hv
  rcases Finset.mem_image.mp hv with ⟨σ, _, rfl⟩
  exact h σ

theorem value_nonneg : 0 ≤ E.value := by
  classical
  have := E.strategyValue_le_value (Classical.arbitrary (Strategy X Y A B))
  exact le_trans (E.winProb_nonneg _) this

theorem value_le_one : E.value ≤ 1 :=
  E.value_le_of_forall_strategy fun σ => E.winProb_le_one σ

/-- **Shared randomness does not help.**  A mixture over `r ∼ ρ` of deterministic strategies
`(sa r, sb r)` wins with probability at most `E.value`.  This is what lets a randomized strategy
built by sampling a neighbour be replaced by a deterministic one, the main step in the proof of
BSVV Lemma 2.2 (concatenation preserves value). -/
theorem randomized_strategies_do_not_help {R : Type*} [Fintype R]
    (ρ : FDist R) (sa : R → X → A) (sb : R → Y → B) :
    (∑ r, (ρ.p r : ℝ) * E.winProb (sa r, sb r)) ≤ E.value := by
  classical
  calc
    (∑ r, (ρ.p r : ℝ) * E.winProb (sa r, sb r))
        ≤ ∑ r, (ρ.p r : ℝ) * E.value := by
          refine Finset.sum_le_sum ?_
          intro r _hr
          exact mul_le_mul_of_nonneg_left (E.strategyValue_le_value (sa r, sb r))
            (NNReal.coe_nonneg (ρ.p r))
    _ = (∑ r, (ρ.p r : ℝ)) * E.value := by rw [Finset.sum_mul]
    _ = E.value := by
          have hmass : (∑ r, (ρ.p r : ℝ)) = 1 := by exact_mod_cast ρ.mass_one
          simp [hmass]

end EGame

/-! ## Every `Game` is an `EGame` -/

/-- A question-pair game, viewed as a hidden-edge game whose hidden edge is the question pair. -/
def EGame.ofGame (G : Game X Y A B) : EGame (X × Y) X Y A B where
  q := G.q
  left := Prod.fst
  right := Prod.snd
  accept := fun z a b => G.accept z.1 z.2 a b

@[simp]
theorem EGame.winProb_ofGame (G : Game X Y A B) (σ : Strategy X Y A B) :
    (EGame.ofGame G).winProb σ = G.winProb σ := by
  classical
  unfold EGame.winProb Game.winProb
  exact FDist.prob_congr G.q (fun _ => Iff.rfl)

@[simp]
theorem EGame.value_ofGame (G : Game X Y A B) [Nonempty A] [Nonempty B] :
    (EGame.ofGame G).value = G.value := by
  classical
  refine le_antisymm ?_ ?_
  · refine EGame.value_le_of_forall_strategy _ ?_
    intro σ
    rw [EGame.winProb_ofGame]
    exact G.strategyValue_le_value σ
  · refine Game.value_le_of_forall_strategy _ ?_
    intro σ
    rw [← EGame.winProb_ofGame]
    exact EGame.strategyValue_le_value _ σ

end

end Games.Fortification
