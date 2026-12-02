import Games.Fortification.PartitionBound
import Games.General.Tensor

/-!
# Parallel repetition from robustness: the recursion step

Reference: Bhangale, Saptharishi, Varma, Venkat (BSVV), *On Fortification of Projection Games*,
arXiv:1504.05556, Lemma C.1; after Moshkovitz, *Parallel Repetition from Fortification*
(stated as Theorem 1.4 in BSVV).

The statement proved here (`value_tensor_le`) is the index-free form of that lemma: if `G₂` is
bi-regular and `(δ, ε)`-robust then for *any* game `G₁`,

`val(G₁ ⊗ G₂) ≤ val(G₁) · (val(G₂) + ε) + δ · |A₁| · |B₁|`,

where `A₁, B₁` are the answer alphabets of `G₁`.  Taking `G₁ = G^(k-1)` and `G₂ = G` recovers
BSVV's `val(G^k) ≤ val(G^(k-1)) · (val(G) + ε) + ε` whenever `δ · (|Σ_X||Σ_Y|)^(k-1) ≤ ε`.
The general form `value_tensor_le_of_control` assumes only a rectangle control of `G₂`.

## Proof outline (following BSVV)

Fix a deterministic strategy `σ` for `G₁ ⊗ G₂` and condition on the `G₁`-question pair `w₁`.
What remains is a game on the `G₂`-question pair in which each prover has already committed to
a `G₁`-answer, determined by its own question alone:

* Alice's `G₁`-answer is `f x₂ = (σ.1 (w₁.1, x₂)).1`;
* Bob's `G₁`-answer is `g y₂ = (σ.2 (w₁.2, y₂)).1`.

The fibres of `f` and `g` cut the `G₂`-question space into `|A₁| · |B₁|` rectangles on which "the
`G₁`-constraint is satisfied" is constant, so the rectangle-partition bound
`Games.Fortification.prob_acc_and_wins_le_of_control` applies: the mass of "both constraints
satisfied" is at most `v` (here `val(G₂) + ε`) times the mass of "the `G₁`-constraint is
satisfied", plus `δ · |A₁| · |B₁|`.

Averaging over `w₁` and then re-disintegrating in the other order identifies the remaining
quantity as an average of `G₁`-winning probabilities, one deterministic `G₁`-strategy for each
frozen `G₂`-question pair, hence at most `val(G₁)` (`prob_tensorLeftWins_le`).
-/

namespace Games.Fortification

open Games
open scoped BigOperators
open Probability

noncomputable section

variable {X₁ Y₁ A₁ B₁ X₂ Y₂ A₂ B₂ : Type*}
variable [Fintype X₁] [Fintype Y₁] [Fintype A₁] [Fintype B₁]
variable [Fintype X₂] [Fintype Y₂] [Fintype A₂] [Fintype B₂]

/-- **The outer game is still only as good as `G₁`.**

Freezing the `G₂`-question pair `w₂` turns the `G₁`-components of `σ` into a deterministic
strategy for `G₁`, so the probability that the `G₁`-constraint is satisfied is an average of
`G₁`-winning probabilities, hence at most `val(G₁)`. -/
theorem prob_tensorLeftWins_le (G₁ : Game X₁ Y₁ A₁ B₁) (G₂ : Game X₂ Y₂ A₂ B₂)
    [Nonempty A₁] [Nonempty B₁]
    (σ : Strategy (X₁ × X₂) (Y₁ × Y₂) (A₁ × A₂) (B₁ × B₂)) :
    (G₁.q.prod G₂.q).prob
        (Game.tensorLeftWins (X₂ := X₂) (Y₂ := Y₂) (A₂ := A₂) (B₂ := B₂) G₁ σ) ≤
      G₁.value := by
  classical
  rw [FDist.prob_prod_fiberwise_snd]
  refine FDist.weighted_sum_le G₂.q _ ?_
  intro w₂
  -- The `G₁`-strategy obtained by freezing the `G₂`-question pair at `w₂`.
  refine le_trans (le_of_eq ?_)
    (G₁.strategyValue_le_value
      ((fun x₁ => (σ.1 (x₁, w₂.1)).1, fun y₁ => (σ.2 (y₁, w₂.2)).1) :
        Strategy X₁ Y₁ A₁ B₁))
  unfold Game.winProb
  exact FDist.prob_congr G₁.q (fun _ => Iff.rfl)

/-- **The recursion step of parallel repetition, from an abstract rectangle control.**

If `G₂` is rectangle-controlled at value `v` with small-rectangle mass `δ ≥ 0`, then for every
game `G₁`

`val(G₁ ⊗ G₂) ≤ val(G₁) · v + δ · |A₁| · |B₁|`.

Both largeness notions in the literature instantiate this: BSVV's side-density version via
`isRectControlled_of_robust`, and Moshkovitz's edge-mass version via `isRectControlled_of_heavy`
(which needs no bi-regularity). -/
theorem value_tensor_le_of_control (G₁ : Game X₁ Y₁ A₁ B₁) (G₂ : Game X₂ Y₂ A₂ B₂)
    [Nonempty A₁] [Nonempty B₁] [Nonempty A₂] [Nonempty B₂]
    [DecidableEq A₁] [DecidableEq B₁]
    {large : Finset X₂ → Finset Y₂ → Prop} {v δ : ℝ} (hδ : 0 ≤ δ)
    (hctl : IsRectControlled G₂ large v δ) :
    (G₁.tensor G₂).value ≤
      G₁.value * v + δ * (Fintype.card A₁ * Fintype.card B₁) := by
  classical
  have hvalnn : 0 ≤ v := hctl.bound_nonneg
  refine Game.value_le_of_forall_strategy _ ?_
  intro σ
  rw [Game.winProb_tensor, FDist.prob_prod_fiberwise_fst]
  -- The `G₁`-acceptance mass, disintegrated over the `G₁`-question pair.
  set outer : (X₁ × Y₁) → ℝ := fun w₁ =>
    G₂.q.prob (fun w₂ =>
      Game.tensorLeftWins (X₂ := X₂) (Y₂ := Y₂) (A₂ := A₂) (B₂ := B₂) G₁ σ (w₁, w₂))
    with houterDef
  -- Fibrewise: the rectangle-partition bound applied inside each `G₁`-question pair.
  have hfibre : ∀ w₁ : X₁ × Y₁,
      G₂.q.prob (fun w₂ =>
          Game.tensorLeftWins G₁ σ (w₁, w₂) ∧ Game.tensorRightWins G₂ σ (w₁, w₂)) ≤
        v * outer w₁ + δ * (Fintype.card A₁ * Fintype.card B₁) := by
    intro w₁
    have hmain :=
      prob_acc_and_wins_le_of_control G₂ hδ hctl
        (fun x₂ => (σ.1 (w₁.1, x₂)).1) (fun y₂ => (σ.2 (w₁.2, y₂)).1)
        (fun a b => G₁.wins w₁.1 w₁.2 a b)
        ((fun x₂ => (σ.1 (w₁.1, x₂)).2, fun y₂ => (σ.2 (w₁.2, y₂)).2) :
          Strategy X₂ Y₂ A₂ B₂)
    have hleft :
        G₂.q.prob (fun w₂ =>
            Game.tensorLeftWins G₁ σ (w₁, w₂) ∧ Game.tensorRightWins G₂ σ (w₁, w₂)) =
          G₂.q.prob (fun z =>
            G₁.wins w₁.1 w₁.2 ((fun x₂ => (σ.1 (w₁.1, x₂)).1) z.1)
                ((fun y₂ => (σ.2 (w₁.2, y₂)).1) z.2) ∧
              G₂.wins z.1 z.2
                ((fun x₂ => (σ.1 (w₁.1, x₂)).2) z.1)
                ((fun y₂ => (σ.2 (w₁.2, y₂)).2) z.2)) :=
      FDist.prob_congr G₂.q (fun _ => Iff.rfl)
    have hright :
        outer w₁ =
          G₂.q.prob (fun z =>
            G₁.wins w₁.1 w₁.2 ((fun x₂ => (σ.1 (w₁.1, x₂)).1) z.1)
              ((fun y₂ => (σ.2 (w₁.2, y₂)).1) z.2)) := by
      rw [houterDef]
      exact FDist.prob_congr G₂.q (fun _ => Iff.rfl)
    rw [hleft, hright]
    exact hmain
  -- Average the fibrewise bounds over the `G₁`-question pair.
  have hsum :
      ∑ w₁ : X₁ × Y₁, (G₁.q.p w₁ : ℝ) *
          G₂.q.prob (fun w₂ =>
            Game.tensorLeftWins G₁ σ (w₁, w₂) ∧ Game.tensorRightWins G₂ σ (w₁, w₂)) ≤
        ∑ w₁ : X₁ × Y₁, (G₁.q.p w₁ : ℝ) *
          (v * outer w₁ + δ * (Fintype.card A₁ * Fintype.card B₁)) := by
    refine Finset.sum_le_sum ?_
    intro w₁ _hw₁
    exact mul_le_mul_of_nonneg_left (hfibre w₁) (by positivity)
  refine hsum.trans ?_
  have hmass : ∑ w₁ : X₁ × Y₁, (G₁.q.p w₁ : ℝ) = 1 := by
    exact_mod_cast congrArg (fun t : NNReal => (t : ℝ)) G₁.q.mass_one
  have hexpand :
      ∑ w₁ : X₁ × Y₁, (G₁.q.p w₁ : ℝ) *
          (v * outer w₁ + δ * (Fintype.card A₁ * Fintype.card B₁)) =
        v * (∑ w₁ : X₁ × Y₁, (G₁.q.p w₁ : ℝ) * outer w₁) +
          δ * (Fintype.card A₁ * Fintype.card B₁) := by
    have hstep : ∀ w₁ : X₁ × Y₁,
        (G₁.q.p w₁ : ℝ) *
            (v * outer w₁ + δ * (Fintype.card A₁ * Fintype.card B₁)) =
          v * ((G₁.q.p w₁ : ℝ) * outer w₁) +
            (G₁.q.p w₁ : ℝ) * (δ * (Fintype.card A₁ * Fintype.card B₁)) := by
      intro w₁; ring
    rw [Finset.sum_congr rfl (fun w₁ _ => hstep w₁), Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hmass, one_mul]
  rw [hexpand]
  -- The remaining average is at most `val(G₁)`.
  have houter :
      ∑ w₁ : X₁ × Y₁, (G₁.q.p w₁ : ℝ) * outer w₁ ≤ G₁.value := by
    rw [houterDef, ← FDist.prob_prod_fiberwise_fst]
    exact prob_tensorLeftWins_le G₁ G₂ σ
  nlinarith [mul_le_mul_of_nonneg_left houter hvalnn]

/-- **The recursion step of parallel repetition from robustness.**

If `G₂` is bi-regular and `(δ, ε)`-robust (with `0 ≤ δ`, `0 ≤ ε`), then for every game `G₁`

`val(G₁ ⊗ G₂) ≤ val(G₁) · (val(G₂) + ε) + δ · |A₁| · |B₁|`.

This is BSVV Lemma C.1, in index-free form. -/
theorem value_tensor_le (G₁ : Game X₁ Y₁ A₁ B₁) (G₂ : Game X₂ Y₂ A₂ B₂)
    [Nonempty A₁] [Nonempty B₁] [Nonempty A₂] [Nonempty B₂]
    [DecidableEq A₁] [DecidableEq B₁]
    {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hbi : G₂.IsBiregular) (hrob : G₂.IsRobust δ ε) :
    (G₁.tensor G₂).value ≤
      G₁.value * (G₂.value + ε) + δ * (Fintype.card A₁ * Fintype.card B₁) :=
  value_tensor_le_of_control G₁ G₂ hδ (isRectControlled_of_robust G₂ hε hbi hrob)

end

end Games.Fortification
