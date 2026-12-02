import Games.MoshkovitzSSE.RectangularFortification
import Games.Fortification.TensorPower
import Games.General.ProjectionLike

/-!
# Strong repetition from rectangular non-expansion fortification

Part of the formalization of Moshkovitz, *Strong Parallel Repetition for Unique Games on Small
Set Expanders* (arXiv:2103.08743 / ECCC TR21-042), a paper that has been withdrawn.

This file proves a corrected form of the repetition theorem of Section 4 of the paper (Theorem
4.2; see entry E103 of `Games/MoshkovitzSSE/ERRATA.md`), which is logically independent of the
retracted fortification lemma:

`val(G^{⊗k}) ≤ (1 − Δ)^k + 2ρ`   (`value_tensorPow_le_of_rectFortified`)

for a `(ρ, Δ)`-rectangularly non-expansion fortified projection game with `ρ ≥ 0`, `0 < Δ ≤ 1`.
The additive `2ρ` is independent of the alphabet size and of `k`.

## Where the projection hypothesis comes in

`Games.MoshkovitzSSE.prob_matched_and_wins_le` needs the rectangles to come from a *matched* pair
of partitions indexed by a single label set.  Conditioning a repeated game on the earlier
coordinates produces rectangles indexed by pairs of already-committed answers (a pair, not a
single label) unless the already-played game is a projection game, in which case an accepting
pair is determined by one component.

That is why the recursion step `value_tensor_le_of_rectFortified` asks the *outer* game to be a
projection game.  This costs nothing for repetition: `Games.Game.isProjectionWith_tensor` says
tensoring preserves the property, so every tensor power of a projection game is one
(`isProjectionWith_tensorPow`).

Equivalently: for projection games, all left parts whose projected answer is `b` can be grouped
into the same `A_b`.
-/

namespace Games.MoshkovitzSSE

open Games Games.Fortification
open scoped BigOperators
open Probability

noncomputable section

/-! ## The recursion step -/

section Step

variable {X₁ Y₁ A₁ B₁ X₂ Y₂ A₂ B₂ : Type*}
variable [Fintype X₁] [Fintype Y₁] [Fintype A₁] [Fintype B₁]
variable [Fintype X₂] [Fintype Y₂] [Fintype A₂] [Fintype B₂]

/-- **The recursion step, alphabet-independent.**

If the fresh coordinate `G₂` is `(ρ, Δ)`-rectangularly non-expansion fortified and the
already-played game `G₁` is a projection game, then

`val(G₁ ⊗ G₂) ≤ val(G₁) · (1 − Δ) + 2ρΔ`.

The additive error `2ρΔ` does not depend on any alphabet size; contrast
`Games.Fortification.value_tensor_le`, whose error is `δ · |A₁| · |B₁|`. -/
theorem value_tensor_le_of_rectFortified (G₁ : Game X₁ Y₁ A₁ B₁) (G₂ : Game X₂ Y₂ A₂ B₂)
    [Nonempty A₁] [Nonempty B₁] [Nonempty A₂] [Nonempty B₂] [DecidableEq A₁]
    {p₁ : X₁ → Y₁ → B₁ → A₁} (hproj : Game.IsProjectionWith G₁ p₁)
    {ρ Δ : ℝ} (hρ : 0 ≤ ρ) (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1)
    (hfort : IsRectFortified G₂ ρ Δ) :
    (G₁.tensor G₂).value ≤ G₁.value * (1 - Δ) + 2 * ρ * Δ := by
  classical
  have hcnn : (0 : ℝ) ≤ 1 - Δ := by linarith
  refine Game.value_le_of_forall_strategy _ ?_
  intro σ
  rw [Game.winProb_tensor, FDist.prob_prod_fiberwise_fst]
  set outer : (X₁ × Y₁) → ℝ := fun w₁ =>
    G₂.q.prob (fun w₂ =>
      Game.tensorLeftWins (X₂ := X₂) (Y₂ := Y₂) (A₂ := A₂) (B₂ := B₂) G₁ σ (w₁, w₂))
    with houterDef
  -- Fibrewise: the matched-partition bound applied inside each `G₁`-question pair.
  have hfibre : ∀ w₁ : X₁ × Y₁,
      G₂.q.prob (fun w₂ =>
          Game.tensorLeftWins G₁ σ (w₁, w₂) ∧ Game.tensorRightWins G₂ σ (w₁, w₂)) ≤
        (1 - Δ) * outer w₁ + 2 * ρ * Δ := by
    intro w₁
    -- Alice's committed `G₁`-answer, and Bob's *projected* `G₁`-answer.  The `G₁`-constraint is
    -- satisfied exactly when these agree, so the rectangles are matched over `A₁`.
    set f : X₂ → A₁ := fun x₂ => (σ.1 (w₁.1, x₂)).1 with hf
    set g : Y₂ → A₁ := fun y₂ => p₁ w₁.1 w₁.2 ((σ.2 (w₁.2, y₂)).1) with hg
    have hmatch : ∀ w₂ : X₂ × Y₂,
        Game.tensorLeftWins G₁ σ (w₁, w₂) ↔ f w₂.1 = g w₂.2 := by
      intro w₂
      exact hproj.wins_iff w₁.1 w₁.2 _ _
    have hmain :=
      prob_matched_and_wins_le G₂ hρ hΔ0 hfort f g
        ((fun x₂ => (σ.1 (w₁.1, x₂)).2, fun y₂ => (σ.2 (w₁.2, y₂)).2) :
          Strategy X₂ Y₂ A₂ B₂)
    have hleft :
        G₂.q.prob (fun w₂ =>
            Game.tensorLeftWins G₁ σ (w₁, w₂) ∧ Game.tensorRightWins G₂ σ (w₁, w₂)) =
          G₂.q.prob (fun z => f z.1 = g z.2 ∧
            G₂.wins z.1 z.2
              ((fun x₂ => (σ.1 (w₁.1, x₂)).2) z.1)
              ((fun y₂ => (σ.2 (w₁.2, y₂)).2) z.2)) := by
      refine FDist.prob_congr G₂.q ?_
      intro z
      exact and_congr_left' (hmatch z)
    have hright : outer w₁ = G₂.q.prob (fun z => f z.1 = g z.2) := by
      rw [houterDef]
      exact FDist.prob_congr G₂.q hmatch
    rw [hleft, hright]
    exact hmain
  -- Average the fibrewise bounds over the `G₁`-question pair.
  have hsum :
      ∑ w₁ : X₁ × Y₁, (G₁.q.p w₁ : ℝ) *
          G₂.q.prob (fun w₂ =>
            Game.tensorLeftWins G₁ σ (w₁, w₂) ∧ Game.tensorRightWins G₂ σ (w₁, w₂)) ≤
        ∑ w₁ : X₁ × Y₁, (G₁.q.p w₁ : ℝ) * ((1 - Δ) * outer w₁ + 2 * ρ * Δ) := by
    refine Finset.sum_le_sum ?_
    intro w₁ _hw₁
    exact mul_le_mul_of_nonneg_left (hfibre w₁) (by positivity)
  refine hsum.trans ?_
  have hmass : ∑ w₁ : X₁ × Y₁, (G₁.q.p w₁ : ℝ) = 1 := by
    exact_mod_cast congrArg (fun t : NNReal => (t : ℝ)) G₁.q.mass_one
  have hexpand :
      ∑ w₁ : X₁ × Y₁, (G₁.q.p w₁ : ℝ) * ((1 - Δ) * outer w₁ + 2 * ρ * Δ) =
        (1 - Δ) * (∑ w₁ : X₁ × Y₁, (G₁.q.p w₁ : ℝ) * outer w₁) + 2 * ρ * Δ := by
    have hstep : ∀ w₁ : X₁ × Y₁,
        (G₁.q.p w₁ : ℝ) * ((1 - Δ) * outer w₁ + 2 * ρ * Δ) =
          (1 - Δ) * ((G₁.q.p w₁ : ℝ) * outer w₁) + (G₁.q.p w₁ : ℝ) * (2 * ρ * Δ) := by
      intro w₁; ring
    rw [Finset.sum_congr rfl (fun w₁ _ => hstep w₁), Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hmass, one_mul]
  rw [hexpand]
  have houter :
      ∑ w₁ : X₁ × Y₁, (G₁.q.p w₁ : ℝ) * outer w₁ ≤ G₁.value := by
    rw [houterDef, ← FDist.prob_prod_fiberwise_fst]
    exact prob_tensorLeftWins_le G₁ G₂ σ
  nlinarith [mul_le_mul_of_nonneg_left houter hcnn]

end Step

/-! ## The tensor power -/

section Power

variable {X Y A B : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable [Nonempty A] [Nonempty B] [DecidableEq A]

omit [Nonempty A] [Nonempty B] [DecidableEq A] in
/-- Tensor powers of a projection game are projection games. -/
theorem isProjectionWith_tensorPow (G : Game X Y A B) {p : X → Y → B → A}
    (hproj : Game.IsProjectionWith G p) :
    ∀ k : ℕ, ∃ pk : PowType X k → PowType Y k → PowType B k → PowType A k,
      Game.IsProjectionWith (tensorPow G k) pk
  | 0 => by
      refine ⟨fun _ _ _ => PUnit.unit, ?_⟩
      intro x y a b
      constructor
      · intro _; exact @Subsingleton.elim PUnit _ a PUnit.unit
      · intro _; trivial
  | k + 1 => by
      obtain ⟨pk, hpk⟩ := isProjectionWith_tensorPow G hproj k
      exact ⟨_, Game.isProjectionWith_tensor hpk hproj⟩

/-- **`val(G^{⊗k}) ≤ (1 − Δ)^k + 2ρ`**: the corrected strong-repetition theorem for Section 4 of
the paper (entry E103 of `Games/MoshkovitzSSE/ERRATA.md`), for a projection game that is
`(ρ, Δ)`-rectangularly non-expansion fortified, with `ρ ≥ 0` and `0 < Δ ≤ 1`.

The additive `2ρ` is independent of `k` and of the alphabet size.  Taking `ρ = ε²` and
`k = ⌈ln(1/ε)/Δ⌉` gives `val(G^{⊗k}) < 3ε` for `0 < ε < 1`, the alphabet-independent conclusion
the withdrawn paper aimed at; the argument does not use the retracted fortification lemma. -/
theorem value_tensorPow_le_of_rectFortified (G : Game X Y A B)
    {p : X → Y → B → A} (hproj : Game.IsProjectionWith G p)
    {ρ Δ : ℝ} (hρ : 0 ≤ ρ) (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1)
    (hfort : IsRectFortified G ρ Δ) (k : ℕ) :
    (tensorPow G k).value ≤ (1 - Δ) ^ k + 2 * ρ := by
  classical
  have hc0 : (0 : ℝ) ≤ 1 - Δ := by linarith
  have hc1 : (1 : ℝ) - Δ < 1 := by linarith
  have hd : (0 : ℝ) ≤ 2 * ρ * Δ := by positivity
  have hquot : (2 * ρ * Δ) / (1 - (1 - Δ)) = 2 * ρ := by
    have : (1 : ℝ) - (1 - Δ) = Δ := by ring
    rw [this]
    field_simp
  have hmain :=
    recursion_bound_geom hc0 hc1 hd (fun j => (tensorPow G j).value)
      (Game.value_le_one _)
      (fun j => by
        obtain ⟨pj, hpj⟩ := isProjectionWith_tensorPow G hproj j
        have h := value_tensor_le_of_rectFortified (tensorPow G j) G hpj hρ hΔ0.le hΔ1 hfort
        calc
          (tensorPow G (j + 1)).value
              ≤ (tensorPow G j).value * (1 - Δ) + 2 * ρ * Δ := h
          _ = (1 - Δ) * (tensorPow G j).value + 2 * ρ * Δ := by ring)
      k
  rwa [hquot] at hmain

end Power

end

end Games.MoshkovitzSSE
