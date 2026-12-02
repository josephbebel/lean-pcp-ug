import Hardness.BhangaleKhot.StrongValue

/-!
# Bhangale–Khot: Unique Games over a uniform alphabet

Definition 2.1 of Bhangale–Khot: an instance `G = (A, B, E, [L], {π_e})` of Unique Games is a
bipartite graph with a permutation `π_e : [L] → [L]` on every edge; a labeling `σ` satisfies
`e = (u, v)` (with `u ∈ A`, `v ∈ B`) when `π_e(σ(v)) = σ(u)`.

The applications of §§4–6 start from Unique Games in this form.  We keep the edge distribution
weighted (a `UniqueGames.DKKMS.WeightedGame`): the paper's left-regular instances are the
uniform-weight case, and the paper's footnote obtains them from weighted ones by edge
multiplicities.  `sval` is `Hardness.BhangaleKhot.WeightedGame.strongValue`, the left-marginal
mass of fully satisfied vertices.
-/

noncomputable section

namespace Hardness.BhangaleKhot

open UniqueGames.DKKMS

/-- **A Unique Games instance over `[L]`** (Definition 2.1): a weighted bipartite game with
alphabet `Fin L` on both sides whose constraint on `e = (u, v)` is `π_e(σ(v)) = σ(u)`. -/
structure UGInstance (A B Ed : Type*) (L : ℕ) where
  /-- The underlying weighted constraint graph. -/
  game : UniqueGames.DKKMS.WeightedGame A B Ed (fun _ => Fin L) (fun _ => Fin L)
  /-- The permutation constraint `π_e`. -/
  perm : Ed → Equiv.Perm (Fin L)
  /-- The constraint of `game` is the permutation constraint. -/
  accepts_iff : ∀ e σ σ', game.accepts e σ σ' ↔ perm e σ' = σ

namespace UGInstance

variable {A B Ed : Type*} {L : ℕ} (G : UGInstance A B Ed L)

/-- A labeling `ℓ : A ∪ B → [L]`. -/
abbrev Labeling := G.game.Assignment

/-- The value `val` of a labeling: the weight of the edges it satisfies. -/
abbrev val (c : G.Labeling) : ℝ := G.game.value c

/-- The strong value `sval` of a labeling: the left-marginal mass of the fully satisfied left
vertices. -/
abbrev sval (c : G.Labeling) : ℝ := WeightedGame.strongValue G.game c

theorem satisfies_iff (c : G.Labeling) (e : Ed) :
    G.game.Satisfies c e ↔ G.perm e (c.labelB (G.game.right e)) = c.labelA (G.game.left e) :=
  G.accepts_iff _ _ _

/-- If the left endpoint of a positive-weight edge is fully satisfied, the edge's permutation
carries the right label to the left label.  Every application uses this in its completeness
proof. -/
theorem perm_eq_of_fullySat {c : G.Labeling} {e : Ed} (he : e ∈ G.game.edges)
    (hw : 0 < G.game.weight e) (hfull : WeightedGame.FullySat G.game c (G.game.left e)) :
    G.perm e (c.labelB (G.game.right e)) = c.labelA (G.game.left e) :=
  (G.satisfies_iff c e).1 (hfull e he rfl hw)

/-- The game is unique: every constraint is a bijection. -/
theorem isUniqueGame : G.game.IsUniqueGame := by
  intro e _
  refine ⟨fun σ => (G.perm e).symm σ, fun σ σ' => ?_, fun σ' => ?_⟩
  · rw [G.accepts_iff, Equiv.symm_apply_eq, eq_comm]
  · rw [Nat.card_eq_one_iff_exists]
    exact ⟨⟨G.perm e σ', by simp⟩, fun ⟨τ, hτ⟩ => by subst hτ; simp⟩

end UGInstance

end Hardness.BhangaleKhot
