import UniqueGames.DKKMS.Statements
import UniqueGames.DKKMS.Weighted.Game

/-!
# Weighted bundled games: the target of the main theorem

The main theorem of Dinur–Khot–Kindler–Minzer–Safra (DKKMS), "Towards a proof of the 2-to-1 Games
Conjecture?" (Section 1.2), reduces `Gap3Lin` to `2`-to-`1` games. `BundledGame` wraps a
`Games.LabelCover.Basic`, whose value is a uniform average over `edges : Finset (A × B)`, while
the edge distribution of the reduction (Section 4.2) is not uniform, and a `Finset` carries no
multiplicities with which to encode weights
(`UniqueGames.DKKMS.LabelCoverBridge.value_eq_wexp_uniform` identifies `LabelCover` with the
uniform case).

So the target carries weights. `WeightedBundledGame` has the same data as `BundledGame`, vertices
`Fin nA`/`Fin nB` and alphabets `Fin sA`/`Fin sB`, over `UniqueGames.DKKMS.WeightedGame` instead of
`LabelCover`, with an edge index `Fin nE` and a probability weight on it. This file defines it,
the YES/NO/`d`-to-`1`/unique predicates on it, the weighted `AlmostPerfect` clause, and
`WeightedMainResultStatement`, the main theorem with this target.

This is the standard formulation of Label Cover hardness, and the paper's `G_folded` is such a
game: a distribution over edges. `BundledGame` remains the target of the statements that go
through `BundledGraph` (the Max-Cut-Gain corollary of Section 1.5).
-/

noncomputable section

namespace UniqueGames.DKKMS

open scoped BigOperators

/-- A weighted game on vertex sets `Fin nA`, `Fin nB` with alphabets `Fin sA`, `Fin sB` and edge
index `Fin nE`, with its five sizes bundled in. -/
structure WeightedBundledGame where
  /-- number of `A`-vertices -/
  nA : ℕ
  /-- number of `B`-vertices -/
  nB : ℕ
  /-- size of `Σ_A` -/
  sA : ℕ
  /-- size of `Σ_B` -/
  sB : ℕ
  /-- size of the edge index -/
  nE : ℕ
  /-- the weighted game itself -/
  game : WeightedGame (Fin nA) (Fin nB) (Fin nE) (fun _ => Fin sA) (fun _ => Fin sB)

namespace WeightedBundledGame

/-- The YES side of a gap: some assignment achieves value at least `t`. -/
def Yes (G : WeightedBundledGame) (t : ℝ) : Prop :=
  ∃ c : G.game.Assignment, t ≤ G.game.value c

/-- The NO side of a gap: no assignment achieves value more than `t`. -/
def No (G : WeightedBundledGame) (t : ℝ) : Prop :=
  ∀ c : G.game.Assignment, G.game.value c ≤ t

/-- The instance is a `d`-to-`1` game. -/
def IsDTo1 (G : WeightedBundledGame) (d : ℕ) : Prop :=
  G.game.IsDTo1 d

/-- The instance is a Unique Game. -/
def IsUniqueGame (G : WeightedBundledGame) : Prop :=
  G.game.IsUniqueGame

/-- **The "moreover" clause of the main theorem**, weighted form: there are an assignment and sets
`RA`, `RB` of vertices such that the edges touching `RA ∪ RB` have total weight at most `δ` and
every other edge is satisfied.

The deleted set is measured by the weight of the edges it touches rather than by a vertex count:
with a non-uniform distribution the vertex count says nothing about how much of the game is
discarded, and it is the discarded weight that `value_ge_of_bad_weight` uses. -/
def AlmostPerfect (G : WeightedBundledGame) (δ : ℝ) : Prop :=
  ∃ (c : G.game.Assignment) (RA : Finset (Fin G.nA)) (RB : Finset (Fin G.nB)),
    (∑ e ∈ G.game.edges.filter fun e => G.game.left e ∈ RA ∨ G.game.right e ∈ RB,
      G.game.weight e) ≤ δ ∧
      ∀ e ∈ G.game.edges, G.game.left e ∉ RA → G.game.right e ∉ RB → G.game.Satisfies c e

theorem almostPerfect_imp_yes {G : WeightedBundledGame} {δ : ℝ} (h : G.AlmostPerfect δ) :
    G.Yes (1 - δ) := by
  classical
  obtain ⟨c, RA, RB, hmass, hsat⟩ := h
  refine ⟨c, ?_⟩
  refine G.game.value_ge_of_bad_weight (Finset.filter_subset _ _) ?_ hmass
  intro e he hne
  by_contra hcon
  refine hne (Finset.mem_filter.2 ⟨he, ?_⟩)
  by_cases hA : G.game.left e ∈ RA
  · exact Or.inl hA
  · by_cases hB : G.game.right e ∈ RB
    · exact Or.inr hB
    · exact absurd (hsat e he hA hB) hcon

end WeightedBundledGame

/-! ## The statement

The quantifier structure is that of `MainResultStatementAt`; only the target type changes.
-/

/-- **The DKKMS main theorem at `Gap3Lin` soundness `s`, with the weighted target**: for every
`δ > 0` there are `ε₀ > 0` and an alphabet size `sA` such that `Gap3Lin(1 - ε₀, s)` reduces (in the
sense of `GapReduces`, with no complexity bound on the map) to weighted `2`-to-`1` games with
alphabet size `sA`, YES instances going to games that are `AlmostPerfect δ` and have value at
least `1 - δ`, and NO instances to games of value at most `δ`. -/
def WeightedMainResultStatementAt (s : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ sA : ℕ,
    GapReduces (Gap3LinYes ε₀) (Gap3LinNo s)
      (fun G : WeightedBundledGame => G.sA = sA ∧ G.IsDTo1 2 ∧ G.AlmostPerfect δ ∧ G.Yes (1 - δ))
      (fun G : WeightedBundledGame => G.sA = sA ∧ G.IsDTo1 2 ∧ G.No δ)

/-- `WeightedMainResultStatementAt` with the `Gap3Lin` soundness constant existentially
quantified.  The clause `1/2 ≤ s` is required for the same reason as in `MainResultStatement`:
below `1/2` the NO promise is unsatisfiable and the statement is vacuous. -/
def WeightedMainResultStatement : Prop :=
  ∃ s : ℝ, 1 / 2 ≤ s ∧ s < 1 ∧ WeightedMainResultStatementAt s

end UniqueGames.DKKMS
