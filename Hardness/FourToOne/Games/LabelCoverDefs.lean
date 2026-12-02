import Games.LabelCover.Basic
import UniqueGames.DKKMS.Statements
import Games.Projection.Basic
import Probability.FDist.Uniform

/-!
# Label cover, `d`-to-`1` games and their promise problems (TR26-179 §1.1-1.2)

This file formalizes the part of §1.1-1.2 of TR26-179 (Fei, Minzer and Wang, "On the Hardness of
4-to-1 Games with Perfect Completeness") that does not depend on the source problem: Definition
1.1 (label cover,
projection and `d`-to-`1` constraints, `val`), Definition 1.3 (`d`-to-`1` games, unique games, the
`GapPLC`/`GapUG`/`Gap-d-to-1` promise problems), and the identification of the value of a
`Games.ProjectionGame` with uniform questions with `val`.

Theorem 1.6 itself is in `Hardness.FourToOne.Games.LabelCover`, which also needs
`Hardness.FourToOne.AppendixA.HypergraphColoring` for its source promise.  Nothing in this file
depends on hypergraph colouring.

## Implementation notes

The file is built on the label-cover definitions of `Games`:

* `Games.LabelCover A B LA LB` is the bipartite graph / alphabets / constraints structure of
  Definition 1.1.  We alias it as `Hardness.FourToOne.LabelCoverInstance`, using the paper's
  variable names (`L`, `R`, `Σ_L`, `Σ_R`).
* `Games.LabelCover.value`/`optValue` are Definition 1.1's `val_Ψ`/`val`.
* `Games.LabelCover.IsDTo1Constraint`/`IsDTo1`/`IsUniqueGame` are Definition 1.3's `d`-to-`1`
  constraint, `d`-to-`1` game and unique-game predicates (parametrized over `d`, so `IsDTo1 4` is
  the paper's target).  We add `IsProjectionConstraint`/`IsProjectionGame`, the projection notion
  without a fibre-size condition, which Definition 1.1 introduces first and `IsDTo1Constraint`
  specializes.
* `UniqueGames.DKKMS.BundledGame` bundles a `LabelCover` with `Fin`-indexed vertex and label types
  so that promise problems can quantify over all finite instances; we use it (and its `Yes`, `No`,
  `IsDTo1`, `IsUniqueGame`) for `GapPLC`/`GapUG`/`Gap-d-to-1`.
* For "NP-hard", Theorem 1.6 uses the reduction notion `UniqueGames.DKKMS.GapReducesPoly` (a
  map in `Complexity.FP` between encoded instances), not the plain
  `UniqueGames.DKKMS.GapReduces`: `UniqueGames.DKKMS.gapReduces_of_degenerate` proves the latter
  is witnessed by a constant map whenever the source is a genuine promise problem and the target
  is inhabited on both sides, so a `GapReduces`-only Theorem 1.6 would be true and mean nothing.
  Since `GapReducesPoly` over a universally quantified encoding is false (see
  `UniqueGames.DKKMS.PolyReduction`), one fixed `InstanceEncoding` is used for each side.

## Contents

* `LabelCoverInstance`, `IsProjectionConstraint`, `IsDToOneConstraint`, `valAt`, `val`: Def. 1.1.
* `IsProjectionGame`, `IsDToOneGame`, `IsUniqueGame`: Def. 1.3 (game-level).
* `BoundedAlphabet`, `GapPLCYes/No`, `GapUGYes/No`, `GapDToOneYes/No`: Def. 1.3 (promise
  problems), following the `Gap3LinYes`/`Gap3LinNo` naming of `UniqueGames.DKKMS.Statements`.
* `toLabelCoverInstance`, `prob_eq_card_filter_div`, `winProb_eq_value_toLabelCoverInstance`,
  `projectionGame_value_eq_val`: a `Games.ProjectionGame` (the model in which Sections 4-6 build
  their games) with uniform questions has value `val` of an associated label-cover instance
  (the quantity Theorem 1.6 is about).
-/

namespace Hardness.FourToOne
open Games

open scoped BigOperators

noncomputable section

/-! ## Definition 1.1: label cover -/

/-- **Definition 1.1** (label cover instance).  A bipartite graph `G = (L ⊔ R, E)`, alphabets
`Σ_L`, `Σ_R`, and a collection of constraints `Φ_e ⊆ Σ_L × Σ_R` for `e ∈ E`.

This is `Games.LabelCover L R LA LB` (`edges : Finset (L × R)`,
`constraint : L × R → Finset (LA × LB)`) under the paper's variable names. -/
abbrev LabelCoverInstance (L R LA LB : Type*) [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R] [Fintype LA] [Fintype LB] [DecidableEq LA] [DecidableEq LB] :=
  LabelCover L R LA LB

variable {L R LA LB : Type*} [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R] [Fintype LA] [Fintype LB] [DecidableEq LA] [DecidableEq LB]

/-- **Definition 1.1** (projection constraint).  `Φ_e` is a projection constraint if there is a
map `φ_e : Σ_L → Σ_R` with `Φ_e = {(σ, φ_e(σ)) ∣ σ ∈ Σ_L}`.

Unlike `IsDToOneConstraint`, this does not fix the fibre size. -/
def IsProjectionConstraint (π : Finset (LA × LB)) : Prop :=
  ∃ f : LA → LB, ∀ a b, (a, b) ∈ π ↔ f a = b

/-- **Definition 1.1** (`d`-to-`1` constraint).  A projection constraint whose map is `d`-to-`1`:
`|φ_e⁻¹(σ)| = d` for every `σ ∈ Σ_R`.  This is `Games.LabelCover.IsDTo1Constraint`. -/
abbrev IsDToOneConstraint (d : ℕ) (π : Finset (LA × LB)) : Prop :=
  LabelCover.IsDTo1Constraint d π

omit [Fintype LB] [DecidableEq LA] in
/-- Every `d`-to-`1` constraint (`d ≥ 1`) is in particular a projection constraint: it is the
graph of a map, which is exactly `IsProjectionConstraint`. -/
theorem IsDToOneConstraint.isProjectionConstraint {d : ℕ} {π : Finset (LA × LB)}
    (h : IsDToOneConstraint d π) : IsProjectionConstraint π := by
  obtain ⟨f, hgraph, -⟩ := h
  exact ⟨f, hgraph⟩

/-- **Definition 1.1** (`val_Ψ(A_L, A_R)`).  The fraction of constraints satisfied by a pair of
assignments; this is `Games.LabelCover.value`. -/
abbrev valAt (Ψ : LabelCoverInstance L R LA LB) (c : LabelCover.Assignment Ψ) : ℝ :=
  Ψ.value c

/-- **Definition 1.1** (`val(Ψ)`).  The maximum of `val_Ψ` over all assignments; this is
`Games.LabelCover.optValue`. -/
abbrev val (Ψ : LabelCoverInstance L R LA LB) : ℝ :=
  Ψ.optValue

/-! ## Definition 1.3: `d`-to-`1` games, unique games -/

/-- **Definition 1.3** (projection game, game-level).  Every constraint of `Ψ` is a projection
constraint. -/
def IsProjectionGame (Ψ : LabelCoverInstance L R LA LB) : Prop :=
  ∀ e ∈ Ψ.edges, IsProjectionConstraint (Ψ.constraint e)

/-- **Definition 1.3** (`d`-to-`1` game).  Every constraint of `Ψ` is `d`-to-`1`; this is
`Games.LabelCover.IsDTo1`. -/
abbrev IsDToOneGame (Ψ : LabelCoverInstance L R LA LB) (d : ℕ) : Prop :=
  Ψ.IsDTo1 d

/-- **Definition 1.3** (unique game): a `1`-to-`1` game; this is
`Games.LabelCover.IsUniqueGame`. -/
abbrev IsUniqueGame (Ψ : LabelCoverInstance L R LA LB) : Prop :=
  Ψ.IsUniqueGame

/-- Every `d`-to-`1` game is a projection game. -/
theorem IsDToOneGame.isProjectionGame {Ψ : LabelCoverInstance L R LA LB} {d : ℕ}
    (h : IsDToOneGame Ψ d) : IsProjectionGame Ψ :=
  fun e he => IsDToOneConstraint.isProjectionConstraint (h e he)

/-! ## Definition 1.3: the promise problems `GapPLC`, `GapUG`, `Gap-d-to-1`

Definition 1.3 restricts both alphabets to size at most `r`.  We phrase these against
`UniqueGames.DKKMS.BundledGame`, the `Fin`-indexed bundling of `LabelCover` over all finite
instances, following the `Gap3LinYes`/`Gap3LinNo` naming of `UniqueGames.DKKMS.Statements`. -/

open UniqueGames.DKKMS in
/-- **Definition 1.3**, the alphabet-size restriction "`GapPLC_r`": both alphabets have size at
most `r`. -/
def BoundedAlphabet (r : ℕ) (G : BundledGame) : Prop :=
  G.sA ≤ r ∧ G.sB ≤ r

open UniqueGames.DKKMS in
/-- **Definition 1.3, `GapPLC_r(c, ·)`, YES side.**  A label-cover instance, with projection
constraints, alphabets of size at most `r`, and value at least `c`. -/
def GapPLCYes (r : ℕ) (c : ℝ) (G : BundledGame) : Prop :=
  BoundedAlphabet r G ∧ IsProjectionGame G.game ∧ G.Yes c

open UniqueGames.DKKMS in
/-- **Definition 1.3, `GapPLC_r(·, s)`, NO side.**  A label-cover instance, with projection
constraints, alphabets of size at most `r`, and value at most `s`. -/
def GapPLCNo (r : ℕ) (s : ℝ) (G : BundledGame) : Prop :=
  BoundedAlphabet r G ∧ IsProjectionGame G.game ∧ G.No s

open UniqueGames.DKKMS in
/-- **Definition 1.3, `GapUG_r(c, ·)`, YES side**: the restriction of `GapPLC_r` to unique-game
instances. -/
def GapUGYes (r : ℕ) (c : ℝ) (G : BundledGame) : Prop :=
  BoundedAlphabet r G ∧ G.IsUniqueGame ∧ G.Yes c

open UniqueGames.DKKMS in
/-- **Definition 1.3, `GapUG_r(·, s)`, NO side**: a unique game with alphabets of size at most
`r` and value at most `s`. -/
def GapUGNo (r : ℕ) (s : ℝ) (G : BundledGame) : Prop :=
  BoundedAlphabet r G ∧ G.IsUniqueGame ∧ G.No s

open UniqueGames.DKKMS in
/-- **Definition 1.3, `Gap-d-to-1_r(c, ·)`, YES side**: the restriction of `GapPLC_r` to `d`-to-`1`
instances. -/
def GapDToOneYes (d r : ℕ) (c : ℝ) (G : BundledGame) : Prop :=
  BoundedAlphabet r G ∧ G.IsDTo1 d ∧ G.Yes c

open UniqueGames.DKKMS in
/-- **Definition 1.3, `Gap-d-to-1_r(·, s)`, NO side**: a `d`-to-`1` game with alphabets of size at
most `r` and value at most `s`. -/
def GapDToOneNo (d r : ℕ) (s : ℝ) (G : BundledGame) : Prop :=
  BoundedAlphabet r G ∧ G.IsDTo1 d ∧ G.No s

/-! ## From `Games.ProjectionGame` to `val`

Sections 4-6 build every game (Games 1a, 1b, 2a, 2b, 2c and 3) as a
`Games.Game`/`Games.ProjectionGame` over explicit finite question/answer types, while Theorem 1.6
(`theorem_1_6` in `Hardness.FourToOne.Games.LabelCover`) is stated about `val`
(`Games.LabelCover.optValue`).  `Games.ProjectionGame` (`proj : X → Y → B → A`, so
`wins x y a b ↔ a = proj x y b`) is the projection-shaped game model those sections use; this
section relates it to `LabelCoverInstance` when the game's question distribution is uniform on a
finite edge set. -/

open Probability in
/-- The question distribution `q` is the uniform distribution on the finite edge set `E`. -/
def IsUniformOn {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (q : FDist (X × Y)) (E : Finset (X × Y)) : Prop :=
  ∀ xy, q.p xy = if xy ∈ E then (E.card : NNReal)⁻¹ else 0

open Games in
/-- **The label-cover instance of a projection game.**  A `ProjectionGame` whose question
distribution is uniform on a finite edge set `E` gives a `LabelCoverInstance` with that edge set
and the constraint `Φ_{(x,y)} = {(a, b) ∣ a = proj x y b}`.  This is a projection constraint from
`Σ_R = B` to `Σ_L = A`, the convention `ProjectionGame` uses, opposite to Definition 1.1's
`Σ_L → Σ_R`; it is a projection constraint in the sense of `IsProjectionConstraint` after swapping
`L` and `R`.

It is a function in `Hardness.FourToOne` rather than `Games.ProjectionGame.toLabelCoverInstance`,
so it is not available by dot notation on a `ProjectionGame`. -/
def toLabelCoverInstance {X Y A B : Type*} [Fintype X] [Fintype Y]
    [Fintype A] [Fintype B] [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
    (G : ProjectionGame X Y A B) (E : Finset (X × Y)) (hE : E.Nonempty) :
    LabelCoverInstance X Y A B where
  edges := E
  constraint := fun e => Finset.univ.filter fun p : A × B => p.1 = G.proj e.1 e.2 p.2
  edges_nonempty := hE

open Games in
/-- Every constraint of `toLabelCoverInstance` is a projection constraint (Definition 1.1, up to
the `L`/`R` swap noted above): it is literally the graph of `fun b => G.proj e.1 e.2 b`, read
backwards. -/
theorem toLabelCoverInstance_isProjectionGame {X Y A B : Type*} [Fintype X]
    [Fintype Y] [Fintype A] [Fintype B] [DecidableEq X] [DecidableEq Y] [DecidableEq A]
    [DecidableEq B] (G : ProjectionGame X Y A B) (E : Finset (X × Y)) (hE : E.Nonempty) :
    ∀ e ∈ (toLabelCoverInstance G E hE).edges,
      ∃ f : B → A, ∀ a b, (a, b) ∈ (toLabelCoverInstance G E hE).constraint e ↔ f b = a := by
  intro e _he
  refine ⟨fun b => G.proj e.1 e.2 b, fun a b => ?_⟩
  simp [toLabelCoverInstance, eq_comm]

open Probability in
/-- **Uniform questions make a probability an edge fraction.**  If `q` is uniform on the finite
edge set `E` then the probability of an event is `|{e ∈ E ∣ P e}| / |E|`, which is exactly the
shape of `Games.LabelCover.value`.

The `DecidablePred` argument is left as an instance *variable* rather than being supplied
classically, so that the lemma applies to whichever instance a use site carries (`winProb` is
elaborated under `classical`, `Games.LabelCover.satisfies` under `Finset.decidableMem`). -/
theorem prob_eq_card_filter_div {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]
    [DecidableEq Y] {q : FDist (X × Y)} {E : Finset (X × Y)} (hq : IsUniformOn q E)
    (P : X × Y → Prop) [DecidablePred P] :
    q.prob P = ((E.filter P).card : ℝ) / (E.card : ℝ) := by
  classical
  have hsub : (∑ e ∈ E, if P e then q.p e else 0)
      = ∑ e : X × Y, if P e then q.p e else 0 := by
    refine Finset.sum_subset (Finset.subset_univ E) fun e _ he => ?_
    rw [hq e, if_neg he]
    simp
  have hval : (∑ e ∈ E, if P e then q.p e else 0)
      = ∑ e ∈ E.filter P, ((E.card : NNReal))⁻¹ := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [hq e, if_pos he]
  have hNN : q.probNNReal P = ((E.filter P).card : NNReal) * ((E.card : NNReal))⁻¹ := by
    rw [FDist.probNNReal, ← hsub, hval, Finset.sum_const, nsmul_eq_mul]
  rw [FDist.prob, hNN]
  push_cast
  rw [div_eq_mul_inv]

open Games in
/-- **Win probability equals satisfied-edge fraction.**  A strategy and a label-cover assignment
are the same datum, a pair of functions `X → A`, `Y → B`, and under uniform questions the
strategy's win probability equals the assignment's satisfied-edge fraction, because the two
acceptance predicates are the same condition `a = proj x y b`. -/
theorem winProb_eq_value_toLabelCoverInstance {X Y A B : Type*} [Fintype X] [Fintype Y]
    [Fintype A] [Fintype B] [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
    (G : ProjectionGame X Y A B) (E : Finset (X × Y)) (hE : E.Nonempty) (hq : IsUniformOn G.q E)
    (c : LabelCover.Assignment (toLabelCoverInstance G E hE)) :
    G.winProb (c.labelA, c.labelB) = (toLabelCoverInstance G E hE).value c := by
  classical
  have hfilter : E.filter (fun xy => G.wins xy.1 xy.2 (c.labelA xy.1) (c.labelB xy.2))
      = E.filter fun e => (toLabelCoverInstance G E hE).satisfies c e := by
    refine Finset.filter_congr fun e _ => ?_
    simp [LabelCover.satisfies, toLabelCoverInstance, ProjectionGame.wins]
  unfold ProjectionGame.winProb
  rw [prob_eq_card_filter_div hq, hfilter]
  rfl

open Games in
/-- **The value identity.**  When `G.q` is uniform on `E`, the projection game's deterministic
value equals the label-cover value `val` of the associated instance: both are the maximum, over
the same strategy/assignment space `(X → A) × (Y → B)`, of the fraction of edges won.

The two maxima are taken with different combinators (`ProjectionGame.value` is a `Finset.max'`,
`LabelCoverInstance.optValue` an `iSup`), so the proof proves both inequalities
(`ProjectionGame.value_le_of_forall_strategy` with `le_ciSup`, and `ciSup_le` with
`ProjectionGame.strategyValue_le_value`), using `winProb_eq_value_toLabelCoverInstance`
pointwise. -/
theorem projectionGame_value_eq_val {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A]
    [Fintype B] [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [Nonempty A]
    [Nonempty B] (G : ProjectionGame X Y A B) (E : Finset (X × Y)) (hE : E.Nonempty)
    (hq : IsUniformOn G.q E) :
    G.value = val (toLabelCoverInstance G E hE) := by
  classical
  have : Nonempty (LabelCover.Assignment (toLabelCoverInstance G E hE)) :=
    ⟨⟨fun _ => Classical.arbitrary A, fun _ => Classical.arbitrary B⟩⟩
  have hbdd : BddAbove (Set.range fun c : LabelCover.Assignment (toLabelCoverInstance G E hE) =>
      (toLabelCoverInstance G E hE).value c) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨c, rfl⟩
    exact LabelCover.value_le_one _ _
  refine le_antisymm (ProjectionGame.value_le_of_forall_strategy _ fun σ => ?_)
    (ciSup_le fun c => ?_)
  · calc G.winProb σ
        = (toLabelCoverInstance G E hE).value ⟨σ.1, σ.2⟩ :=
          winProb_eq_value_toLabelCoverInstance G E hE hq ⟨σ.1, σ.2⟩
      _ ≤ val (toLabelCoverInstance G E hE) := le_ciSup hbdd _
  · rw [← winProb_eq_value_toLabelCoverInstance G E hE hq c]
    exact ProjectionGame.strategyValue_le_value _ _


end

end Hardness.FourToOne
