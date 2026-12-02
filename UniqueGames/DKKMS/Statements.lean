import UniqueGames.DKKMS.Completeness.Counting
import Games.LabelCover.Basic

/-!
# The statements of Section 1 of DKKMS

This file states, in terms of the `LabelCover` / `IsDTo1` definitions of
`Games.LabelCover.Basic`, the results of Section 1 of Dinur, Khot, Kindler, Minzer and Safra
(DKKMS), *Towards a Proof of the 2-to-1 Games Conjecture?*:

* `UniqueGamesConjecture`: the Unique Games Conjecture (Section 1.1);
* `DTo1Conjecture`: the `d`-to-`1` Games Conjecture (Section 1.1);
* `MainResultStatement`: the paper's main theorem (Section 1.2), `2`-to-`1` hardness with
  imperfect completeness *and* the "moreover, one can remove a `δ` fraction of the vertices"
  clause;
* `UGHalfStatement`: the corollary on Unique Games hardness with completeness `1/2`
  (Section 1.5);
* `MaxCutGainStatement`: the Max-Cut-Gain corollary (Section 1.5);
* `Gap3LinHardness`: Håstad's `Gap3Lin` hardness in regular form (Section 4.1), which supplies
  the soundness constant `s*` the other three share.

## What is and is not captured

`GapReduces` quantifies over an arbitrary function `S → T`, without a
computability requirement. Its completeness and soundness clauses alone do
not express NP-hardness: `gapReduces_of_degenerate` exhibits the resulting
degenerate witness for disjoint source promises and suitable target witnesses.

`UniqueGames.DKKMS.PolyReduction` supplies the computational formulation using
`Complexity.FP` and bit-string encodings of `BundledGame`. It defines
`GapReducesPoly`, `UniqueGamesConjecturePoly`, and `DTo1ConjecturePoly`.
Hardness in the paper's sense additionally requires an NP-hard source and a
polynomial-time implementation of the specific completeness/soundness map.

## Where the statements are proved

The two conjectures are open and are recorded as `Prop`s only, with no accompanying theorem.
Multiplicity-preserving forms of the main theorem and of the Unique Games corollary are proved
in `UniqueGames.DKKMS.MainResult.Weighted` and `UniqueGames.DKKMS.Applications.CorrUG`.
`BundledGame` stores only a `Finset` of endpoint pairs and cannot represent the weighted repeated
constraints the reduction produces; the unweighted statements below are derived from the
weighted ones by an approximate transfer in `UniqueGames.DKKMS.Applications.Unweighted`
(`mainResultStatement_holds`, `ugHalfStatement_holds`).  The Max-Cut-Gain corollary is stated
here (`MaxCutGainStatement`) and proved in `UniqueGames.DKKMS.Applications.MaxCutGain`
(`maxCutGain_holds`, `corollary_MCG`), because its proof runs the
Khot–O'Donnell reduction and `UniqueGames.KhotODonnell` imports this file.
-/

noncomputable section

namespace UniqueGames.DKKMS
open Games


open scoped BigOperators

/-! ## Gap-preserving reductions -/

/-- A gap-preserving many-one reduction between two promise problems: one map carrying YES
instances to YES instances and NO instances to NO instances.

## This notion is vacuous; `UniqueGames.DKKMS.GapReducesPoly` is the computational one

`f` is an **arbitrary** function `S → T`, with no computability requirement.  Consequently,
whenever the source's YES and NO sides are disjoint (they are — it is a promise problem) and the
target has at least one YES instance `t⁺` and at least one NO instance `t⁻`, the map
`f s := if srcYes s then t⁺ else t⁻` discharges `GapReduces` with no mathematical content at
all.  This is proved, as a theorem about this definition, in `UniqueGames.DKKMS.PolyReduction`:
`UniqueGames.DKKMS.gapReduces_of_degenerate`.

So `UniqueGamesConjecture`, `DTo1Conjecture`, `MainResultStatementAt`, `UGHalfStatementAt`,
`MaxCutGainStatement`, `UniqueGames.RichGames.RichTwoToOneConjecture` and the `SlidingScale`
conjectures, all of which are phrased with `GapReduces`, are **not** formalizations of the
conjectures they are named after; they are theorems of ZFC.

`UniqueGames.DKKMS.GapReducesPoly` in `UniqueGames.DKKMS.PolyReduction` requires the map to
be a member of `Complexity.FP` (complexitylib's polynomial-time Turing-machine class) acting on
encoded instances, with `UniqueGames.DKKMS.bundledGameEncoding` supplying the encoding of
`BundledGame`.  `UniqueGames.DKKMS.GapReducesPoly.gapReduces` shows it implies this notion;
`UniqueGames.DKKMS.UniqueGamesConjecturePoly` and `UniqueGames.DKKMS.DTo1ConjecturePoly` are the
computational conjectures.

`GapReduces` is still used because the completeness/soundness content of Sections 4–5 is stated
against it throughout and that content is real: what those sections prove is that one
*specific* map transfers YES to YES and NO to NO.  What `GapReduces` fails to record is that the
map is efficient. -/
def GapReduces {S T : Type*} (srcYes srcNo : S → Prop) (tgtYes tgtNo : T → Prop) : Prop :=
  ∃ f : S → T, (∀ s, srcYes s → tgtYes (f s)) ∧ (∀ s, srcNo s → tgtNo (f s))

theorem GapReduces.trans {S T W : Type*} {sy sn : S → Prop} {ty tn : T → Prop}
    {wy wn : W → Prop} (h₁ : GapReduces sy sn ty tn) (h₂ : GapReduces ty tn wy wn) :
    GapReduces sy sn wy wn := by
  obtain ⟨f, hfy, hfn⟩ := h₁
  obtain ⟨g, hgy, hgn⟩ := h₂
  exact ⟨g ∘ f, fun s hs => hgy _ (hfy s hs), fun s hs => hgn _ (hfn s hs)⟩

/-! ## Bundled finite games

`LabelCover` takes its four types as parameters.  To quantify over *all* finite instances we
bundle the sizes and use `Fin`, which loses nothing: every finite type is equivalent to a `Fin`.
-/

/-- A finite `LabelCover` instance with its four sizes bundled in. -/
structure BundledGame where
  /-- number of `A`-vertices -/
  nA : ℕ
  /-- number of `B`-vertices -/
  nB : ℕ
  /-- size of `Σ_A` -/
  sA : ℕ
  /-- size of `Σ_B` -/
  sB : ℕ
  /-- the instance itself -/
  game : LabelCover (Fin nA) (Fin nB) (Fin sA) (Fin sB)

namespace BundledGame

/-- The YES side of a gap: some assignment achieves value at least `t`. -/
def Yes (G : BundledGame) (t : ℝ) : Prop :=
  ∃ c : LabelCover.Assignment G.game, t ≤ G.game.value c

/-- The NO side of a gap: no assignment achieves value more than `t`. -/
def No (G : BundledGame) (t : ℝ) : Prop :=
  ∀ c : LabelCover.Assignment G.game, G.game.value c ≤ t

/-- The instance is a `d`-to-`1` game. -/
def IsDTo1 (G : BundledGame) (d : ℕ) : Prop :=
  G.game.IsDTo1 d

/-- The instance is a Unique Game. -/
def IsUniqueGame (G : BundledGame) : Prop :=
  G.game.IsUniqueGame

/-- **The "moreover" clause of the main theorem.**  There is a coloring and a set of at most a
`δ` fraction of the vertices such that, after deleting those vertices and every constraint
touching them, the coloring satisfies *all* the remaining constraints.

This is the property KMS need for the Vertex Cover and Independent Set applications; it is
strictly stronger than "value at least `1-δ`" and is why the paper states it separately. -/
def AlmostPerfect (G : BundledGame) (δ : ℝ) : Prop :=
  ∃ (c : LabelCover.Assignment G.game) (RA : Finset (Fin G.nA)) (RB : Finset (Fin G.nB)),
    ((RA.card + RB.card : ℝ) ≤ δ * (G.nA + G.nB)) ∧
      ∀ e ∈ G.game.edges, e.1 ∉ RA → e.2 ∉ RB → G.game.satisfies c e

end BundledGame

/-! ## Deleting vertices costs only the constraints they touch -/

/-- **The removal clause implies a value bound.**  If a coloring satisfies every constraint that
avoids the deleted vertices, and the deleted vertices touch at most a `δ'` fraction of the
constraints, then the coloring has value at least `1-δ'`.

This is the elementary step between the two YES-case clauses of the main theorem; the paper
takes it for granted.  Note that it needs the *edge* fraction, not the vertex fraction: a
`δ` fraction of the vertices can carry many more than a `δ` fraction of the edges in an irregular
graph, which is why the paper insists its construction is regular. -/
theorem value_ge_of_removal {A B LA LB : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] [Fintype LA] [Fintype LB] [DecidableEq LA] [DecidableEq LB]
    (G : LabelCover A B LA LB) (c : LabelCover.Assignment G)
    (RA : Finset A) (RB : Finset B) (δ' : ℝ)
    (h : ∀ e ∈ G.edges, e.1 ∉ RA → e.2 ∉ RB → G.satisfies c e)
    (hedge : ((G.edges.filter fun e => e.1 ∈ RA ∨ e.2 ∈ RB).card : ℝ)
      ≤ δ' * (G.edges.card : ℝ)) :
    1 - δ' ≤ G.value c := by
  classical
  have hEpos : (0 : ℝ) < (G.edges.card : ℝ) := by
    exact_mod_cast Finset.card_pos.2 G.edges_nonempty
  have hsub : (G.edges.filter fun e => ¬ G.satisfies c e)
      ⊆ (G.edges.filter fun e => e.1 ∈ RA ∨ e.2 ∈ RB) := by
    intro e he
    rw [Finset.mem_filter] at he ⊢
    refine ⟨he.1, ?_⟩
    by_contra hc
    push Not at hc
    exact he.2 (h e he.1 hc.1 hc.2)
  have h1 : ((G.edges.filter fun e => ¬ G.satisfies c e).card : ℝ) ≤ δ' * (G.edges.card : ℝ) :=
    le_trans (by exact_mod_cast Finset.card_le_card hsub) hedge
  have h2 : ((G.edges.filter fun e => G.satisfies c e).card : ℝ)
      + ((G.edges.filter fun e => ¬ G.satisfies c e).card : ℝ) = (G.edges.card : ℝ) := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := G.edges)
      (p := fun e => G.satisfies c e)
  rw [LabelCover.value, LabelCover.numSatisfied, le_div_iff₀ hEpos]
  linarith

/-! ## The source problem: regular `Gap3Lin` -/

namespace ThreeLin

variable {ι E : Type*} [DecidableEq ι] [Fintype ι] [Fintype E]

/-- **A regular `3`-Lin instance** in the sense of Section 4.1 of DKKMS: every equation has three
distinct variables (built into `ThreeLin`), every variable appears in exactly five equations, and
two distinct equations share at most one variable. -/
structure IsRegular (inst : ThreeLin ι E) : Prop where
  /-- Two distinct equations share at most one variable. -/
  thin : inst.PairwiseThin
  /-- Every variable appears in exactly five equations. -/
  degree : ∀ i : ι, (Finset.univ.filter fun e => i ∈ inst.vars e).card = 5

open Classical in
/-- The fraction of equations an assignment satisfies. -/
def satFrac (inst : ThreeLin ι E) (x : Space ι) : ℝ :=
  ((Finset.univ.filter fun e => inst.Satisfies x e).card : ℝ) / (Fintype.card E : ℝ)

end ThreeLin

/-- A regular `3`-Lin instance with its two sizes bundled in. -/
structure BundledThreeLin where
  /-- number of variables -/
  n : ℕ
  /-- number of equations -/
  m : ℕ
  /-- the instance -/
  inst : ThreeLin (Fin n) (Fin m)
  /-- it is regular -/
  regular : inst.IsRegular

/-- The YES side of `Gap3Lin(1-ε, s)`. -/
def Gap3LinYes (ε : ℝ) (I : BundledThreeLin) : Prop :=
  ∃ x, 1 - ε ≤ I.inst.satFrac x

/-- The NO side of `Gap3Lin(1-ε, s)`. -/
def Gap3LinNo (s : ℝ) (I : BundledThreeLin) : Prop :=
  ∀ x, I.inst.satFrac x ≤ s

/-! ## Håstad's theorem in regular form, and the constant `s*` -/

/-- **The `Gap3Lin` hardness theorem of Section 4.1 of DKKMS.**  "There is an absolute constant
`s* < 1` such that for every `ε > 0`, `Gap3Lin(1-ε, s*)` is NP-hard on regular instances."

NP-hardness is not expressible here (see the module docstring), so this is recorded as a
gap-preserving reduction from an *abstract* source promise problem `(srcYes, srcNo)` — the role
NP plays in the paper — at a **single** soundness constant `s` shared by every `ε`.  That single
constant is the point: this `s*` is what the soundness parameters of the main theorem and of the
two corollaries are all supposed to be, and stating it separately is what lets them be tied
together (`twoToOne_hardness_of_gap3lin`, `uniqueGames_hardness_of_gap3lin` below).

The theorem itself is Håstad's `Gap3Lin(1-ε, 1/2+ε)` hardness followed by the "routine exercise"
of regularization; both are external to DKKMS, which is why no proof accompanies this. -/
def Gap3LinHardness {S : Type*} (srcYes srcNo : S → Prop) (s : ℝ) : Prop :=
  s < 1 ∧ ∀ ε : ℝ, 0 < ε → GapReduces srcYes srcNo (Gap3LinYes ε) (Gap3LinNo s)

/-! ## The conjectures of Section 1 -/

/-- **The Unique Games Conjecture** (Section 1.1 of DKKMS).  For every `δ > 0` there is an
alphabet size `sA` such that distinguishing Unique Games of value `≥ 1-δ` from those of value
`≤ δ` is as hard as the source problem.

Recorded as a `Prop` only: it is an open conjecture and this development neither proves nor uses
it. -/
def UniqueGamesConjecture {S : Type*} (srcYes srcNo : S → Prop) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ sA : ℕ,
    GapReduces srcYes srcNo
      (fun G : BundledGame => G.sA = sA ∧ G.IsUniqueGame ∧ G.Yes (1 - δ))
      (fun G : BundledGame => G.sA = sA ∧ G.IsUniqueGame ∧ G.No δ)

/-- **The `d`-to-`1` Games Conjecture** (Section 1.1 of DKKMS).  Same shape as
`UniqueGamesConjecture`, with *perfect* completeness and `d`-to-`1` constraints. -/
def DTo1Conjecture {S : Type*} (srcYes srcNo : S → Prop) (d : ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ sA : ℕ,
    GapReduces srcYes srcNo
      (fun G : BundledGame => G.sA = sA ∧ G.IsDTo1 d ∧ G.Yes 1)
      (fun G : BundledGame => G.sA = sA ∧ G.IsDTo1 d ∧ G.No δ)

/-! ## The main theorem -/

/-- **The main theorem of DKKMS** (Section 1.2), at a fixed `Gap3Lin` soundness `s`.  For
every `δ > 0` there are `ε > 0` and an alphabet size `sA` such that distinguishing `2`-to-`1`
games with a `(1-δ)`-satisfying coloring — one that moreover satisfies *all* constraints after
deleting a `δ` fraction of the vertices — from those of value at most `δ` is as hard as regular
`Gap3Lin(1-ε, s)`.

The paper proves it from its main hypothesis on the Grassmann agreement test (Section 3.3,
`MainHypothesis`); the statement here does not assume that hypothesis.  The `2`-to-`1`
conjecture `DTo1Conjecture … 2` asks for perfect completeness; this statement is the
imperfect-completeness variant, which is what the linearity of the reduction forces. -/
def MainResultStatementAt (s : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ∃ sA : ℕ,
    GapReduces (Gap3LinYes ε) (Gap3LinNo s)
      (fun G : BundledGame => G.sA = sA ∧ G.IsDTo1 2 ∧ G.AlmostPerfect δ ∧ G.Yes (1 - δ))
      (fun G : BundledGame => G.sA = sA ∧ G.IsDTo1 2 ∧ G.No δ)

/-- The main theorem with the `Gap3Lin` soundness constant existentially quantified.
Use `MainResultStatementAt s` when the constant must be shared with `Gap3LinHardness`.

**`1/2 ≤ s` is required, and without it the statement is vacuous.**  `Gap3LinNo s` says
`∀ x, satFrac x ≤ s`; for `s < 1/2` that is unsatisfiable, because a uniformly random assignment
satisfies each `F₂`-equation with probability `1/2`, so *every* `3`-Lin instance has an assignment
with `satFrac ≥ 1/2`.  With an unsatisfiable NO promise the NO half of `GapReduces` is free and
the YES half is discharged by the constant map to a fixed one-edge game with full constraint
(which is `IsDTo1 2`, has value `1` and is `AlmostPerfect δ` with nothing removed) — so at, say,
`s = -1` the whole statement is provable with no mathematics.  `1/2` is also exactly the constant
Håstad's `Gap3Lin(1-ε, 1/2+ε)` supplies, so the clause matches the paper as well as being
necessary. -/
def MainResultStatement : Prop :=
  ∃ s : ℝ, 1 / 2 ≤ s ∧ s < 1 ∧ MainResultStatementAt s

/-! ### Weighted and unweighted forms of the main theorem

`MainResultStatement` uses `BundledGame`, an unweighted `LabelCover` with a uniform average
on `edges : Finset (A × B)`. The folded reduction has a nonuniform edge distribution.
A finite edge set cannot encode weights by repeated edges, and complete bipartite vertex
blow-ups realize only rank-one weight arrays. A general simulation needs controlled copy-pair
sets and a soundness bound uniform over labels assigned to those copies.

`UniqueGames.DKKMS.Applications.Unweighted` supplies this transfer through
`UniqueGames.DKKMS.Applications.Blowup` and `UniqueGames.DKKMS.exists_quasirandomBlowup`:
completeness is preserved, while soundness has an arbitrarily small additive loss. Its
`mainResultStatementAt_of_weighted` composes the transfer with the weighted main result.
Rational edge weights alone do not supply the copy-label soundness comparison.

The unweighted `AlmostPerfect` criterion counts deleted vertices, not edge mass.
`BundledGame.exists_padB_almostPerfect` pads the B side with isolated vertices so deleting
all A vertices fits the prescribed fraction and leaves no constraints. It preserves value,
alphabet and constraint degree. This vertex-fraction clause is therefore weaker than the
weighted mass-based deletion condition used in the folded reduction.

The weighted construction uses the renormalized folded game of
`UniqueGames.DKKMS.Reduction.FoldedGame`, its completeness and mass-deletion bounds, the
soundness composition `ThreeLin.foldedGame_soundness` of `UniqueGames.DKKMS.MainResult.Section53`,
and finite equivalences of the alphabets and vertex sets with `Fin` types.
-/

/-! ## Unique Games with completeness `1/2` -/

/-- **The Unique Games corollary of DKKMS** (Section 1.5), at a fixed `Gap3Lin` soundness `s`.
For every `ε > 0` there is an alphabet size for which distinguishing Unique Games of value
`≥ 1/2` from those of value `≤ ε` is as hard as regular `Gap3Lin`.

The completeness parameter `ε₀` of the source is allowed to depend on the target soundness `ε`,
exactly as in `MainResultStatement`; the `Gap3Lin` soundness `s` is a single absolute constant
because `Gap3LinHardness` provides one. -/
def UGHalfStatementAt (s : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ sA : ℕ,
    GapReduces (Gap3LinYes ε₀) (Gap3LinNo s)
      (fun G : BundledGame => G.sA = sA ∧ G.IsUniqueGame ∧ G.Yes (1 / 2))
      (fun G : BundledGame => G.sA = sA ∧ G.IsUniqueGame ∧ G.No ε)

/-- The Unique Games corollary with the `Gap3Lin` soundness constant existentially quantified.

`1/2 ≤ s` is required for the same reason as in `MainResultStatement`: without it `Gap3LinNo s`
is unsatisfiable and the statement is discharged by a constant map to a one-edge Unique Game of
value `1`. -/
def UGHalfStatement : Prop :=
  ∃ s : ℝ, 1 / 2 ≤ s ∧ s < 1 ∧ UGHalfStatementAt s

/-! ### Weighted and unweighted forms of the Unique Games corollary

The conversion first forms a common-alphabet 2-to-2 game, rather than splitting the
bipartite 2-to-1 game directly. `TwoToOneSquare` supplies the square and its bounds;
`WeightedGame.TwoToTwoSplit` splits each 2-to-2 constraint into two perfect matchings and pads by
a disjoint satisfiable component. `UniqueGames.DKKMS.Applications.CorrUG` composes these
operations as `twoToOneToUniqueReduction` and `weightedCorollaryUG`.

`ugHalfStatementAt_of_weighted` in `UniqueGames.DKKMS.Applications.Unweighted` then uses the
approximate weighted-to-unweighted transfer. Its completeness threshold `1/2` is preserved exactly;
the soundness budget includes the additive transfer loss. `UGHalfStatementAt` has no
`AlmostPerfect` clause, so no vertex-deletion condition needs to be established for it.
`UGHalfStatement` is the premise of `corollary_MCG`.
-/

/-! ## Tying the constants to `Gap3LinHardness`

The three statements above each carry their own `Gap3Lin` soundness parameter.  These two
theorems say what that parameter is *for*: composed with `Gap3LinHardness` at the **same** `s`,
they give hardness of the target problem relative to the abstract source, which is what the
paper's "NP-hard" abbreviates.  Both are `GapReduces.trans`.
-/

/-- **The main theorem composed with `Gap3LinHardness`.**  The `2`-to-`1` gap problem is as hard
as the abstract source, at the alphabet size the reduction produces. -/
theorem twoToOne_hardness_of_gap3lin {S : Type*} {srcYes srcNo : S → Prop} {s : ℝ}
    (h3 : Gap3LinHardness srcYes srcNo s) (hm : MainResultStatementAt s) :
    ∀ δ : ℝ, 0 < δ → ∃ sA : ℕ,
      GapReduces srcYes srcNo
        (fun G : BundledGame => G.sA = sA ∧ G.IsDTo1 2 ∧ G.AlmostPerfect δ ∧ G.Yes (1 - δ))
        (fun G : BundledGame => G.sA = sA ∧ G.IsDTo1 2 ∧ G.No δ) := by
  intro δ hδ
  obtain ⟨ε, hε, sA, hred⟩ := hm δ hδ
  exact ⟨sA, (h3.2 ε hε).trans hred⟩

/-- **The Unique Games corollary composed with `Gap3LinHardness`.**  Unique Games with
completeness `1/2` and soundness `ε` are as hard as the abstract source. -/
theorem uniqueGames_hardness_of_gap3lin {S : Type*} {srcYes srcNo : S → Prop} {s : ℝ}
    (h3 : Gap3LinHardness srcYes srcNo s) (hu : UGHalfStatementAt s) :
    ∀ ε : ℝ, 0 < ε → ∃ sA : ℕ,
      GapReduces srcYes srcNo
        (fun G : BundledGame => G.sA = sA ∧ G.IsUniqueGame ∧ G.Yes (1 / 2))
        (fun G : BundledGame => G.sA = sA ∧ G.IsUniqueGame ∧ G.No ε) := by
  intro ε hε
  obtain ⟨ε₀, hε₀, sA, hred⟩ := hu ε hε
  exact ⟨sA, (h3.2 ε₀ hε₀).trans hred⟩

/-! ## Max-Cut-Gain -/

/-- A finite graph with its size bundled in, for the Max-Cut statement. -/
structure BundledGraph where
  /-- number of vertices -/
  n : ℕ
  /-- the edges -/
  edges : Finset (Fin n × Fin n)
  /-- a graph with no edges has no meaningful cut fraction -/
  edges_nonempty : edges.Nonempty

open Classical in
/-- The fraction of edges crossing a cut. -/
def BundledGraph.cutFraction (G : BundledGraph) (s : Fin G.n → Bool) : ℝ :=
  ((G.edges.filter fun e => s e.1 ≠ s e.2).card : ℝ) / (G.edges.card : ℝ)

/-- **The Max-Cut-Gain corollary of DKKMS** (Section 1.5).  There is `c₁ > 0` such that for
every `ε > 0` it is hard to distinguish graphs with a cut of `1/2 + ε` of the edges from graphs
whose every cut takes at most `1/2 + c₁ ε / log(1/ε)`.

## Two hypotheses beyond the paper's

1. **`1/2 ≤ s`**, for the reason recorded at `MainResultStatement`: otherwise `Gap3LinNo s` is
   unsatisfiable and the statement is vacuous.
2. **`ε < 1/2` is required, and without it the statement is false.**  For `ε > 1/2` the YES
   target `∃ t, 1/2 + ε ≤ cutFraction t` is unsatisfiable (`cutFraction ≤ 1`), while the source
   YES promise `Gap3LinYes ε₀` is satisfiable for every `ε₀ > 0` (a satisfiable regular instance
   has `satFrac = 1`), so no reduction can exist.  At `ε = 1` the NO side degenerates too, since
   `Real.log (1/1) = 0` makes `c₁ε/log(1/ε)` equal `0` in Lean's convention.  The paper writes
   "for every `ε > 0`" but means the small-`ε` regime; `ε < 1/2` records that. -/
def MaxCutGainStatement : Prop :=
  ∃ s : ℝ, 1 / 2 ≤ s ∧ s < 1 ∧ ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
    GapReduces (Gap3LinYes ε₀) (Gap3LinNo s)
      (fun G : BundledGraph => ∃ t, 1 / 2 + ε ≤ G.cutFraction t)
      (fun G : BundledGraph => ∀ t, G.cutFraction t ≤ 1 / 2 + c₁ * ε / Real.log (1 / ε))

/-! ### Where the Max-Cut-Gain corollary is proved

`UniqueGames.DKKMS.Applications.MaxCutGain` supplies `maxCutGain_holds` and
`corollary_MCG : UGHalfStatement → MaxCutGainStatement`. The latter uses the former
without its explicit premise. Their construction uses the Khot–O'Donnell results,
including the zero-diagonal unweighting theorem
`UniqueGames.KhotODonnell.exists_bundledGraph_of_diagFree`, whose two-sided additive-error transfer
is provided through `UniqueGames.KhotODonnell.Unweighting.Blowup`.

These results are proved in a separate module because `UniqueGames.KhotODonnell` imports this
file. `BundledGraph`, `BundledGraph.cutFraction` and `MaxCutGainStatement` are defined here so
that other modules, including `Hardness.IndependentSet`, can refer to them without an import
cycle.
-/

end UniqueGames.DKKMS
