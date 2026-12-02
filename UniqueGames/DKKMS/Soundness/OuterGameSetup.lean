import UniqueGames.DKKMS.AgreementTest.AgrOn
import UniqueGames.DKKMS.ListDecoding.PrivateEvents
import UniqueGames.DKKMS.Reduction.UnfoldedGame
import UniqueGames.DKKMS.Soundness.Players
import UniqueGames.DKKMS.AgreementTest.WindowGrassmann
import UniqueGames.DKKMS.Soundness.LemAux
import UniqueGames.DKKMS.Reduction.Covering
import UniqueGames.DKKMS.AgreementTest.Hypothesis
import UniqueGames.DKKMS.TestSide.TrivialMeet
import UniqueGames.DKKMS.TestSide.Assembly
import UniqueGames.DKKMS.ListDecoding.FlagSampling
import UniqueGames.DKKMS.Statements
import UniqueGames.DKKMS.Soundness.Regime
import Games.Rao.Theorem4
import Mathlib.Algebra.Order.Chebyshev

/-!
# DKKMS Section 5.2: soundness

> **Lemma (Soundness).**  Assume the main hypothesis (Section 3.3).  For every `δ > 0` there
> exists large enough `ℓ ≪ k`, such that given an assignment `Ã, B` for `G_folded` that satisfies a
> `δ` fraction of the constraints, there is an assignment for the `3`-Lin instance `(X, Eq)` that
> satisfies more than an `s*` fraction of the equations.

This is the soundness lemma of Section 5.2 of Dinur, Khot, Kindler, Minzer and Safra (DKKMS),
*Towards a Proof of the 2-to-1 Games Conjecture?*; the main hypothesis is `MainHypothesis`.  The
paper's proof extracts, from `Ã, B`, a strategy for the two players in an **outer PCP game** and
contradicts that game's soundness (Lemma (Soundness of outer PCP), from Khot, Minzer and Safra
(KMS), Section 3.4).  This file and its continuations `UniqueGames.DKKMS.Soundness.OuterBlockGame`
and `UniqueGames.DKKMS.Soundness.LemS` lay out that argument:

* the outer PCP game itself (`outerExp`, `outerAccepts`, `outerValue`) and its soundness;
* `lem_aux`, the linear-algebra estimate of Section 5.2 that `dim(W ∩ X_V) = |V| - r` with high
  probability;
* `eq1` and `claim_high_agr`, which convert the fraction `p(U)` of constraints satisfied above a
  tuple into agreement `agr(F_U)` of the induced table;
* `lem_s`, the soundness lemma itself.

## The structure of the argument

The mathematical core of `claim_high_agr` is the two-step estimate

```
E_{L'}[q(L')]  ≥  E_{L'}[p(L')²]  ≥  (E_{L'}[p(L')])²
```

whose first step is the pointwise inequality `q(L') ≥ p(L')²` ("whenever `L₁` and `L₂` both agree
with `F'[L']` they agree with each other") and whose second is Cauchy–Schwarz.  Those are
`pAt_sq_le_qAt` and `sq_avgOn_le_avgOn_sq`, and `sq_pAvg_le_qAvg` combines them.

`eq1` uses `Covering.statDist_coveringDist_le` (the covering lemma of DKKMS Section 4.4, KMS
Lemma 4.6): the paper's randomized second table is dominated by the best local answer
(`Soundness.exists_max_pAt`), `pOfTuple_le_wexp_coveringDist` turns `p(U)` into an
`𝓛'`-expectation, `abs_wexp_sub_wexp_le` moves it to `𝓛`, and `wexp_uniformVarDist` identifies
that with `eq1`'s right-hand side.  `claim_high_agr` then follows using `agrOn_eq_avgOn_qAt` (the
identification of `E_{L'}[q(L')]` with `agr(F_U)`, definitional once `agr` is read on the
zoom-out) and `sq_sub_le_sq_of_sub_le` (the squaring step).

`lem_aux` is proved from `lem_aux_uncond` in `UniqueGames.DKKMS.Soundness.LemAux`, which has
the better constant `2^r·β`.
The paper's proof of the soundness lemma bounds the probability of three events,
`Pr[E₁ ∧ E₂ ∧ E₃] ≥ δα(ℓ)/4`; item 1 of that bound is `event_one`, via
`unfoldedValue_eq_avgOn_pOfTuple` (the identification of the paper's `E_U[p(U)]` with the value of
`G_unfolded`) and `card_filter_le_of_le_avgOn` (the averaging argument).

`lem_s` is assembled from three named inputs:

* `event_one_eighteen` — item 1 of the event bound, with its constant made explicit;
* `lemS_strategies` — items 2–5, i.e. the two covering events, the `Q`-list event and the players'
  strategies: items 2 and 3 are `event_two` and `event_three`, item 4 is `event_two_and_three`
  and `avgOn_event_one_two_three`, and item 5 is `lemS_goodEvent`, which composes everything the
  paper does after fixing a maximal pair — player 2's answer, the selection bound, the `2^{-i}`
  agreement event and the derandomization (`UniqueGames.DKKMS.Soundness.Players` and the modules
  it imports);
* `outer_soundness_bundled` — item 6, KMS Section 3.4, in the only form the assembly can use
  (constant quantified before the instance).

What the assembly contributes is the parameter regime and the contradiction: `β := T/k` with `T`
fixed before `k` (`UniqueGames.DKKMS.Soundness.Regime`) is simultaneously small enough for
the covering property and for item 1's error allowance, while `β·k = T` makes the outer bound
`exp(-cβk/exp q)` fall below the players' `k`-independent success probability.  The paper's
`β = log log k / k` is not needed; a constant `βk` suffices.

## How the statements are read

Several natural formal readings of the paper's statements are false or vacuous; each choice is
explained at the declaration.

* `outer_soundness` assumes `s < 1`: at `s = 1` the hypothesis is vacuous while the conclusion
  `outerValue ≤ exp(-βk/exp q) < 1` fails on any satisfiable instance.
* In `claim_high_agr` the `∃ C` comes before the binders for `β`, `k`, `ℓ`; otherwise a large `C`
  drives the left-hand side below `0 ≤ agrOn`.  It also assumes `0 ≤ β ≤ 1`, without which
  `p(U)` can exceed `1` and the statement is false.
* In `lem_s` the instance ranges over `BundledThreeLin`, quantified after `k`: on a fixed finite
  equation type, `∃ k₀, ∀ k ≥ k₀, … (legitTuples inst k).Nonempty → …` is discharged by
  `k₀ := |E| + 1`.
* In `eq1` the window and the fibre are fixed to `Gr(X_U,ℓ-1)` and `Zoom[L',X_U]`; as
  unconstrained existentials they could be taken empty.  `eq1` also assumes `2 ≤ ℓ` and `ℓ ≤ k`.
* `lem_aux` needs no adjustment beyond `0 ≤ β ≤ 1`: at `β = 0` both sides are `1`, and for large
  `β` the bound is negative and the claim trivial; `r` is pinned by the codimension hypothesis.

## A reformulation of the soundness lemma

`lem_s` is stated for the *unfolded* value of a pair `(A, B)` whose `A`-side tables are
`(H_U,h_U)`-**invariant**, rather than for `G_folded` directly (`G_folded` is `foldedGame` in
`UniqueGames.DKKMS.Reduction.FoldedGame`, and `foldedValue_bridge` in
`UniqueGames.DKKMS.Soundness.FoldedBridge` converts an assignment of it into such a pair).

That is how the paper's proof begins ("Let `A` be the unfolding of `Ã`, and from now on we
consider the assignment `A, B` for `G_unfolded` … it is clear by unpacking the definitions that
the table `F_U[·]` is invariant under `(H_U, h_U)`").  Invariance is a property of the given
assignment, derived from folding: without it the statement is *false*, since `G_unfolded` ignores
the equations entirely (`value_globalStrategy_eq_one`).
-/

noncomputable section

namespace UniqueGames.DKKMS

open ConstantRegime Grassmann.Pseudorandom

open scoped BigOperators
open Boolean Grassmann
open Games

/-! ## Two averaging lemmas -/

/-- A constant factors out of a uniform average on the right. -/
theorem avgOn_mul_right {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℝ) (c : ℝ) :
    Probability.avgOn s (fun x => f x * c) = Probability.avgOn s f * c := by
  classical
  rw [avgOn_eq_sum_inv, avgOn_eq_sum_inv, Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ => by ring


/-- **The averaging argument of the soundness lemma.**  If a function bounded by `1` has average
at least `δ` on a finite set, then at least a `δ/2` fraction of the set has value at least `δ/2`.

> By an averaging argument, for at least a `δ/2` fraction of the tuples `U`, we have
> `p(U) ≥ δ/2`.

The proof splits the sum at the threshold: the points above it contribute at most `1` each, the
points below it strictly less than `δ/2` each.  `0 ≤ δ` is needed to discard the points below the
threshold that are outside the set. -/
theorem card_filter_le_of_le_avgOn {α : Type*} [DecidableEq α] {s : Finset α} {f : α → ℝ}
    {δ : ℝ} (hδ : 0 ≤ δ) (hf1 : ∀ x ∈ s, f x ≤ 1) (hδs : δ ≤ Probability.avgOn s f) :
    δ / 2 * (s.card : ℝ) ≤ ((s.filter fun x => δ / 2 ≤ f x).card : ℝ) := by
  classical
  by_cases hcard : s.card = 0
  · rw [hcard]
    simp
  have hpos : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hcard
  have hsum : δ * (s.card : ℝ) ≤ ∑ x ∈ s, f x := by
    have hrw : Probability.avgOn s f = (∑ x ∈ s, f x) / (s.card : ℝ) := by
      unfold Probability.avgOn
      rw [dite_eq_right hcard]
    rw [hrw] at hδs
    exact (le_div_iff₀ hpos).1 hδs
  have hhigh : ∑ x ∈ s.filter (fun x => δ / 2 ≤ f x), f x
      ≤ ((s.filter fun x => δ / 2 ≤ f x).card : ℝ) := by
    calc ∑ x ∈ s.filter (fun x => δ / 2 ≤ f x), f x
        ≤ ∑ _x ∈ s.filter (fun x => δ / 2 ≤ f x), (1 : ℝ) :=
          Finset.sum_le_sum fun x hx => hf1 x (Finset.mem_filter.1 hx).1
      _ = ((s.filter fun x => δ / 2 ≤ f x).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hlow : ∑ x ∈ s.filter (fun x => ¬ δ / 2 ≤ f x), f x ≤ δ * (s.card : ℝ) / 2 := by
    calc ∑ x ∈ s.filter (fun x => ¬ δ / 2 ≤ f x), f x
        ≤ ∑ _x ∈ s.filter (fun x => ¬ δ / 2 ≤ f x), δ / 2 :=
          Finset.sum_le_sum fun x hx => le_of_lt (not_le.1 (Finset.mem_filter.1 hx).2)
      _ = ((s.filter fun x => ¬ δ / 2 ≤ f x).card : ℝ) * (δ / 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (s.card : ℝ) * (δ / 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (by linarith)
          exact_mod_cast Finset.card_filter_le _ _
      _ = δ * (s.card : ℝ) / 2 := by ring
  have hsplit := Finset.sum_filter_add_sum_filter_not s (fun x => δ / 2 ≤ f x) f
  have hgoal : δ / 2 * (s.card : ℝ) = δ * (s.card : ℝ) / 2 := by ring
  rw [hgoal]
  linarith

namespace Soundness
open Grassmann

universe u

variable {V : Type u} [AddCommGroup V] [Module F2 V] [Finite V] {ell : ℕ}

variable [Module.Finite F2 V]


/-! ## The `Q`-list event on a window

Step 3 of the proof of the soundness lemma applies `qList_nonempty_and_small` to `F_U`, the table
`A U` seen on `Gr(X_U, ℓ)`.  `A U` is an assignment on the *ambient* space, so `F_U` is
`windowRestrict (A U) X_U`, and the hypothesis `agr(F_U) ≥ δ²/8` that `event_one_eighteen`
supplies is stated as `agrOn`.  `agr_windowRestrict` converts between them.
-/

/-- Push a pair on the subtype window `↥X` into the ambient space. -/
def windowPairPush (X : Submodule F2 V) (p : Pair ↥X) : Pair V where
  W := p.W.map X.subtype
  g := p.g.comp (Submodule.equivSubtypeMap X p.W).symm.toLinearMap

/-- Pull an ambient side condition lying in `X` back to the subtype window `↥X`. -/
def windowSideCondition (X : Submodule F2 V) (sc : SideCondition V) (hHX : sc.H ≤ X) :
    SideCondition ↥X where
  H := Submodule.comap X.subtype sc.H
  h := sc.h.comp (Submodule.comapSubtypeEquivOfLe hHX).toLinearMap

omit [Finite V] [Module.Finite F2 V] in
/-- Pulling a side condition into a containing window preserves its dimension. -/
theorem finrank_windowSideCondition (X : Submodule F2 V) (sc : SideCondition V)
    (hHX : sc.H ≤ X) :
    Module.finrank F2 (windowSideCondition X sc hHX).H = Module.finrank F2 sc.H := by
  exact LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hHX)

omit [Finite V] [Module.Finite F2 V] in
@[simp] theorem windowPairPush_W (X : Submodule F2 V) (p : Pair ↥X) :
    (windowPairPush X p).W = p.W.map X.subtype := rfl

omit [Finite V] [Module.Finite F2 V] in
/-- A pushed window pair still lies inside its ambient window. -/
theorem windowPairPush_le (X : Submodule F2 V) (p : Pair ↥X) :
    (windowPairPush X p).W ≤ X := by
  intro x hx
  obtain ⟨y, _, rfl⟩ := hx
  exact y.2

omit [Finite V] [Module.Finite F2 V] in
/-- Pushing a pair along the injective window subtype preserves its dimension. -/
theorem finrank_windowPairPush (X : Submodule F2 V) (p : Pair ↥X) :
    Module.finrank F2 (windowPairPush X p).W = Module.finrank F2 p.W := by
  exact (LinearEquiv.finrank_eq (Submodule.equivSubtypeMap X p.W)).symm

omit [Finite V] [Module.Finite F2 V] in
/-- Ambient containment in a pushed pair is exactly containment after pulling back to the
window. -/
theorem le_windowPairPush_iff {X Q : Submodule F2 V} (hQX : Q ≤ X) (p : Pair ↥X) :
    Q ≤ (windowPairPush X p).W ↔ Submodule.comap X.subtype Q ≤ p.W := by
  constructor
  · intro h x hx
    have hxmap : X.subtype x ∈ (windowPairPush X p).W := h hx
    obtain ⟨y, hy, hxy⟩ := hxmap
    have : y = x := X.injective_subtype hxy
    exact this ▸ hy
  · intro h
    have hmapQ : Submodule.map X.subtype (Submodule.comap X.subtype Q) = Q := by
      rw [Submodule.map_comap_eq_of_le]
      rw [Submodule.range_subtype]
      exact hQX
    rw [windowPairPush_W, ← hmapQ]
    exact Submodule.map_mono h

omit [Finite V] [Module.Finite F2 V] in
/-- Respecting a pulled side condition is exactly respecting the ambient side condition after
pushing the pair out of the window. -/
theorem respects_windowPairPush_iff (X : Submodule F2 V) (sc : SideCondition V)
    (hHX : sc.H ≤ X) (p : Pair ↥X)
    (hle : (windowSideCondition X sc hHX).H ≤ p.W) :
    (windowSideCondition X sc hHX).Respects hle p.g ↔
      sc.Respects ((le_windowPairPush_iff hHX p).2
        (show Submodule.comap X.subtype sc.H ≤ p.W from hle)) (windowPairPush X p).g := by
  rw [SideCondition.respects_iff, SideCondition.respects_iff]
  constructor
  · intro h x
    let xX : (windowSideCondition X sc hHX).H :=
      ⟨⟨x, hHX x.2⟩, x.2⟩
    have hx := h xX
    change p.g _ = sc.h x at hx
    change p.g ((Submodule.equivSubtypeMap X p.W).symm _) = sc.h x
    have hpre : (Submodule.equivSubtypeMap X p.W).symm
          ⟨(x : V), ((le_windowPairPush_iff hHX p).2
            (show Submodule.comap X.subtype sc.H ≤ p.W from hle)) x.2⟩ =
        ⟨⟨x, hHX x.2⟩, hle xX.2⟩ := by
      apply Subtype.ext
      rfl
    exact (congrArg p.g hpre).trans hx
  · intro h x
    let xH : sc.H := ⟨x, x.2⟩
    have hx := h xH
    change p.g ((Submodule.equivSubtypeMap X p.W).symm _) = sc.h xH at hx
    change p.g _ = sc.h xH
    have hpre : (Submodule.equivSubtypeMap X p.W).symm
          ⟨(x : X), ((le_windowPairPush_iff hHX p).2
            (show Submodule.comap X.subtype sc.H ≤ p.W from hle)) x.2⟩ =
        ⟨x, hle x.2⟩ := by
      apply Subtype.ext
      rfl
    exact (congrArg p.g hpre).symm.trans hx

/-- Pull an ambient pair lying in `X` back to a pair on the subtype window `↥X`. -/
def windowPairPull (X : Submodule F2 V) (p : Pair V) (hpX : p.W ≤ X) : Pair ↥X where
  W := Submodule.comap X.subtype p.W
  g := p.g.comp (Submodule.comapSubtypeEquivOfLe hpX).toLinearMap

omit [Finite V] [Module.Finite F2 V] in
/-- Two pairs are equal when their spaces agree and their functions agree after transporting
membership along that equality. -/
theorem Pair.ext_of_W_eq (p q : Pair V) (hW : p.W = q.W)
    (hg : ∀ x : p.W, p.g x = q.g ⟨x, hW ▸ x.property⟩) : p = q := by
  cases p with
  | mk W g =>
      cases q with
      | mk W' g' =>
          dsimp at hW hg
          subst W'
          congr
          ext x
          simpa using hg x

omit [Finite V] [Module.Finite F2 V] in
/-- A window extension of a pulled pair pushes to an ambient extension of the original pair. -/
theorem Extends.windowPairPush {X : Submodule F2 V} {p : Pair V} (hpX : p.W ≤ X)
    {p' : Pair ↥X} (hext : Extends (windowPairPull X p hpX) p') :
    Extends p (windowPairPush X p') := by
  obtain ⟨hle, hg⟩ := hext
  let sc : SideCondition V := ⟨p.W, p.g⟩
  have hresp : (windowSideCondition X sc hpX).Respects hle p'.g := by
    exact hg
  refine ⟨(le_windowPairPush_iff hpX p').2 hle, ?_⟩
  exact (respects_windowPairPush_iff X sc hpX p' hle).1 hresp

omit [Finite V] [Module.Finite F2 V] in
/-- Pulling an ambient pair into a containing window and pushing it back is exact. -/
theorem windowPairPush_windowPairPull (X : Submodule F2 V) (p : Pair V) (hpX : p.W ≤ X) :
    windowPairPush X (windowPairPull X p hpX) = p := by
  refine Pair.ext_of_W_eq _ _ ?_ ?_
  · change Submodule.map X.subtype (Submodule.comap X.subtype p.W) = p.W
    rw [Submodule.map_comap_eq_of_le]
    simpa only [Submodule.range_subtype] using hpX
  · intro x
    rfl

omit [Finite V] [Module.Finite F2 V] in
/-- Restricting an invariant assignment to a window containing the side-condition space preserves
invariance under the pulled side condition. -/
theorem isInvariant_windowRestrict (F : Assignment ell V) (X : Submodule F2 V)
    (sc : SideCondition V) (hHX : sc.H ≤ X) (hinv : IsInvariant F sc) :
    IsInvariant (windowRestrict F X) (windowSideCondition X sc hHX) := by
  classical
  intro L hdisj
  let LA : GrVertex ell V := windowPush X L
  have hdisjA : (LA : Submodule F2 V) ⊓ sc.H = ⊥ := by
    rw [eq_bot_iff] at hdisj ⊢
    intro x hx
    obtain ⟨y, hyL, hyx⟩ := hx.1
    have hyH : y ∈ (windowSideCondition X sc hHX).H := by
      change X.subtype y ∈ sc.H
      rw [hyx]
      exact hx.2
    have hy0 := hdisj ⟨hyL, hyH⟩
    rw [show x = X.subtype y from hyx.symm, hy0]
    rfl
  obtain ⟨fA, hfAH, hfA⟩ := hinv LA hdisjA
  have hHXrange : sc.H ≤ X.subtype.range := by
    rw [Submodule.range_subtype]
    exact hHX
  have hmapSup : Submodule.map X.subtype
        ((L : Submodule F2 ↥X) ⊔ (windowSideCondition X sc hHX).H) =
      (LA : Submodule F2 V) ⊔ sc.H := by
    rw [Submodule.map_sup]
    have hmapL : Submodule.map X.subtype (L : Submodule F2 ↥X) =
        (LA : Submodule F2 V) := rfl
    have hmapH : Submodule.map X.subtype (Submodule.comap X.subtype sc.H) = sc.H := by
      rw [Submodule.map_comap_eq_of_le hHXrange]
    rw [show (windowSideCondition X sc hHX).H =
      Submodule.comap X.subtype sc.H from rfl, hmapL, hmapH]
  let emb : ↥((L : Submodule F2 ↥X) ⊔ (windowSideCondition X sc hHX).H) →ₗ[F2]
      ↥((LA : Submodule F2 V) ⊔ sc.H) :=
    { toFun := fun x => ⟨X.subtype x, by
        rw [← hmapSup]
        exact Submodule.mem_map_of_mem x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨fA.comp emb, ?_, ?_⟩
  · ext x
    have hx := congrArg (fun g : LocalFun sc.H => g
      ((Submodule.comapSubtypeEquivOfLe hHX) x)) hfAH
    exact hx
  · intro L' hL'
    have hmapSup' : Submodule.map X.subtype
          ((L' : Submodule F2 ↥X) ⊔ (windowSideCondition X sc hHX).H) =
        ((windowPush X L').1 : Submodule F2 V) ⊔ sc.H := by
      rw [Submodule.map_sup]
      have hmapL' : Submodule.map X.subtype (L' : Submodule F2 ↥X) =
          ((windowPush X L').1 : Submodule F2 V) := rfl
      have hmapH : Submodule.map X.subtype (Submodule.comap X.subtype sc.H) = sc.H := by
        rw [Submodule.map_comap_eq_of_le hHXrange]
      rw [show (windowSideCondition X sc hHX).H =
        Submodule.comap X.subtype sc.H from rfl, hmapL', hmapH]
    have hclass : ((windowPush X L').1 : Submodule F2 V) ⊔ sc.H =
        (LA : Submodule F2 V) ⊔ sc.H := by
      rw [← hmapSup', ← hmapSup, hL']
    have hvalue := hfA (windowPush X L').1 hclass
    rw [windowRestrict]
    rw [hvalue]
    ext x
    rfl

omit [Finite V] [Module.Finite F2 V] in
/-- Ambient genericity of a conditioning space and side condition remains genericity after both
are pulled into a window. -/
theorem inf_windowSideCondition_eq_bot {X Q : Submodule F2 V} (sc : SideCondition V)
    (hHX : sc.H ≤ X) (hQH : Q ⊓ sc.H = ⊥) :
    Submodule.comap X.subtype Q ⊓ (windowSideCondition X sc hHX).H = ⊥ := by
  change Submodule.comap X.subtype Q ⊓ Submodule.comap X.subtype sc.H = ⊥
  rw [← Submodule.comap_inf, hQH]
  simp

/-- The test-side lemma of DKKMS Section 3.5 (`maximal_respects_sideCondition`), instantiated on
a window table and returned as the side-condition conclusion for the pushed ambient pair. -/
theorem maximal_windowPairPush_respects_sideCondition :
    ∀ (q r : ℕ) (τr : ℝ), 0 < τr → τr ≤ 1 → ∃ ℓ₀ : ℕ, ∀ ell ≥ ℓ₀, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∀ (V : Type) [AddCommGroup V] [Module F2 V] [Finite V] [Module.Finite F2 V],
        ∀ X : Submodule F2 V, Module.finrank F2 X = n →
        ∀ τ : ℕ → ℝ, τ r = τr → (∀ i < r, τ i = 10 ^ (-9 : ℤ) * τ (i + 1) ^ 12) →
          ∀ (F : Assignment ell V) (sc : SideCondition V) (_hHX : sc.H ≤ X),
            IsInvariant F sc → Module.finrank F2 sc.H + 2 * ell ≤ n →
            ∀ Q : Submodule F2 V, Module.finrank F2 Q = q → Q ≤ X → Q ⊓ sc.H = ⊥ →
              ∀ p : Pair ↥X,
                p ∈ QList (windowRestrict F X) τ (Submodule.comap X.subtype Q) →
                submoduleCodim p.W ≤ r →
                ∃ hle : sc.H ≤ (windowPairPush X p).W,
                  sc.Respects hle (windowPairPush X p).g := by
  intro q r τr hτr hτr1
  obtain ⟨ℓ₀, hℓ₀⟩ := maximal_respects_sideCondition q r τr hτr hτr1
  refine ⟨ℓ₀, ?_⟩
  intro ell hell
  obtain ⟨n₀, hn₀⟩ := hℓ₀ ell hell
  refine ⟨n₀, ?_⟩
  intro n hn V _ _ _ _ X hX τ hτr' hrec F sc hHX hinv hdim Q hQ hQX hQH p hp hcod
  have hXrank : Module.finrank F2 ↥X = n := by
    simpa using hX
  have hscdim : Module.finrank F2 (windowSideCondition X sc hHX).H + 2 * ell ≤ n := by
    rw [finrank_windowSideCondition]
    exact hdim
  have hQrank : Module.finrank F2 (Submodule.comap X.subtype Q) = q := by
    rw [(Submodule.comapSubtypeEquivOfLe hQX).finrank_eq]
    exact hQ
  have hinvX := isInvariant_windowRestrict F X sc hHX hinv
  have hQHX := inf_windowSideCondition_eq_bot sc hHX hQH
  obtain ⟨hle, hresp⟩ := hn₀ n hn ↥X hXrank τ hτr' hrec
    (windowRestrict F X) (windowSideCondition X sc hHX) hinvX hscdim
    (Submodule.comap X.subtype Q) hQrank hQHX p hp hcod
  let hleA : sc.H ≤ (windowPairPush X p).W :=
    (le_windowPairPush_iff hHX p).2
      (show Submodule.comap X.subtype sc.H ≤ p.W from hle)
  refine ⟨hleA, ?_⟩
  exact (respects_windowPairPush_iff X sc hHX p hle).1 hresp

omit [Finite V] [Module.Finite F2 V] in
/-- The agreement indicator is unchanged when both its space and pair are pushed out of a
window. -/
theorem agreesWith_windowPairPush (F : Assignment ell V) (X : Submodule F2 V)
    (p : Pair ↥X) (K : GrVertex ell ↥X) :
    agreesWith (windowRestrict F X) p K =
      agreesWith F (windowPairPush X p) (windowPush X K).1 := by
  classical
  have hiff : ((K : Submodule F2 ↥X) ≤ p.W) ↔
      ((windowPush X K).1 : Submodule F2 V) ≤ (windowPairPush X p).W := by
    exact (Submodule.map_le_map_iff_of_injective X.injective_subtype _ _).symm
  rw [agreesWith, agreesWith]
  by_cases hK : (K : Submodule F2 ↥X) ≤ p.W
  · have hK' := hiff.1 hK
    rw [dite_eq_left hK, dite_eq_left hK']
    have heq : windowRestrict F X K = resLE hK p.g ↔
        F (windowPush X K).1 = resLE hK' (windowPairPush X p).g := by
      constructor
      · intro h
        ext y
        obtain ⟨x, rfl⟩ :=
          (Submodule.equivSubtypeMap X (K : Submodule F2 ↥X)).surjective y
        have hx := congrArg (fun g : VertexFun K => g x) h
        change F (windowPush X K).1
            (Submodule.equivSubtypeMap X (K : Submodule F2 ↥X) x) = _
        rw [← windowRestrict_apply F X K x, hx]
        rfl
      · intro h
        ext x
        have hx := congrArg (fun g : VertexFun (windowPush X K).1 =>
          g (Submodule.equivSubtypeMap X (K : Submodule F2 ↥X) x)) h
        change windowRestrict F X K x = _
        rw [windowRestrict_apply]
        exact hx
    by_cases h : windowRestrict F X K = resLE hK p.g
    · rw [ite_eq_left h, ite_eq_left (heq.1 h)]
    · rw [ite_eq_right h, ite_eq_right fun h' => h (heq.2 h')]
  · have hK' : ¬((windowPush X K).1 : Submodule F2 V) ≤ (windowPairPush X p).W :=
      fun h => hK (hiff.2 h)
    rw [dite_eq_right hK, dite_eq_right hK']

/-- The zoom supporting a window pair is exactly the ambient zoom supporting its pushed pair. -/
def windowPairZoomEquiv (X : Submodule F2 V) {q : ℕ} (Q : GrVertex q ↥X)
    (p : Pair ↥X) :
    {K : GrVertex ell ↥X // K ∈ zoom ell (Q : Submodule F2 ↥X) p.W} ≃
      {L : GrVertex ell V // L ∈ zoom ell
        ((windowPush X Q).1 : Submodule F2 V) (windowPairPush X p).W} where
  toFun K := ⟨(windowPush X K.1).1, mem_zoom.2 ⟨
    Submodule.map_mono (mem_zoom.1 K.2).1,
    Submodule.map_mono (mem_zoom.1 K.2).2⟩⟩
  invFun L := by
    have hLX : (L.1 : Submodule F2 V) ≤ X :=
      (mem_zoom.1 L.2).2.trans (windowPairPush_le X p)
    let K := windowPull X ⟨L.1, bot_le, hLX⟩
    refine ⟨K, mem_zoom.2 ⟨?_, ?_⟩⟩
    · change (Q : Submodule F2 ↥X) ≤ Submodule.comap X.subtype (L.1 : Submodule F2 V)
      rw [← Submodule.comap_map_eq_of_injective X.injective_subtype
        (Q : Submodule F2 ↥X)]
      exact Submodule.comap_mono (mem_zoom.1 L.2).1
    · change Submodule.comap X.subtype (L.1 : Submodule F2 V) ≤ p.W
      rw [← Submodule.comap_map_eq_of_injective X.injective_subtype p.W]
      exact Submodule.comap_mono (mem_zoom.1 L.2).2
  left_inv K := by
    apply Subtype.ext
    exact (windowGrEquiv X).left_inv K.1
  right_inv L := by
    apply Subtype.ext
    exact congrArg (fun z : ZoomType ell (⊥ : Submodule F2 V) X => z.1)
      ((windowGrEquiv X).right_inv
        ⟨L.1, bot_le, (mem_zoom.1 L.2).2.trans (windowPairPush_le X p)⟩)

omit [Module.Finite F2 V] in
/-- Occurrence density is invariant under pushing a pair and its conditioning subspace out of a
window. -/
theorem agrWith_windowPairPush (F : Assignment ell V) (X : Submodule F2 V)
    {q : ℕ} (Q : GrVertex q ↥X) (p : Pair ↥X) :
    agrWith (windowRestrict F X) (Q : Submodule F2 ↥X) p =
      agrWith F ((windowPush X Q).1 : Submodule F2 V) (windowPairPush X p) := by
  rw [agrWith, agrWith]
  exact avgOn_eq_avgOn_of_equiv (windowPairZoomEquiv X Q p)
    (agreesWith (windowRestrict F X) p) (agreesWith F (windowPairPush X p))
    fun K => agreesWith_windowPairPush F X p K.1

omit [Module.Finite F2 V] in
/-- Ambient form of `agrWith_windowPairPush`, with the conditioning space pulled back by
`comap`. -/
theorem agrWith_windowPairPush_comap (F : Assignment ell V) {X : Submodule F2 V}
    {q : ℕ} (Q : GrVertex q V) (hQX : (Q : Submodule F2 V) ≤ X) (p : Pair ↥X) :
    agrWith (windowRestrict F X) (Submodule.comap X.subtype (Q : Submodule F2 V)) p =
      agrWith F (Q : Submodule F2 V) (windowPairPush X p) := by
  let QX : GrVertex q ↥X := windowPull X ⟨Q, bot_le, hQX⟩
  have hpush : (windowPush X QX).1 = Q := by
    exact congrArg (fun z : ZoomType q (⊥ : Submodule F2 V) X => z.1)
      ((windowGrEquiv X).right_inv ⟨Q, bot_le, hQX⟩)
  have hmain := agrWith_windowPairPush F X QX p
  have hQXcoe : (QX : Submodule F2 ↥X) =
      Submodule.comap X.subtype (Q : Submodule F2 V) := rfl
  rw [← hQXcoe, hmain, hpush]

omit [Module.Finite F2 V] in
/-- Pulling a pair lying in the window preserves its occurrence density relative to a conditioning
space contained in that window. -/
theorem agrWith_windowPairPull (F : Assignment ell V) {X : Submodule F2 V}
    {q : ℕ} (Q : GrVertex q V) (hQX : (Q : Submodule F2 V) ≤ X) (p : Pair V)
    (hpX : p.W ≤ X) :
    agrWith (windowRestrict F X) (Submodule.comap X.subtype (Q : Submodule F2 V))
        (windowPairPull X p hpX) = agrWith F (Q : Submodule F2 V) p := by
  rw [agrWith_windowPairPush_comap F Q hQX]
  rw [windowPairPush_windowPairPull]

omit [Finite V] in
/-- The codimension of a window pair gives the ambient dimension equation for its push. -/
theorem finrank_windowPairPush_add_codim (X : Submodule F2 V) (p : Pair ↥X) :
    Module.finrank F2 (windowPairPush X p).W + submoduleCodim p.W =
      Module.finrank F2 X := by
  rw [finrank_windowPairPush]
  dsimp only [submoduleCodim]
  have hle : Module.finrank F2 p.W ≤ Module.finrank F2 ↥X := Submodule.finrank_le p.W
  omega

omit [Finite V] in
/-- The codimension of a pulled ambient pair is its codimension inside the containing window. -/
theorem finrank_add_submoduleCodim_windowPairPull (X : Submodule F2 V) (p : Pair V)
    (hpX : p.W ≤ X) :
    Module.finrank F2 p.W + submoduleCodim (windowPairPull X p hpX).W =
      Module.finrank F2 X := by
  dsimp only [submoduleCodim, windowPairPull]
  rw [finrank_comap_subtype hpX]
  have hle := Submodule.finrank_mono hpX
  omega

omit [Module.Finite F2 V] in
/-- A positive-threshold occurring pair must contain its conditioning subspace. -/
theorem le_of_occursQ_of_pos {F : Assignment ell V} {τ : ℕ → ℝ}
    {Q : Submodule F2 V} {p : Pair V} (hpos : 0 < τ (submoduleCodim p.W))
    (hocc : OccursQ F τ Q p) : Q ≤ p.W := by
  by_contra hQp
  have hempty : zoom ell Q p.W = ∅ := by
    exact Finset.eq_empty_of_forall_notMem fun L hL =>
      hQp ((mem_zoom.1 hL).1.trans (mem_zoom.1 hL).2)
  have hzero : agrWith F Q p = 0 := by
    rw [agrWith, hempty, Probability.avgOn, dite_eq_left (by simp)]
  rw [OccursQ, hzero] at hocc
  linarith

omit [Module.Finite F2 V] in
/-- Window occurrence supplies the same threshold for the pushed ambient pair. -/
theorem threshold_le_agrWith_windowPairPush_of_occurs (F : Assignment ell V)
    {X : Submodule F2 V} {q : ℕ} (Q : GrVertex q V)
    (hQX : (Q : Submodule F2 V) ≤ X) (τ : ℕ → ℝ) (p : Pair ↥X)
    (hocc : OccursQ (windowRestrict F X) τ
      (Submodule.comap X.subtype (Q : Submodule F2 V)) p) :
    τ (submoduleCodim p.W) ≤ agrWith F (Q : Submodule F2 V) (windowPairPush X p) := by
  rw [← agrWith_windowPairPush_comap F Q hQX p]
  exact hocc

omit [Module.Finite F2 V] in
/-- A positive-threshold window occurrence also gives ambient containment in the pushed pair. -/
theorem le_windowPairPush_of_occurs (F : Assignment ell V) {X : Submodule F2 V}
    {q : ℕ} (Q : GrVertex q V) (hQX : (Q : Submodule F2 V) ≤ X)
    (τ : ℕ → ℝ) (p : Pair ↥X) (hpos : 0 < τ (submoduleCodim p.W))
    (hocc : OccursQ (windowRestrict F X) τ
      (Submodule.comap X.subtype (Q : Submodule F2 V)) p) :
    (Q : Submodule F2 V) ≤ (windowPairPush X p).W := by
  rw [le_windowPairPush_iff hQX]
  exact le_of_occursQ_of_pos hpos hocc

/-- The event "`Q` has a `Q`-list member of codimension at most `r`", for the window table, with
`Q` given as an *ambient* subspace.  Pulling back by `comap` needs no containment proof, which is
what lets this be a plain predicate on `GrVertex q V` and hence usable as an integrand against the
game's own `Q`-distribution. -/
def QListNonemptyAmb {V : Type u} [AddCommGroup V] [Module F2 V] [Finite V] [Module.Finite F2 V]
    {ell r q : ℕ} (F : Assignment ell V) (W : Submodule F2 V) (τ : ℕ → ℝ)
    (Q : GrVertex q V) : Prop :=
  ∃ p ∈ QList (windowRestrict F W) τ (Submodule.comap W.subtype (Q : Submodule F2 V)),
    submoduleCodim p.W ≤ r

/-- On a subspace of the window, the ambient form is the window form: `comap` undoes `map`. -/
theorem qListNonemptyAmb_push {V : Type u} [AddCommGroup V] [Module F2 V] [Finite V]
    [Module.Finite F2 V] {ell r q : ℕ} (F : Assignment ell V) (W : Submodule F2 V) (τ : ℕ → ℝ)
    (Q : GrVertex q ↥W) :
    QListNonemptyAmb (r := r) F W τ (windowPush W Q).1
      ↔ ∃ p ∈ QList (windowRestrict F W) τ (Q : Submodule F2 ↥W), submoduleCodim p.W ≤ r := by
  rw [QListNonemptyAmb]
  have hround : Submodule.comap W.subtype ((windowPush W Q).1 : Submodule F2 V)
      = (Q : Submodule F2 ↥W) :=
    Submodule.comap_map_eq_of_injective W.injective_subtype _
  rw [hround]

open Boolean Grassmann
open Classical in
/-- **The `Q`-list event, over the ambient zoom.**  The same average as in
`qList_event_of_agrOn`, taken over `Zoom[⊥, W]` instead of over `Gr(↥W, q)`.  This is the shape
the transfer to the game's `Q`-distribution needs, since that distribution lives on ambient
subspaces. -/
theorem avg_window_eq_avgOn_zoom {V : Type u} [AddCommGroup V] [Module F2 V] [Finite V]
    [Module.Finite F2 V] {ell r q : ℕ} (F : Assignment ell V) (W : Submodule F2 V) (τ : ℕ → ℝ) :
    (Probability.avg fun Q : GrVertex q ↥W =>
        if ∃ p ∈ QList (windowRestrict F W) τ (Q : Submodule F2 ↥W), submoduleCodim p.W ≤ r
          then (1 : ℝ) else 0)
      = Probability.avgOn (zoom q (⊥ : Submodule F2 V) W)
          fun Q' => if QListNonemptyAmb (r := r) F W τ Q' then (1 : ℝ) else 0 := by
  classical
  rw [← avg_eq_avgOn_of_equiv (windowGrEquivZoom (ell := q) W)
    (fun Q' => if QListNonemptyAmb (r := r) F W τ Q' then (1 : ℝ) else 0)]
  refine congrArg Probability.avg (funext fun Q => ?_)
  have hcoe : ((windowGrEquivZoom (ell := q) W Q).1 : GrVertex q V) = (windowPush W Q).1 := rfl
  rw [hcoe]
  by_cases h : ∃ p ∈ QList (windowRestrict F W) τ (Q : Submodule F2 ↥W), submoduleCodim p.W ≤ r
  · rw [ite_eq_left h, ite_eq_left ((qListNonemptyAmb_push F W τ Q).2 h)]
  · rw [ite_eq_right h, ite_eq_right fun hc => h ((qListNonemptyAmb_push F W τ Q).1 hc)]

open Boolean Grassmann
open Classical in
/-- **The `Q`-list event, window-relative.**  This is `qList_nonempty_and_small`'s first item with
its hypothesis phrased on the ambient table confined to `W`, which is the form the soundness lemma
has it in.

`n` is the dimension of the *window*, not of the ambient space; in the application `W = X_U` has
dimension `3k`, which is what makes `qList_nonempty_and_small`'s `n₀` a lower bound on `k`. -/
theorem qList_event_of_agrOn (δ : ℝ) (hδ : 0 < δ) :
    ∃ q r : ℕ, ∃ C : ℝ, 0 < C ∧ C ≤ 1 ∧ ∃ α : ℕ → ℝ,
      (∀ ell, 0 < α ell ∧ α ell < 1) ∧ ∃ _e : ℕ → ℕ,
      ∃ ℓ₀ : ℕ, ∀ ell ≥ ℓ₀, ∃ n₀ : ℕ, ∀ n ≥ n₀,
        ∀ (V : Type) [AddCommGroup V] [Module F2 V] [Finite V] [Module.Finite F2 V],
          ∀ W : Submodule F2 V, Module.finrank F2 ↥W = n →
          ∀ τ : ℕ → ℝ, τ r = C → (∀ i < r, τ i = 10 ^ (-9 : ℤ) * τ (i + 1) ^ 12) →
            ∀ F : Assignment ell V, δ ≤ agrOn F W →
              α ell ≤ Probability.avg fun Q : GrVertex q ↥W =>
                if ∃ p ∈ QList (windowRestrict F W) τ (Q : Submodule F2 ↥W),
                    submoduleCodim p.W ≤ r
                  then (1 : ℝ) else 0 := by
  obtain ⟨q, r, C, hC, hC1, α, hα, e, ℓ₀, hmain⟩ := qList_nonempty_and_small δ hδ
  refine ⟨q, r, C, hC, hC1, α, hα, e, ℓ₀, fun ell hell => ?_⟩
  obtain ⟨n₀, hn⟩ := hmain ell hell
  refine ⟨n₀, fun n hn₀ V _ _ _ _ W hW τ hτr hτrec F hagr => ?_⟩
  have : Finite ↥W := Subtype.finite
  refine (hn n hn₀ ↥W hW τ hτr hτrec (windowRestrict F W)).1 ?_
  rwa [Soundness.agr_windowRestrict]

omit [Module.Finite F2 V] in
/-- `agr F` is `agrOn F ⊤`, the agreement read on the whole space. -/
theorem agr_eq_agrOn_top (F : Assignment ell V) :
    agr F = agrOn F (⊤ : Submodule F2 V) :=
  agrT_eq_agrTOn_top F (ell - 1)

/-! ## The two conditional success probabilities

The paper writes, for a fixed `L' ∈ Gr(X_U, ℓ-1)`,

```
p(L') = Pr_{L ⊃ L'}[ F_U[L]|_{L'} = F'_U[L'] ] ,
q(L') = Pr_{L₁,L₂ ⊃ L'}[ F_U[L₁]|_{L'} = F_U[L₂]|_{L'} ] .
```

Here `F'_U[L']` is the (randomized) `B`-side answer, which for the purpose of the inequality is
just *some* linear function `σ` on `L'`; carrying it as a parameter is what makes the argument
usable for any second table.
-/

/-- The `{0,1}`-indicator that `F[L]` restricts to `σ` on `L'`. -/
def agreesAt (F : Assignment ell V) (Lp : Submodule F2 V) (σ : LocalFun Lp)
    (L : GrVertex ell V) : ℝ := by
  classical
  exact if h : Lp ≤ (L : Submodule F2 V) then (if resLE h (F L) = σ then (1 : ℝ) else 0) else 0

omit [Finite V] [Module.Finite F2 V] in
theorem agreesAt_nonneg (F : Assignment ell V) (Lp : Submodule F2 V) (σ : LocalFun Lp)
    (L : GrVertex ell V) : 0 ≤ agreesAt F Lp σ L := by
  classical
  unfold agreesAt
  split
  · split <;> norm_num
  · norm_num

/-- `p(L')`, the success probability of the "two-function" test above `L'`. -/
def pAt (F : Assignment ell V) (Z : Finset (GrVertex ell V)) (Lp : Submodule F2 V)
    (σ : LocalFun Lp) : ℝ :=
  Probability.avgOn Z (agreesAt F Lp σ)

/-- `q(L')`, the success probability of the agreement test above `L'`. -/
def qAt (F : Assignment ell V) (Z : Finset (GrVertex ell V)) (Lp : Submodule F2 V) : ℝ :=
  Probability.avgOn Z fun L₁ => Probability.avgOn Z fun L₂ => agreeOn F Lp L₁ L₂

omit [Finite V] [Module.Finite F2 V] in
/-- **The pointwise step.**  If `L₁` and `L₂` both agree with `σ` on `L'`, they agree with each
other there.  Numerically: the product of the two indicators is below the agreement indicator. -/
theorem mul_agreesAt_le_agreeOn (F : Assignment ell V) {Lp : Submodule F2 V} (σ : LocalFun Lp)
    {L₁ L₂ : GrVertex ell V} (h₁ : Lp ≤ (L₁ : Submodule F2 V))
    (h₂ : Lp ≤ (L₂ : Submodule F2 V)) :
    agreesAt F Lp σ L₁ * agreesAt F Lp σ L₂ ≤ agreeOn F Lp L₁ L₂ := by
  classical
  unfold agreesAt agreeOn
  rw [dite_eq_left h₁, dite_eq_left h₂, dite_eq_left ⟨h₁, h₂⟩]
  by_cases ha : resLE h₁ (F L₁) = σ
  · by_cases hb : resLE h₂ (F L₂) = σ
    · rw [ite_eq_left ha, ite_eq_left hb, ite_eq_left (ha.trans hb.symm)]
      norm_num
    · rw [ite_eq_right hb, mul_zero]
      split <;> norm_num
  · rw [ite_eq_right ha, zero_mul]
    split <;> norm_num

omit [Finite V] [Module.Finite F2 V] in
omit [Finite V] [Module.Finite F2 V] in
/-- **`q(L') ≥ p(L')²`**, the first half of `claim_high_agr`. -/
theorem pAt_sq_le_qAt (F : Assignment ell V) {Z : Finset (GrVertex ell V)}
    {Lp : Submodule F2 V} (σ : LocalFun Lp) (hZ : ∀ L ∈ Z, Lp ≤ (L : Submodule F2 V)) :
    (pAt F Z Lp σ) ^ 2 ≤ qAt F Z Lp := by
  classical
  have hstep : ∀ L₁ ∈ Z, agreesAt F Lp σ L₁ * pAt F Z Lp σ
      ≤ Probability.avgOn Z fun L₂ => agreeOn F Lp L₁ L₂ := by
    intro L₁ hL₁
    have h : Probability.avgOn Z (fun L₂ => agreesAt F Lp σ L₂ * agreesAt F Lp σ L₁)
        ≤ Probability.avgOn Z fun L₂ => agreeOn F Lp L₁ L₂ := by
      refine ThreeLin.avgOn_le_avgOn _ fun L₂ hL₂ => ?_
      rw [mul_comm]
      exact mul_agreesAt_le_agreeOn F σ (hZ L₁ hL₁) (hZ L₂ hL₂)
    rwa [avgOn_mul_right, mul_comm] at h
  calc (pAt F Z Lp σ) ^ 2 = Probability.avgOn Z (fun L₁ => agreesAt F Lp σ L₁ * pAt F Z Lp σ) := by
        rw [avgOn_mul_right, pAt, sq]
    _ ≤ qAt F Z Lp := ThreeLin.avgOn_le_avgOn _ hstep

/-- A uniform average of a function bounded by `1` is bounded by `1`; on the empty set both sides
are compared as `0 ≤ 1`. -/
theorem avgOn_le_one {α : Type*} [DecidableEq α] {s : Finset α} {f : α → ℝ}
    (h : ∀ x ∈ s, f x ≤ 1) : Probability.avgOn s f ≤ 1 := by
  classical
  unfold Probability.avgOn
  by_cases hc : s.card = 0
  · rw [dite_eq_left hc]
    norm_num
  · have hpos : (0 : ℝ) < (s.card : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hc
    rw [dite_eq_right hc, div_le_one hpos]
    calc ∑ x ∈ s, f x ≤ ∑ _x ∈ s, (1 : ℝ) := Finset.sum_le_sum h
      _ = (s.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]

omit [Finite V] [Module.Finite F2 V] in
theorem agreesAt_le_one (F : Assignment ell V) (Lp : Submodule F2 V) (σ : LocalFun Lp)
    (L : GrVertex ell V) : agreesAt F Lp σ L ≤ 1 := by
  classical
  unfold agreesAt
  split
  · split <;> norm_num
  · norm_num

omit [Finite V] [Module.Finite F2 V] in
theorem pAt_nonneg (F : Assignment ell V) (Z : Finset (GrVertex ell V))
    (Lp : Submodule F2 V) (σ : LocalFun Lp) : 0 ≤ pAt F Z Lp σ :=
  Probability.avgOn_nonneg_of_nonneg _ _ fun L _ => agreesAt_nonneg F Lp σ L

omit [Finite V] [Module.Finite F2 V] in
theorem pAt_le_one (F : Assignment ell V) (Z : Finset (GrVertex ell V))
    (Lp : Submodule F2 V) (σ : LocalFun Lp) : pAt F Z Lp σ ≤ 1 :=
  avgOn_le_one fun L _ => agreesAt_le_one F Lp σ L

omit [Module.Finite F2 V] in
/-- **`agr(F)` on a zoom-out is the average of `q(L')`.**  `claim_high_agr` needs this
identification in order to apply `sq_pAvg_le_qAvg`, and it is definitional: `agrTOn` *is* the
double average that `qAt` names. -/
theorem agrOn_eq_avgOn_qAt (F : Assignment ell V) (W : Submodule F2 V) :
    agrOn F W = Probability.avgOn (zoom (ell - 1) (⊥ : Submodule F2 V) W) fun Lp =>
      qAt F (zoom ell (Lp : Submodule F2 V) W) (Lp : Submodule F2 V) :=
  rfl

omit [Finite V] [Module.Finite F2 V] in
/-- **`claim_high_agr`, exact form.**  Averaging the two steps over `L'`:
`E[q] ≥ E[p²] ≥ (E[p])²`.

This is the whole content of the paper's claim apart from the covering-property error terms; the
paper's `agr(F_U) ≥ p(U)² - O(√β k^{1/4} 2^ℓ)` is this inequality plus `eq1`. -/
theorem sq_pAvg_le_qAvg (F : Assignment ell V) {W : Finset (GrVertex (ell - 1) V)}
    (Z : GrVertex (ell - 1) V → Finset (GrVertex ell V))
    (σ : ∀ Lp : GrVertex (ell - 1) V, LocalFun (Lp : Submodule F2 V))
    (hZ : ∀ Lp ∈ W, ∀ L ∈ Z Lp, (Lp : Submodule F2 V) ≤ (L : Submodule F2 V)) :
    (Probability.avgOn W fun Lp => pAt F (Z Lp) (Lp : Submodule F2 V) (σ Lp)) ^ 2
      ≤ Probability.avgOn W fun Lp => qAt F (Z Lp) (Lp : Submodule F2 V) := by
  classical
  refine le_trans (sq_avgOn_le_avgOn_sq W _) (ThreeLin.avgOn_le_avgOn _ fun Lp hLp => ?_)
  exact pAt_sq_le_qAt F (σ Lp) (hZ Lp hLp)

/-! ## Two small facts used to prove `eq1`

The acceptance indicator that `ThreeLin.pOfTuple` is written with — "there is a containment
`L' ⊆ L` under which `A[L]` restricts to the `B`-side answer" — is literally `agreesAt` at that
answer; and among the finitely many local functions on `L'` there is a best one. Together they
turn `p(U)` into an average of `pAt`s whose second argument no longer mentions `V`, which is what
lets the covering property be applied. -/

open Boolean Grassmann
omit [Finite V] [Module.Finite F2 V] in
open Classical in
/-- The `∃ h, resLE h … = σ` indicator of `pOfTuple` *is* `agreesAt`.  The two proofs of
`L' ≤ L` are equal by proof irrelevance, which is definitional, so the existential carries no
information beyond the containment. -/
theorem indicator_eq_agreesAt (F : Assignment ell V) (Lp : Submodule F2 V) (σ : LocalFun Lp)
    (L : GrVertex ell V) :
    (if ∃ h : Lp ≤ (L : Submodule F2 V), resLE h (F L) = σ then (1 : ℝ) else 0)
      = agreesAt F Lp σ L := by
  classical
  unfold agreesAt
  by_cases h : Lp ≤ (L : Submodule F2 V)
  · rw [dite_eq_left h]
    by_cases hσ : resLE h (F L) = σ
    · rw [ite_eq_left ⟨h, hσ⟩, ite_eq_left hσ]
    · rw [ite_eq_right hσ, ite_eq_right]
      rintro ⟨h', hh⟩
      exact hσ hh
  · rw [dite_eq_right h, ite_eq_right]
    rintro ⟨h', -⟩
    exact h h'

omit [Module.Finite F2 V] in
/-- **A best local answer exists.**  `LocalFun L'` is a finite type (it is a set of linear maps
out of a finite space) and is nonempty, so `pAt F Z L' ·` attains its maximum.

This is how the paper's *randomized* second table `F'_U[L']` is replaced by a deterministic one:
the maximizer dominates every randomization, so the inequality of `eq1` only gets easier. -/
theorem exists_max_pAt (F : Assignment ell V) (Z : Finset (GrVertex ell V))
    (Lp : Submodule F2 V) :
    ∃ σ : LocalFun Lp, ∀ τ : LocalFun Lp, pAt F Z Lp τ ≤ pAt F Z Lp σ := by
  classical
  have : Nonempty (LocalFun Lp) := ⟨0⟩
  exact Finite.exists_max _

end Soundness

namespace ThreeLin
open Grassmann

variable {ι E : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq E] [Fintype E]
variable {inst : ThreeLin ι E} {ell : ℕ}
variable [Fintype (Space ι)] [Module.Finite F2 (Space ι)]

/-! ## The outer PCP game

> * The verifier chooses `U, V` as in the edge distribution of `G_unfolded`.  That is, `U` is
>   selected uniformly in `𝒰` and `V` comes from replacing each equation with probability `β` by a
>   single variable.
> * The verifier chooses `Q ∈ Gr(X_V, q)` uniformly and sends `(U,Q)` to the first player, and
>   `(V,Q)` to the second player.
> * Player `1` answers with `a ∈ {0,1}^U` and player `2` answers with `b ∈ {0,1}^V`.  The verifier
>   accepts iff `a|_V = b` and `a` satisfies all of the linear equations on `U`.
-/

open Grassmann Boolean
open Classical in
/-- **The verifier's distribution in the outer PCP game.**  The first two stages are those of
`edgeExp`; the third replaces the two nested subspaces by a single uniform `Q ∈ Gr(X_V, q)`.

The integrand is allowed to depend on the variable set `V` as well as on `U` and `Q`, which
`edgeExp` does not permit — the second player's question contains `V`. -/
def outerExp (inst : ThreeLin ι E) (β : ℝ) (q k : ℕ)
    (f : Finset E → Finset ι → GrVertex q (Space ι) → ℝ) : ℝ :=
  Probability.avgOn (legitTuples inst k) fun U =>
    wexp (restrictionFinset inst U) (restrictionWeight inst β U) fun p =>
      Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι)) (coordSpace (restrVars inst U p)))
        fun Q => f U (restrVars inst U p) Q

/-- The verifier's acceptance predicate: the two answers agree on `V`, and the first player's
answer satisfies every equation of `U`. -/
def outerAccepts (inst : ThreeLin ι E) (U : Finset E) (V : Finset ι) (a b : Space ι) : Prop :=
  (∀ i ∈ V, a i = b i) ∧ ∀ e ∈ U, inst.Satisfies a e

open Grassmann
open Classical in
/-- The players' success probability.  A strategy for player `1` reads `(U, Q)`, one for player
`2` reads `(V, Q)`; both answer with a Boolean assignment, which is compared only on `U`
respectively `V`. -/
def outerValue (inst : ThreeLin ι E) (β : ℝ) (q k : ℕ)
    (s₁ : Finset E → GrVertex q (Space ι) → Space ι)
    (s₂ : Finset ι → GrVertex q (Space ι) → Space ι) : ℝ :=
  outerExp inst β q k fun U V Q =>
    if outerAccepts inst U V (s₁ U Q) (s₂ V Q) then (1 : ℝ) else 0

/-! ## The outer game as a repeated projection game

The proof of Lemma (Soundness of outer PCP) in KMS (Section 3, on the outer PCP) is a three-step
chain:

1. the single-shot game `G_{β,q}` has soundness `1 - Ω(β/2^q)`;
2. the remark on constant rejection (KMS Section 3.3): the `⌈2^q/β⌉`-fold repetition of `G_{β,q}`
   has soundness below an absolute constant `< 1`;
3. `G_{β,q}^{(k)}` is a `βk/2^q`-fold repetition of that constant-soundness game, so parallel
   repetition for projection games with no dependence on the answer size gives `2^{-Ω(βk/2^q)}`.

Step 3's parallel repetition input is Rao's Theorem 4 (`Games.Rao.raoTheorem4_projection`, with
the absolute constant `raoTheorem4Alpha = 10⁻⁶` produced *before* the type binders).  This section
does the composition: everything below `exists_outerBlockGame` is proved here, and Rao's theorem
enters at `rao_parallelRepeat_value_le_exp`.

### Caveat on the paper's step 2

As literally phrased, the remark invokes *strong* parallel repetition ("a game of value `1-δ` has
`1/δ`-fold repetition value below an absolute constant"), which is **false** for general
projection games (Raz, odd-cycle counterexample).  The remark's *conclusion* is nevertheless true
for `G_{β,q}`, by a dilution/hard-coordinate argument that does not use any repetition theorem:
the event "this coordinate keeps a single variable *and* the advice is trivial there" has
probability `β·2^{-q}`, is visible to the variable player, and may be handed to the equation
player for free; conditioned on it, one coordinate is an independent copy of the plain
equation-vs-variable game, whose value is `1 - (1-s*)/3`.  That argument is what
`exists_outerBlockGame` below states.  This is a gap in the justification of the remark, not a
false theorem.
-/

section OuterGameBridge

open Boolean Grassmann Games.Rao Probability

/-- **Rao's parallel repetition theorem in exponential form.**  `raoTheorem4_projection` gives
`(1-ε/2)^(α·ε·n)`; since `1 - ε/2 ≤ exp(-ε/2)` this is at most `exp(-(α·ε²/2)·n)`.

This is where Rao's theorem enters the argument. -/
theorem rao_parallelRepeat_value_le_exp
    {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
    (G : ProjectionGame X Y A B) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hval : G.value ≤ 1 - ε) (n : ℕ) :
    (G.parallelRepeat n).value ≤ Real.exp (-(raoTheorem4RealAlpha * ε ^ 2 / 2) * n) := by
  have h := ProjectionGame.parallel_repetition_theorem4_real_exp G n hε0 hval
  refine h.trans ?_
  have hb0 : (0 : ℝ) ≤ 1 - ε / 2 := by linarith
  have hbe : 1 - ε / 2 ≤ Real.exp (-(ε / 2)) := by
    have := Real.add_one_le_exp (-(ε / 2)); linarith
  have hz : (0 : ℝ) ≤ raoTheorem4RealAlpha * ε * (n : ℝ) := by
    have := raoTheorem4RealAlpha_pos
    positivity
  calc (1 - ε / 2) ^ (raoTheorem4RealAlpha * ε * (n : ℝ))
      ≤ (Real.exp (-(ε / 2))) ^ (raoTheorem4RealAlpha * ε * (n : ℝ)) :=
        Real.rpow_le_rpow hb0 hbe hz
    _ = Real.exp (-(ε / 2) * (raoTheorem4RealAlpha * ε * (n : ℝ))) := by
        rw [← Real.exp_mul]
    _ = Real.exp (-(raoTheorem4RealAlpha * ε ^ 2 / 2) * (n : ℝ)) := by ring_nf

/-- The probability of an event under an independent product distribution, summed with the
second factor's marginal on the outside.  This is the Fubini flip of `FDist.prod`'s native
`bind`-order expansion (which sums over the *first* factor outside); we need the other order to
match `ProjectionGame.randomized_strategies_do_not_help`'s shape. -/
theorem FDist.prob_prod_comm {α β : Type*} [Fintype α] [Fintype β]
    (μ : FDist α) (ν : FDist β) (E : α × β → Prop) [DecidablePred E] :
    (μ.prod ν).prob E = ∑ b, (ν.p b : ℝ) * μ.prob (fun a => E (a, b)) := by
  classical
  unfold FDist.prob FDist.probNNReal
  have h1 : (∑ z : α × β, if E z then (μ.prod ν).p z else 0) =
      ∑ z : α × β, if E z then μ.p z.1 * ν.p z.2 else 0 := by
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hE : E z <;> simp [hE, FDist.prod_apply]
  rw [h1, ← Finset.univ_product_univ, Finset.sum_product_right]
  push_cast
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hE : E (a, b)
  · simp [hE, mul_comm]
  · simp [hE]

/-- Single-step case of `parallelRepeat_value_antitone`: one extra repeated coordinate can only
help the provers.  Proof: take an arbitrary strategy `σ` for `G^(n+1)`; treat the last question
pair as public shared randomness `r`, and build from `σ` a strategy `τ(r)` for `H := G^n` by
extending an `n`-tuple of questions with `r` via `finSnoc` and reading off `σ`'s answer on the
first `n` coordinates.  Winning all `n+1` coordinates of `G^(n+1)` under `σ` implies winning all
`n` coordinates of `H` under `τ(r)`, so `(G^(n+1)).winProb σ ≤ Σ_r ρ(r)·H.winProb(τ(r)) ≤ H.value`
by `randomized_strategies_do_not_help`. -/
theorem ProjectionGame.parallelRepeat_value_succ_le
    {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B]
    (G : ProjectionGame X Y A B) (n : ℕ) :
    (G.parallelRepeat (n + 1)).value ≤ (G.parallelRepeat n).value := by
  classical
  set H := G.parallelRepeat n with hH
  refine (G.parallelRepeat (n + 1)).value_le_of_forall_strategy ?_
  intro σ
  set τx : X × Y → (Fin n → X) → Fin n → A :=
    fun r xs i => σ.1 (FDist.finSnoc xs r.1) i.castSucc with hτx
  set τy : X × Y → (Fin n → Y) → Fin n → B :=
    fun r ys i => σ.2 (FDist.finSnoc ys r.2) i.castSucc with hτy
  have hval : (∑ r, (G.q.p r : ℝ) * H.winProb (τx r, τy r)) ≤ H.value :=
    H.randomized_strategies_do_not_help G.q τx τy
  refine le_trans ?_ hval
  rw [G.parallelRepeat_winProb_eq_rawRepeatWinProb (n + 1) σ]
  unfold ProjectionGame.rawRepeatWinProb
  set initf : (Fin (n + 1) → X × Y) → Fin n → X × Y := fun q i => q i.castSucc with hinitf
  set lastf : (Fin (n + 1) → X × Y) → X × Y := fun q => q (Fin.last n) with hlastf
  have hqx_eq : ∀ q : Fin (n + 1) → X × Y,
      Games.ProjectionGame.qx q = FDist.finSnoc (Games.ProjectionGame.qx (initf q)) (lastf q).1 := by
    intro q
    funext j
    refine Fin.lastCases ?_ ?_ j
    · simp [FDist.finSnoc, Fin.last, lastf, Games.ProjectionGame.qx]
    · intro i
      simp [FDist.finSnoc_castSucc, initf, Games.ProjectionGame.qx]
  have hqy_eq : ∀ q : Fin (n + 1) → X × Y,
      Games.ProjectionGame.qy q = FDist.finSnoc (Games.ProjectionGame.qy (initf q)) (lastf q).2 := by
    intro q
    funext j
    refine Fin.lastCases ?_ ?_ j
    · simp [FDist.finSnoc, Fin.last, lastf, Games.ProjectionGame.qy]
    · intro i
      simp [FDist.finSnoc_castSucc, initf, Games.ProjectionGame.qy]
  have hweak : ∀ q : Fin (n + 1) → X × Y,
      G.rawRepeatWins (n + 1) σ q →
      G.rawRepeatWins n (τx (lastf q), τy (lastf q)) (initf q) := by
    intro q hq
    rw [G.rawRepeatWins_iff] at hq
    rw [G.rawRepeatWins_iff]
    intro i
    have hxi := hq i.castSucc
    rw [hqx_eq q, hqy_eq q] at hxi
    simpa [τx, τy, initf, Games.ProjectionGame.qx, Games.ProjectionGame.qy] using hxi
  calc
    (FDist.iid G.q (n + 1)).prob (fun q => G.rawRepeatWins (n + 1) σ q)
        ≤ (FDist.iid G.q (n + 1)).prob
            (fun q => G.rawRepeatWins n (τx (lastf q), τy (lastf q)) (initf q)) :=
          (FDist.iid G.q (n + 1)).prob_mono hweak
    _ = ((FDist.iid G.q (n + 1)).map (fun q => (initf q, lastf q))).prob
            (fun z => G.rawRepeatWins n (τx z.2, τy z.2) z.1) := by
          rw [FDist.prob_map_preimage]
    _ = ((FDist.iid G.q n).prod G.q).prob
            (fun z => G.rawRepeatWins n (τx z.2, τy z.2) z.1) := by
          congr 1
          simpa [initf, lastf, Fin.last] using FDist.iid_succ_map_init_last G.q n
    _ = ∑ r, (G.q.p r : ℝ) * (FDist.iid G.q n).prob
            (fun a => G.rawRepeatWins n (τx r, τy r) a) :=
          FDist.prob_prod_comm (FDist.iid G.q n) G.q _
    _ = ∑ r, (G.q.p r : ℝ) * H.winProb (τx r, τy r) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [hH, G.parallelRepeat_winProb_eq_rawRepeatWinProb n (τx r, τy r)]
          rfl

/-- Dropping coordinates only helps the provers. -/
theorem parallelRepeat_value_antitone
    {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B]
    (G : ProjectionGame X Y A B) {m n : ℕ} (h : m ≤ n) :
    (G.parallelRepeat n).value ≤ (G.parallelRepeat m).value := by
  induction n, h using Nat.le_induction with
  | base => exact le_refl _
  | succ n _hmn ih => exact (ProjectionGame.parallelRepeat_value_succ_le G n).trans ih

/-- Pushing a finite distribution forward along an equivalence commutes with taking `n`-fold iid
copies: `iid (μ.map e) n = (iid μ n).map (piCongrRight (fun _ => e))`.  Both sides have the same
pointwise mass `∏ i, μ.p (e.symm (ys i))`, by `iid_apply_pointwise` and `map_equiv_apply`. -/
theorem FDist.iid_map_equiv {α β : Type*} [Fintype α] [Fintype β]
    (μ : FDist α) (e : α ≃ β) (n : ℕ) :
    FDist.iid (μ.map e) n = (FDist.iid μ n).map (Equiv.piCongrRight (fun _ : Fin n => e)) := by
  classical
  apply FDist.ext
  intro ys
  rw [FDist.iid_apply_pointwise, FDist.map_equiv_apply]
  have hsymm : ∀ i, (Equiv.piCongrRight (fun _ : Fin n => e)).symm ys i = e.symm (ys i) := by
    intro i; rfl
  rw [FDist.iid_apply_pointwise]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [FDist.map_equiv_apply, hsymm]

/-- The equivalence splitting an `X × Y`-valued `n`-tuple into a pair of `n`-tuples; the inverse
of the `Games.ProjectionGame.qx`/`Games.ProjectionGame.qy` pairing used by
`ProjectionGame.parallelRepeat`. -/
def qxyEquiv (n : ℕ) (X Y : Type*) :
    (Fin n → X × Y) ≃ (Fin n → X) × (Fin n → Y) where
  toFun t := (Games.ProjectionGame.qx t, Games.ProjectionGame.qy t)
  invFun p i := (p.1 i, p.2 i)
  left_inv t := by funext i; simp [Games.ProjectionGame.qx, Games.ProjectionGame.qy]
  right_inv p := by
    refine Prod.ext ?_ ?_ <;> funext i <;> simp [Games.ProjectionGame.qx, Games.ProjectionGame.qy]

/-- Un-flattening inverse of `flattenBlockStrategy`: read a strategy for `G^(r*n)` back as a
strategy for `(G^n)^r` via `finBlockEquiv`. -/
def unflattenStrategy {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (r n : ℕ)
    (τ : Strategy (Fin (r * n) → X) (Fin (r * n) → Y) (Fin (r * n) → A) (Fin (r * n) → B)) :
    Strategy (Fin r → Fin n → X) (Fin r → Fin n → Y) (Fin r → Fin n → A) (Fin r → Fin n → B) :=
  (fun xss => (finBlockEquiv r n A).symm (τ.1 (finBlockEquiv r n X xss)),
    fun yss => (finBlockEquiv r n B).symm (τ.2 (finBlockEquiv r n Y yss)))

/-- Unflattening turns the win predicate of `G^(r*n)` into that of `(G^n)^r`, coordinate for
coordinate, under the `finProdFinEquiv : Fin r × Fin n ≃ Fin (r*n)` reindexing. -/
theorem rawRepeatWins_unflatten_iff
    {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (G : ProjectionGame X Y A B) (r n : ℕ)
    (τ : Strategy (Fin (r * n) → X) (Fin (r * n) → Y) (Fin (r * n) → A) (Fin (r * n) → B))
    (t : Fin r → Fin n → X × Y) :
    (G.parallelRepeat n).rawRepeatWins r (unflattenStrategy r n τ)
        (Equiv.piCongrRight (fun _ : Fin r => qxyEquiv n X Y) t) ↔
      G.rawRepeatWins (r * n) τ (finBlockEquiv r n (X × Y) t) := by
  classical
  rw [(G.parallelRepeat n).rawRepeatWins_iff, G.rawRepeatWins_iff]
  set qx1 : Fin r → Fin n → X :=
    Games.ProjectionGame.qx (Equiv.piCongrRight (fun _ : Fin r => qxyEquiv n X Y) t) with hqx1def
  set qy1 : Fin r → Fin n → Y :=
    Games.ProjectionGame.qy (Equiv.piCongrRight (fun _ : Fin r => qxyEquiv n X Y) t) with hqy1def
  set qxf : Fin (r * n) → X := Games.ProjectionGame.qx (finBlockEquiv r n (X × Y) t) with hqxfdef
  set qyf : Fin (r * n) → Y := Games.ProjectionGame.qy (finBlockEquiv r n (X × Y) t) with hqyfdef
  have hqx1 : ∀ i : Fin r, qx1 i = fun j => qxf (finProdFinEquiv (i, j)) := by
    intro i; funext j
    simp [qx1, qxf, Games.ProjectionGame.qx, qxyEquiv]
  have hqy1 : ∀ i : Fin r, qy1 i = fun j => qyf (finProdFinEquiv (i, j)) := by
    intro i; funext j
    simp [qy1, qyf, Games.ProjectionGame.qy, qxyEquiv]
  have hflatx : finBlockEquiv r n X qx1 = qxf := by
    funext k
    set p := finProdFinEquiv.symm k with hp
    have hk : finProdFinEquiv p = k := finProdFinEquiv.apply_symm_apply k
    rw [← hk, finBlockEquiv_apply_pair, hqx1 p.1]
  have hflaty : finBlockEquiv r n Y qy1 = qyf := by
    funext k
    set p := finProdFinEquiv.symm k with hp
    have hk : finProdFinEquiv p = k := finProdFinEquiv.apply_symm_apply k
    rw [← hk, finBlockEquiv_apply_pair, hqy1 p.1]
  have has1 : ∀ i : Fin r, (unflattenStrategy r n τ).1 qx1 i =
      fun j => (τ.1 qxf) (finProdFinEquiv (i, j)) := by
    intro i
    funext j
    show ((finBlockEquiv r n A).symm (τ.1 (finBlockEquiv r n X qx1))) i j =
      (τ.1 qxf) (finProdFinEquiv (i, j))
    rw [hflatx, finBlockEquiv_symm_apply]
  have hbs1 : ∀ i : Fin r, (unflattenStrategy r n τ).2 qy1 i =
      fun j => (τ.2 qyf) (finProdFinEquiv (i, j)) := by
    intro i
    funext j
    show ((finBlockEquiv r n B).symm (τ.2 (finBlockEquiv r n Y qy1))) i j =
      (τ.2 qyf) (finProdFinEquiv (i, j))
    rw [hflaty, finBlockEquiv_symm_apply]
  have hwins_iff : ∀ i : Fin r,
      (G.parallelRepeat n).wins (qx1 i) (qy1 i)
          ((unflattenStrategy r n τ).1 qx1 i) ((unflattenStrategy r n τ).2 qy1 i) ↔
        ∀ j : Fin n,
          G.wins (qxf (finProdFinEquiv (i, j))) (qyf (finProdFinEquiv (i, j)))
            ((τ.1 qxf) (finProdFinEquiv (i, j))) ((τ.2 qyf) (finProdFinEquiv (i, j))) := by
    intro i
    unfold ProjectionGame.wins
    rw [G.parallelRepeat_proj_apply, has1 i, hbs1 i]
    rw [funext_iff]
    apply forall_congr'
    intro j
    rw [hqx1 i, hqy1 i]
  simp_rw [hwins_iff]
  constructor
  · intro h k
    set p := finProdFinEquiv.symm k with hp
    have hk : finProdFinEquiv p = k := finProdFinEquiv.apply_symm_apply k
    rw [← hk]
    exact h p.1 p.2
  · intro h i j
    exact h (finProdFinEquiv (i, j))

/-- Unflattening a strategy for `G^(r*n)` gives a strategy for `(G^n)^r` with the same win
probability: the inverse direction of `parallelRepeat_block_winProb_eq_flatten`. -/
theorem parallelRepeat_winProb_unflatten
    {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (G : ProjectionGame X Y A B) (r n : ℕ)
    (τ : Strategy (Fin (r * n) → X) (Fin (r * n) → Y) (Fin (r * n) → A) (Fin (r * n) → B)) :
    ((G.parallelRepeat n).parallelRepeat r).winProb (unflattenStrategy r n τ) =
      (G.parallelRepeat (r * n)).winProb τ := by
  classical
  set H := G.parallelRepeat n with hH
  rw [H.parallelRepeat_winProb_eq_rawRepeatWinProb r (unflattenStrategy r n τ),
      G.parallelRepeat_winProb_eq_rawRepeatWinProb (r * n) τ]
  unfold ProjectionGame.rawRepeatWinProb
  have hHq : H.q = (FDist.iid G.q n).map (qxyEquiv n X Y) := rfl
  rw [hHq, FDist.iid_map_equiv, FDist.prob_map_preimage]
  have hflat : (FDist.iid (FDist.iid G.q n) r).prob
      (fun t => G.rawRepeatWins (r * n) τ (finBlockEquiv r n (X × Y) t)) =
      (FDist.iid G.q (r * n)).prob (fun q => G.rawRepeatWins (r * n) τ q) := by
    have h1 := FDist.prob_map_preimage (μ := FDist.iid (FDist.iid G.q n) r)
      (f := finBlockEquiv r n (X × Y)) (E := fun q => G.rawRepeatWins (r * n) τ q)
    rw [FDist.iid_iid_flatten] at h1
    exact h1.symm
  rw [← hflat]
  exact FDist.prob_congr _ (fun t => rawRepeatWins_unflatten_iff G r n τ t)

/-- Regrouping `r·n` coordinates into `r` blocks of `n`.  The *reverse* inequality
`(G^n).value ^ r ≤ (G^(r*n)).value` is `parallelRepeat_value_pow_le_parallelRepeat_mul_value`;
this direction (in fact an equality) comes from `unflattenStrategy`, the inverse of
`flattenBlockStrategy`, transported via `finBlockEquiv`. -/
theorem parallelRepeat_mul_value_le_block
    {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B]
    (G : ProjectionGame X Y A B) (r n : ℕ) :
    (G.parallelRepeat (r * n)).value ≤ ((G.parallelRepeat n).parallelRepeat r).value := by
  classical
  refine (G.parallelRepeat (r * n)).value_le_of_forall_strategy ?_
  intro τ
  rw [← parallelRepeat_winProb_unflatten G r n τ]
  exact ((G.parallelRepeat n).parallelRepeat r).strategyValue_le_value (unflattenStrategy r n τ)

/-- **KMS step 3.**  If the `m`-fold repetition of `G` already has an absolute gap `ε₀`,
then the `k`-fold repetition decays exponentially in the number `⌊k/m⌋` of whole blocks.

The paper writes `k = (2^q/β)·(βk/2^q)`, which needs a divisibility that does not hold in general;
dropping the `k % m` leftover coordinates (`parallelRepeat_value_antitone`) handles this at no
cost in the constant. -/
theorem parallelRepeat_value_le_exp_of_block_gap
    {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
    (G : ProjectionGame X Y A B) {ε₀ : ℝ} (hε0 : 0 < ε₀) (hε1 : ε₀ ≤ 1) {m : ℕ}
    (hgap : (G.parallelRepeat m).value ≤ 1 - ε₀) (k : ℕ) :
    (G.parallelRepeat k).value
      ≤ Real.exp (-(raoTheorem4RealAlpha * ε₀ ^ 2 / 2) * ((k / m : ℕ) : ℝ)) := by
  have h1 : (G.parallelRepeat k).value ≤ (G.parallelRepeat ((k / m) * m)).value :=
    parallelRepeat_value_antitone G (Nat.div_mul_le_self k m)
  have h2 := parallelRepeat_mul_value_le_block G (k / m) m
  have h3 := rao_parallelRepeat_value_le_exp (G.parallelRepeat m) hε0 hε1 hgap (k / m)
  exact h1.trans (h2.trans h3)

/-- `2^q ≤ exp q`, the slack that turns the paper's `2^{-Ω(βk/2^q)}` into the Lean statement's
`exp(-c·βk/exp q)`. -/
theorem two_pow_le_exp (q : ℕ) : (2 : ℝ) ^ q ≤ Real.exp q := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  calc (2 : ℝ) ^ q ≤ (Real.exp 1) ^ q := by gcongr
    _ = Real.exp q := by rw [← Real.exp_nat_mul]; simp

/-- The variable player's question label in the single-shot outer game `G_{β,q}`: the retained
variable set together with the advice.  The `Option` wrapper only guarantees the type is nonempty
(`Gr(X, q)` is empty when `q` exceeds the ambient dimension), so that a question distribution
exists in every degenerate case. -/
abbrev OuterVarQ (ι : Type*) [DecidableEq ι] [Fintype ι] (q : ℕ) : Type _ :=
  Option (Finset ι × GrVertex q (Space ι))

/-- The equation player's question label in the single-shot outer game `G_{β,q}`. -/
abbrev OuterEqQ (ι E : Type*) [Fintype ι] (q : ℕ) : Type _ :=
  Option (E × GrVertex q (Space ι))

/-- The block length `⌈2^q/β⌉ + 1` of the KMS remark on constant rejection.  The `+1` keeps it
positive (and the `⌈·⌉` well behaved) at `β = 0`, where the paper's `2^q/β` is meaningless. -/
noncomputable def outerBlockLen (β : ℝ) (q : ℕ) : ℕ := ⌈(2 : ℝ) ^ q / β⌉₊ + 1

theorem outerBlockLen_pos (β : ℝ) (q : ℕ) : 0 < outerBlockLen β q := Nat.succ_pos _

theorem outerBlockLen_mul_le {β : ℝ} (h0 : 0 < β) (h1 : β ≤ 1) (q : ℕ) :
    ((outerBlockLen β q : ℕ) : ℝ) * β ≤ 3 * 2 ^ q := by
  have h2q : (1 : ℝ) ≤ 2 ^ q := one_le_pow₀ (by norm_num)
  have hy : (0 : ℝ) ≤ (2 : ℝ) ^ q / β := by positivity
  have hceil : ((⌈(2 : ℝ) ^ q / β⌉₊ : ℕ) : ℝ) < (2 : ℝ) ^ q / β + 1 := Nat.ceil_lt_add_one hy
  have hm : ((outerBlockLen β q : ℕ) : ℝ) ≤ (2 : ℝ) ^ q / β + 2 := by
    rw [outerBlockLen]
    push_cast
    linarith
  have hdiv : (2 : ℝ) ^ q / β * β = 2 ^ q := div_mul_cancel₀ _ (ne_of_gt h0)
  nlinarith [hm, hdiv, h0, h1, h2q]

/-- Once `βk/2^q ≥ 6`, the number `⌊k / ⌈2^q/β⌉⌋` of whole blocks is at least `βk/(6·2^q)`. -/
theorem outerBlockLen_div_lower {β : ℝ} (h0 : 0 < β) (h1 : β ≤ 1) (q k : ℕ)
    (hx : 6 ≤ β * k / (2 : ℝ) ^ q) :
    β * k / (2 : ℝ) ^ q / 6 ≤ ((k / outerBlockLen β q : ℕ) : ℝ) := by
  set m : ℕ := outerBlockLen β q with hmdef
  have hmpos : 0 < m := outerBlockLen_pos β q
  have h2q : (0 : ℝ) < 2 ^ q := by positivity
  set r : ℕ := k / m with hrdef
  have hnat : k < m * (r + 1) := Nat.lt_mul_div_succ k hmpos
  have hkR : (k : ℝ) < (m : ℝ) * ((r : ℝ) + 1) := by exact_mod_cast hnat
  have hmβ : (m : ℝ) * β ≤ 3 * 2 ^ q := outerBlockLen_mul_le h0 h1 q
  have hxk : 6 * (2 : ℝ) ^ q ≤ β * k := by
    rw [le_div_iff₀ h2q] at hx
    linarith
  have hkey : β * (k : ℝ) < 3 * 2 ^ q * ((r : ℝ) + 1) := by
    have hstep : β * (k : ℝ) < β * ((m : ℝ) * ((r : ℝ) + 1)) :=
      mul_lt_mul_of_pos_left hkR h0
    nlinarith [hmβ, Nat.cast_nonneg (α := ℝ) r]
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by
    by_contra hcon
    push Not at hcon
    have hrn : r < 2 := by exact_mod_cast hcon
    have hrle : (r : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp hrn
    nlinarith
  have hfinal : β * (k : ℝ) < 6 * 2 ^ q * (r : ℝ) := by nlinarith
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 6), div_le_iff₀ h2q]
  nlinarith

/-! ### Normalization of the outer game's expectation

`outerExp` is an iterated expectation whose two uniform stages are `Probability.avgOn`s, and
`avgOn` returns `0` on the empty set.  So "sends constants to constants" is exactly the statement
that both uniform stages are nonempty: `legitTuples inst k` by hypothesis (it is a property of the
source instance — the paper gets it from regularity), and `Gr(X_V, q)` because legitimacy forces
`|V| ≥ |U| = k ≥ q`.  This mirrors `graphExp_const` one stage lower. -/

omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- **`outerExp` is additive in its integrand.**  All three stages are. -/
theorem outerExp_add (β : ℝ) (q k : ℕ)
    (f g : Finset E → Finset ι → GrVertex q (Space ι) → ℝ) :
    outerExp inst β q k (fun U V Q => f U V Q + g U V Q)
      = outerExp inst β q k f + outerExp inst β q k g := by
  classical
  simp only [outerExp]
  rw [← avgOn_add]
  refine avgOn_congr _ fun U _ => ?_
  simp only [wexp]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [avgOn_add]
  ring

omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- **`outerExp` only sees its integrand on legitimate tuples.** -/
theorem outerExp_congr (β : ℝ) (q k : ℕ)
    {f g : Finset E → Finset ι → GrVertex q (Space ι) → ℝ}
    (h : ∀ U ∈ legitTuples inst k, ∀ V Q, f U V Q = g U V Q) :
    outerExp inst β q k f = outerExp inst β q k g := by
  classical
  simp only [outerExp, wexp]
  refine avgOn_congr _ fun U hU => Finset.sum_congr rfl fun p _ => ?_
  exact congrArg _ (avgOn_congr _ fun Q _ => h U hU _ Q)

omit [Fintype (Space ι)] in
/-- **`outerExp` is a probability distribution.**  Needs `q ≤ k` so that the advice window
`Gr(X_V, q)` is nonempty, and a legitimate `k`-tuple to exist at all. -/
theorem outerExp_const {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) {q k : ℕ}
    (hne : (legitTuples inst k).Nonempty) (hqk : q ≤ k) (c : ℝ) :
    outerExp inst β q k (fun _ _ _ => c) = c := by
  classical
  have hU : ∀ U ∈ legitTuples inst k,
      wexp (restrictionFinset inst U) (restrictionWeight inst β U)
          (fun p => Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι))
            (coordSpace (restrVars inst U p))) fun _ => c) = c := by
    intro U hUmem
    have hcard : U.card = k := card_of_mem_legitTuples hUmem
    have hlegit : inst.Legit U := legit_of_mem_legitTuples hUmem
    refine (wexp_congr_of_ne_zero _ _ _ (fun _ => c) ?_).trans
      ((isProbWeight_restrictionWeight h0 h1 U).wexp_const c)
    intro p _ hw
    have hvalid : inst.ValidRestriction U (toRestriction U p) :=
      validRestriction_of_restrictionWeight_ne_zero hw
    have hVeq : (restrVars inst U p).card
        = (restrictVars inst U (toRestriction U p)).card := rfl
    have hle := le_card_restrictVars hlegit hvalid
    have hcardV : q ≤ (restrVars inst U p).card := by omega
    exact avgOn_const (zoom_coordSpace_nonempty hcardV) c
  rw [outerExp, avgOn_congr _ hU, avgOn_const hne]

open Boolean Grassmann
open Classical in
/-- The players' *failure* probability, the complement of `outerValue`. -/
def outerRejectExp (inst : ThreeLin ι E) (β : ℝ) (q k : ℕ)
    (s₁ : Finset E → GrVertex q (Space ι) → Space ι)
    (s₂ : Finset ι → GrVertex q (Space ι) → Space ι) : ℝ :=
  outerExp inst β q k fun U V Q =>
    if outerAccepts inst U V (s₁ U Q) (s₂ V Q) then (0 : ℝ) else 1

omit [Fintype (Space ι)] in
/-- **Acceptance and rejection partition the probability space.** -/
theorem outerValue_add_outerRejectExp {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) {q k : ℕ}
    (hne : (legitTuples inst k).Nonempty) (hqk : q ≤ k)
    (s₁ : Finset E → GrVertex q (Space ι) → Space ι)
    (s₂ : Finset ι → GrVertex q (Space ι) → Space ι) :
    outerValue inst β q k s₁ s₂ + outerRejectExp inst β q k s₁ s₂ = 1 := by
  classical
  have key : outerExp inst β q k (fun U V Q =>
        (if outerAccepts inst U V (s₁ U Q) (s₂ V Q) then (1 : ℝ) else 0)
          + (if outerAccepts inst U V (s₁ U Q) (s₂ V Q) then (0 : ℝ) else 1))
      = outerExp inst β q k (fun _ _ _ => (1 : ℝ)) := by
    refine congrArg _ (funext fun U => funext fun V => funext fun Q => ?_)
    by_cases h : outerAccepts inst U V (s₁ U Q) (s₂ V Q) <;> simp [h]
  rw [outerValue, outerRejectExp, ← outerExp_add, key, outerExp_const h0 h1 hne hqk]

omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- The outer game's value vanishes when the source instance has no legitimate `k`-tuple:
`Probability.avgOn ∅ = 0`. -/
theorem outerValue_of_legitTuples_eq_empty (β : ℝ) (q k : ℕ)
    (hemp : legitTuples inst k = ∅)
    (s₁ : Finset E → GrVertex q (Space ι) → Space ι)
    (s₂ : Finset ι → GrVertex q (Space ι) → Space ι) :
    outerValue inst β q k s₁ s₂ = 0 := by
  classical
  rw [outerValue, outerExp, hemp]
  simp [Probability.avgOn]

omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- **The outer game's value is a probability.**  Every stage of `outerExp` averages a
`[0,1]`-valued quantity: the two uniform stages by `avgOn_le_one`, the restriction stage because
`restrictionWeight` is a probability weight.  Unlike `outerValue_add_outerRejectExp` this needs no
relation between `q` and `k`: an empty advice window makes the value `0`, not `1`. -/
theorem outerValue_le_one {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) (q k : ℕ)
    (s₁ : Finset E → GrVertex q (Space ι) → Space ι)
    (s₂ : Finset ι → GrVertex q (Space ι) → Space ι) :
    outerValue inst β q k s₁ s₂ ≤ 1 := by
  classical
  simp only [outerValue, outerExp]
  refine Soundness.avgOn_le_one fun U _ => ?_
  refine (isProbWeight_restrictionWeight h0 h1 U).wexp_le fun p _ => ?_
  refine Soundness.avgOn_le_one fun Q _ => ?_
  split <;> norm_num

omit [Fintype (Space ι)] in
/-- The advice window is *empty* once it asks for more dimensions than `X_V` has: a member of
`zoom q ⊥ (coordSpace V)` is a `q`-dimensional subspace of a space of dimension `|V|`.

This is the converse companion of `zoom_coordSpace_nonempty`. -/
theorem zoom_coordSpace_eq_empty {q : ℕ} {V : Finset ι} (hV : V.card < q) :
    zoom q (⊥ : Submodule F2 (Space ι)) (coordSpace V) = ∅ := by
  classical
  refine Finset.eq_empty_of_forall_notMem fun L hL => ?_
  have hle : (L : Submodule F2 (Space ι)) ≤ coordSpace V := (mem_zoom.1 hL).2
  have hmono := Submodule.finrank_mono (R := F2) hle
  rw [L.2, finrank_coordSpace] at hmono
  omega

omit [Fintype (Space ι)] in
/-- **The outer game degenerates to `0` when the advice window is over-dimensioned.**  A
legitimate `k`-tuple keeps at most `3k` variables (`card_restrictVars_le`), so for `3 * k < q`
every `Gr(X_V, q)` is empty and `Probability.avgOn ∅ = 0`. -/
theorem outerValue_eq_zero_of_three_mul_lt (β : ℝ) {q k : ℕ} (hq : 3 * k < q)
    (s₁ : Finset E → GrVertex q (Space ι) → Space ι)
    (s₂ : Finset ι → GrVertex q (Space ι) → Space ι) :
    outerValue inst β q k s₁ s₂ = 0 := by
  classical
  have hU : ∀ U ∈ legitTuples inst k,
      wexp (restrictionFinset inst U) (restrictionWeight inst β U)
          (fun p => Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι))
            (coordSpace (restrVars inst U p)))
              fun Q => if outerAccepts inst U (restrVars inst U p) (s₁ U Q)
                  (s₂ (restrVars inst U p) Q) then (1 : ℝ) else 0) = 0 := by
    intro U hUmem
    have hcard : U.card = k := card_of_mem_legitTuples hUmem
    rw [wexp]
    refine Finset.sum_eq_zero fun p _ => ?_
    have hVeq : (restrVars inst U p).card
        = (restrictVars inst U (toRestriction U p)).card := rfl
    have hVle := card_restrictVars_le (inst := inst) U (toRestriction U p)
    have hVlt : (restrVars inst U p).card < q := by omega
    rw [zoom_coordSpace_eq_empty hVlt]
    simp [Probability.avgOn]
  rw [outerValue, outerExp, avgOn_congr _ hU]
  simp [Probability.avgOn]

/-! ### KMS step 1: the singled-out-variable decomposition

The pieces of `le_outerRejectExp_of_satFrac_le` below, which assumes the instance-size clause
`482k ≤ (1-s)|E|`; the complementary regime is the open question `RigidRegimeClaim`.  Two
points about the setup:

* the second player's view at a singled-out coordinate is `singledAssign` below,
  `g y := s₂ (insert y V₀) Q y`, with `V₀` the variable set of the *other* `k-1` coordinates.
  (`outerExp` never queries `s₂` at a singleton once `k ≥ 2`.)  It is `x`-blind by construction,
  so the "the view does not depend on which variable was singled out" step is a typing fact, not a
  probabilistic one — what the trivial-advice event provides is a *common* advice window
  `Gr(X_{V₀}, q)` on which the three branches `x ∈ inst.vars e₀` can be compared;
* the density of the trivial-advice event is `2^{-(q+1)}`, not `2^{-q}`: exactly
  `(2^{|V|-q}-1)/(2^{|V|}-1) < 2^{-q}`.  `le_avgOn_zoom_insert` below delivers the correct
  `2^{-(q+1)}`, which is why the constant of `le_outerRejectExp_of_satFrac_le` is
  `outerRejectConst`, not `(1-s)/3`.
-/

/-- Dual of `Soundness.avgOn_le_const`: a uniform *lower* bound transfers to the average only on a
nonempty index set, because `Probability.avgOn ∅ = 0`.  This asymmetry is exactly why
`le_outerRejectExp_of_satFrac_le` needs `(legitTuples inst k).Nonempty` while
`outerValue_le_one` does not. -/
theorem const_le_avgOn {α : Type*} [DecidableEq α] {s : Finset α} {f : α → ℝ} {c : ℝ}
    (hs : s.Nonempty) (h : ∀ x ∈ s, c ≤ f x) : c ≤ Probability.avgOn s f := by
  classical
  have hcard0 : 0 < s.card := Finset.card_pos.2 hs
  have hne0 : s.card ≠ 0 := by omega
  have hR : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast hcard0
  unfold Probability.avgOn
  rw [dite_eq_right hne0, le_div_iff₀ hR]
  calc c * (s.card : ℝ) = ∑ _x ∈ s, c := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ x ∈ s, f x := Finset.sum_le_sum h

/-- Dual of `wexp_le_of_weight_ne_zero`: a single branch of a nonnegative weighted sum is a lower
bound for the whole. -/
theorem le_wexp_of_single_branch {α : Type*} {s : Finset α} {w f : α → ℝ}
    (hw : IsProbWeight s w) (hf : ∀ x ∈ s, 0 ≤ f x) {x₀ : α} (hx₀ : x₀ ∈ s) :
    w x₀ * f x₀ ≤ wexp s w f :=
  Finset.single_le_sum (f := fun x => w x * f x)
    (fun x hx => mul_nonneg (hw.nonneg x hx) (hf x hx)) hx₀

omit [DecidableEq ι] [Fintype ι] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- `X_V ⊆ X_W` for `V ⊆ W`. -/
theorem coordSpace_mono {V W : Finset ι} (h : V ⊆ W) :
    coordSpace (ι := ι) V ≤ coordSpace (ι := ι) W := fun _ hv =>
  mem_coordSpace.2 fun i hi => mem_coordSpace.1 hv i fun hiV => hi (h hiV)

open Boolean Grassmann
omit [Fintype (Space ι)] in
open Classical in
/-- **The trivial-advice event, quantitatively.**  Adding one variable to the window multiplies
the density of a `Gr(X_{V₀}, q)`-supported event by at most `2^{q+1}`.  This is the Grassmannian
substitute for KMS's "all `q` advice vectors are zero" (`UniqueGames/DKKMS/ERRATA.md` E2), and the source of the
factor `2^{-(q+1)}` in the rejection bound; it is a pure instantiation of
`le_avgOn_zoom_of_avgOn_below` at codimension `c = 1`. -/
theorem le_avgOn_zoom_insert {q : ℕ} {V₀ : Finset ι} {x : ι} (hx : x ∉ V₀) (hdim : q ≤ V₀.card)
    (p : GrVertex q (Space ι) → Prop)
    (hp : ∀ L : GrVertex q (Space ι), p L → (L : Submodule F2 (Space ι)) ≤ coordSpace V₀)
    {τ : ℝ} (hτ0 : 0 ≤ τ)
    (hτ : τ ≤ Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι)) (coordSpace V₀))
      (fun L => if p L then (1 : ℝ) else 0)) :
    τ / 2 ^ (q + 1)
      ≤ Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι)) (coordSpace (insert x V₀)))
          (fun L => if p L then (1 : ℝ) else 0) := by
  have hUW : coordSpace (ι := ι) V₀ ≤ coordSpace (ι := ι) (insert x V₀) :=
    coordSpace_mono (Finset.subset_insert x V₀)
  have hrank : Module.finrank F2 (coordSpace (ι := ι) V₀) + 1
      = Module.finrank F2 (coordSpace (ι := ι) (insert x V₀)) := by
    rw [finrank_coordSpace, finrank_coordSpace, Finset.card_insert_of_notMem hx]
  have hdim' : q ≤ Module.finrank F2 (coordSpace (ι := ι) V₀) := by
    rw [finrank_coordSpace]; exact hdim
  simpa using
    le_avgOn_zoom_of_avgOn_below (ell := q) (c := 1) hUW hrank hdim' p hp hτ0 hτ

/-- **The global assignment of KMS step 1.**  `V₀` is the variable set kept by the *other* `k-1`
coordinates and `Q` the advice; `singledAssign s₂ V₀ Q y` is what the variable player answers at
`y` when `y` is the variable singled out by the remaining coordinate.  It is a total element of
`Space ι`, so `inst.satFrac` applies to it, and it does not mention the singled-out equation or
the singled-out variable — which is the whole "the view is `x`-blind" step, here by typing. -/
def singledAssign {q : ℕ} (s₂ : Finset ι → GrVertex q (Space ι) → Space ι)
    (V₀ : Finset ι) (Q : GrVertex q (Space ι)) : Space ι :=
  fun y => s₂ (insert y V₀) Q y

omit [DecidableEq E] [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- Two assignments that agree on `inst.vars e` satisfy `e` together, so a satisfying `a` and a
failing `g` must differ somewhere on `inst.vars e`. -/
theorem exists_ne_of_satisfies_of_not_satisfies {a g : Space ι} {e : E}
    (ha : inst.Satisfies a e) (hg : ¬ inst.Satisfies g e) :
    ∃ x ∈ inst.vars e, a x ≠ g x := by
  by_contra hcon
  push Not at hcon
  exact hg (satisfies_iff.2
    ((Finset.sum_congr rfl fun i hi => (hcon i hi).symm).trans (satisfies_iff.1 ha)))

open Boolean Grassmann
omit [DecidableEq E] [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
/-- **The failure-catching bound.**  Fix the other coordinates' data `(V₀, Q)` and put
`g := singledAssign s₂ V₀ Q`.  If the singled-out equation `e₀ ∈ U` fails `g`, then at least one
of the three branches `x ∈ inst.vars e₀` rejects: either the equation player's answer violates
`e₀` outright (then all three reject), or it satisfies `e₀`, hence differs from `g` at some
`x ∈ inst.vars e₀`, and that branch breaks the `a|_V = b` clause because `x ∈ insert x V₀`.

This is the "`≥ 1/3`" of KMS step 1, in the form the `β/3` branch weights use. -/
theorem one_le_sum_reject_of_not_satisfies {q : ℕ} {U : Finset E} {e₀ : E} (he₀ : e₀ ∈ U)
    {V₀ : Finset ι} {Q : GrVertex q (Space ι)}
    (s₁ : Finset E → GrVertex q (Space ι) → Space ι)
    (s₂ : Finset ι → GrVertex q (Space ι) → Space ι)
    (hfail : ¬ inst.Satisfies (singledAssign s₂ V₀ Q) e₀) :
    (1 : ℝ) ≤ ∑ x ∈ inst.vars e₀,
      (if outerAccepts inst U (insert x V₀) (s₁ U Q) (s₂ (insert x V₀) Q) then (0 : ℝ) else 1) := by
  classical
  have hnn : ∀ x ∈ inst.vars e₀, (0 : ℝ) ≤
      (if outerAccepts inst U (insert x V₀) (s₁ U Q) (s₂ (insert x V₀) Q) then (0 : ℝ) else 1) := by
    intro x _
    split <;> norm_num
  obtain ⟨x, hx, hrej⟩ : ∃ x ∈ inst.vars e₀,
      ¬ outerAccepts inst U (insert x V₀) (s₁ U Q) (s₂ (insert x V₀) Q) := by
    by_cases hsat : inst.Satisfies (s₁ U Q) e₀
    · obtain ⟨x, hx, hne⟩ := exists_ne_of_satisfies_of_not_satisfies hsat hfail
      exact ⟨x, hx, fun hacc => hne (hacc.1 x (Finset.mem_insert_self x V₀))⟩
    · obtain ⟨x, hx⟩ := inst.vars_nonempty e₀
      exact ⟨x, hx, fun hacc => hsat (hacc.2 e₀ he₀)⟩
  have hle := Finset.single_le_sum hnn hx
  rw [ite_eq_right hrej] at hle
  linarith

/-- Extend a restriction of `U.erase e₀` by a choice `o` at `e₀`.  This is the section of the
restriction stage along one coordinate that `wexp_restrictionWeight_split` integrates out. -/
def consRestr (U : Finset E) (e₀ : E) (o : Option ι)
    (p' : ∀ e ∈ U.erase e₀, Option ι) : ∀ e ∈ U, Option ι :=
  fun e he => if h : e = e₀ then o else p' e (Finset.mem_erase.2 ⟨h, he⟩)

/-- The choice at `e₀`, read off a restriction of `U.erase e₀` by dropping the `e₀`-coordinate.
The section of `consRestr` used to invert it. -/
def dropRestr (U : Finset E) (e₀ : E) (p : ∀ e ∈ U, Option ι) : ∀ e ∈ U.erase e₀, Option ι :=
  fun e he => p e (Finset.mem_of_mem_erase he)

omit [DecidableEq ι] [Fintype ι] [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
theorem consRestr_dropRestr {U : Finset E} {e₀ : E} (he₀ : e₀ ∈ U) (p : ∀ e ∈ U, Option ι) :
    consRestr U e₀ (p e₀ he₀) (dropRestr U e₀ p) = p := by
  funext e he
  unfold consRestr dropRestr
  split
  · next h => subst h; rfl
  · rfl

omit [DecidableEq ι] [Fintype ι] [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
theorem dropRestr_consRestr {U : Finset E} {e₀ : E} (o : Option ι)
    (p' : ∀ e ∈ U.erase e₀, Option ι) :
    dropRestr U e₀ (consRestr U e₀ o p') = p' := by
  funext e he
  show consRestr U e₀ o p' e (Finset.mem_of_mem_erase he) = p' e he
  unfold consRestr
  rw [dite_eq_right (Finset.mem_erase.1 he).1]

omit [DecidableEq ι] [Fintype ι] [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
theorem consRestr_self {U : Finset E} {e₀ : E} (he₀ : e₀ ∈ U) (o : Option ι)
    (p' : ∀ e ∈ U.erase e₀, Option ι) :
    consRestr U e₀ o p' e₀ he₀ = o := by
  unfold consRestr
  rw [dite_eq_left rfl]

omit [Fintype ι] [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- Peeling the coordinate `e₀` off `restrictionWeight`: the product of the independent
per-coordinate weights over `U` is the weight at `e₀` times the product over `U.erase e₀`. -/
theorem restrictionWeight_erase (inst : ThreeLin ι E) (β : ℝ) {U : Finset E} {e₀ : E}
    (he₀ : e₀ ∈ U) (p : ∀ e ∈ U, Option ι) :
    restrictionWeight inst β U p
      = stepWeight inst β e₀ (p e₀ he₀) * restrictionWeight inst β (U.erase e₀) (dropRestr U e₀ p) := by
  classical
  set d : E → ℝ := fun e => if h : e ∈ U then stepWeight inst β e (p e h) else 0 with hd
  have hLHS : restrictionWeight inst β U p = ∏ e ∈ U, d e := by
    rw [restrictionWeight, ← Finset.prod_attach U d]
    exact Finset.prod_congr rfl fun e _ => by simp only [hd, dite_eq_left e.2]
  have hd0 : d e₀ = stepWeight inst β e₀ (p e₀ he₀) := by simp only [hd, dite_eq_left he₀]
  have hRHS : restrictionWeight inst β (U.erase e₀) (dropRestr U e₀ p) = ∏ e ∈ U.erase e₀, d e := by
    rw [restrictionWeight, ← Finset.prod_attach (U.erase e₀) d]
    refine Finset.prod_congr rfl fun e _ => ?_
    have he : e.1 ∈ U := Finset.mem_of_mem_erase e.2
    simp only [hd, dite_eq_left he, dropRestr]
  rw [hLHS, ← Finset.mul_prod_erase U d he₀, hd0, hRHS]

-- The proof of `wexp_restrictionWeight_split` is a `Finset.sum_bij'` along the mutually inverse
-- maps `consRestr`/`dropRestr`, `restrictionFinset inst U ≃ Option ι × restrictionFinset inst
-- (U.erase e₀)`; the weight factorizes by `restrictionWeight_erase`.  This is more than
-- `wexp_restrictionWeight_coord`, whose integrand depends on `p e₀` only: `singledFailProb`
-- depends on the whole of `p'` as well.
omit [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- **Splitting the restriction stage at one coordinate.**  The `k` coordinates of
`restrictionWeight` are independent, so integrating out the choice at `e₀` leaves `stepWeight` at
`e₀` against the product weight on `U.erase e₀`. -/
theorem wexp_restrictionWeight_split (inst : ThreeLin ι E) (β : ℝ) {U : Finset E} {e₀ : E}
    (he₀ : e₀ ∈ U) (F : (∀ e ∈ U, Option ι) → ℝ) :
    wexp (restrictionFinset inst U) (restrictionWeight inst β U) F
      = ∑ o : Option ι, stepWeight inst β e₀ o *
          wexp (restrictionFinset inst (U.erase e₀)) (restrictionWeight inst β (U.erase e₀))
            (fun p' => F (consRestr U e₀ o p')) := by
  classical
  simp only [wexp, Finset.mul_sum]
  rw [← Finset.sum_product']
  refine Finset.sum_bij'
    (i := fun p _ => (p e₀ he₀, dropRestr U e₀ p))
    (j := fun x _ => consRestr U e₀ x.1 x.2)
    (fun p _ => by simp) (fun x _ => by simp)
    (fun p _ => consRestr_dropRestr he₀ p)
    (fun x _ => by
      obtain ⟨o, p'⟩ := x
      exact Prod.ext (consRestr_self he₀ o p') (dropRestr_consRestr o p'))
    (fun p _ => by
      rw [restrictionWeight_erase inst β he₀ p, consRestr_dropRestr he₀ p]
      ring)

omit [Fintype ι] [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- The variable set of a restriction that singles out `x` at `e₀`: the singled-out variable,
together with the variables kept by the other `k-1` coordinates. -/
theorem restrVars_consRestr {U : Finset E} {e₀ : E} (he₀ : e₀ ∈ U) {x : ι}
    (p' : ∀ e ∈ U.erase e₀, Option ι) :
    restrVars inst U (consRestr U e₀ (some x) p')
      = insert x (restrVars inst (U.erase e₀) p') := by
  classical
  ext i
  simp only [restrVars, restrictVars, toRestriction, consRestr, keptVars, Finset.mem_biUnion,
    Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro ⟨a, ha, hi⟩
    rw [dite_eq_left ha] at hi
    by_cases hae : a = e₀
    · subst hae
      rw [dite_eq_left rfl] at hi
      simp only [Option.elim, Finset.mem_singleton] at hi
      exact Or.inl hi
    · rw [dite_eq_right hae] at hi
      exact Or.inr ⟨a, ⟨hae, ha⟩, by
        rw [dite_eq_left (show a ≠ e₀ ∧ a ∈ U from ⟨hae, ha⟩)]; exact hi⟩
  · rintro (rfl | ⟨a, ⟨hae, ha⟩, hi⟩)
    · exact ⟨e₀, he₀, by rw [dite_eq_left he₀, dite_eq_left rfl]; simp⟩
    · refine ⟨a, ha, ?_⟩
      rw [dite_eq_left ha, dite_eq_right hae]
      rw [dite_eq_left (show a ≠ e₀ ∧ a ∈ U from ⟨hae, ha⟩)] at hi
      exact hi

open Grassmann Boolean
open Classical in
/-- The inner two stages of `outerRejectExp` at a fixed legitimate tuple `U`. -/
def rejInner (inst : ThreeLin ι E) (β : ℝ) (q : ℕ)
    (s₁ : Finset E → GrVertex q (Space ι) → Space ι)
    (s₂ : Finset ι → GrVertex q (Space ι) → Space ι) (U : Finset E) : ℝ :=
  wexp (restrictionFinset inst U) (restrictionWeight inst β U) fun p =>
    Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι)) (coordSpace (restrVars inst U p)))
      fun Q => if outerAccepts inst U (restrVars inst U p) (s₁ U Q)
        (s₂ (restrVars inst U p) Q) then (0 : ℝ) else 1

omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
theorem outerRejectExp_eq_avgOn_rejInner (inst : ThreeLin ι E) (β : ℝ) (q k : ℕ)
    (s₁ : Finset E → GrVertex q (Space ι) → Space ι)
    (s₂ : Finset ι → GrVertex q (Space ι) → Space ι) :
    outerRejectExp inst β q k s₁ s₂
      = Probability.avgOn (legitTuples inst k) (rejInner inst β q s₁ s₂) := rfl

open Grassmann Boolean
open Classical in
/-- **The event KMS step 1 counts, at one coordinate.**  With `e₀` removed, `V₀` is the variable
set of the remaining `k-1` coordinates and `Q` ranges over the *trivial-advice* window
`Gr(X_{V₀}, q)`; the integrand is the indicator that `e₀` fails the global assignment
`singledAssign s₂ V₀ Q`. -/
def singledFailProb (inst : ThreeLin ι E) (β : ℝ) (q : ℕ)
    (s₂ : Finset ι → GrVertex q (Space ι) → Space ι) (U : Finset E) (e₀ : E) : ℝ :=
  wexp (restrictionFinset inst (U.erase e₀)) (restrictionWeight inst β (U.erase e₀)) fun p' =>
    Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι))
        (coordSpace (restrVars inst (U.erase e₀) p'))) fun Q =>
      if inst.Satisfies (singledAssign s₂ (restrVars inst (U.erase e₀) p') Q) e₀
        then (0 : ℝ) else 1

-- The per-coordinate assembly below chains four ingredients:
--   1. `wexp_restrictionWeight_split he₀` peels the choice at `e₀` off the restriction stage;
--   2. drop every branch but the three `some x`, `x ∈ inst.vars e₀`, each of weight `β/3`
--      (`stepWeight`), by `le_wexp_of_single_branch` / nonnegativity;
--   3. on branch `x`, `restrVars_consRestr` rewrites the advice window as
--      `Gr(X_{insert x V₀}, q)` and `le_avgOn_zoom_insert` (with `p L := L ≤ coordSpace V₀ ∧
--      the branch rejects`) transfers the density from the common window `Gr(X_{V₀}, q)` at cost
--      `2^{-(q+1)}`.  `x ∉ V₀` and `q ≤ V₀.card` both come from `Legit U` via
--      `le_card_restrictVars` and `hqk`;
--   4. `one_le_sum_reject_of_not_satisfies` sums the three branches against the failure
--      indicator of `singledFailProb`.
omit [Fintype ι] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- **Legitimacy keeps the singled-out variable out of the other coordinates' window.**  If `x`
is a variable of `e₀` and `V₀` is the (valid) restriction window of `U.erase e₀`, then `x ∉ V₀`:
otherwise some `e ≠ e₀` of `U` would keep a variable also belonging to `e₀`, contradicting
`Legit U`. -/
theorem notMem_restrVars_erase_of_mem_vars {k : ℕ} {U : Finset E} (hU : U ∈ legitTuples inst k)
    {e₀ : E} (he₀ : e₀ ∈ U) {p' : ∀ e ∈ U.erase e₀, Option ι}
    (hvalid : inst.ValidRestriction (U.erase e₀) (toRestriction (U.erase e₀) p'))
    {x : ι} (hx : x ∈ inst.vars e₀) : x ∉ restrVars inst (U.erase e₀) p' := by
  classical
  intro hxV
  obtain ⟨e, he, hxkept⟩ := mem_restrictVars.1 hxV
  have he_ne : e ≠ e₀ := (Finset.mem_erase.1 he).1
  have heU : e ∈ U := Finset.mem_of_mem_erase he
  have hdisj : Disjoint (inst.vars e₀) (inst.vars e) :=
    legit_of_mem_legitTuples hU e₀ he₀ e heU (Ne.symm he_ne)
  exact (Finset.disjoint_left.1 hdisj hx) (keptVars_subset hvalid he hxkept)

omit [Fintype ι] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- `q` is at most the size of the restriction window of `U.erase e₀`, whenever `U` is legitimate
of size `k` and the restriction is valid: `q < k` and `k - 1 ≤ |V₀|` (`le_card_restrictVars`). -/
theorem le_card_restrVars_erase {k : ℕ} {U : Finset E} (hU : U ∈ legitTuples inst k)
    {e₀ : E} (he₀ : e₀ ∈ U) {q : ℕ} (hqk : q < k) {p' : ∀ e ∈ U.erase e₀, Option ι}
    (hvalid : inst.ValidRestriction (U.erase e₀) (toRestriction (U.erase e₀) p')) :
    q ≤ (restrVars inst (U.erase e₀) p').card := by
  have hlegitErase : inst.Legit (U.erase e₀) := fun e he e' he' hee' =>
    legit_of_mem_legitTuples hU e (Finset.mem_of_mem_erase he) e' (Finset.mem_of_mem_erase he') hee'
  have hle : (U.erase e₀).card ≤ (restrVars inst (U.erase e₀) p').card :=
    le_card_restrictVars hlegitErase hvalid
  have hcardErase : (U.erase e₀).card = k - 1 := by
    rw [Finset.card_erase_of_mem he₀, card_of_mem_legitTuples hU]
  omega

/-- Decidability instances are irrelevant to `ite`: any two `Decidable c` instances give the same
`if c then a else b`.  Used to reconcile a structurally-found `Decidable` instance (from a `set`
predicate) with the `Classical.propDecidable` instance baked into a lemma stated for an
abstract `Prop`-valued predicate (e.g. `le_avgOn_zoom_insert`). -/
theorem ite_decidable_irrel {c : Prop} (d₁ d₂ : Decidable c) {a b : ℝ} :
    @ite ℝ c d₁ a b = @ite ℝ c d₂ a b := by
  cases d₁ <;> cases d₂ <;> simp_all

open Boolean Grassmann
omit [Fintype (Space ι)] in
open Classical in
/-- **The per-coordinate transfer, at a fixed valid restriction of the other coordinates.**
Combines `one_le_sum_reject_of_not_satisfies` (Step A: the three branches catch a failure of
`singledAssign`) with `le_avgOn_zoom_insert` (Step B: each branch's trivial-advice window
transfers to the branch's own window at cost `2^{q+1}`). -/
theorem singledFail_le_two_pow_mul_sum_reject {q k : ℕ} (hqk : q < k) {U : Finset E}
    (hU : U ∈ legitTuples inst k) {e₀ : E} (he₀ : e₀ ∈ U) {β : ℝ}
    {p' : ∀ e ∈ U.erase e₀, Option ι} (hw : restrictionWeight inst β (U.erase e₀) p' ≠ 0)
    (s₁ : Finset E → GrVertex q (Space ι) → Space ι)
    (s₂ : Finset ι → GrVertex q (Space ι) → Space ι) :
    Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι)) (coordSpace (restrVars inst (U.erase e₀) p')))
        (fun Q => if inst.Satisfies (singledAssign s₂ (restrVars inst (U.erase e₀) p') Q) e₀
          then (0 : ℝ) else 1)
      ≤ 2 ^ (q + 1) * ∑ x ∈ inst.vars e₀,
          Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι))
              (coordSpace (insert x (restrVars inst (U.erase e₀) p'))))
            (fun Q => if outerAccepts inst U (insert x (restrVars inst (U.erase e₀) p'))
                (s₁ U Q) (s₂ (insert x (restrVars inst (U.erase e₀) p')) Q) then (0 : ℝ) else 1) := by
  classical
  set V₀ := restrVars inst (U.erase e₀) p' with hV₀def
  have hvalid : inst.ValidRestriction (U.erase e₀) (toRestriction (U.erase e₀) p') :=
    validRestriction_of_restrictionWeight_ne_zero hw
  have hdim : q ≤ V₀.card := le_card_restrVars_erase hU he₀ hqk hvalid
  have hxnotin : ∀ x ∈ inst.vars e₀, x ∉ V₀ :=
    fun x hx => notMem_restrVars_erase_of_mem_vars hU he₀ hvalid hx
  -- Step A: the three branches `x ∈ vars e₀` catch a failure of `singledAssign`.
  have hstepA :
      Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι)) (coordSpace V₀))
          (fun Q => if inst.Satisfies (singledAssign s₂ V₀ Q) e₀ then (0 : ℝ) else 1)
        ≤ ∑ x ∈ inst.vars e₀, Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι)) (coordSpace V₀))
            (fun Q => if outerAccepts inst U (insert x V₀) (s₁ U Q) (s₂ (insert x V₀) Q)
              then (0 : ℝ) else 1) := by
    rw [← avgOn_sum]
    refine avgOn_le_avgOn _ fun Q _ => ?_
    by_cases hsat : inst.Satisfies (singledAssign s₂ V₀ Q) e₀
    · rw [ite_eq_left hsat]
      exact Finset.sum_nonneg fun x _ => by split <;> norm_num
    · rw [ite_eq_right hsat]
      exact one_le_sum_reject_of_not_satisfies he₀ s₁ s₂ hsat
  -- Step B: each branch's window transfers at cost `2^{q+1}`.
  have hstepB : ∀ x ∈ inst.vars e₀,
      Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι)) (coordSpace V₀))
          (fun Q => if outerAccepts inst U (insert x V₀) (s₁ U Q) (s₂ (insert x V₀) Q)
            then (0 : ℝ) else 1)
        ≤ 2 ^ (q + 1) * Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι)) (coordSpace (insert x V₀)))
            (fun Q => if outerAccepts inst U (insert x V₀) (s₁ U Q) (s₂ (insert x V₀) Q)
              then (0 : ℝ) else 1) := by
    intro x hx
    have hxV₀ := hxnotin x hx
    set p : GrVertex q (Space ι) → Prop :=
      fun L => (L : Submodule F2 (Space ι)) ≤ coordSpace V₀ ∧
        ¬ outerAccepts inst U (insert x V₀) (s₁ U L) (s₂ (insert x V₀) L) with hpdef
    -- `p` is made opaque so every `if p Q then …` below resolves `Decidable (p Q)` uniformly via
    -- `Classical.propDecidable`, matching what `le_avgOn_zoom_insert` bakes in for its abstract
    -- predicate argument; without this, instance search finds a *different* (structural) instance
    -- for the transparent `set`-definition and the two forms fail to unify.
    clear_value p
    have hp : ∀ L : GrVertex q (Space ι), p L → (L : Submodule F2 (Space ι)) ≤ coordSpace V₀ := by
      intro L h; rw [hpdef] at h; exact h.1
    have hsmall_eq : Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι)) (coordSpace V₀))
        (fun Q => if outerAccepts inst U (insert x V₀) (s₁ U Q) (s₂ (insert x V₀) Q)
          then (0 : ℝ) else 1)
      = Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι)) (coordSpace V₀))
          (fun Q => if p Q then (1 : ℝ) else 0) := by
      refine avgOn_congr _ fun L hL => ?_
      have hLle : (L : Submodule F2 (Space ι)) ≤ coordSpace V₀ := (mem_zoom.1 hL).2
      by_cases h : outerAccepts inst U (insert x V₀) (s₁ U L) (s₂ (insert x V₀) L)
      · rw [ite_eq_left h, ite_eq_right (by rw [hpdef]; push Not; intro _; exact h)]
      · rw [ite_eq_right h, ite_eq_left (by rw [hpdef]; exact ⟨hLle, h⟩)]
    have hbig_le : Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι)) (coordSpace (insert x V₀)))
          (fun Q => if p Q then (1 : ℝ) else 0)
        ≤ Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι)) (coordSpace (insert x V₀)))
          (fun Q => if outerAccepts inst U (insert x V₀) (s₁ U Q) (s₂ (insert x V₀) Q)
            then (0 : ℝ) else 1) := by
      refine avgOn_le_avgOn _ fun L _ => ?_
      by_cases h : outerAccepts inst U (insert x V₀) (s₁ U L) (s₂ (insert x V₀) L)
      · rw [ite_eq_left h, ite_eq_right (show ¬ p L by rw [hpdef]; push Not; intro _; exact h)]
      · rw [ite_eq_right h]
        by_cases hple : p L
        · rw [ite_eq_left hple]
        · rw [ite_eq_right hple]; norm_num
    have hτ0 : (0 : ℝ) ≤ Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι)) (coordSpace V₀))
        (fun Q => if p Q then (1 : ℝ) else 0) :=
      Probability.avgOn_nonneg_of_nonneg _ _ fun L _ => by split <;> norm_num
    have htransfer := le_avgOn_zoom_insert (q := q) (V₀ := V₀) (x := x) hxV₀ hdim p hp hτ0
      (le_refl (Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι)) (coordSpace V₀))
        (fun Q => if p Q then (1 : ℝ) else 0)))
    have hpos : (0 : ℝ) < 2 ^ (q + 1) := by positivity
    have hτle : Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι)) (coordSpace V₀))
        (fun Q => if p Q then (1 : ℝ) else 0)
      ≤ Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι)) (coordSpace (insert x V₀)))
          (fun Q => if p Q then (1 : ℝ) else 0) * 2 ^ (q + 1) := (div_le_iff₀ hpos).1 htransfer
    rw [hsmall_eq]
    nlinarith [mul_le_mul_of_nonneg_right hbig_le hpos.le]
  calc
    Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι)) (coordSpace V₀))
        (fun Q => if inst.Satisfies (singledAssign s₂ V₀ Q) e₀ then (0 : ℝ) else 1)
      ≤ ∑ x ∈ inst.vars e₀, Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι)) (coordSpace V₀))
          (fun Q => if outerAccepts inst U (insert x V₀) (s₁ U Q) (s₂ (insert x V₀) Q)
            then (0 : ℝ) else 1) := hstepA
    _ ≤ ∑ x ∈ inst.vars e₀, 2 ^ (q + 1) *
          Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι)) (coordSpace (insert x V₀)))
            (fun Q => if outerAccepts inst U (insert x V₀) (s₁ U Q) (s₂ (insert x V₀) Q)
              then (0 : ℝ) else 1) := Finset.sum_le_sum hstepB
    _ = 2 ^ (q + 1) * ∑ x ∈ inst.vars e₀,
          Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι)) (coordSpace (insert x V₀)))
            (fun Q => if outerAccepts inst U (insert x V₀) (s₁ U Q) (s₂ (insert x V₀) Q)
              then (0 : ℝ) else 1) := by rw [Finset.mul_sum]

omit [Fintype (Space ι)] in
/-- **KMS step 1 at one coordinate.**  Rejection at the coordinate `e₀` of `U` happens with
probability at least `(β/3)·2^{-(q+1)}` times the probability that `e₀` fails the global
assignment read off the other coordinates. -/
theorem singledFailProb_le_rejInner {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) {q k : ℕ} (hqk : q < k)
    {U : Finset E} (hU : U ∈ legitTuples inst k) {e₀ : E} (he₀ : e₀ ∈ U)
    (s₁ : Finset E → GrVertex q (Space ι) → Space ι)
    (s₂ : Finset ι → GrVertex q (Space ι) → Space ι) :
    β / 3 / 2 ^ (q + 1) * singledFailProb inst β q s₂ U e₀ ≤ rejInner inst β q s₁ s₂ U := by
  classical
  set w := restrictionWeight inst β (U.erase e₀) with hwdef
  set s := restrictionFinset inst (U.erase e₀) with hsdef
  have hprob : IsProbWeight s w := isProbWeight_restrictionWeight h0 h1 (U.erase e₀)
  -- Step 1: `singledFailProb` transfers to the `k`-branch sum at cost `2^{q+1}`.
  have hstep1 : singledFailProb inst β q s₂ U e₀
      ≤ 2 ^ (q + 1) * ∑ x ∈ inst.vars e₀, wexp s w
          (fun p' => Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι))
              (coordSpace (insert x (restrVars inst (U.erase e₀) p'))))
            (fun Q => if outerAccepts inst U (insert x (restrVars inst (U.erase e₀) p'))
                (s₁ U Q) (s₂ (insert x (restrVars inst (U.erase e₀) p')) Q) then (0 : ℝ) else 1)) := by
    have hscale : wexp s w (fun p' => 2 ^ (q + 1) * ∑ x ∈ inst.vars e₀,
          Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι))
              (coordSpace (insert x (restrVars inst (U.erase e₀) p'))))
            (fun Q => if outerAccepts inst U (insert x (restrVars inst (U.erase e₀) p'))
                (s₁ U Q) (s₂ (insert x (restrVars inst (U.erase e₀) p')) Q) then (0 : ℝ) else 1))
        = 2 ^ (q + 1) * ∑ x ∈ inst.vars e₀, wexp s w
            (fun p' => Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι))
                (coordSpace (insert x (restrVars inst (U.erase e₀) p'))))
              (fun Q => if outerAccepts inst U (insert x (restrVars inst (U.erase e₀) p'))
                  (s₁ U Q) (s₂ (insert x (restrVars inst (U.erase e₀) p')) Q) then (0 : ℝ) else 1)) := by
      rw [wexp_const_mul, wexp_sum]
    rw [← hscale]
    exact wexp_le_wexp_of_weight_ne_zero hprob fun p' _ hw' =>
      singledFail_le_two_pow_mul_sum_reject hqk hU he₀ hw' s₁ s₂
  -- Step 2: the sum over the three branches `x ∈ vars e₀` is dominated by `rejInner`.
  have hstep2 : (β / 3) * ∑ x ∈ inst.vars e₀, wexp s w
      (fun p' => Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι))
          (coordSpace (insert x (restrVars inst (U.erase e₀) p'))))
        (fun Q => if outerAccepts inst U (insert x (restrVars inst (U.erase e₀) p'))
            (s₁ U Q) (s₂ (insert x (restrVars inst (U.erase e₀) p')) Q) then (0 : ℝ) else 1))
      ≤ rejInner inst β q s₁ s₂ U := by
    have hsplit := wexp_restrictionWeight_split inst β (U := U) he₀
      (fun p => Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι)) (coordSpace (restrVars inst U p)))
        fun Q => if outerAccepts inst U (restrVars inst U p) (s₁ U Q)
          (s₂ (restrVars inst U p) Q) then (0 : ℝ) else 1)
    have hrhs_eq : rejInner inst β q s₁ s₂ U
        = ∑ o : Option ι, stepWeight inst β e₀ o * wexp s w
            (fun p' => Probability.avgOn
                (zoom q (⊥ : Submodule F2 (Space ι)) (coordSpace (restrVars inst U (consRestr U e₀ o p'))))
              (fun Q => if outerAccepts inst U (restrVars inst U (consRestr U e₀ o p'))
                  (s₁ U Q) (s₂ (restrVars inst U (consRestr U e₀ o p')) Q) then (0 : ℝ) else 1)) := by
      rw [rejInner]; exact hsplit
    rw [hrhs_eq]
    have hnonneg : ∀ o ∈ (Finset.univ : Finset (Option ι)),
        o ∉ (inst.vars e₀).image Option.some →
        0 ≤ stepWeight inst β e₀ o * wexp s w
            (fun p' => Probability.avgOn
                (zoom q (⊥ : Submodule F2 (Space ι)) (coordSpace (restrVars inst U (consRestr U e₀ o p'))))
              (fun Q => if outerAccepts inst U (restrVars inst U (consRestr U e₀ o p'))
                  (s₁ U Q) (s₂ (restrVars inst U (consRestr U e₀ o p')) Q) then (0 : ℝ) else 1)) := by
      intro o _ _
      refine mul_nonneg (stepWeight_nonneg h0 h1 e₀ o) ?_
      exact hprob.wexp_nonneg fun p' _ =>
        Probability.avgOn_nonneg_of_nonneg _ _ fun Q _ => by split <;> norm_num
    have hsubset : (inst.vars e₀).image Option.some ⊆ (Finset.univ : Finset (Option ι)) :=
      Finset.subset_univ _
    have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg hsubset hnonneg
    rw [Finset.sum_image (fun a _ b _ hab => Option.some_injective ι hab)] at hsum_le
    refine le_trans (le_of_eq ?_) hsum_le
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [stepWeight_some, ite_eq_left hx]
    congr 1
    simp only [wexp]
    refine Finset.sum_congr rfl fun p' _ => ?_
    have hrv : restrVars inst U (consRestr U e₀ (some x) p') = insert x (restrVars inst (U.erase e₀) p') :=
      restrVars_consRestr he₀ p'
    rw [hrv]
  have hpos : (0 : ℝ) < 2 ^ (q + 1) := by positivity
  have hc : (0 : ℝ) ≤ β / 3 / 2 ^ (q + 1) := by positivity
  have hstep1' := mul_le_mul_of_nonneg_left hstep1 hc
  have heq : β / 3 / 2 ^ (q + 1) * (2 ^ (q + 1) * ∑ x ∈ inst.vars e₀, wexp s w
      (fun p' => Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι))
          (coordSpace (insert x (restrVars inst (U.erase e₀) p'))))
        (fun Q => if outerAccepts inst U (insert x (restrVars inst (U.erase e₀) p'))
            (s₁ U Q) (s₂ (insert x (restrVars inst (U.erase e₀) p')) Q) then (0 : ℝ) else 1)))
      = β / 3 * ∑ x ∈ inst.vars e₀, wexp s w
          (fun p' => Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι))
              (coordSpace (insert x (restrVars inst (U.erase e₀) p'))))
            (fun Q => if outerAccepts inst U (insert x (restrVars inst (U.erase e₀) p'))
                (s₁ U Q) (s₂ (insert x (restrVars inst (U.erase e₀) p')) Q) then (0 : ℝ) else 1)) := by
    field_simp
  rw [heq] at hstep1'
  linarith [hstep1', hstep2]

/-! ### The first moment: counting legitimate extensions

`singledFailProb inst β q s₂ U e₀` depends on `U` only through `U.erase e₀`
(`singledFailProb_eq`), so the double sum `∑_{U ∈ legitTuples k} ∑_{e₀ ∈ U}` is really a sum over
*pairs* `(S, e)` with `S` a legitimate `(k-1)`-tuple and `e` a legitimate extension of it
(`sum_legitTuples_sum_erase`).  Regularity bounds the number of equations that fail to extend a
given `S` by `241·|S|` (`card_notExtends_le`: the three buckets are `e ∈ S`, `e` shares a variable
with `S`, and `e` violates `LegitB` against `S`, the last two both inside the distance-two
neighbourhood `blockSet`), and `hsize` makes that loss at most half of the `(1-s)`-fraction of
equations that fail the global assignment. -/

omit [DecidableEq E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- **The regularity handshake.**  Double counting the incidences `{(i,e) : i ∈ inst.vars e}`:
every equation has three variables (`ThreeLin.card_vars`) and, on a regular instance, every
variable occurs in exactly five equations (`IsRegular.degree`).  Hence `3|E| = 5|ι|`, so a regular
instance has *more* equations than variables — which is what lets the instance-size clause
`482k ≤ (1-s)|E|` be discharged from the variable-side regime hypothesis `k² ≤ |ι|`
(`UniqueGames/DKKMS/ERRATA.md` E2, H3/H4). -/
theorem three_mul_card_eq_five_mul_card (hreg : inst.IsRegular) :
    3 * Fintype.card E = 5 * Fintype.card ι := by
  classical
  have hcard : ∀ e : E, (inst.vars e).card = ∑ i : ι, if i ∈ inst.vars e then 1 else 0 := by
    intro e; rw [← Finset.card_filter]; congr 1; ext i; simp
  have key : ∑ _e : E, 3 = ∑ _i : ι, 5 := by
    calc ∑ _e : E, 3 = ∑ e : E, (inst.vars e).card :=
          Finset.sum_congr rfl fun e _ => (inst.card_vars e).symm
      _ = ∑ e : E, ∑ i : ι, (if i ∈ inst.vars e then 1 else 0) :=
          Finset.sum_congr rfl fun e _ => hcard e
      _ = ∑ i : ι, ∑ e : E, (if i ∈ inst.vars e then 1 else 0) := Finset.sum_comm
      _ = ∑ i : ι, (Finset.univ.filter fun e => i ∈ inst.vars e).card :=
          Finset.sum_congr rfl fun i _ => (Finset.card_filter _ _).symm
      _ = ∑ _i : ι, 5 := Finset.sum_congr rfl fun i _ => hreg.degree i
  simp only [Finset.sum_const, smul_eq_mul, Finset.card_univ] at key
  omega

omit [DecidableEq E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- A regular instance has at least as many equations as variables; see
`three_mul_card_eq_five_mul_card`. -/
theorem card_le_card_of_isRegular (hreg : inst.IsRegular) :
    Fintype.card ι ≤ Fintype.card E := by
  have := three_mul_card_eq_five_mul_card (inst := inst) hreg
  omega

omit [DecidableEq E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- **H4 is free once `k` is large and the instance is large relative to `k`.**  This is what
discharges the instance-size clause of `le_outerRejectExp_of_satFrac_le` (hence of
`outer_soundness`) at `lem_s`, from the variable-side regime hypothesis `k² ≤ |ι|` (H3 of
`UniqueGames/DKKMS/ERRATA.md` E2, already present there) together with a threshold on `k` that may depend on `s`
because `lem_s` fixes `s` before choosing `k₀`.

The chain is `482k ≤ (1-s)k·k ≤ (1-s)|ι| ≤ (1-s)|E|`: the first step is the threshold, the second
is `hsq`, and the third is the regularity handshake `card_le_card_of_isRegular`. -/
theorem size_clause_of_sq_le_card {s : ℝ} (hs1 : s < 1) (hreg : inst.IsRegular) {k : ℕ}
    (hk : ⌈(482 : ℝ) / (1 - s)⌉₊ ≤ k) (hsq : k ^ 2 ≤ Fintype.card ι) :
    (482 : ℝ) * k ≤ (1 - s) * Fintype.card E := by
  have hs : (0 : ℝ) < 1 - s := by linarith
  have hkR : (482 : ℝ) / (1 - s) ≤ (k : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hk)
  have h1 : (482 : ℝ) ≤ (1 - s) * k := by rw [div_le_iff₀ hs] at hkR; linarith
  have h2 : ((k : ℝ)) ^ 2 ≤ (Fintype.card E : ℝ) := by
    have : k ^ 2 ≤ Fintype.card E := le_trans hsq (card_le_card_of_isRegular hreg)
    exact_mod_cast this
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  nlinarith [h1, h2, hs, hk0]

omit [Fintype ι] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- The equations using a variable from `T`; by regularity there are at most `5|T|` of them. -/
theorem card_eqNbhd_le (hreg : inst.IsRegular) (T : Finset ι) :
    (T.biUnion fun y => Finset.univ.filter fun e => y ∈ inst.vars e).card ≤ 5 * T.card := by
  classical
  calc (T.biUnion fun y => Finset.univ.filter fun e => y ∈ inst.vars e).card
      ≤ ∑ y ∈ T, (Finset.univ.filter fun e => y ∈ inst.vars e).card := Finset.card_biUnion_le
    _ = ∑ _y ∈ T, 5 := Finset.sum_congr rfl fun y _ => hreg.degree y
    _ = 5 * T.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

omit [Fintype ι] [DecidableEq E] [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- The variables used by the equations of `S`: at most `3|S|`, since every equation has three. -/
theorem card_varsOf_le (S : Finset E) : (S.biUnion inst.vars).card ≤ 3 * S.card := by
  classical
  calc (S.biUnion inst.vars).card ≤ ∑ e ∈ S, (inst.vars e).card := Finset.card_biUnion_le
    _ = ∑ _e ∈ S, 3 := Finset.sum_congr rfl fun e _ => inst.card_vars e
    _ = 3 * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- **The distance-two neighbourhood of `S` in the incidence structure.**  An equation `e` outside
`blockSet inst S` neither shares a variable with `S` nor co-occurs, through a third equation, with
a variable of `S` — i.e. it can be added to `S` without breaking `Legit` or `LegitB`. -/
def blockSet (inst : ThreeLin ι E) (S : Finset E) : Finset E := by
  classical
  exact (((S.biUnion inst.vars).biUnion fun y =>
        Finset.univ.filter fun f => y ∈ inst.vars f).biUnion inst.vars).biUnion fun x =>
      Finset.univ.filter fun e => x ∈ inst.vars e

omit [Fintype ι] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
theorem mem_blockSet {S : Finset E} {e : E} :
    e ∈ blockSet inst S ↔ ∃ y ∈ S.biUnion inst.vars, ∃ f : E, y ∈ inst.vars f ∧
      ∃ x ∈ inst.vars f, x ∈ inst.vars e := by
  classical
  unfold blockSet
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, ⟨f, ⟨y, hy, hyf⟩, hxf⟩, hxe⟩
    exact ⟨y, hy, f, hyf, x, hxf, hxe⟩
  · rintro ⟨y, hy, f, hyf, x, hxf, hxe⟩
    exact ⟨x, ⟨f, ⟨y, hy, hyf⟩, hxf⟩, hxe⟩

omit [Fintype ι] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- `|blockSet inst S| ≤ 225 |S|`: three variables per equation, five equations per variable,
twice. -/
theorem card_blockSet_le (hreg : inst.IsRegular) (S : Finset E) :
    (blockSet inst S).card ≤ 225 * S.card := by
  classical
  have h1 : (S.biUnion inst.vars).card ≤ 3 * S.card := card_varsOf_le S
  have h2 : ((S.biUnion inst.vars).biUnion fun y =>
      Finset.univ.filter fun f => y ∈ inst.vars f).card ≤ 5 * (3 * S.card) :=
    le_trans (card_eqNbhd_le hreg _) (by omega)
  have h3 : (((S.biUnion inst.vars).biUnion fun y =>
      Finset.univ.filter fun f => y ∈ inst.vars f).biUnion inst.vars).card
        ≤ 3 * (5 * (3 * S.card)) :=
    le_trans (card_varsOf_le _) (by omega)
  have h4 := card_eqNbhd_le (inst := inst) hreg
    ((((S.biUnion inst.vars).biUnion fun y =>
      Finset.univ.filter fun f => y ∈ inst.vars f).biUnion inst.vars))
  have : (blockSet inst S).card ≤ 5 * (3 * (5 * (3 * S.card))) := by
    refine le_trans ?_ (by omega : 5 * (((S.biUnion inst.vars).biUnion fun y =>
      Finset.univ.filter fun f => y ∈ inst.vars f).biUnion inst.vars).card
        ≤ 5 * (3 * (5 * (3 * S.card))))
    exact h4
  omega

omit [Fintype ι] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- **Everything outside `S ∪ blockSet inst S` extends `S` legitimately.**  Failing `Legit` means
sharing a variable with `S`, and failing `LegitB` means co-occurring with a variable of `S` in a
third equation; both put `e` in the distance-two neighbourhood. -/
theorem mem_legitTuples_insert_of_notMem_blockSet {k : ℕ} {S : Finset E}
    (hlegit : inst.Legit S) (hlegitB : inst.LegitB S) (hcard : S.card + 1 = k)
    {e : E} (heS : e ∉ S) (hbl : e ∉ blockSet inst S) :
    insert e S ∈ legitTuples inst k := by
  classical
  have hnb : ∀ y ∈ S.biUnion inst.vars, ∀ f : E, y ∈ inst.vars f →
      ∀ x ∈ inst.vars f, x ∉ inst.vars e := fun y hy f hyf x hxf hxe =>
    hbl (mem_blockSet.2 ⟨y, hy, f, hyf, x, hxf, hxe⟩)
  have hvarsS : ∀ b ∈ S, ∀ y ∈ inst.vars b, y ∈ S.biUnion inst.vars := fun b hb y hy =>
    Finset.mem_biUnion.2 ⟨b, hb, hy⟩
  refine mem_legitTuples.2 ⟨by rw [Finset.card_insert_of_notMem heS, hcard], ?_, ?_⟩
  · intro a ha b hb hab
    rcases Finset.mem_insert.1 ha with rfl | haS
    · rcases Finset.mem_insert.1 hb with rfl | hbS
      · exact absurd rfl hab
      · refine Finset.disjoint_left.2 fun y hya hyb => ?_
        exact hnb y (hvarsS b hbS y hyb) b hyb y hyb hya
    · rcases Finset.mem_insert.1 hb with rfl | hbS
      · refine Finset.disjoint_left.2 fun y hya hyb => ?_
        exact hnb y (hvarsS a haS y hya) a hya y hya hyb
      · exact hlegit a haS b hbS hab
  · intro a ha b hb hab x hx y hy f hxf hyf
    rcases Finset.mem_insert.1 ha with rfl | haS
    · rcases Finset.mem_insert.1 hb with rfl | hbS
      · exact absurd rfl hab
      · exact hnb y (hvarsS b hbS y hy) f hyf x hxf hx
    · rcases Finset.mem_insert.1 hb with rfl | hbS
      · exact hnb x (hvarsS a haS x hx) f hxf y hyf hy
      · exact hlegitB a haS b hbS hab x hx y hy f hxf hyf

/-- The equations that extend the legitimate `(k-1)`-tuple `S` to a legitimate `k`-tuple. -/
def extSet (inst : ThreeLin ι E) (k : ℕ) (S : Finset E) : Finset E :=
  Finset.univ.filter fun e => insert e S ∈ legitTuples inst k

omit [Fintype ι] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
theorem mem_extSet {k : ℕ} {S : Finset E} {e : E} :
    e ∈ extSet inst k S ↔ insert e S ∈ legitTuples inst k := by
  simp [extSet]

omit [Fintype ι] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- **The regularity count.**  At most `241|S|` equations fail to extend a legitimate `S`: `|S|`
of them lie in `S` itself and the rest lie in `blockSet inst S`, of size `≤ 225|S|`. -/
theorem card_notExtends_le (hreg : inst.IsRegular) {k : ℕ} {S : Finset E}
    (hlegit : inst.Legit S) (hlegitB : inst.LegitB S) (hcard : S.card + 1 = k) :
    Fintype.card E ≤ (extSet inst k S).card + 241 * S.card := by
  classical
  have hsub : (Finset.univ.filter fun e => insert e S ∉ legitTuples inst k)
      ⊆ S ∪ blockSet inst S := by
    intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    by_contra hmem
    rw [Finset.mem_union, not_or] at hmem
    exact he (mem_legitTuples_insert_of_notMem_blockSet hlegit hlegitB hcard hmem.1 hmem.2)
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le S (blockSet inst S)
  have h3 := card_blockSet_le hreg S
  have h4 : (extSet inst k S).card
      + (Finset.univ.filter fun e => insert e S ∉ legitTuples inst k).card
        = Fintype.card E := by
    rw [extSet, Finset.card_filter_add_card_filter_not]
    exact Finset.card_univ
  omega

omit [Fintype ι] [DecidableEq E] [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
theorem LegitB.subset {U W : Finset E} (hU : inst.LegitB U) (hW : W ⊆ U) : inst.LegitB W :=
  fun e he e' he' hne x hx y hy f hxf hyf => hU e (hW he) e' (hW he') hne x hx y hy f hxf hyf

omit [Fintype ι] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- Erasing one equation from a legitimate `k`-tuple leaves a legitimate `(k-1)`-tuple. -/
theorem erase_mem_legitTuples {k : ℕ} {U : Finset E} (hU : U ∈ legitTuples inst k) {e : E}
    (he : e ∈ U) : U.erase e ∈ legitTuples inst (k - 1) :=
  mem_legitTuples.2
    ⟨by rw [Finset.card_erase_of_mem he, card_of_mem_legitTuples hU],
      (legit_of_mem_legitTuples hU).subset (Finset.erase_subset _ _),
      (legitB_of_mem_legitTuples hU).subset (Finset.erase_subset _ _)⟩

omit [Fintype ι] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- An equation extending a legitimate `(k-1)`-tuple is not already in it. -/
theorem notMem_of_mem_extSet {k : ℕ} (hk : 1 ≤ k) {S : Finset E}
    (hS : S ∈ legitTuples inst (k - 1)) {e : E} (he : e ∈ extSet inst k S) : e ∉ S := by
  intro heS
  have h1 : (insert e S).card = k := card_of_mem_legitTuples (mem_extSet.1 he)
  have h2 : S.card = k - 1 := card_of_mem_legitTuples hS
  rw [Finset.insert_eq_self.2 heS] at h1
  omega

omit [Fintype ι] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- **The double count.**  Pairs `(U, e₀)` with `U` a legitimate `k`-tuple and `e₀ ∈ U` are the
same as pairs `(S, e)` with `S` a legitimate `(k-1)`-tuple and `e` a legitimate extension of it.
The integrand may depend on `S` — it does, through `(V₀, Q)` — but not on `e`'s membership. -/
theorem sum_legitTuples_sum_erase {k : ℕ} (hk : 1 ≤ k) (F : Finset E → E → ℝ) :
    ∑ U ∈ legitTuples inst k, ∑ e ∈ U, F (U.erase e) e
      = ∑ S ∈ legitTuples inst (k - 1), ∑ e ∈ extSet inst k S, F S e := by
  classical
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (i := fun p => (⟨p.1.erase p.2, p.2⟩ : (_ : Finset E) × E))
    (j := fun p => (⟨insert p.2 p.1, p.2⟩ : (_ : Finset E) × E)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨U, e⟩ hp
    rw [Finset.mem_sigma] at hp ⊢
    refine ⟨erase_mem_legitTuples hp.1 hp.2, ?_⟩
    rw [mem_extSet, Finset.insert_erase hp.2]
    exact hp.1
  · rintro ⟨S, e⟩ hp
    rw [Finset.mem_sigma] at hp ⊢
    exact ⟨mem_extSet.1 hp.2, Finset.mem_insert_self _ _⟩
  · rintro ⟨U, e⟩ hp
    rw [Finset.mem_sigma] at hp
    simp only [Finset.insert_erase hp.2]
  · rintro ⟨S, e⟩ hp
    rw [Finset.mem_sigma] at hp
    simp only [Finset.erase_insert (notMem_of_mem_extSet hk hp.1 hp.2)]
  · rintro ⟨U, e⟩ _
    rfl

/-! ### The legitimacy mass of `𝒰`, and the de-conditioning it pays for

The outer game averages over `legitTuples inst k`, i.e. over the uniform `k`-subset law of the
equations *conditioned* on the global pairwise legitimacy event, whereas a parallel repetition
draws its `k` coordinates independently.  DKKMS dispose of the difference in one sentence — "due
to regularity of the instance, every variable appears in a constant number of equations and hence
the fraction of `U` that are not legitimate is negligible, i.e. `O(k²/|X|)`, and dropping these
does not affect our analysis" — without a proof.  This block supplies the estimate, in the sharp
form the de-conditioning needs:

* `legitTuples_nonempty_of_isRegular`: greedily, `241k ≤ |E|` already forces `𝒰 ≠ ∅`;
* `card_legitTuples_succ_ge`: the recursion `|𝒰_k|·(|E| - 241k) ≤ (k+1)|𝒰_{k+1}|`, which is
  `card_notExtends_le` summed through the double count `sum_legitTuples_sum_erase`;
* `card_legitTuples_ge`: `Pr[legit] ≥ 1 - 241k(k-1)/(2|E|)`, the paper's `O(k²/|X|)`;
* `avgOn_legitTuples_le_avgOn_powersetCard`: the de-conditioning itself, `Pr[legit]⁻¹` for a
  nonnegative integrand.

The constant `241` is inherited from `card_notExtends_le` (`|S| + 225|S|` rounded up), i.e. from
`degree = 5` and `|vars e| = 3` traversed twice.  Everything here is about DKKMS's own *unordered*
`legitTuples`; `UniqueGames.KMS.Outer.LegitimateMass` proves the ordered/`FDist.iid` analogue,
and cannot be imported here (`UniqueGames.KMS.Outer.Projection` imports this file).
-/

omit [Fintype ι] [DecidableEq E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- The empty tuple is legitimate: both legitimacy conditions quantify over *pairs* of equations
of the tuple. -/
theorem empty_mem_legitTuples (inst : ThreeLin ι E) : (∅ : Finset E) ∈ legitTuples inst 0 :=
  mem_legitTuples.2 ⟨Finset.card_empty, fun e he => absurd he (Finset.notMem_empty e),
    fun e he => absurd he (Finset.notMem_empty e)⟩

omit [Fintype ι] [DecidableEq E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
theorem legitTuples_zero (inst : ThreeLin ι E) : legitTuples inst 0 = {∅} := by
  classical
  refine Finset.eq_singleton_iff_unique_mem.2 ⟨empty_mem_legitTuples inst, fun U hU => ?_⟩
  exact Finset.card_eq_zero.1 (card_of_mem_legitTuples hU)

omit [Fintype ι] [DecidableEq E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
theorem card_legitTuples_zero (inst : ThreeLin ι E) : (legitTuples inst 0).card = 1 := by
  rw [legitTuples_zero, Finset.card_singleton]

omit [Fintype ι] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- **Legitimate tuples exist as soon as the instance is large enough.**  Greedy: a legitimate
`j`-tuple `S` blocks at most `241·j` equations (`card_notExtends_le`), so any equation outside
that set extends it. -/
theorem legitTuples_nonempty_of_isRegular (hreg : inst.IsRegular) :
    ∀ k : ℕ, 241 * k ≤ Fintype.card E → (legitTuples inst k).Nonempty := by
  intro k
  induction k with
  | zero => intro _; exact ⟨∅, empty_mem_legitTuples inst⟩
  | succ n ih =>
    intro hk
    obtain ⟨S, hS⟩ := ih (by omega)
    have hcard : S.card + 1 = n + 1 := by rw [card_of_mem_legitTuples hS]
    have hnot := card_notExtends_le hreg (legit_of_mem_legitTuples hS)
      (legitB_of_mem_legitTuples hS) hcard
    rw [card_of_mem_legitTuples hS] at hnot
    have hpos : 0 < (extSet inst (n + 1) S).card := by omega
    obtain ⟨e, he⟩ := Finset.card_pos.1 hpos
    exact ⟨insert e S, mem_extSet.1 he⟩

omit [DecidableEq E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- The satisfied fraction is a ratio of cardinalities, hence nonnegative. -/
theorem satFrac_nonneg (inst : ThreeLin ι E) (x : Space ι) : 0 ≤ inst.satFrac x := by
  classical
  rw [ThreeLin.satFrac]
  positivity

omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- **The instance-size clause H4 already implies that legitimate tuples exist.**  `satFrac` is a
nonnegative ratio, so `hs` forces `0 ≤ s`, hence `482k ≤ (1-s)|E| ≤ |E|`; and `241k ≤ 482k` is the
greedy threshold of `legitTuples_nonempty_of_isRegular`.

This is what discharges the `(legitTuples inst k).Nonempty` obligation of
`exists_outerBlockGame` inside `outer_soundness_core`, where H4 is in force. -/
theorem legitTuples_nonempty_of_size_clause {s : ℝ} {k : ℕ} (hreg : inst.IsRegular)
    (hs : ∀ x : Space ι, inst.satFrac x ≤ s)
    (hsize : (482 : ℝ) * k ≤ (1 - s) * (Fintype.card E : ℝ)) :
    (legitTuples inst k).Nonempty := by
  have hs0 : (0 : ℝ) ≤ s := le_trans (satFrac_nonneg inst 0) (hs 0)
  have hEnn : (0 : ℝ) ≤ (Fintype.card E : ℝ) := Nat.cast_nonneg _
  have hknn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
  have hEle : (482 : ℝ) * k ≤ (Fintype.card E : ℝ) := by nlinarith
  have hnat : 241 * k ≤ Fintype.card E := by
    have hR : (241 : ℝ) * k ≤ (Fintype.card E : ℝ) := by linarith
    exact_mod_cast hR
  exact legitTuples_nonempty_of_isRegular hreg k hnat

omit [Fintype ι] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- **The legitimacy recursion.**  Double counting the pairs `(U, e₀)` with `U` legitimate of size
`k+1` and `e₀ ∈ U` (`sum_legitTuples_sum_erase`) turns the per-step conflict bound
`card_notExtends_le` into a lower bound for `|𝒰_{k+1}|` in terms of `|𝒰_k|`. -/
theorem card_legitTuples_succ_ge (hreg : inst.IsRegular) (k : ℕ) :
    ((legitTuples inst k).card : ℝ) * ((Fintype.card E : ℝ) - 241 * k)
      ≤ ((k : ℝ) + 1) * ((legitTuples inst (k + 1)).card : ℝ) := by
  classical
  have hbij := sum_legitTuples_sum_erase (inst := inst) (k := k + 1)
    (Nat.le_add_left 1 k) (fun _ _ => (1 : ℝ))
  simp only [Nat.add_sub_cancel] at hbij
  have hL : ∑ U ∈ legitTuples inst (k + 1), ∑ _e ∈ U, (1 : ℝ)
      = ((k : ℝ) + 1) * ((legitTuples inst (k + 1)).card : ℝ) := by
    have hU : ∀ U ∈ legitTuples inst (k + 1), ∑ _e ∈ U, (1 : ℝ) = (k : ℝ) + 1 := by
      intro U hUmem
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_of_mem_legitTuples hUmem]
      push_cast
      ring
    rw [Finset.sum_congr rfl hU, Finset.sum_const, nsmul_eq_mul]
    ring
  have hR : ∀ S ∈ legitTuples inst k,
      (Fintype.card E : ℝ) - 241 * k ≤ ∑ _e ∈ extSet inst (k + 1) S, (1 : ℝ) := by
    intro S hS
    have hcard : S.card + 1 = k + 1 := by rw [card_of_mem_legitTuples hS]
    have h := card_notExtends_le hreg (legit_of_mem_legitTuples hS)
      (legitB_of_mem_legitTuples hS) hcard
    rw [card_of_mem_legitTuples hS] at h
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcast : (Fintype.card E : ℝ) ≤ ((extSet inst (k + 1) S).card : ℝ) + 241 * k := by
      exact_mod_cast h
    linarith
  have hsum := Finset.sum_le_sum hR
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  calc ((legitTuples inst k).card : ℝ) * ((Fintype.card E : ℝ) - 241 * k)
      ≤ ∑ _S ∈ legitTuples inst k, ∑ _e ∈ extSet inst (k + 1) _S, (1 : ℝ) := hsum
    _ = ∑ U ∈ legitTuples inst (k + 1), ∑ _e ∈ U, (1 : ℝ) := hbij.symm
    _ = ((k : ℝ) + 1) * ((legitTuples inst (k + 1)).card : ℝ) := hL

/-- **The arithmetic core of the legitimacy-mass induction.**  Here `p` stands for `|E|^n`,
`f` for `n!`, `Lc` for `|𝒰_n|` and `Lc'` for `|𝒰_{n+1}|`.  The identity that drives it is
`(2m - 241n(n-1))(m - 241n) - (2m - 241(n+1)n)m = 241²n²(n-1)`. -/
theorem legitMass_step_arith {m n p f Lc Lc' : ℝ}
    (hm : 0 ≤ m) (hmn : 241 * n ≤ m) (hp : 0 ≤ p) (hf : 0 < f)
    (hn21 : 0 ≤ n * n * (n - 1))
    (hIH : (2 * m - 241 * n * (n - 1)) * p ≤ 2 * m * (f * Lc))
    (hrec : Lc * (m - 241 * n) ≤ (n + 1) * Lc') :
    (2 * m - 241 * (n + 1) * n) * (m * p) ≤ 2 * m * ((f * (n + 1)) * Lc') := by
  have hmsub : (0 : ℝ) ≤ m - 241 * n := by linarith
  have hkey : (2 * m - 241 * n * (n - 1)) * p * (m - 241 * n)
      - (2 * m - 241 * (n + 1) * n) * (m * p)
      = 241 ^ 2 * (p * (n * n * (n - 1))) := by ring
  have step1 : (2 * m - 241 * (n + 1) * n) * (m * p)
      ≤ (2 * m - 241 * n * (n - 1)) * p * (m - 241 * n) := by
    have := mul_nonneg hp hn21
    linarith
  have step2 : (2 * m - 241 * n * (n - 1)) * p * (m - 241 * n)
      ≤ 2 * m * (f * Lc) * (m - 241 * n) :=
    mul_le_mul_of_nonneg_right hIH hmsub
  have hc : (0 : ℝ) ≤ 2 * m * f :=
    mul_nonneg (mul_nonneg (by norm_num) hm) hf.le
  have step3 : 2 * m * (f * Lc) * (m - 241 * n) ≤ 2 * m * ((f * (n + 1)) * Lc') := by
    have h := mul_le_mul_of_nonneg_left hrec hc
    linarith
  linarith

omit [Fintype ι] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- **The legitimacy mass, in division-free form.**  Iterating `card_legitTuples_succ_ge` gives
`k! · |𝒰_k| ≥ ∏_{j<k}(|E| - 241 j)`, and `∏_{j<k}(1 - 241j/|E|) ≥ 1 - 241 k(k-1)/(2|E|)`; the two
are combined here into one statement with the denominator `2|E|` cleared. -/
theorem card_legitTuples_mul_ge (hreg : inst.IsRegular) :
    ∀ k : ℕ, 241 * k ≤ Fintype.card E →
      (2 * (Fintype.card E : ℝ) - 241 * (k : ℝ) * ((k : ℝ) - 1)) * (Fintype.card E : ℝ) ^ k
        ≤ 2 * (Fintype.card E : ℝ)
            * ((Nat.factorial k : ℝ) * ((legitTuples inst k).card : ℝ)) := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [card_legitTuples_zero]
    norm_num
  | succ n ih =>
    intro hk
    have hn : 241 * n ≤ Fintype.card E := by omega
    have hIH := ih hn
    have hrec := card_legitTuples_succ_ge (inst := inst) hreg n
    have hn21 : (0 : ℝ) ≤ (n : ℝ) * (n : ℝ) * ((n : ℝ) - 1) := by
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · norm_num
      · have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hpos
        nlinarith
    have hmn : (241 : ℝ) * (n : ℝ) ≤ (Fintype.card E : ℝ) := by exact_mod_cast hn
    have key := legitMass_step_arith (m := (Fintype.card E : ℝ)) (n := (n : ℝ))
      (p := (Fintype.card E : ℝ) ^ n) (f := (Nat.factorial n : ℝ))
      (Lc := ((legitTuples inst n).card : ℝ)) (Lc' := ((legitTuples inst (n + 1)).card : ℝ))
      (Nat.cast_nonneg _) hmn (by positivity)
      (by exact_mod_cast Nat.factorial_pos n) hn21 hIH hrec
    calc (2 * (Fintype.card E : ℝ) - 241 * ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1))
          * (Fintype.card E : ℝ) ^ (n + 1)
        = (2 * (Fintype.card E : ℝ) - 241 * ((n : ℝ) + 1) * (n : ℝ))
            * ((Fintype.card E : ℝ) * (Fintype.card E : ℝ) ^ n) := by push_cast; ring
      _ ≤ 2 * (Fintype.card E : ℝ)
            * (((Nat.factorial n : ℝ) * ((n : ℝ) + 1))
              * ((legitTuples inst (n + 1)).card : ℝ)) := key
      _ = 2 * (Fintype.card E : ℝ)
            * ((Nat.factorial (n + 1) : ℝ) * ((legitTuples inst (n + 1)).card : ℝ)) := by
          rw [Nat.factorial_succ]; push_cast; ring

omit [Fintype ι] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- **The legitimacy probability.**  On a regular instance a uniformly random `k`-subset of the
equations is legitimate with probability at least `1 - 241k(k-1)/(2|E|)`.  This is the
quantitative form of the paper's "the fraction of `U` that are not legitimate is negligible, i.e.
`O(k²/|X|)`". -/
theorem card_legitTuples_ge (hreg : inst.IsRegular) (hm : 0 < Fintype.card E) (k : ℕ)
    (hk : 241 * k ≤ Fintype.card E) :
    (1 - 241 * (k : ℝ) * ((k : ℝ) - 1) / (2 * (Fintype.card E : ℝ)))
        * (((Fintype.card E).choose k : ℕ) : ℝ)
      ≤ ((legitTuples inst k).card : ℝ) := by
  have hmR : (0 : ℝ) < (Fintype.card E : ℝ) := by exact_mod_cast hm
  have h2m : (0 : ℝ) < 2 * (Fintype.card E : ℝ) := by linarith
  have hkey := card_legitTuples_mul_ge (inst := inst) hreg k hk
  have hfacpos : (0 : ℝ) < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hchnn : (0 : ℝ) ≤ (((Fintype.card E).choose k : ℕ) : ℝ) := Nat.cast_nonneg _
  have hchoose : (Nat.factorial k : ℝ) * (((Fintype.card E).choose k : ℕ) : ℝ)
      ≤ (Fintype.card E : ℝ) ^ k := by
    have h1 : Nat.factorial k * ((Fintype.card E).choose k) ≤ (Fintype.card E) ^ k := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow _ _
    exact_mod_cast h1
  rcases le_or_gt (2 * (Fintype.card E : ℝ) - 241 * (k : ℝ) * ((k : ℝ) - 1)) 0 with hneg | hpos
  · have hle : (1 - 241 * (k : ℝ) * ((k : ℝ) - 1) / (2 * (Fintype.card E : ℝ))) ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ h2m]
      linarith
    exact le_trans (mul_nonpos_of_nonpos_of_nonneg hle hchnn) (Nat.cast_nonneg _)
  · have h2 : (2 * (Fintype.card E : ℝ) - 241 * (k : ℝ) * ((k : ℝ) - 1))
          * ((Nat.factorial k : ℝ) * (((Fintype.card E).choose k : ℕ) : ℝ))
        ≤ (2 * (Fintype.card E : ℝ) - 241 * (k : ℝ) * ((k : ℝ) - 1))
            * (Fintype.card E : ℝ) ^ k :=
      mul_le_mul_of_nonneg_left hchoose hpos.le
    have h3 := h2.trans hkey
    have h4 : (2 * (Fintype.card E : ℝ) - 241 * (k : ℝ) * ((k : ℝ) - 1))
          * (((Fintype.card E).choose k : ℕ) : ℝ)
        ≤ 2 * (Fintype.card E : ℝ) * ((legitTuples inst k).card : ℝ) := by
      have hh : (Nat.factorial k : ℝ)
            * ((2 * (Fintype.card E : ℝ) - 241 * (k : ℝ) * ((k : ℝ) - 1))
              * (((Fintype.card E).choose k : ℕ) : ℝ))
          ≤ (Nat.factorial k : ℝ)
            * (2 * (Fintype.card E : ℝ) * ((legitTuples inst k).card : ℝ)) := by
        linarith
      exact le_of_mul_le_mul_left hh hfacpos
    rw [show (1 - 241 * (k : ℝ) * ((k : ℝ) - 1) / (2 * (Fintype.card E : ℝ)))
          = (2 * (Fintype.card E : ℝ) - 241 * (k : ℝ) * ((k : ℝ) - 1))
            / (2 * (Fintype.card E : ℝ)) by field_simp]
    rw [div_mul_eq_mul_div, div_le_iff₀ h2m]
    linarith

omit [Fintype ι] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- **De-conditioning the outer uniform stage.**  The outer
game averages over `legitTuples inst k`, i.e. over the uniform `k`-subset law *conditioned* on the
global pairwise legitimacy event; `parallelRepeat` averages over the unconditioned law.  For a
nonnegative integrand the conditioning costs exactly the factor `Pr[legit]⁻¹`, which
`card_legitTuples_ge` bounds.

Instantiating `g` at
`fun U => wexp (restrictionFinset inst U) (restrictionWeight inst β U) (fun p => …)` turns this
into the de-conditioning bound for `outerExp` (hence for `outerValue`). -/
theorem avgOn_legitTuples_le_avgOn_powersetCard (hreg : inst.IsRegular)
    (hm : 0 < Fintype.card E) {k : ℕ} (hk : 241 * k ≤ Fintype.card E)
    (g : Finset E → ℝ) (hg : ∀ U, 0 ≤ g U) :
    (1 - 241 * (k : ℝ) * ((k : ℝ) - 1) / (2 * (Fintype.card E : ℝ)))
        * Probability.avgOn (legitTuples inst k) g
      ≤ Probability.avgOn (Finset.univ.powersetCard k : Finset (Finset E)) g := by
  classical
  have hsub : legitTuples inst k ⊆ (Finset.univ.powersetCard k : Finset (Finset E)) := by
    intro U hU
    exact Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, card_of_mem_legitTuples hU⟩
  have hsum : ∑ U ∈ legitTuples inst k, g U
      ≤ ∑ U ∈ (Finset.univ.powersetCard k : Finset (Finset E)), g U :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun U _ _ => hg U)
  have hSL : (0 : ℝ) ≤ ∑ U ∈ legitTuples inst k, g U := Finset.sum_nonneg fun U _ => hg U
  have hAnn : 0 ≤ Probability.avgOn (Finset.univ.powersetCard k : Finset (Finset E)) g :=
    Probability.avgOn_nonneg_of_nonneg _ _ fun U _ => hg U
  have hNcard : ((Finset.univ.powersetCard k : Finset (Finset E))).card
      = (Fintype.card E).choose k := by
    rw [Finset.card_powersetCard, Finset.card_univ]
  rcases Nat.eq_zero_or_pos (legitTuples inst k).card with hL0 | hLpos
  · have hzero : Probability.avgOn (legitTuples inst k) g = 0 := by
      simp only [Probability.avgOn, hL0, ↓reduceDIte]
    rw [hzero, mul_zero]
    exact hAnn
  · have hNpos : 0 < ((Finset.univ.powersetCard k : Finset (Finset E))).card :=
      lt_of_lt_of_le hLpos (Finset.card_le_card hsub)
    have hLR : (0 : ℝ) < ((legitTuples inst k).card : ℝ) := by exact_mod_cast hLpos
    have hNR : (0 : ℝ) < (((Finset.univ.powersetCard k : Finset (Finset E))).card : ℝ) := by
      exact_mod_cast hNpos
    have hLne : ¬ (legitTuples inst k).card = 0 := by omega
    have hNne : ¬ ((Finset.univ.powersetCard k : Finset (Finset E))).card = 0 := by omega
    have hAv : Probability.avgOn (legitTuples inst k) g
        = (∑ U ∈ legitTuples inst k, g U) / ((legitTuples inst k).card : ℝ) := by
      simp only [Probability.avgOn, hLne, ↓reduceDIte]
    have hAv2 : Probability.avgOn (Finset.univ.powersetCard k : Finset (Finset E)) g
        = (∑ U ∈ (Finset.univ.powersetCard k : Finset (Finset E)), g U)
            / (((Finset.univ.powersetCard k : Finset (Finset E))).card : ℝ) := by
      simp only [Probability.avgOn, hNne, ↓reduceDIte]
    have hcg : (1 - 241 * (k : ℝ) * ((k : ℝ) - 1) / (2 * (Fintype.card E : ℝ)))
          * (((Finset.univ.powersetCard k : Finset (Finset E))).card : ℝ)
        ≤ ((legitTuples inst k).card : ℝ) := by
      rw [hNcard]
      exact card_legitTuples_ge hreg hm k hk
    have h1 : (1 - 241 * (k : ℝ) * ((k : ℝ) - 1) / (2 * (Fintype.card E : ℝ)))
        ≤ ((legitTuples inst k).card : ℝ)
            / (((Finset.univ.powersetCard k : Finset (Finset E))).card : ℝ) := by
      rw [le_div_iff₀ hNR]
      exact hcg
    have haL : (0 : ℝ) ≤ (∑ U ∈ legitTuples inst k, g U) / ((legitTuples inst k).card : ℝ) :=
      div_nonneg hSL hLR.le
    rw [hAv, hAv2]
    calc (1 - 241 * (k : ℝ) * ((k : ℝ) - 1) / (2 * (Fintype.card E : ℝ)))
          * ((∑ U ∈ legitTuples inst k, g U) / ((legitTuples inst k).card : ℝ))
        ≤ (((legitTuples inst k).card : ℝ)
              / (((Finset.univ.powersetCard k : Finset (Finset E))).card : ℝ))
            * ((∑ U ∈ legitTuples inst k, g U) / ((legitTuples inst k).card : ℝ)) :=
          mul_le_mul_of_nonneg_right h1 haL
      _ = (∑ U ∈ legitTuples inst k, g U)
            / (((Finset.univ.powersetCard k : Finset (Finset E))).card : ℝ) := by
          field_simp
      _ ≤ (∑ U ∈ (Finset.univ.powersetCard k : Finset (Finset E)), g U)
            / (((Finset.univ.powersetCard k : Finset (Finset E))).card : ℝ) := by
          gcongr

open Boolean
omit [DecidableEq E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
/-- **`satFrac g ≤ s` caps the satisfied equations, in any subset.**  At most `s|E|` equations of
`A` satisfy `g`, so at least `|A| - s|E|` fail it. -/
theorem le_card_filter_not_satisfies {s : ℝ} {g : Space ι} (hsat : inst.satFrac g ≤ s)
    (hm : 0 < Fintype.card E) (A : Finset E) :
    (A.card : ℝ) - s * Fintype.card E
      ≤ ((A.filter fun e => ¬ inst.Satisfies g e).card : ℝ) := by
  classical
  have hmR : (0 : ℝ) < (Fintype.card E : ℝ) := by exact_mod_cast hm
  have hdiv : ((Finset.univ.filter fun e => inst.Satisfies g e).card : ℝ)
      / (Fintype.card E : ℝ) ≤ s := by simpa [satFrac] using hsat
  rw [div_le_iff₀ hmR] at hdiv
  have hsplit : (A.filter fun e => inst.Satisfies g e).card
      + (A.filter fun e => ¬ inst.Satisfies g e).card = A.card :=
    Finset.card_filter_add_card_filter_not _
  have hle : (A.filter fun e => inst.Satisfies g e).card
      ≤ (Finset.univ.filter fun e => inst.Satisfies g e).card := by
    refine Finset.card_le_card fun e he => ?_
    rw [Finset.mem_filter] at he ⊢
    exact ⟨Finset.mem_univ e, he.2⟩
  have hleR : ((A.filter fun e => inst.Satisfies g e).card : ℝ)
      ≤ ((Finset.univ.filter fun e => inst.Satisfies g e).card : ℝ) := by exact_mod_cast hle
  have hsplitR : ((A.filter fun e => inst.Satisfies g e).card : ℝ)
      + ((A.filter fun e => ¬ inst.Satisfies g e).card : ℝ) = (A.card : ℝ) := by
    exact_mod_cast hsplit
  linarith

omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
/-- **The first moment, pointwise in the advice.**  Regularity (`card_notExtends_le`) and the
instance-size clause `hsize` leave at least half of the `(1-s)`-fraction of failing equations
inside the legitimate extensions of `S`. -/
theorem le_sum_extSet_indicator {s : ℝ} (hs1 : s < 1) {k : ℕ} (hk : 1 ≤ k)
    (hreg : inst.IsRegular) {g : Space ι} (hsat : inst.satFrac g ≤ s)
    (hsize : (482 : ℝ) * k ≤ (1 - s) * Fintype.card E)
    {S : Finset E} (hS : S ∈ legitTuples inst (k - 1)) :
    (1 - s) / 2 * Fintype.card E
      ≤ ∑ e ∈ extSet inst k S, if inst.Satisfies g e then (0 : ℝ) else 1 := by
  classical
  have hs : (0 : ℝ) < 1 - s := by linarith
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hmR0 : (0 : ℝ) < (Fintype.card E : ℝ) := by nlinarith
  have hm : 0 < Fintype.card E := by exact_mod_cast hmR0
  have hcardS : S.card = k - 1 := card_of_mem_legitTuples hS
  have hA := card_notExtends_le hreg (legit_of_mem_legitTuples hS)
    (legitB_of_mem_legitTuples hS) (by omega : S.card + 1 = k)
  have hSk : S.card ≤ k := by omega
  have hAR : ((Fintype.card E : ℕ) : ℝ)
      ≤ ((extSet inst k S).card : ℝ) + 241 * (S.card : ℝ) := by exact_mod_cast hA
  have hSkR : ((S.card : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hSk
  have hsum : ∑ e ∈ extSet inst k S, (if inst.Satisfies g e then (0 : ℝ) else 1)
      = (((extSet inst k S).filter fun e => ¬ inst.Satisfies g e).card : ℝ) := by
    rw [Finset.card_filter]
    push_cast
    exact Finset.sum_congr rfl fun e _ => by split_ifs <;> simp
  rw [hsum]
  have hfail := le_card_filter_not_satisfies hsat hm (extSet inst k S)
  nlinarith [hfail, hAR, hSkR, hsize]

open Grassmann Boolean
open Classical in
/-- `singledFailProb` depends on the tuple `U` only through the other coordinates `U.erase e₀`;
this is that dependence made explicit, so that the double count `sum_legitTuples_sum_erase`
applies to it. -/
def singledFailProbOn (inst : ThreeLin ι E) (β : ℝ) (q : ℕ)
    (s₂ : Finset ι → GrVertex q (Space ι) → Space ι) (S : Finset E) (e₀ : E) : ℝ :=
  wexp (restrictionFinset inst S) (restrictionWeight inst β S) fun p' =>
    Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι))
        (coordSpace (restrVars inst S p'))) fun Q =>
      if inst.Satisfies (singledAssign s₂ (restrVars inst S p') Q) e₀
        then (0 : ℝ) else 1

omit [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
theorem singledFailProb_eq (inst : ThreeLin ι E) (β : ℝ) (q : ℕ)
    (s₂ : Finset ι → GrVertex q (Space ι) → Space ι) (U : Finset E) (e₀ : E) :
    singledFailProb inst β q s₂ U e₀ = singledFailProbOn inst β q s₂ (U.erase e₀) e₀ := rfl

open Grassmann Boolean
omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
/-- Both integration stages are linear, so a sum over equations may be taken inside them. -/
theorem sum_extSet_singledFailProbOn_eq (inst : ThreeLin ι E) (β : ℝ) (q k : ℕ)
    (s₂ : Finset ι → GrVertex q (Space ι) → Space ι) (S : Finset E) :
    ∑ e ∈ extSet inst k S, singledFailProbOn inst β q s₂ S e
      = wexp (restrictionFinset inst S) (restrictionWeight inst β S) fun p' =>
          Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι))
              (coordSpace (restrVars inst S p'))) fun Q =>
            ∑ e ∈ extSet inst k S,
              if inst.Satisfies (singledAssign s₂ (restrVars inst S p') Q) e
                then (0 : ℝ) else 1 := by
  rw [show (fun p' => Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι))
          (coordSpace (restrVars inst S p'))) fun Q =>
            ∑ e ∈ extSet inst k S,
              if inst.Satisfies (singledAssign s₂ (restrVars inst S p') Q) e
                then (0 : ℝ) else 1)
      = (fun p' => ∑ e ∈ extSet inst k S,
          Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι))
            (coordSpace (restrVars inst S p'))) fun Q =>
              if inst.Satisfies (singledAssign s₂ (restrVars inst S p') Q) e
                then (0 : ℝ) else 1)
      from funext fun p' => avgOn_sum _ _ _, wexp_sum]
  rfl

open Grassmann Boolean
omit [Fintype (Space ι)] in
open Classical in
/-- **The first moment at a fixed `(k-1)`-tuple.**  Both integration stages are averages of a
quantity bounded below by `(1-s)|E|/2` pointwise (`le_sum_extSet_indicator`); the advice window is
nonempty because `q < k ≤ |V₀|` on the restrictions of nonzero weight. -/
theorem le_sum_extSet_singledFailProbOn {s β : ℝ} (hs1 : s < 1) (h0 : 0 ≤ β) (h1 : β ≤ 1)
    {q k : ℕ} (hqk : q < k) (hk : 1 ≤ k) (hreg : inst.IsRegular)
    (hsat : ∀ x : Space ι, inst.satFrac x ≤ s)
    (hsize : (482 : ℝ) * k ≤ (1 - s) * Fintype.card E)
    (s₂ : Finset ι → GrVertex q (Space ι) → Space ι)
    {S : Finset E} (hS : S ∈ legitTuples inst (k - 1)) :
    (1 - s) / 2 * Fintype.card E
      ≤ ∑ e ∈ extSet inst k S, singledFailProbOn inst β q s₂ S e := by
  classical
  rw [sum_extSet_singledFailProbOn_eq]
  have hprob := isProbWeight_restrictionWeight (inst := inst) h0 h1 S
  have hcardS : S.card = k - 1 := card_of_mem_legitTuples hS
  have hlegit : inst.Legit S := legit_of_mem_legitTuples hS
  refine le_trans (le_of_eq (hprob.wexp_const ((1 - s) / 2 * Fintype.card E)).symm) ?_
  refine wexp_le_wexp_of_weight_ne_zero hprob fun p' _ hw => ?_
  have hvalid : inst.ValidRestriction S (toRestriction S p') :=
    validRestriction_of_restrictionWeight_ne_zero hw
  have hle := le_card_restrictVars hlegit hvalid
  have hVeq : (restrVars inst S p').card
      = (restrictVars inst S (toRestriction S p')).card := rfl
  have hcardV : q ≤ (restrVars inst S p').card := by omega
  exact const_le_avgOn (zoom_coordSpace_nonempty hcardV) fun Q _ =>
    le_sum_extSet_indicator hs1 hk hreg (hsat _) hsize hS

-- The first moment is the step that needs an instance-size hypothesis, and `hsize` is it
-- (without it the question is `RigidRegimeClaim`).
-- `satFrac g ≤ s` bounds the failing fraction of `g` in the *uniform* measure on `E`, but what
-- the game tests is the law of the singled-out equation `e₀` *conditioned on the rest of `U`
-- being legitimate*, and that conditioning is not innocuous: it is exactly what `ceInst`
-- exploits.  Regularity caps the conflict degree — for a legit `S` with `|S| = k-1` the set
-- `A S := {e | S ∪ {e} ∈ legitTuples inst k}` misses at most `(k-1) + 3·5·(k-1) +
-- 3·5·3·5·(k-1) ≤ 241k` equations (`IsRegular.degree = 5`, `card_vars = 3`, the three buckets
-- being `e ∈ S`, `e` shares a variable with `S`, `e` violates `LegitB` against `S`) — but that
-- still leaves an additive `241k/|E|` loss, so the failing fraction inside `A S` is only
-- `≥ (1-s) - 241k/|E|`, and one needs `482k ≤ (1-s)|E|` to halve it.  Regularity alone does not
-- deliver near-uniformity; `hsize` is the H4 clause of `UniqueGames/DKKMS/ERRATA.md` E2, which records DKKMS
-- assuming the instance large relative to `k`.  At `lem_s` it is discharged from `k ^ 3 ≤ I.n`
-- and regularity (`size_clause_of_sq_le_card`).
--
-- The proof: the counting is `card_notExtends_le` (via `blockSet`, the distance-two
-- neighbourhood), the double count is `sum_legitTuples_sum_erase` (`Finset.sum_sigma'` plus
-- `Finset.sum_nbij'` against `U ↦ (U.erase e, e)`), the `S`-dependence is isolated in
-- `singledFailProbOn` (`singledFailProb_eq`: `singledFailProb` sees `U` only through
-- `U.erase e₀`), and the pointwise bound is `le_sum_extSet_indicator`.
omit [Fintype (Space ι)] in
/-- **The first moment.**  Averaged over legitimate tuples, the expected number of coordinates
whose equation fails the global assignment read off the others is at least `(1-s)k/2`.

`hqk : q < k` is necessary, for the same reason `le_outerRejectExp_of_satFrac_le` needs `hne`:
`singledFailProb` averages over the advice window `Gr(X_{V₀}, q)`, which is **empty** when
`q > |V₀|`, and `Probability.avgOn ∅ = 0`.  With `q > 3(k-1)` every window is empty, so the
right-hand side is `0` while the left-hand side is positive.  It costs nothing:
`le_outerRejectExp_of_satFrac_le_of_size`, the only use, already carries `q < k`. -/
theorem le_avgOn_sum_singledFailProb {s β : ℝ} (hs1 : s < 1) (h0 : 0 ≤ β) (h1 : β ≤ 1) {q k : ℕ}
    (hqk : q < k) (hne : (legitTuples inst k).Nonempty) (hreg : inst.IsRegular)
    (hsat : ∀ x : Space ι, inst.satFrac x ≤ s)
    (hsize : (482 : ℝ) * k ≤ (1 - s) * Fintype.card E)
    (s₂ : Finset ι → GrVertex q (Space ι) → Space ι) :
    (1 - s) / 2 * k
      ≤ Probability.avgOn (legitTuples inst k)
          (fun U => ∑ e₀ ∈ U, singledFailProb inst β q s₂ U e₀) := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [Nat.cast_zero, mul_zero]
    refine const_le_avgOn hne fun U hU => ?_
    rw [show U = ∅ from Finset.card_eq_zero.1 (card_of_mem_legitTuples hU)]
    simp
  have hs : (0 : ℝ) < 1 - s := by linarith
  have hcard0 : 0 < (legitTuples inst k).card := Finset.card_pos.2 hne
  have hNR : (0 : ℝ) < ((legitTuples inst k).card : ℝ) := by exact_mod_cast hcard0
  -- the two double counts, both instances of `sum_legitTuples_sum_erase`
  have hone := sum_legitTuples_sum_erase (inst := inst) hk (fun _ _ => (1 : ℝ))
  have hL : ∑ U ∈ legitTuples inst k, ∑ _e ∈ U, (1 : ℝ)
      = (k : ℝ) * ((legitTuples inst k).card : ℝ) := by
    rw [Finset.sum_congr rfl fun U hU => by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_of_mem_legitTuples hU],
      Finset.sum_const, nsmul_eq_mul]
    ring
  have hRc : ∑ S ∈ legitTuples inst (k - 1), ∑ _e ∈ extSet inst k S, (1 : ℝ)
      = ∑ S ∈ legitTuples inst (k - 1), ((extSet inst k S).card : ℝ) :=
    Finset.sum_congr rfl fun S _ => by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hextle : ∑ S ∈ legitTuples inst (k - 1), ((extSet inst k S).card : ℝ)
      ≤ ((legitTuples inst (k - 1)).card : ℝ) * (Fintype.card E : ℝ) := by
    have h1' : ∑ S ∈ legitTuples inst (k - 1), ((extSet inst k S).card : ℝ)
        ≤ ∑ _S ∈ legitTuples inst (k - 1), (Fintype.card E : ℝ) :=
      Finset.sum_le_sum fun S _ => by exact_mod_cast Finset.card_le_univ (extSet inst k S)
    rwa [Finset.sum_const, nsmul_eq_mul] at h1'
  have hcount : (k : ℝ) * ((legitTuples inst k).card : ℝ)
      ≤ ((legitTuples inst (k - 1)).card : ℝ) * (Fintype.card E : ℝ) := by
    rw [← hL, hone, hRc]; exact hextle
  -- the per-tuple first moment, summed over the `(k-1)`-tuples
  have hsum := Finset.sum_le_sum fun S (hS : S ∈ legitTuples inst (k - 1)) =>
    le_sum_extSet_singledFailProbOn hs1 h0 h1 hqk hk hreg hsat hsize s₂ hS
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have hbij := sum_legitTuples_sum_erase (inst := inst) hk (singledFailProbOn inst β q s₂)
  have hkey : (1 - s) / 2 * (k : ℝ) * ((legitTuples inst k).card : ℝ)
      ≤ ∑ U ∈ legitTuples inst k, ∑ e₀ ∈ U, singledFailProb inst β q s₂ U e₀ := by
    simp only [singledFailProb_eq]
    rw [hbij]
    nlinarith [hsum, hcount, hs]
  unfold Probability.avgOn
  rw [dite_eq_right (by omega : (legitTuples inst k).card ≠ 0), le_div_iff₀ hNR]
  exact hkey

/-- The absolute constant of KMS step 1 in the *subspace*-advice model.  It is smaller than the
`(1-s)/3` of KMS, and necessarily so: the trivial-advice event has density `2^{-(q+1)}` rather
than `2^{-q}`, and the `k` per-coordinate rejection events share the advice `Q`, so they are
neither disjoint nor independent and the accumulation is a second-moment (Chung–Erdős) step, not
a sum.  No later result depends on the value: `outerValue_le_one_sub_linear` existentially
quantifies the constant and `outer_soundness_core` only uses `0 < a ≤ 1`. -/
def outerRejectConst (s : ℝ) : ℝ := min 1 ((1 - s) ^ 2 / 864)

theorem outerRejectConst_pos {s : ℝ} (hs1 : s < 1) : 0 < outerRejectConst s := by
  have hs : 0 < 1 - s := by linarith
  exact lt_min one_pos (by positivity)

theorem outerRejectConst_le_one (s : ℝ) : outerRejectConst s ≤ 1 := min_le_left _ _

omit [DecidableEq E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- `satFrac` is a quotient of cardinalities, hence nonnegative, so any `s` dominating it at every
assignment is itself nonnegative.  With `hs1 : s < 1` this pins `1 - s` into `(0, 1]`, which is
what makes `outerRejectConst s = (1-s)²/864` (rather than the `min` biting) and what the
small-`k` arithmetic below needs. -/
theorem nonneg_of_satFrac_le {s : ℝ} (hsat : ∀ x : Space ι, inst.satFrac x ≤ s) : 0 ≤ s :=
  le_trans (by unfold ThreeLin.satFrac; positivity) (hsat 0)

omit [Fintype (Space ι)] in
/-- **The one-coordinate rejection bound, averaged over the legitimate tuples.**  Summing
`singledFailProb_le_rejInner` over the `k` coordinates of a fixed `U` gives
`c · ∑_{e₀ ∈ U} singledFailProb ≤ k · rejInner U` with `c = (β/3)·2^{-(q+1)}`, because the `k`
per-coordinate rejection events all sit inside the *same* rejection probability `rejInner U` and
are simply added.  Averaging over `U` and feeding the first moment
`le_avgOn_sum_singledFailProb` therefore cancels the factor `k` and leaves the `k`-free bound
below.

Recovering the factor `k` — i.e. `min 1 (βk/2^q)` rather than `β/2^q` — is the accumulation step
of the second-moment section below: the `k` events are neither disjoint nor independent (they
share the advice `Q`), so a second-moment (Chung–Erdős / Bonferroni) argument is needed and a
plain sum will not do. -/
theorem le_outerRejectExp_single_coord {s β : ℝ} (hs1 : s < 1) (h0 : 0 ≤ β) (h1 : β ≤ 1)
    {q k : ℕ} (hqk : q < k) (hne : (legitTuples inst k).Nonempty) (hreg : inst.IsRegular)
    (hsat : ∀ x : Space ι, inst.satFrac x ≤ s)
    (hsize : (482 : ℝ) * k ≤ (1 - s) * Fintype.card E)
    (s₁ : Finset E → GrVertex q (Space ι) → Space ι)
    (s₂ : Finset ι → GrVertex q (Space ι) → Space ι) :
    β / 3 / 2 ^ (q + 1) * ((1 - s) / 2) ≤ outerRejectExp inst β q k s₁ s₂ := by
  classical
  have hk : 0 < k := lt_of_le_of_lt (Nat.zero_le q) hqk
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  set c : ℝ := β / 3 / 2 ^ (q + 1) with hcdef
  have hc0 : (0 : ℝ) ≤ c := by rw [hcdef]; positivity
  have hpt : ∀ U ∈ legitTuples inst k,
      c * ∑ e₀ ∈ U, singledFailProb inst β q s₂ U e₀
        ≤ (k : ℝ) * rejInner inst β q s₁ s₂ U := by
    intro U hU
    rw [Finset.mul_sum]
    calc ∑ e₀ ∈ U, c * singledFailProb inst β q s₂ U e₀
        ≤ ∑ _e₀ ∈ U, rejInner inst β q s₁ s₂ U :=
          Finset.sum_le_sum fun e₀ he₀ => singledFailProb_le_rejInner h0 h1 hqk hU he₀ s₁ s₂
      _ = (k : ℝ) * rejInner inst β q s₁ s₂ U := by
          rw [Finset.sum_const, nsmul_eq_mul, card_of_mem_legitTuples hU]
  have hmono := avgOn_le_avgOn (legitTuples inst k) hpt
  rw [avgOn_const_mul, avgOn_const_mul] at hmono
  have hfirst := le_avgOn_sum_singledFailProb hs1 h0 h1 hqk hne hreg hsat hsize s₂
  rw [outerRejectExp_eq_avgOn_rejInner]
  have hscaled := mul_le_mul_of_nonneg_left hfirst hc0
  have hkey : (k : ℝ) * (c * ((1 - s) / 2))
      ≤ (k : ℝ) * Probability.avgOn (legitTuples inst k) (rejInner inst β q s₁ s₂) := by nlinarith
  exact le_of_mul_le_mul_left hkey hkR

/-- The arithmetic of the small-`k` regime.  When `(1-s)k ≤ 72` the `k`-free bound
`le_outerRejectExp_single_coord` already dominates the target, because
`outerRejectConst s ≤ (1-s)²/864` and `min 1 (βk/2^q) ≤ βk/2^q`. -/
theorem outerRejectConst_mul_min_le_single {s β : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (hβ0 : 0 ≤ β)
    {q k : ℕ} (hsmall : (1 - s) * k ≤ 72) :
    outerRejectConst s * min 1 (β * k / 2 ^ q) ≤ β / 3 / 2 ^ (q + 1) * ((1 - s) / 2) := by
  have h1s : (0 : ℝ) < 1 - s := by linarith
  have hle1 : (1 : ℝ) - s ≤ 1 := by linarith
  have ht : (0 : ℝ) < 2 ^ q := by positivity
  have hkR : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hmin1 : min (1 : ℝ) (β * k / 2 ^ q) ≤ β * k / 2 ^ q := min_le_right _ _
  have hmin0 : (0 : ℝ) ≤ min (1 : ℝ) (β * k / 2 ^ q) :=
    le_min zero_le_one (by positivity)
  have hconst : outerRejectConst s ≤ (1 - s) ^ 2 / 864 := min_le_right _ _
  have hconst0 : (0 : ℝ) ≤ outerRejectConst s := le_of_lt (outerRejectConst_pos hs1)
  have hnum : (1 - s) ^ 2 / 864 * (β * k) ≤ β / 3 / 2 * ((1 - s) / 2) := by
    nlinarith [mul_nonneg (mul_nonneg hβ0 h1s.le) (sub_nonneg.2 hsmall)]
  calc outerRejectConst s * min (1 : ℝ) (β * k / 2 ^ q)
      ≤ (1 - s) ^ 2 / 864 * (β * k / 2 ^ q) :=
        mul_le_mul hconst hmin1 hmin0 (by positivity)
    _ = (1 - s) ^ 2 / 864 * (β * k) / 2 ^ q := by ring
    _ ≤ β / 3 / 2 * ((1 - s) / 2) / 2 ^ q := by gcongr
    _ = β / 3 / 2 ^ (q + 1) * ((1 - s) / 2) := by rw [pow_succ]; ring

/-! ### The second-moment accumulation

`innerExp` factors out the two-stage average nested inside `rejInner` (weighted restriction, then
uniform advice), so it can be applied to integrands other than the accept/reject indicator — in
particular to the count `N` of coordinates that are singled out, hidden from the advice, and
rejecting, and to its square. -/

open Boolean Grassmann
open Classical in
/-- **A reusable name for the two-stage average nested inside `rejInner`.**  `rejInner` is the
special case `g p Q := if outerAccepts … then 0 else 1` (`rejInner_eq_innerExp`); the
second-moment accumulation needs the *same* two-stage average applied to other integrands. -/
def innerExp (inst : ThreeLin ι E) (β : ℝ) (q : ℕ) (U : Finset E)
    (g : (∀ e ∈ U, Option ι) → GrVertex q (Space ι) → ℝ) : ℝ :=
  wexp (restrictionFinset inst U) (restrictionWeight inst β U) fun p =>
    Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι)) (coordSpace (restrVars inst U p))) fun Q => g p Q

open Boolean Grassmann
omit [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
theorem rejInner_eq_innerExp (β : ℝ) (q : ℕ)
    (s₁ : Finset E → GrVertex q (Space ι) → Space ι)
    (s₂ : Finset ι → GrVertex q (Space ι) → Space ι) (U : Finset E) :
    rejInner inst β q s₁ s₂ U
      = innerExp inst β q U (fun p Q =>
          if outerAccepts inst U (restrVars inst U p) (s₁ U Q) (s₂ (restrVars inst U p) Q)
            then (0 : ℝ) else 1) := rfl

omit [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- **`innerExp` is additive in its integrand.** -/
theorem innerExp_add (β : ℝ) (q : ℕ) (U : Finset E)
    (g h : (∀ e ∈ U, Option ι) → GrVertex q (Space ι) → ℝ) :
    innerExp inst β q U (fun p Q => g p Q + h p Q)
      = innerExp inst β q U g + innerExp inst β q U h := by
  classical
  simp only [innerExp]
  rw [← wexp_add]
  exact congrArg (wexp _ _) (funext fun p => avgOn_add _ _ _)

omit [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- **`innerExp` is homogeneous.** -/
theorem innerExp_const_mul (β : ℝ) (q : ℕ) (U : Finset E) (c : ℝ)
    (g : (∀ e ∈ U, Option ι) → GrVertex q (Space ι) → ℝ) :
    innerExp inst β q U (fun p Q => c * g p Q) = c * innerExp inst β q U g := by
  classical
  simp only [innerExp]
  rw [← wexp_const_mul]
  exact congrArg (wexp _ _) (funext fun p => avgOn_const_mul _ _ _)

omit [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- **`innerExp` commutes with a finite sum in its integrand.** -/
theorem innerExp_sum (β : ℝ) (q : ℕ) (U : Finset E) {γ : Type*} (J : Finset γ)
    (g : γ → (∀ e ∈ U, Option ι) → GrVertex q (Space ι) → ℝ) :
    innerExp inst β q U (fun p Q => ∑ j ∈ J, g j p Q) = ∑ j ∈ J, innerExp inst β q U (g j) := by
  classical
  simp only [innerExp]
  rw [← wexp_sum]
  exact congrArg (wexp _ _) (funext fun p => avgOn_sum _ _ _)

omit [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- **`innerExp` is monotone in its integrand.** -/
theorem innerExp_le_innerExp {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) (q : ℕ) (U : Finset E)
    {g h : (∀ e ∈ U, Option ι) → GrVertex q (Space ι) → ℝ}
    (hgh : ∀ p ∈ restrictionFinset inst U, ∀ Q ∈
        zoom q (⊥ : Submodule F2 (Space ι)) (coordSpace (restrVars inst U p)), g p Q ≤ h p Q) :
    innerExp inst β q U g ≤ innerExp inst β q U h := by
  classical
  simp only [innerExp]
  refine (isProbWeight_restrictionWeight h0 h1 U).wexp_le_wexp fun p hp => ?_
  exact avgOn_le_avgOn _ fun Q hQ => hgh p hp Q hQ

omit [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- **`innerExp` is nonnegative on a nonnegative integrand.** -/
theorem innerExp_nonneg {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) (q : ℕ) (U : Finset E)
    {g : (∀ e ∈ U, Option ι) → GrVertex q (Space ι) → ℝ}
    (hg : ∀ p ∈ restrictionFinset inst U, ∀ Q ∈
        zoom q (⊥ : Submodule F2 (Space ι)) (coordSpace (restrVars inst U p)), 0 ≤ g p Q) :
    0 ≤ innerExp inst β q U g := by
  classical
  simp only [innerExp]
  exact (isProbWeight_restrictionWeight h0 h1 U).wexp_nonneg fun p hp =>
    Probability.avgOn_nonneg_of_nonneg _ _ fun Q hQ => hg p hp Q hQ

/-- **The pure-arithmetic core of Bonferroni's inequality.**  For a *natural number* `N`,
`N - N(N-1)/2 ≤ 1`.  This is equivalent to `(N-1)(N-2) ≥ 0`, which holds at every integer but
not for a general real `N`: `N = 1.5` gives `1.5 - 1.5·0.5/2 = 1.125 > 1`. -/
theorem real_bonferroni_le (N : ℕ) : (N : ℝ) - (N : ℝ) * ((N : ℝ) - 1) / 2 ≤ 1 := by
  rcases N with _ | _ | n
  · norm_num
  · norm_num
  · have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    push_cast
    nlinarith [sq_nonneg (n : ℝ)]

/-- **Bonferroni's inequality, summed.**  If `X` is `{0,1}`-valued on `s` and `REJ` is a `{0,1}`
value forced to `1` whenever some `X a = 1`, then `(3/2)∑X - (1/2)∑∑ X⊗X ≤ REJ`.  This is
`1_{N>0} ≥ N - N(N-1)/2` (`real_bonferroni_le`) rearranged via `N - N(N-1)/2 = (3/2)N - (1/2)N²`
and `N² = (∑X)² = ∑∑ X⊗X`, combined with `1_{N>0} ≤ REJ`. -/
theorem sum_bonferroni_le {α : Type*} (s : Finset α) (X : α → ℝ) (REJ : ℝ)
    (hX : ∀ a ∈ s, X a = 0 ∨ X a = 1) (hREJ : REJ = 0 ∨ REJ = 1)
    (himp : (∃ a ∈ s, X a = 1) → REJ = 1) :
    (3 / 2 : ℝ) * (∑ a ∈ s, X a) - (1 / 2) * ∑ a ∈ s, ∑ b ∈ s, X a * X b ≤ REJ := by
  classical
  have hid : (3 / 2 : ℝ) * (∑ a ∈ s, X a) - (1 / 2) * ∑ a ∈ s, ∑ b ∈ s, X a * X b
      = (∑ a ∈ s, X a) - (∑ a ∈ s, X a) * ((∑ a ∈ s, X a) - 1) / 2 := by
    rw [← Finset.sum_mul_sum]; ring
  rw [hid]
  set N : ℕ := (s.filter (fun a => X a = 1)).card with hNdef
  have hXsum : ∑ a ∈ s, X a = (N : ℝ) := by
    rw [hNdef, Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun a ha => ?_
    rcases hX a ha with h0 | h1
    · rw [h0]; simp
    · rw [h1]; simp
  rw [hXsum]
  rcases Nat.eq_zero_or_pos N with hN0 | hNpos
  · rw [hN0]
    rcases hREJ with h | h <;> rw [h] <;> norm_num
  · have hex : ∃ a ∈ s, X a = 1 := by
      have hne : (s.filter (fun a => X a = 1)).Nonempty := Finset.card_pos.1 (hNdef ▸ hNpos)
      obtain ⟨a, ha⟩ := hne
      exact ⟨a, (Finset.mem_filter.1 ha).1, (Finset.mem_filter.1 ha).2⟩
    rw [himp hex]
    exact real_bonferroni_le N

open Grassmann Boolean
open Classical in
/-- **The per-sample `e₀`-summand of the count `N`.**  Fix a legitimate `U`, a full
restriction `p` of `U` (not just of `U.erase e₀` as `singledFailProb` does) and an advice `Q` drawn
from the *full* window `Gr(X_V, q)` with `V = restrVars inst U p` (again unlike `singledFailProb`,
which only sees the smaller `Gr(X_{V₀}, q)`).  The indicator is `1` exactly when: `e₀` is singled
out by `p` at some variable `x`; `Q` is *hidden* from `x`, i.e. `Q ≤ X_{V \ {x}}`; and the round at
`(U, p, Q)` rejects.  Summed over `e₀ ∈ U` it is the count `singledCount` that the second-moment
argument of `le_outerRejectExp_of_satFrac_le_of_size_of_many` calls `N`. -/
def singledHiddenRejectInd (inst : ThreeLin ι E) (_β : ℝ) (q : ℕ)
    (s₁ : Finset E → GrVertex q (Space ι) → Space ι)
    (s₂ : Finset ι → GrVertex q (Space ι) → Space ι) (U : Finset E)
    (p : ∀ e ∈ U, Option ι) (Q : GrVertex q (Space ι)) (e₀ : E) : ℝ :=
  if h : e₀ ∈ U then
    match p e₀ h with
    | none => 0
    | some x =>
      if (Q : Submodule F2 (Space ι)) ≤ coordSpace ((restrVars inst U p).erase x) ∧
          ¬ outerAccepts inst U (restrVars inst U p) (s₁ U Q) (s₂ (restrVars inst U p) Q)
        then (1 : ℝ) else 0
  else 0

omit [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- `singledHiddenRejectInd` is `{0,1}`-valued. -/
theorem singledHiddenRejectInd_eq_zero_or_one (_β : ℝ) (q : ℕ)
    (s₁ : Finset E → GrVertex q (Space ι) → Space ι)
    (s₂ : Finset ι → GrVertex q (Space ι) → Space ι) (U : Finset E)
    (p : ∀ e ∈ U, Option ι) (Q : GrVertex q (Space ι)) (e₀ : E) :
    singledHiddenRejectInd inst β q s₁ s₂ U p Q e₀ = 0
      ∨ singledHiddenRejectInd inst β q s₁ s₂ U p Q e₀ = 1 := by
  classical
  unfold singledHiddenRejectInd
  split
  · split
    · left; rfl
    · split <;> [right; left] <;> rfl
  · left; rfl

omit [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- If `singledHiddenRejectInd` is `1` at `e₀`, the round at `(U, p, Q)` rejects — this is the
whole content of "`N > 0` implies reject": the count is a sum of these indicators, so a positive
count forces some `e₀`'s indicator to be `1`, hence forces the (`e₀`-independent) global rejection
event. -/
theorem outerAccepts_false_of_singledHiddenRejectInd_eq_one {β : ℝ} {q : ℕ}
    {s₁ : Finset E → GrVertex q (Space ι) → Space ι}
    {s₂ : Finset ι → GrVertex q (Space ι) → Space ι} {U : Finset E}
    {p : ∀ e ∈ U, Option ι} {Q : GrVertex q (Space ι)} {e₀ : E}
    (h1 : singledHiddenRejectInd inst β q s₁ s₂ U p Q e₀ = 1) :
    ¬ outerAccepts inst U (restrVars inst U p) (s₁ U Q) (s₂ (restrVars inst U p) Q) := by
  classical
  unfold singledHiddenRejectInd at h1
  split at h1
  · next h he₀ =>
    split at h1
    · simp at h1
    · next x _ =>
      split at h1
      · next hand => exact hand.2
      · simp at h1
  · simp at h1

omit [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- **`innerExp` is additive-in-reverse** (a `sub` companion to `innerExp_add`, since the
Bonferroni assembly needs a subtraction, not just addition of a negated integrand). -/
theorem innerExp_sub (β : ℝ) (q : ℕ) (U : Finset E)
    (g h : (∀ e ∈ U, Option ι) → GrVertex q (Space ι) → ℝ) :
    innerExp inst β q U (fun p Q => g p Q - h p Q)
      = innerExp inst β q U g - innerExp inst β q U h := by
  classical
  have hadd := innerExp_add (inst := inst) β q U g (fun p Q => -h p Q)
  have hneg := innerExp_const_mul (inst := inst) β q U (-1) h
  simp only [neg_one_mul] at hneg
  have heq : (fun p Q => g p Q - h p Q) = (fun p Q => g p Q + (fun p Q => -h p Q) p Q) := by
    funext p Q; ring
  rw [heq, hadd, hneg]
  ring

open Boolean Grassmann
omit [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
/-- **The per-`U` Bonferroni bound.**  Combines the pointwise fact `sum_bonferroni_le` (applied to
`singledHiddenRejectInd`, which is `{0,1}`-valued by `singledHiddenRejectInd_eq_zero_or_one` and
forces rejection by `outerAccepts_false_of_singledHiddenRejectInd_eq_one`) with the linearity of
`innerExp` (`innerExp_sum`, `innerExp_const_mul`, `innerExp_sub`) and its monotonicity
(`innerExp_le_innerExp`) to integrate the pointwise bound over the whole two-stage average.  The
two `innerExp` moments on the right are bounded separately. -/
theorem key_bonferroni_rejInner {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) (q : ℕ)
    (s₁ : Finset E → GrVertex q (Space ι) → Space ι)
    (s₂ : Finset ι → GrVertex q (Space ι) → Space ι) (U : Finset E) :
    (3 / 2 : ℝ) * ∑ e₀ ∈ U, innerExp inst β q U
        (fun p Q => singledHiddenRejectInd inst β q s₁ s₂ U p Q e₀)
      - (1 / 2) * ∑ e₀ ∈ U, ∑ e₁ ∈ U, innerExp inst β q U
          (fun p Q => singledHiddenRejectInd inst β q s₁ s₂ U p Q e₀
            * singledHiddenRejectInd inst β q s₁ s₂ U p Q e₁)
      ≤ rejInner inst β q s₁ s₂ U := by
  classical
  have hT : ∑ e₀ ∈ U, innerExp inst β q U
      (fun p Q => singledHiddenRejectInd inst β q s₁ s₂ U p Q e₀)
      = innerExp inst β q U (fun p Q => ∑ e₀ ∈ U, singledHiddenRejectInd inst β q s₁ s₂ U p Q e₀) :=
    (innerExp_sum β q U U (fun e₀ p Q => singledHiddenRejectInd inst β q s₁ s₂ U p Q e₀)).symm
  have hTpairInner : ∀ e₀ ∈ U, ∑ e₁ ∈ U, innerExp inst β q U
        (fun p Q => singledHiddenRejectInd inst β q s₁ s₂ U p Q e₀
          * singledHiddenRejectInd inst β q s₁ s₂ U p Q e₁)
      = innerExp inst β q U (fun p Q => ∑ e₁ ∈ U,
          singledHiddenRejectInd inst β q s₁ s₂ U p Q e₀
            * singledHiddenRejectInd inst β q s₁ s₂ U p Q e₁) := fun e₀ _ =>
    (innerExp_sum β q U U (fun e₁ p Q => singledHiddenRejectInd inst β q s₁ s₂ U p Q e₀
      * singledHiddenRejectInd inst β q s₁ s₂ U p Q e₁)).symm
  have hTT : ∑ e₀ ∈ U, ∑ e₁ ∈ U, innerExp inst β q U
        (fun p Q => singledHiddenRejectInd inst β q s₁ s₂ U p Q e₀
          * singledHiddenRejectInd inst β q s₁ s₂ U p Q e₁)
      = innerExp inst β q U (fun p Q => ∑ e₀ ∈ U, ∑ e₁ ∈ U,
          singledHiddenRejectInd inst β q s₁ s₂ U p Q e₀
            * singledHiddenRejectInd inst β q s₁ s₂ U p Q e₁) := by
    rw [Finset.sum_congr rfl hTpairInner]
    exact (innerExp_sum β q U U (fun e₀ p Q => ∑ e₁ ∈ U,
      singledHiddenRejectInd inst β q s₁ s₂ U p Q e₀
        * singledHiddenRejectInd inst β q s₁ s₂ U p Q e₁)).symm
  rw [hT, hTT, rejInner_eq_innerExp, ← innerExp_const_mul, ← innerExp_const_mul, ← innerExp_sub]
  refine innerExp_le_innerExp h0 h1 q U fun p _ Q _ => ?_
  refine sum_bonferroni_le U (fun e₀ => singledHiddenRejectInd inst β q s₁ s₂ U p Q e₀) _
    (fun e₀ _ => singledHiddenRejectInd_eq_zero_or_one β q s₁ s₂ U p Q e₀) (by split <;> simp)
    fun ⟨e₀, _, hone⟩ => ?_
  rw [ite_eq_right (outerAccepts_false_of_singledHiddenRejectInd_eq_one hone)]

omit [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- The diagonal term of `Tpair` collapses to `T`: `singledHiddenRejectInd` is `{0,1}`-valued, so
its square is itself. -/
theorem singledHiddenRejectInd_mul_self {β : ℝ} {q : ℕ}
    (s₁ : Finset E → GrVertex q (Space ι) → Space ι)
    (s₂ : Finset ι → GrVertex q (Space ι) → Space ι) (U : Finset E)
    (p : ∀ e ∈ U, Option ι) (Q : GrVertex q (Space ι)) (e₀ : E) :
    singledHiddenRejectInd inst β q s₁ s₂ U p Q e₀ * singledHiddenRejectInd inst β q s₁ s₂ U p Q e₀
      = singledHiddenRejectInd inst β q s₁ s₂ U p Q e₀ := by
  rcases singledHiddenRejectInd_eq_zero_or_one β q s₁ s₂ U p Q e₀ with h | h <;> rw [h] <;> ring

omit [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- **KMS step 1's Bonferroni bound, with the diagonal collapsed.**  Rewriting
`key_bonferroni_rejInner`'s double sum as diagonal (`= T`) plus off-diagonal cancels the diagonal
against the `(3/2)T` term, leaving
`rejInner(U) ≥ Λ(N) - (1/2)·(off-diagonal pair mass)`. -/
theorem key_bonferroni_rejInner' {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) (q : ℕ)
    (s₁ : Finset E → GrVertex q (Space ι) → Space ι)
    (s₂ : Finset ι → GrVertex q (Space ι) → Space ι) (U : Finset E) :
    (∑ e₀ ∈ U, innerExp inst β q U
        (fun p Q => singledHiddenRejectInd inst β q s₁ s₂ U p Q e₀))
      - (1 / 2) * ∑ e₀ ∈ U, ∑ e₁ ∈ U.erase e₀, innerExp inst β q U
          (fun p Q => singledHiddenRejectInd inst β q s₁ s₂ U p Q e₀
            * singledHiddenRejectInd inst β q s₁ s₂ U p Q e₁)
      ≤ rejInner inst β q s₁ s₂ U := by
  classical
  have hsplit : ∀ e₀ ∈ U, ∑ e₁ ∈ U, innerExp inst β q U
        (fun p Q => singledHiddenRejectInd inst β q s₁ s₂ U p Q e₀
          * singledHiddenRejectInd inst β q s₁ s₂ U p Q e₁)
      = innerExp inst β q U (fun p Q => singledHiddenRejectInd inst β q s₁ s₂ U p Q e₀)
        + ∑ e₁ ∈ U.erase e₀, innerExp inst β q U
            (fun p Q => singledHiddenRejectInd inst β q s₁ s₂ U p Q e₀
              * singledHiddenRejectInd inst β q s₁ s₂ U p Q e₁) := by
    intro e₀ he₀
    rw [← Finset.insert_erase he₀, Finset.sum_insert (Finset.notMem_erase e₀ U),
      Finset.insert_erase he₀]
    congr 1
    exact congrArg (innerExp inst β q U) (funext fun p => funext fun Q =>
      singledHiddenRejectInd_mul_self s₁ s₂ U p Q e₀)
  have hkey := key_bonferroni_rejInner (inst := inst) h0 h1 q s₁ s₂ U
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib] at hkey
  have hle : (3 / 2 : ℝ) * ∑ e₀ ∈ U, innerExp inst β q U
        (fun p Q => singledHiddenRejectInd inst β q s₁ s₂ U p Q e₀)
      - (1 / 2) * ((∑ e₀ ∈ U, innerExp inst β q U
            (fun p Q => singledHiddenRejectInd inst β q s₁ s₂ U p Q e₀))
          + ∑ e₀ ∈ U, ∑ e₁ ∈ U.erase e₀, innerExp inst β q U
              (fun p Q => singledHiddenRejectInd inst β q s₁ s₂ U p Q e₀
                * singledHiddenRejectInd inst β q s₁ s₂ U p Q e₁))
      = (∑ e₀ ∈ U, innerExp inst β q U
            (fun p Q => singledHiddenRejectInd inst β q s₁ s₂ U p Q e₀))
        - (1 / 2) * ∑ e₀ ∈ U, ∑ e₁ ∈ U.erase e₀, innerExp inst β q U
            (fun p Q => singledHiddenRejectInd inst β q s₁ s₂ U p Q e₀
              * singledHiddenRejectInd inst β q s₁ s₂ U p Q e₁) := by ring
  rwa [hle] at hkey

open Grassmann Boolean
omit [Fintype (Space ι)] in
omit [DecidableEq E] [Fintype E] in
open Classical in
/-- **The transfer, keeping the "hidden" conjunct.**  A companion of the step `hstepB` in
`singledFail_le_two_pow_mul_sum_reject`: the same `le_avgOn_zoom_insert` transfer, but stopping
*before* the final weakening to a plain reject-indicator, so the "`Q` is hidden from `x`" conjunct
survives on the right.  This is what `singledHiddenRejectInd`'s own average needs, since (unlike
`rejInner`) it does not drop that conjunct. -/
theorem avgOn_reject_le_avgOn_hidden_reject {q : ℕ} {V₀ : Finset ι} {x : ι} (hx : x ∉ V₀)
    (hdim : q ≤ V₀.card) {U : Finset E}
    (s₁ : Finset E → GrVertex q (Space ι) → Space ι)
    (s₂ : Finset ι → GrVertex q (Space ι) → Space ι) :
    Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι)) (coordSpace V₀))
        (fun Q => if outerAccepts inst U (insert x V₀) (s₁ U Q) (s₂ (insert x V₀) Q)
          then (0 : ℝ) else 1)
      ≤ 2 ^ (q + 1) * Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι)) (coordSpace (insert x V₀)))
          (fun Q => if (Q : Submodule F2 (Space ι)) ≤ coordSpace V₀ ∧
              ¬ outerAccepts inst U (insert x V₀) (s₁ U Q) (s₂ (insert x V₀) Q)
            then (1 : ℝ) else 0) := by
  classical
  set p : GrVertex q (Space ι) → Prop :=
    fun L => (L : Submodule F2 (Space ι)) ≤ coordSpace V₀ ∧
      ¬ outerAccepts inst U (insert x V₀) (s₁ U L) (s₂ (insert x V₀) L) with hpdef
  clear_value p
  have hp : ∀ L : GrVertex q (Space ι), p L → (L : Submodule F2 (Space ι)) ≤ coordSpace V₀ := by
    intro L h; rw [hpdef] at h; exact h.1
  have hsmall_eq : Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι)) (coordSpace V₀))
      (fun Q => if outerAccepts inst U (insert x V₀) (s₁ U Q) (s₂ (insert x V₀) Q)
        then (0 : ℝ) else 1)
    = Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι)) (coordSpace V₀))
        (fun Q => if p Q then (1 : ℝ) else 0) := by
    refine avgOn_congr _ fun L hL => ?_
    have hLle : (L : Submodule F2 (Space ι)) ≤ coordSpace V₀ := (mem_zoom.1 hL).2
    by_cases h : outerAccepts inst U (insert x V₀) (s₁ U L) (s₂ (insert x V₀) L)
    · rw [ite_eq_left h, ite_eq_right (by rw [hpdef]; push Not; intro _; exact h)]
    · rw [ite_eq_right h, ite_eq_left (by rw [hpdef]; exact ⟨hLle, h⟩)]
  have hbig_eq : Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι)) (coordSpace (insert x V₀)))
      (fun Q => if p Q then (1 : ℝ) else 0)
    = Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι)) (coordSpace (insert x V₀)))
        (fun Q => if (Q : Submodule F2 (Space ι)) ≤ coordSpace V₀ ∧
            ¬ outerAccepts inst U (insert x V₀) (s₁ U Q) (s₂ (insert x V₀) Q)
          then (1 : ℝ) else 0) := by
    refine avgOn_congr _ fun L _ => ?_
    simp only [hpdef]
  have hτ0 : (0 : ℝ) ≤ Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι)) (coordSpace V₀))
      (fun Q => if p Q then (1 : ℝ) else 0) :=
    Probability.avgOn_nonneg_of_nonneg _ _ fun L _ => by split <;> norm_num
  have htransfer := le_avgOn_zoom_insert (q := q) (V₀ := V₀) (x := x) hx hdim p hp hτ0
    (le_refl (Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι)) (coordSpace V₀))
      (fun Q => if p Q then (1 : ℝ) else 0)))
  rw [hbig_eq] at htransfer
  rw [hsmall_eq]
  have hpos : (0 : ℝ) < 2 ^ (q + 1) := by positivity
  rw [div_le_iff₀ hpos] at htransfer
  nlinarith [htransfer]

open Boolean Grassmann
omit [Fintype (Space ι)] in
open Classical in
/-- **The per-coordinate transfer, keeping the "hidden" conjunct.**  The "hidden" companion of
`singledFail_le_two_pow_mul_sum_reject`: same two steps (`one_le_sum_reject_of_not_satisfies`,
then `avgOn_reject_le_avgOn_hidden_reject` in place of `le_avgOn_zoom_insert`), but the conclusion
keeps the "`Q` is hidden from `x`" conjunct that `singledFail_le_two_pow_mul_sum_reject` drops. -/
theorem singledFail_le_two_pow_mul_sum_hidden_reject {q k : ℕ} (hqk : q < k) {U : Finset E}
    (hU : U ∈ legitTuples inst k) {e₀ : E} (he₀ : e₀ ∈ U) {β : ℝ}
    {p' : ∀ e ∈ U.erase e₀, Option ι} (hw : restrictionWeight inst β (U.erase e₀) p' ≠ 0)
    (s₁ : Finset E → GrVertex q (Space ι) → Space ι)
    (s₂ : Finset ι → GrVertex q (Space ι) → Space ι) :
    Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι)) (coordSpace (restrVars inst (U.erase e₀) p')))
        (fun Q => if inst.Satisfies (singledAssign s₂ (restrVars inst (U.erase e₀) p') Q) e₀
          then (0 : ℝ) else 1)
      ≤ 2 ^ (q + 1) * ∑ x ∈ inst.vars e₀,
          Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι))
              (coordSpace (insert x (restrVars inst (U.erase e₀) p'))))
            (fun Q => if (Q : Submodule F2 (Space ι)) ≤ coordSpace (restrVars inst (U.erase e₀) p') ∧
                ¬ outerAccepts inst U (insert x (restrVars inst (U.erase e₀) p'))
                  (s₁ U Q) (s₂ (insert x (restrVars inst (U.erase e₀) p')) Q)
              then (1 : ℝ) else 0) := by
  classical
  set V₀ := restrVars inst (U.erase e₀) p' with hV₀def
  have hvalid : inst.ValidRestriction (U.erase e₀) (toRestriction (U.erase e₀) p') :=
    validRestriction_of_restrictionWeight_ne_zero hw
  have hdim : q ≤ V₀.card := le_card_restrVars_erase hU he₀ hqk hvalid
  have hxnotin : ∀ x ∈ inst.vars e₀, x ∉ V₀ :=
    fun x hx => notMem_restrVars_erase_of_mem_vars hU he₀ hvalid hx
  have hstepA :
      Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι)) (coordSpace V₀))
          (fun Q => if inst.Satisfies (singledAssign s₂ V₀ Q) e₀ then (0 : ℝ) else 1)
        ≤ ∑ x ∈ inst.vars e₀, Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι)) (coordSpace V₀))
            (fun Q => if outerAccepts inst U (insert x V₀) (s₁ U Q) (s₂ (insert x V₀) Q)
              then (0 : ℝ) else 1) := by
    rw [← avgOn_sum]
    refine avgOn_le_avgOn _ fun Q _ => ?_
    by_cases hsat : inst.Satisfies (singledAssign s₂ V₀ Q) e₀
    · rw [ite_eq_left hsat]
      exact Finset.sum_nonneg fun x _ => by split <;> norm_num
    · rw [ite_eq_right hsat]
      exact one_le_sum_reject_of_not_satisfies he₀ s₁ s₂ hsat
  have hstepB : ∀ x ∈ inst.vars e₀,
      Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι)) (coordSpace V₀))
          (fun Q => if outerAccepts inst U (insert x V₀) (s₁ U Q) (s₂ (insert x V₀) Q)
            then (0 : ℝ) else 1)
        ≤ 2 ^ (q + 1) * Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι)) (coordSpace (insert x V₀)))
            (fun Q => if (Q : Submodule F2 (Space ι)) ≤ coordSpace V₀ ∧
                ¬ outerAccepts inst U (insert x V₀) (s₁ U Q) (s₂ (insert x V₀) Q)
              then (1 : ℝ) else 0) :=
    fun x hx => avgOn_reject_le_avgOn_hidden_reject (hxnotin x hx) hdim s₁ s₂
  refine le_trans hstepA (le_trans (Finset.sum_le_sum hstepB) (le_of_eq ?_))
  rw [Finset.mul_sum]

open Grassmann Boolean
omit [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
/-- `singledHiddenRejectInd` unfolded at a restriction extending `p'` by singling out `x` at
`e₀`. -/
theorem singledHiddenRejectInd_consRestr_some {β : ℝ} {q : ℕ}
    (s₁ : Finset E → GrVertex q (Space ι) → Space ι)
    (s₂ : Finset ι → GrVertex q (Space ι) → Space ι) {U : Finset E} {e₀ : E} (he₀ : e₀ ∈ U) {x : ι}
    (p' : ∀ e ∈ U.erase e₀, Option ι) (hxV₀ : x ∉ restrVars inst (U.erase e₀) p')
    (Q : GrVertex q (Space ι)) :
    singledHiddenRejectInd inst β q s₁ s₂ U (consRestr U e₀ (some x) p') Q e₀
      = if (Q : Submodule F2 (Space ι)) ≤ coordSpace (restrVars inst (U.erase e₀) p') ∧
          ¬ outerAccepts inst U (insert x (restrVars inst (U.erase e₀) p')) (s₁ U Q)
            (s₂ (insert x (restrVars inst (U.erase e₀) p')) Q)
        then (1 : ℝ) else 0 := by
  classical
  unfold singledHiddenRejectInd
  rw [dite_eq_left he₀]
  simp only [consRestr_self he₀]
  rw [restrVars_consRestr he₀, Finset.erase_insert hxV₀]

open Grassmann Boolean
omit [Fintype (Space ι)] in
open Classical in
/-- **`T(e₀)` dominates the `(β/3)/2^{q+1}` scaling of `singledFailProb`.**  The first-moment
ingredient: mirrors `singledFailProb_le_rejInner`'s proof, but keeps `singledHiddenRejectInd`'s
"hidden" conjunct throughout (via `singledFail_le_two_pow_mul_sum_hidden_reject` in place of
`singledFail_le_two_pow_mul_sum_reject`) instead of collapsing into the coarser, `e₀`-summed
`rejInner` bound. -/
theorem singledFailProb_le_T {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) {q k : ℕ} (hqk : q < k)
    {U : Finset E} (hU : U ∈ legitTuples inst k) {e₀ : E} (he₀ : e₀ ∈ U)
    (s₁ : Finset E → GrVertex q (Space ι) → Space ι)
    (s₂ : Finset ι → GrVertex q (Space ι) → Space ι) :
    β / 3 / 2 ^ (q + 1) * singledFailProb inst β q s₂ U e₀
      ≤ innerExp inst β q U (fun p Q => singledHiddenRejectInd inst β q s₁ s₂ U p Q e₀) := by
  classical
  set w := restrictionWeight inst β (U.erase e₀) with hwdef
  set s := restrictionFinset inst (U.erase e₀) with hsdef
  have hprob : IsProbWeight s w := isProbWeight_restrictionWeight h0 h1 (U.erase e₀)
  have hstep1 : singledFailProb inst β q s₂ U e₀
      ≤ 2 ^ (q + 1) * ∑ x ∈ inst.vars e₀, wexp s w
          (fun p' => Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι))
              (coordSpace (insert x (restrVars inst (U.erase e₀) p'))))
            (fun Q => if (Q : Submodule F2 (Space ι)) ≤ coordSpace (restrVars inst (U.erase e₀) p') ∧
                ¬ outerAccepts inst U (insert x (restrVars inst (U.erase e₀) p'))
                  (s₁ U Q) (s₂ (insert x (restrVars inst (U.erase e₀) p')) Q)
              then (1 : ℝ) else 0)) := by
    have hscale : wexp s w (fun p' => 2 ^ (q + 1) * ∑ x ∈ inst.vars e₀,
          Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι))
              (coordSpace (insert x (restrVars inst (U.erase e₀) p'))))
            (fun Q => if (Q : Submodule F2 (Space ι)) ≤ coordSpace (restrVars inst (U.erase e₀) p') ∧
                ¬ outerAccepts inst U (insert x (restrVars inst (U.erase e₀) p'))
                  (s₁ U Q) (s₂ (insert x (restrVars inst (U.erase e₀) p')) Q)
              then (1 : ℝ) else 0))
        = 2 ^ (q + 1) * ∑ x ∈ inst.vars e₀, wexp s w
            (fun p' => Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι))
                (coordSpace (insert x (restrVars inst (U.erase e₀) p'))))
              (fun Q => if (Q : Submodule F2 (Space ι)) ≤ coordSpace (restrVars inst (U.erase e₀) p') ∧
                  ¬ outerAccepts inst U (insert x (restrVars inst (U.erase e₀) p'))
                    (s₁ U Q) (s₂ (insert x (restrVars inst (U.erase e₀) p')) Q)
                then (1 : ℝ) else 0)) := by
      rw [wexp_const_mul, wexp_sum]
    rw [← hscale]
    exact wexp_le_wexp_of_weight_ne_zero hprob fun p' _ hw' =>
      singledFail_le_two_pow_mul_sum_hidden_reject hqk hU he₀ hw' s₁ s₂
  have hstep2 : (β / 3) * ∑ x ∈ inst.vars e₀, wexp s w
      (fun p' => Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι))
          (coordSpace (insert x (restrVars inst (U.erase e₀) p'))))
        (fun Q => if (Q : Submodule F2 (Space ι)) ≤ coordSpace (restrVars inst (U.erase e₀) p') ∧
            ¬ outerAccepts inst U (insert x (restrVars inst (U.erase e₀) p'))
              (s₁ U Q) (s₂ (insert x (restrVars inst (U.erase e₀) p')) Q)
          then (1 : ℝ) else 0))
      ≤ innerExp inst β q U (fun p Q => singledHiddenRejectInd inst β q s₁ s₂ U p Q e₀) := by
    have hsplit := wexp_restrictionWeight_split inst β (U := U) he₀
      (fun p => Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι)) (coordSpace (restrVars inst U p)))
        fun Q => singledHiddenRejectInd inst β q s₁ s₂ U p Q e₀)
    have hrhs_eq : innerExp inst β q U (fun p Q => singledHiddenRejectInd inst β q s₁ s₂ U p Q e₀)
        = ∑ o : Option ι, stepWeight inst β e₀ o * wexp s w
            (fun p' => Probability.avgOn
                (zoom q (⊥ : Submodule F2 (Space ι)) (coordSpace (restrVars inst U (consRestr U e₀ o p'))))
              (fun Q => singledHiddenRejectInd inst β q s₁ s₂ U (consRestr U e₀ o p') Q e₀)) := by
      rw [innerExp]; exact hsplit
    rw [hrhs_eq]
    have hlegitErase : inst.Legit (U.erase e₀) := fun e he e' he' hee' =>
      legit_of_mem_legitTuples hU e (Finset.mem_of_mem_erase he) e' (Finset.mem_of_mem_erase he') hee'
    have hnonneg : ∀ o ∈ (Finset.univ : Finset (Option ι)),
        o ∉ (inst.vars e₀).image Option.some →
        0 ≤ stepWeight inst β e₀ o * wexp s w
            (fun p' => Probability.avgOn
                (zoom q (⊥ : Submodule F2 (Space ι)) (coordSpace (restrVars inst U (consRestr U e₀ o p'))))
              (fun Q => singledHiddenRejectInd inst β q s₁ s₂ U (consRestr U e₀ o p') Q e₀)) := by
      intro o _ _
      refine mul_nonneg (stepWeight_nonneg h0 h1 e₀ o) ?_
      exact hprob.wexp_nonneg fun p' _ =>
        Probability.avgOn_nonneg_of_nonneg _ _ fun Q _ => by
          rcases singledHiddenRejectInd_eq_zero_or_one β q s₁ s₂ U (consRestr U e₀ o p') Q e₀
            with h | h <;> rw [h] ; norm_num
    have hsubset : (inst.vars e₀).image Option.some ⊆ (Finset.univ : Finset (Option ι)) :=
      Finset.subset_univ _
    have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg hsubset hnonneg
    rw [Finset.sum_image (fun a _ b _ hab => Option.some_injective ι hab)] at hsum_le
    refine le_trans ?_ hsum_le
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    rw [stepWeight_some, ite_eq_left hx]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine wexp_le_wexp_of_weight_ne_zero hprob fun p' _ hw' => ?_
    have hxV₀ : x ∉ restrVars inst (U.erase e₀) p' :=
      fun hxmem => notMem_restrVars_erase_of_mem_vars hU he₀
        (validRestriction_of_restrictionWeight_ne_zero hw') hx hxmem
    rw [restrVars_consRestr he₀]
    exact le_of_eq (avgOn_congr _ fun Q _ =>
      (singledHiddenRejectInd_consRestr_some (β := β) s₁ s₂ he₀ p' hxV₀ Q).symm)
  have hpos : (0 : ℝ) < 2 ^ (q + 1) := by positivity
  have hc : (0 : ℝ) ≤ β / 3 / 2 ^ (q + 1) := by positivity
  have hstep1' := mul_le_mul_of_nonneg_left hstep1 hc
  have heq : β / 3 / 2 ^ (q + 1) * (2 ^ (q + 1) * ∑ x ∈ inst.vars e₀, wexp s w
      (fun p' => Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι))
          (coordSpace (insert x (restrVars inst (U.erase e₀) p'))))
        (fun Q => if (Q : Submodule F2 (Space ι)) ≤ coordSpace (restrVars inst (U.erase e₀) p') ∧
            ¬ outerAccepts inst U (insert x (restrVars inst (U.erase e₀) p'))
              (s₁ U Q) (s₂ (insert x (restrVars inst (U.erase e₀) p')) Q)
          then (1 : ℝ) else 0)))
      = β / 3 * ∑ x ∈ inst.vars e₀, wexp s w
          (fun p' => Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι))
              (coordSpace (insert x (restrVars inst (U.erase e₀) p'))))
            (fun Q => if (Q : Submodule F2 (Space ι)) ≤ coordSpace (restrVars inst (U.erase e₀) p') ∧
                ¬ outerAccepts inst U (insert x (restrVars inst (U.erase e₀) p'))
                  (s₁ U Q) (s₂ (insert x (restrVars inst (U.erase e₀) p')) Q)
              then (1 : ℝ) else 0)) := by
    field_simp
  rw [heq] at hstep1'
  linarith [hstep1', hstep2]

omit [Fintype (Space ι)] in
/-- **The first moment, in full: `Λ(N) ≥ (1-s)y/12`.**  Sums `singledFailProb_le_T` over the `k`
coordinates of `U`, then feeds `le_avgOn_sum_singledFailProb`'s first moment.  This is the first
moment of the count `N` itself (unlike `le_outerRejectExp_single_coord`, which collapses the same
first moment into the coarser, `k`-free `k · rejInner` bound). -/
theorem le_avgOn_sum_T {s β : ℝ} (hs1 : s < 1) (h0 : 0 ≤ β) (h1 : β ≤ 1) {q k : ℕ} (hqk : q < k)
    (hne : (legitTuples inst k).Nonempty) (hreg : inst.IsRegular)
    (hsat : ∀ x : Space ι, inst.satFrac x ≤ s)
    (hsize : (482 : ℝ) * k ≤ (1 - s) * Fintype.card E)
    (s₁ : Finset E → GrVertex q (Space ι) → Space ι)
    (s₂ : Finset ι → GrVertex q (Space ι) → Space ι) :
    β / 3 / 2 ^ (q + 1) * ((1 - s) / 2 * k)
      ≤ Probability.avgOn (legitTuples inst k) (fun U => ∑ e₀ ∈ U, innerExp inst β q U
          (fun p Q => singledHiddenRejectInd inst β q s₁ s₂ U p Q e₀)) := by
  classical
  have hfirst := le_avgOn_sum_singledFailProb hs1 h0 h1 hqk hne hreg hsat hsize s₂
  have hpt : ∀ U ∈ legitTuples inst k, β / 3 / 2 ^ (q + 1) * ∑ e₀ ∈ U, singledFailProb inst β q s₂ U e₀
      ≤ ∑ e₀ ∈ U, innerExp inst β q U (fun p Q => singledHiddenRejectInd inst β q s₁ s₂ U p Q e₀) := by
    intro U hU
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun e₀ he₀ => singledFailProb_le_T h0 h1 hqk hU he₀ s₁ s₂
  have hmono := avgOn_le_avgOn (legitTuples inst k) hpt
  rw [avgOn_const_mul] at hmono
  have hc : (0 : ℝ) ≤ β / 3 / 2 ^ (q + 1) := by positivity
  have hscaled := mul_le_mul_of_nonneg_left hfirst hc
  linarith [hmono, hscaled]

/-! ### The second moment: advice density, restriction marginals, Chung–Erdős

Everything from here to `le_outerRejectExp_of_satFrac_le_of_size_of_many` supplies the two halves
the first moment (`le_avgOn_sum_T`) does not: an *upper* bound on the second moment of the count
`N` of singled-out, hidden, rejecting coordinates, and Cauchy–Schwarz for the composed three-stage
average of the outer game (whence Chung–Erdős, `Λ(1_{N>0}) ≥ Λ(N)²/Λ(N²)`).
-/

omit [Fintype ι] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- Two coordinate subspaces meet inside the coordinate subspace of the intersection.  Only the
`≤` half is needed, and only for the double erasure of the codimension-`2` advice bound. -/
theorem le_coordSpace_erase_erase {V : Finset ι} {x₀ x₁ : ι} {Q : Submodule F2 (Space ι)}
    (h₀ : Q ≤ coordSpace (ι := ι) (V.erase x₀)) (h₁ : Q ≤ coordSpace (ι := ι) (V.erase x₁)) :
    Q ≤ coordSpace (ι := ι) ((V.erase x₀).erase x₁) := by
  intro v hv
  refine mem_coordSpace.2 fun i hi => ?_
  by_cases hix : i = x₁
  · subst hix
    exact mem_coordSpace.1 (h₁ hv) i (Finset.notMem_erase i V)
  · exact mem_coordSpace.1 (h₀ hv) i fun hmem => hi (Finset.mem_erase.2 ⟨hix, hmem⟩)

open Boolean Grassmann
omit [Fintype (Space ι)] in
open Classical in
/-- **The advice-density bound at codimension `1`.**  At most a `2^{-q}` fraction of the
trivial-advice window `Gr(X_V, q)` is hidden from a single kept variable `x ∈ V`.

This is the upper-bound companion of `le_avgOn_zoom_insert`, and the reason the diagonal of the
second moment contributes only `y = βk/2^q`. -/
theorem avgOn_zoom_erase_le {q : ℕ} {V : Finset ι} {x : ι} (hx : x ∈ V) :
    Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι)) (coordSpace V))
        (fun Q : GrVertex q (Space ι) =>
          if (Q : Submodule F2 (Space ι)) ≤ coordSpace (V.erase x) then (1 : ℝ) else 0)
      ≤ 1 / 2 ^ q := by
  classical
  have hcard : 1 ≤ V.card := Finset.card_pos.2 ⟨x, hx⟩
  have hUW : coordSpace (ι := ι) (V.erase x) ≤ coordSpace (ι := ι) V :=
    coordSpace_mono (Finset.erase_subset _ _)
  have hrank : Module.finrank F2 (coordSpace (ι := ι) (V.erase x)) + 1
      = Module.finrank F2 (coordSpace (ι := ι) V) := by
    rw [finrank_coordSpace, finrank_coordSpace, Finset.card_erase_of_mem hx]
    omega
  have hbase := avgOn_zoom_below_le (ell := q) (q := 0) (c := 1)
    (Q := (⊥ : Submodule F2 (Space ι))) bot_le hUW (by simp) (Nat.zero_le q) hrank
  simpa using hbase

open Boolean Grassmann
omit [Fintype (Space ι)] in
open Classical in
/-- **The advice-density bound at codimension `2`.**  At most a `2^{-2q}` fraction of the
trivial-advice window is hidden from two *distinct* kept variables — the estimate that makes the
off-diagonal of the second moment `y²` rather than `y`. -/
theorem avgOn_zoom_erase_two_le {q : ℕ} {V : Finset ι} {x₀ x₁ : ι} (hx₀ : x₀ ∈ V) (hx₁ : x₁ ∈ V)
    (hne : x₀ ≠ x₁) :
    Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι)) (coordSpace V))
        (fun Q : GrVertex q (Space ι) =>
          if (Q : Submodule F2 (Space ι)) ≤ coordSpace (V.erase x₀)
              ∧ (Q : Submodule F2 (Space ι)) ≤ coordSpace (V.erase x₁) then (1 : ℝ) else 0)
      ≤ 1 / 2 ^ (2 * q) := by
  classical
  have hx₁' : x₁ ∈ V.erase x₀ := Finset.mem_erase.2 ⟨hne.symm, hx₁⟩
  have hcard : 2 ≤ V.card := Finset.one_lt_card.2 ⟨x₀, hx₀, x₁, hx₁, hne⟩
  have hsub : (V.erase x₀).erase x₁ ⊆ V :=
    (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have hUW : coordSpace (ι := ι) ((V.erase x₀).erase x₁) ≤ coordSpace (ι := ι) V :=
    coordSpace_mono hsub
  have hrank : Module.finrank F2 (coordSpace (ι := ι) ((V.erase x₀).erase x₁)) + 2
      = Module.finrank F2 (coordSpace (ι := ι) V) := by
    rw [finrank_coordSpace, finrank_coordSpace, Finset.card_erase_of_mem hx₁',
      Finset.card_erase_of_mem hx₀]
    omega
  have hbase := avgOn_zoom_below_le (ell := q) (q := 0) (c := 2)
    (Q := (⊥ : Submodule F2 (Space ι))) bot_le hUW (by simp) (Nat.zero_le q) hrank
  refine le_trans (avgOn_le_avgOn _ fun Q _ => ?_) (by simpa using hbase)
  by_cases h : (Q : Submodule F2 (Space ι)) ≤ coordSpace (V.erase x₀)
      ∧ (Q : Submodule F2 (Space ι)) ≤ coordSpace (V.erase x₁)
  · rw [ite_eq_left h, ite_eq_left (le_coordSpace_erase_erase h.1 h.2)]
  · rw [ite_eq_right h]
    split <;> norm_num

open Boolean Grassmann
omit [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
/-- `singledHiddenRejectInd` vanishes at a coordinate the restriction does not single out. -/
theorem singledHiddenRejectInd_eq_zero_of_none {β : ℝ} {q : ℕ}
    (s₁ : Finset E → GrVertex q (Space ι) → Space ι)
    (s₂ : Finset ι → GrVertex q (Space ι) → Space ι) {U : Finset E} {p : ∀ e ∈ U, Option ι}
    (Q : GrVertex q (Space ι)) {e₀ : E} (he₀ : e₀ ∈ U) (hp : p e₀ he₀ = none) :
    singledHiddenRejectInd inst β q s₁ s₂ U p Q e₀ = 0 := by
  classical
  unfold singledHiddenRejectInd
  rw [dite_eq_left he₀]
  simp only [hp]

open Grassmann Boolean
omit [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
/-- If `singledHiddenRejectInd` fires at `e₀`, the advice is hidden from the variable `e₀` singles
out — the "hidden" half of the indicator, extracted for the second-moment bounds. -/
theorem le_coordSpace_erase_of_singledHiddenRejectInd_eq_one {β : ℝ} {q : ℕ}
    {s₁ : Finset E → GrVertex q (Space ι) → Space ι}
    {s₂ : Finset ι → GrVertex q (Space ι) → Space ι} {U : Finset E} {p : ∀ e ∈ U, Option ι}
    {Q : GrVertex q (Space ι)} {e₀ : E} (he₀ : e₀ ∈ U) {x : ι} (hp : p e₀ he₀ = some x)
    (h : singledHiddenRejectInd inst β q s₁ s₂ U p Q e₀ = 1) :
    (Q : Submodule F2 (Space ι)) ≤ coordSpace ((restrVars inst U p).erase x) := by
  classical
  unfold singledHiddenRejectInd at h
  rw [dite_eq_left he₀] at h
  simp only [hp] at h
  by_cases hc : (Q : Submodule F2 (Space ι)) ≤ coordSpace ((restrVars inst U p).erase x)
      ∧ ¬ outerAccepts inst U (restrVars inst U p) (s₁ U Q) (s₂ (restrVars inst U p) Q)
  · exact hc.1
  · rw [ite_eq_right hc] at h
    norm_num at h

omit [Fintype ι] [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- A restriction that singles out `x` at `e₀` keeps `x` in its variable window. -/
theorem mem_restrVars_of_eq_some {U : Finset E} {e₀ : E} (he₀ : e₀ ∈ U)
    {p : ∀ e ∈ U, Option ι} {x : ι} (hp : p e₀ he₀ = some x) :
    x ∈ restrVars inst U p := by
  classical
  have hcons := consRestr_dropRestr he₀ p
  rw [hp] at hcons
  have hV : restrVars inst U p = insert x (restrVars inst (U.erase e₀) (dropRestr U e₀ p)) := by
    conv_lhs => rw [← hcons]
    exact restrVars_consRestr he₀ _
  rw [hV]
  exact Finset.mem_insert_self _ _

open Grassmann Boolean
omit [Fintype E] [Fintype (Space ι)] in
open Classical in
/-- **The `Q`-stage bound at one coordinate.**  Whatever the restriction, the advice average of
`singledHiddenRejectInd` is at most `2^{-q}`: either `e₀` is not singled out (and the indicator
vanishes) or it is, and the indicator forces the advice into a codimension-`1` subspace. -/
theorem avgOn_singledHiddenRejectInd_le {β : ℝ} {q : ℕ}
    (s₁ : Finset E → GrVertex q (Space ι) → Space ι)
    (s₂ : Finset ι → GrVertex q (Space ι) → Space ι) {U : Finset E} (p : ∀ e ∈ U, Option ι)
    {e₀ : E} (he₀ : e₀ ∈ U) :
    Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι)) (coordSpace (restrVars inst U p)))
        (fun Q => singledHiddenRejectInd inst β q s₁ s₂ U p Q e₀)
      ≤ 1 / 2 ^ q := by
  classical
  cases hp : p e₀ he₀ with
  | none =>
      refine le_of_eq_of_le (avgOn_eq_zero_of_forall fun Q _ => ?_) (by positivity)
      exact singledHiddenRejectInd_eq_zero_of_none s₁ s₂ Q he₀ hp
  | some x =>
      have hxV : x ∈ restrVars inst U p := mem_restrVars_of_eq_some he₀ hp
      refine le_trans (avgOn_le_avgOn _ fun Q _ => ?_) (avgOn_zoom_erase_le (q := q) hxV)
      rcases singledHiddenRejectInd_eq_zero_or_one β q s₁ s₂ U p Q e₀ with h | h
      · rw [h]; split <;> norm_num
      · rw [h, ite_eq_left (le_coordSpace_erase_of_singledHiddenRejectInd_eq_one he₀ hp h)]

open Grassmann Boolean
omit [Fintype E] [Fintype (Space ι)] in
open Classical in
/-- **The `Q`-stage bound at two coordinates.**  When the restriction singles out *distinct*
variables at `e₀` and `e₁`, the product of the two indicators forces the advice into a
codimension-`2` subspace, so its advice average is at most `2^{-2q}`. -/
theorem avgOn_singledHiddenRejectInd_mul_le {β : ℝ} {q : ℕ}
    (s₁ : Finset E → GrVertex q (Space ι) → Space ι)
    (s₂ : Finset ι → GrVertex q (Space ι) → Space ι) {U : Finset E} {p : ∀ e ∈ U, Option ι}
    {e₀ e₁ : E} (he₀ : e₀ ∈ U) (he₁ : e₁ ∈ U) {x₀ x₁ : ι}
    (hp₀ : p e₀ he₀ = some x₀) (hp₁ : p e₁ he₁ = some x₁) (hxne : x₀ ≠ x₁) :
    Probability.avgOn (zoom q (⊥ : Submodule F2 (Space ι)) (coordSpace (restrVars inst U p)))
        (fun Q => singledHiddenRejectInd inst β q s₁ s₂ U p Q e₀
          * singledHiddenRejectInd inst β q s₁ s₂ U p Q e₁)
      ≤ 1 / 2 ^ (2 * q) := by
  classical
  have hx₀V : x₀ ∈ restrVars inst U p := mem_restrVars_of_eq_some he₀ hp₀
  have hx₁V : x₁ ∈ restrVars inst U p := mem_restrVars_of_eq_some he₁ hp₁
  refine le_trans (avgOn_le_avgOn _ fun Q _ => ?_)
    (avgOn_zoom_erase_two_le hx₀V hx₁V hxne)
  rcases singledHiddenRejectInd_eq_zero_or_one β q s₁ s₂ U p Q e₀ with h₀ | h₀
  · rw [h₀, zero_mul]; split <;> norm_num
  rcases singledHiddenRejectInd_eq_zero_or_one β q s₁ s₂ U p Q e₁ with h₁ | h₁
  · rw [h₁, mul_zero]; split <;> norm_num
  rw [h₀, h₁, mul_one,
    ite_eq_left ⟨le_coordSpace_erase_of_singledHiddenRejectInd_eq_one he₀ hp₀ h₀,
      le_coordSpace_erase_of_singledHiddenRejectInd_eq_one he₁ hp₁ h₁⟩]

omit [DecidableEq ι] [Fintype ι] [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- The choice `consRestr` makes away from `e₀` is the one it was handed. -/
theorem consRestr_of_ne {U : Finset E} {e₀ e : E} (o : Option ι)
    (p' : ∀ e ∈ U.erase e₀, Option ι) (he : e ∈ U) (hne : e ≠ e₀) :
    consRestr U e₀ o p' e he = p' e (Finset.mem_erase.2 ⟨hne, he⟩) := by
  unfold consRestr
  rw [dite_eq_right hne]

omit [Fintype ι] [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- The restriction weight factorizes along `consRestr`. -/
theorem restrictionWeight_consRestr (inst : ThreeLin ι E) (β : ℝ) {U : Finset E} {e₀ : E}
    (he₀ : e₀ ∈ U) (o : Option ι) (p' : ∀ e ∈ U.erase e₀, Option ι) :
    restrictionWeight inst β U (consRestr U e₀ o p')
      = stepWeight inst β e₀ o * restrictionWeight inst β (U.erase e₀) p' := by
  rw [restrictionWeight_erase inst β he₀, consRestr_self he₀, dropRestr_consRestr]

omit [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- **The one-coordinate marginal bound.**  An integrand that vanishes unless `e₀` is singled out
and is at most `c` on the support has expectation at most `β·c` — the mass of "`e₀` is singled
out" being exactly `β` (`sum_stepWeight_some`). -/
theorem wexp_restrictionWeight_le_of_singled {β c : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1)
    {U : Finset E} {e₀ : E} (he₀ : e₀ ∈ U) (F : (∀ e ∈ U, Option ι) → ℝ)
    (hnone : ∀ p : ∀ e ∈ U, Option ι, p e₀ he₀ = none → F p ≤ 0)
    (hbd : ∀ p : ∀ e ∈ U, Option ι, restrictionWeight inst β U p ≠ 0 → F p ≤ c) :
    wexp (restrictionFinset inst U) (restrictionWeight inst β U) F ≤ β * c := by
  classical
  have hprob := isProbWeight_restrictionWeight (inst := inst) (β := β) h0 h1 (U.erase e₀)
  rw [wexp_restrictionWeight_split inst β he₀ F, Fintype.sum_option]
  have hnone' : stepWeight inst β e₀ none *
      wexp (restrictionFinset inst (U.erase e₀)) (restrictionWeight inst β (U.erase e₀))
        (fun p' => F (consRestr U e₀ none p')) ≤ 0 := by
    have hw : wexp (restrictionFinset inst (U.erase e₀)) (restrictionWeight inst β (U.erase e₀))
        (fun p' => F (consRestr U e₀ none p')) ≤ 0 :=
      hprob.wexp_le fun p' _ => hnone _ (consRestr_self he₀ none p')
    have := mul_le_mul_of_nonneg_left hw (stepWeight_nonneg (inst := inst) h0 h1 e₀ none)
    simpa using this
  have hsome : ∀ i : ι, stepWeight inst β e₀ (some i) *
      wexp (restrictionFinset inst (U.erase e₀)) (restrictionWeight inst β (U.erase e₀))
        (fun p' => F (consRestr U e₀ (some i) p'))
      ≤ stepWeight inst β e₀ (some i) * c := by
    intro i
    by_cases hst : stepWeight inst β e₀ (some i) = 0
    · rw [hst, zero_mul, zero_mul]
    refine mul_le_mul_of_nonneg_left ?_ (stepWeight_nonneg (inst := inst) h0 h1 e₀ (some i))
    refine le_trans (wexp_le_wexp_of_weight_ne_zero hprob (g := fun _ => c) ?_)
      (le_of_eq (hprob.wexp_const c))
    intro p' _ hw'
    refine hbd _ ?_
    rw [restrictionWeight_consRestr inst β he₀]
    exact mul_ne_zero hst hw'
  have hsum : ∑ i : ι, stepWeight inst β e₀ (some i) *
      wexp (restrictionFinset inst (U.erase e₀)) (restrictionWeight inst β (U.erase e₀))
        (fun p' => F (consRestr U e₀ (some i) p'))
      ≤ β * c := by
    refine le_trans (Finset.sum_le_sum fun i _ => hsome i) (le_of_eq ?_)
    rw [← Finset.sum_mul, sum_stepWeight_some]
  linarith

omit [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- **The two-coordinate marginal bound.**  Two *distinct* coordinates are singled out
independently, so the mass of the joint event is `β²`. -/
theorem wexp_restrictionWeight_le_of_singled_two {β c : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1)
    {U : Finset E} {e₀ e₁ : E} (he₀ : e₀ ∈ U) (he₁ : e₁ ∈ U.erase e₀)
    (F : (∀ e ∈ U, Option ι) → ℝ)
    (hnone₀ : ∀ p : ∀ e ∈ U, Option ι, p e₀ he₀ = none → F p ≤ 0)
    (hnone₁ : ∀ p : ∀ e ∈ U, Option ι, p e₁ (Finset.mem_of_mem_erase he₁) = none → F p ≤ 0)
    (hbd : ∀ p : ∀ e ∈ U, Option ι, restrictionWeight inst β U p ≠ 0 → F p ≤ c) :
    wexp (restrictionFinset inst U) (restrictionWeight inst β U) F ≤ β ^ 2 * c := by
  classical
  have hne : e₁ ≠ e₀ := (Finset.mem_erase.1 he₁).1
  have hprob := isProbWeight_restrictionWeight (inst := inst) (β := β) h0 h1 (U.erase e₀)
  rw [wexp_restrictionWeight_split inst β he₀ F, Fintype.sum_option]
  have hnone' : stepWeight inst β e₀ none *
      wexp (restrictionFinset inst (U.erase e₀)) (restrictionWeight inst β (U.erase e₀))
        (fun p' => F (consRestr U e₀ none p')) ≤ 0 := by
    have hw : wexp (restrictionFinset inst (U.erase e₀)) (restrictionWeight inst β (U.erase e₀))
        (fun p' => F (consRestr U e₀ none p')) ≤ 0 :=
      hprob.wexp_le fun p' _ => hnone₀ _ (consRestr_self he₀ none p')
    have := mul_le_mul_of_nonneg_left hw (stepWeight_nonneg (inst := inst) h0 h1 e₀ none)
    simpa using this
  have hsome : ∀ i : ι, stepWeight inst β e₀ (some i) *
      wexp (restrictionFinset inst (U.erase e₀)) (restrictionWeight inst β (U.erase e₀))
        (fun p' => F (consRestr U e₀ (some i) p'))
      ≤ stepWeight inst β e₀ (some i) * (β * c) := by
    intro i
    by_cases hst : stepWeight inst β e₀ (some i) = 0
    · rw [hst, zero_mul, zero_mul]
    refine mul_le_mul_of_nonneg_left ?_ (stepWeight_nonneg (inst := inst) h0 h1 e₀ (some i))
    refine wexp_restrictionWeight_le_of_singled (inst := inst) h0 h1 he₁ _ ?_ ?_
    · intro p' hp'
      refine hnone₁ _ ?_
      rw [consRestr_of_ne (U := U) (e₀ := e₀) (some i) p'
        (Finset.mem_of_mem_erase he₁) hne]
      exact hp'
    · intro p' hw'
      refine hbd _ ?_
      rw [restrictionWeight_consRestr inst β he₀]
      exact mul_ne_zero hst hw'
  have hsum : ∑ i : ι, stepWeight inst β e₀ (some i) *
      wexp (restrictionFinset inst (U.erase e₀)) (restrictionWeight inst β (U.erase e₀))
        (fun p' => F (consRestr U e₀ (some i) p'))
      ≤ β ^ 2 * c := by
    refine le_trans (Finset.sum_le_sum fun i _ => hsome i) (le_of_eq ?_)
    rw [← Finset.sum_mul, sum_stepWeight_some]
    ring
  linarith

open Grassmann
omit [Fintype E] [Fintype (Space ι)] in
open Classical in
/-- **The first-moment bound at one coordinate, from above**: `T(e₀,U) ≤ β·2^{-q}`.  Combines the
one-coordinate marginal (mass `β` for "`e₀` is singled out") with the codimension-`1` advice
density.  This is the diagonal of the second moment. -/
theorem innerExp_singledHiddenRejectInd_le {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) {q : ℕ}
    (s₁ : Finset E → GrVertex q (Space ι) → Space ι)
    (s₂ : Finset ι → GrVertex q (Space ι) → Space ι) {U : Finset E} {e₀ : E} (he₀ : e₀ ∈ U) :
    innerExp inst β q U (fun p Q => singledHiddenRejectInd inst β q s₁ s₂ U p Q e₀)
      ≤ β * (1 / 2 ^ q) := by
  classical
  simp only [innerExp]
  refine wexp_restrictionWeight_le_of_singled h0 h1 he₀ _ (fun p hp => ?_) (fun p _ => ?_)
  · exact le_of_eq (avgOn_eq_zero_of_forall fun Q _ =>
      singledHiddenRejectInd_eq_zero_of_none s₁ s₂ Q he₀ hp)
  · exact avgOn_singledHiddenRejectInd_le s₁ s₂ p he₀

open Grassmann
omit [Fintype (Space ι)] in
open Classical in
/-- **The off-diagonal second-moment bound**: `Tpair(e₀,e₁,U) ≤ β²·2^{-2q}` for `e₀ ≠ e₁` in a
legitimate tuple.  The two-coordinate marginal supplies `β²`; legitimacy makes the two singled-out
variables distinct, so the advice density is the codimension-`2` one. -/
theorem innerExp_singledHiddenRejectInd_mul_le {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) {q k : ℕ}
    (s₁ : Finset E → GrVertex q (Space ι) → Space ι)
    (s₂ : Finset ι → GrVertex q (Space ι) → Space ι) {U : Finset E}
    (hU : U ∈ legitTuples inst k) {e₀ e₁ : E} (he₀ : e₀ ∈ U) (he₁ : e₁ ∈ U.erase e₀) :
    innerExp inst β q U (fun p Q => singledHiddenRejectInd inst β q s₁ s₂ U p Q e₀
        * singledHiddenRejectInd inst β q s₁ s₂ U p Q e₁)
      ≤ β ^ 2 * (1 / 2 ^ (2 * q)) := by
  classical
  have he₁' : e₁ ∈ U := Finset.mem_of_mem_erase he₁
  have hne : e₁ ≠ e₀ := (Finset.mem_erase.1 he₁).1
  simp only [innerExp]
  refine wexp_restrictionWeight_le_of_singled_two h0 h1 he₀ he₁ _ (fun p hp => ?_)
    (fun p hp => ?_) (fun p hw => ?_)
  · refine le_of_eq (avgOn_eq_zero_of_forall fun Q _ => ?_)
    rw [singledHiddenRejectInd_eq_zero_of_none s₁ s₂ Q he₀ hp, zero_mul]
  · refine le_of_eq (avgOn_eq_zero_of_forall fun Q _ => ?_)
    rw [singledHiddenRejectInd_eq_zero_of_none s₁ s₂ Q he₁' hp, mul_zero]
  · cases hp₀ : p e₀ he₀ with
    | none =>
        refine le_of_eq_of_le (avgOn_eq_zero_of_forall fun Q _ => ?_) (by positivity)
        rw [singledHiddenRejectInd_eq_zero_of_none s₁ s₂ Q he₀ hp₀, zero_mul]
    | some x₀ =>
        cases hp₁ : p e₁ he₁' with
        | none =>
            refine le_of_eq_of_le (avgOn_eq_zero_of_forall fun Q _ => ?_) (by positivity)
            rw [singledHiddenRejectInd_eq_zero_of_none s₁ s₂ Q he₁' hp₁, mul_zero]
        | some x₁ =>
            have hvalid := validRestriction_of_restrictionWeight_ne_zero hw
            have hx₀ : x₀ ∈ inst.vars e₀ :=
              hvalid e₀ he₀ x₀ (by rw [toRestriction_mem he₀]; exact hp₀)
            have hx₁ : x₁ ∈ inst.vars e₁ :=
              hvalid e₁ he₁' x₁ (by rw [toRestriction_mem he₁']; exact hp₁)
            have hdisj := legit_of_mem_legitTuples hU e₀ he₀ e₁ he₁' (Ne.symm hne)
            have hxne : x₀ ≠ x₁ := fun hxx =>
              Finset.disjoint_left.1 hdisj hx₀ (hxx ▸ hx₁)
            exact avgOn_singledHiddenRejectInd_mul_le s₁ s₂ he₀ he₁' hp₀ hp₁ hxne

open Boolean Grassmann
open Classical in
/-- **The count `N`.**  At a sample `(U, p, Q)` of the outer game, the number of coordinates of
`U` that are singled out by `p`, hidden from the advice `Q`, and rejecting.  This is the count `N`
of the second-moment argument; `singledHiddenRejectInd` is its `e₀`-summand. -/
def singledCount (inst : ThreeLin ι E) (β : ℝ) (q : ℕ)
    (s₁ : Finset E → GrVertex q (Space ι) → Space ι)
    (s₂ : Finset ι → GrVertex q (Space ι) → Space ι) (U : Finset E)
    (p : ∀ e ∈ U, Option ι) (Q : GrVertex q (Space ι)) : ℝ :=
  ∑ e₀ ∈ U, singledHiddenRejectInd inst β q s₁ s₂ U p Q e₀

omit [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- The count is a sum of `{0,1}`-valued indicators, hence nonnegative. -/
theorem singledCount_nonneg {β : ℝ} {q : ℕ}
    (s₁ : Finset E → GrVertex q (Space ι) → Space ι)
    (s₂ : Finset ι → GrVertex q (Space ι) → Space ι) (U : Finset E)
    (p : ∀ e ∈ U, Option ι) (Q : GrVertex q (Space ι)) :
    0 ≤ singledCount inst β q s₁ s₂ U p Q := by
  refine Finset.sum_nonneg fun e₀ _ => ?_
  rcases singledHiddenRejectInd_eq_zero_or_one β q s₁ s₂ U p Q e₀ with h | h
  · rw [h]
  · rw [h]; norm_num

omit [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- **A positive count forces rejection.**  Some coordinate's indicator is then `1`, and that
indicator's own content is that the round rejects. -/
theorem outerAccepts_false_of_singledCount_pos {β : ℝ} {q : ℕ}
    {s₁ : Finset E → GrVertex q (Space ι) → Space ι}
    {s₂ : Finset ι → GrVertex q (Space ι) → Space ι} {U : Finset E}
    {p : ∀ e ∈ U, Option ι} {Q : GrVertex q (Space ι)}
    (h : 0 < singledCount inst β q s₁ s₂ U p Q) :
    ¬ outerAccepts inst U (restrVars inst U p) (s₁ U Q) (s₂ (restrVars inst U p) Q) := by
  classical
  obtain ⟨e₀, -, hne0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt h)
  rcases singledHiddenRejectInd_eq_zero_or_one β q s₁ s₂ U p Q e₀ with h0 | h1
  · exact absurd h0 hne0
  · exact outerAccepts_false_of_singledHiddenRejectInd_eq_one h1

omit [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- **The pointwise expansion of `N²`**: diagonal (which collapses, `singledHiddenRejectInd` being
`{0,1}`-valued) plus off-diagonal. -/
theorem singledCount_sq_eq {β : ℝ} {q : ℕ}
    (s₁ : Finset E → GrVertex q (Space ι) → Space ι)
    (s₂ : Finset ι → GrVertex q (Space ι) → Space ι) (U : Finset E)
    (p : ∀ e ∈ U, Option ι) (Q : GrVertex q (Space ι)) :
    singledCount inst β q s₁ s₂ U p Q ^ 2
      = (∑ e₀ ∈ U, singledHiddenRejectInd inst β q s₁ s₂ U p Q e₀)
        + ∑ e₀ ∈ U, ∑ e₁ ∈ U.erase e₀, singledHiddenRejectInd inst β q s₁ s₂ U p Q e₀
            * singledHiddenRejectInd inst β q s₁ s₂ U p Q e₁ := by
  classical
  have hstep : ∀ e₀ ∈ U, ∑ e₁ ∈ U, singledHiddenRejectInd inst β q s₁ s₂ U p Q e₀
        * singledHiddenRejectInd inst β q s₁ s₂ U p Q e₁
      = singledHiddenRejectInd inst β q s₁ s₂ U p Q e₀
        + ∑ e₁ ∈ U.erase e₀, singledHiddenRejectInd inst β q s₁ s₂ U p Q e₀
            * singledHiddenRejectInd inst β q s₁ s₂ U p Q e₁ := by
    intro e₀ he₀
    rw [← Finset.sum_erase_add U _ he₀, singledHiddenRejectInd_mul_self]
    ring
  rw [singledCount, sq, Finset.sum_mul_sum, Finset.sum_congr rfl hstep, Finset.sum_add_distrib]

open Boolean Grassmann
omit [Fintype (Space ι)] in
open Classical in
/-- **The second moment at a fixed tuple**: `Λ_U(N²) ≤ k·β·2^{-q} + k²·β²·2^{-2q}`. -/
theorem innerExp_singledCount_sq_le {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) {q k : ℕ}
    (s₁ : Finset E → GrVertex q (Space ι) → Space ι)
    (s₂ : Finset ι → GrVertex q (Space ι) → Space ι) {U : Finset E}
    (hU : U ∈ legitTuples inst k) :
    innerExp inst β q U (fun p Q => singledCount inst β q s₁ s₂ U p Q ^ 2)
      ≤ (k : ℝ) * (β * (1 / 2 ^ q)) + (k : ℝ) ^ 2 * (β ^ 2 * (1 / 2 ^ (2 * q))) := by
  classical
  have hcard : U.card = k := card_of_mem_legitTuples hU
  have hexp : innerExp inst β q U (fun p Q => singledCount inst β q s₁ s₂ U p Q ^ 2)
      = innerExp inst β q U
          (fun p Q => (∑ e₀ ∈ U, singledHiddenRejectInd inst β q s₁ s₂ U p Q e₀)
            + ∑ e₀ ∈ U, ∑ e₁ ∈ U.erase e₀, singledHiddenRejectInd inst β q s₁ s₂ U p Q e₀
                * singledHiddenRejectInd inst β q s₁ s₂ U p Q e₁) :=
    congrArg (innerExp inst β q U)
      (funext fun p => funext fun Q => singledCount_sq_eq s₁ s₂ U p Q)
  have hdiagEq : innerExp inst β q U
      (fun p Q => ∑ e₀ ∈ U, singledHiddenRejectInd inst β q s₁ s₂ U p Q e₀)
      = ∑ e₀ ∈ U, innerExp inst β q U
          (fun p Q => singledHiddenRejectInd inst β q s₁ s₂ U p Q e₀) :=
    innerExp_sum β q U U (fun e₀ p Q => singledHiddenRejectInd inst β q s₁ s₂ U p Q e₀)
  have hoffEq : innerExp inst β q U
      (fun p Q => ∑ e₀ ∈ U, ∑ e₁ ∈ U.erase e₀,
        singledHiddenRejectInd inst β q s₁ s₂ U p Q e₀
          * singledHiddenRejectInd inst β q s₁ s₂ U p Q e₁)
      = ∑ e₀ ∈ U, ∑ e₁ ∈ U.erase e₀, innerExp inst β q U
          (fun p Q => singledHiddenRejectInd inst β q s₁ s₂ U p Q e₀
            * singledHiddenRejectInd inst β q s₁ s₂ U p Q e₁) := by
    rw [innerExp_sum β q U U (fun e₀ p Q => ∑ e₁ ∈ U.erase e₀,
      singledHiddenRejectInd inst β q s₁ s₂ U p Q e₀
        * singledHiddenRejectInd inst β q s₁ s₂ U p Q e₁)]
    exact Finset.sum_congr rfl fun e₀ _ =>
      innerExp_sum β q U (U.erase e₀) (fun e₁ p Q =>
        singledHiddenRejectInd inst β q s₁ s₂ U p Q e₀
          * singledHiddenRejectInd inst β q s₁ s₂ U p Q e₁)
  rw [hexp, innerExp_add β q U
      (fun p Q => ∑ e₀ ∈ U, singledHiddenRejectInd inst β q s₁ s₂ U p Q e₀)
      (fun p Q => ∑ e₀ ∈ U, ∑ e₁ ∈ U.erase e₀,
        singledHiddenRejectInd inst β q s₁ s₂ U p Q e₀
          * singledHiddenRejectInd inst β q s₁ s₂ U p Q e₁),
    hdiagEq, hoffEq]
  have hdiag : ∑ e₀ ∈ U, innerExp inst β q U
      (fun p Q => singledHiddenRejectInd inst β q s₁ s₂ U p Q e₀)
      ≤ (k : ℝ) * (β * (1 / 2 ^ q)) := by
    refine le_trans (Finset.sum_le_sum fun e₀ he₀ =>
      innerExp_singledHiddenRejectInd_le h0 h1 s₁ s₂ he₀) (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, hcard]
  have hoff : ∑ e₀ ∈ U, ∑ e₁ ∈ U.erase e₀, innerExp inst β q U
      (fun p Q => singledHiddenRejectInd inst β q s₁ s₂ U p Q e₀
        * singledHiddenRejectInd inst β q s₁ s₂ U p Q e₁)
      ≤ (k : ℝ) ^ 2 * (β ^ 2 * (1 / 2 ^ (2 * q))) := by
    have hinner : ∀ e₀ ∈ U, ∑ e₁ ∈ U.erase e₀, innerExp inst β q U
        (fun p Q => singledHiddenRejectInd inst β q s₁ s₂ U p Q e₀
          * singledHiddenRejectInd inst β q s₁ s₂ U p Q e₁)
        ≤ (k : ℝ) * (β ^ 2 * (1 / 2 ^ (2 * q))) := by
      intro e₀ he₀
      refine le_trans (Finset.sum_le_sum fun e₁ he₁ =>
        innerExp_singledHiddenRejectInd_mul_le h0 h1 s₁ s₂ hU he₀ he₁) ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have hle : (U.erase e₀).card ≤ k := le_trans (Finset.card_erase_le) (le_of_eq hcard)
      exact_mod_cast hle
    refine le_trans (Finset.sum_le_sum hinner) (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, hcard]
    ring
  linarith

omit [DecidableEq ι] [Fintype ι] [DecidableEq E] [Fintype E] [Fintype (Space ι)]
  [Module.Finite F2 (Space ι)] in
/-- **A nonnegative quadratic has nonpositive discriminant.**  The one real-analysis step behind
Cauchy–Schwarz, isolated so the `nlinarith`/`field_simp` work stays out of the main argument. -/
theorem sq_le_mul_of_quadratic_nonneg {A B C : ℝ} (hC : 0 ≤ C)
    (h : ∀ t : ℝ, 0 ≤ A - 2 * t * B + t ^ 2 * C) : B ^ 2 ≤ A * C := by
  rcases hC.lt_or_eq with hCpos | hC0
  · have hCne : C ≠ 0 := ne_of_gt hCpos
    have ht := h (B / C)
    have hval : A - 2 * (B / C) * B + (B / C) ^ 2 * C = A - B ^ 2 / C := by
      field_simp
      ring
    rw [hval] at ht
    have h2 := mul_le_mul_of_nonneg_right ht hCpos.le
    have h3 : (A - B ^ 2 / C) * C = A * C - B ^ 2 := by field_simp
    rw [zero_mul, h3] at h2
    linarith
  · have hB : B = 0 := by
      by_contra hB
      have ht := h ((A + 1) / (2 * B))
      have hval : A - 2 * ((A + 1) / (2 * B)) * B + ((A + 1) / (2 * B)) ^ 2 * C = -1 := by
        rw [← hC0]
        field_simp
        ring
      rw [hval] at ht
      linarith
    rw [hB, ← hC0]
    norm_num

open Boolean Grassmann
open Classical in
/-- **The outer game's full three-stage average, as one positive linear functional.**  `Λ g` is
`g` averaged over the legitimate tuple `U`, the `β`-biased restriction `p`, and the trivial-advice
window `Q` — exactly the law `outerRejectExp` measures the rejection indicator against
(`outerRejectExp_eq_outerInnerExp`). -/
def outerInnerExp (inst : ThreeLin ι E) (β : ℝ) (q k : ℕ)
    (g : (U : Finset E) → (∀ e ∈ U, Option ι) → GrVertex q (Space ι) → ℝ) : ℝ :=
  Probability.avgOn (legitTuples inst k) fun U => innerExp inst β q U (g U)

open Boolean Grassmann
omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
/-- `outerRejectExp` is `Λ` applied to the rejection indicator. -/
theorem outerRejectExp_eq_outerInnerExp (inst : ThreeLin ι E) (β : ℝ) (q k : ℕ)
    (s₁ : Finset E → GrVertex q (Space ι) → Space ι)
    (s₂ : Finset ι → GrVertex q (Space ι) → Space ι) :
    outerRejectExp inst β q k s₁ s₂
      = outerInnerExp inst β q k (fun U p Q =>
          if outerAccepts inst U (restrVars inst U p) (s₁ U Q) (s₂ (restrVars inst U p) Q)
            then (0 : ℝ) else 1) := by
  rw [outerRejectExp_eq_avgOn_rejInner, outerInnerExp]
  exact avgOn_congr _ fun U _ => rejInner_eq_innerExp β q s₁ s₂ U

omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- `Λ` is additive. -/
theorem outerInnerExp_add (β : ℝ) (q k : ℕ)
    (g h : (U : Finset E) → (∀ e ∈ U, Option ι) → GrVertex q (Space ι) → ℝ) :
    outerInnerExp inst β q k (fun U p Q => g U p Q + h U p Q)
      = outerInnerExp inst β q k g + outerInnerExp inst β q k h := by
  classical
  simp only [outerInnerExp]
  rw [← avgOn_add]
  exact avgOn_congr _ fun U _ => innerExp_add β q U (g U) (h U)

omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- `Λ` is homogeneous. -/
theorem outerInnerExp_const_mul (β : ℝ) (q k : ℕ) (c : ℝ)
    (g : (U : Finset E) → (∀ e ∈ U, Option ι) → GrVertex q (Space ι) → ℝ) :
    outerInnerExp inst β q k (fun U p Q => c * g U p Q) = c * outerInnerExp inst β q k g := by
  classical
  simp only [outerInnerExp]
  rw [← avgOn_const_mul]
  exact avgOn_congr _ fun U _ => innerExp_const_mul β q U c (g U)

omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- `Λ` is positive. -/
theorem outerInnerExp_nonneg {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) {q k : ℕ}
    {g : (U : Finset E) → (∀ e ∈ U, Option ι) → GrVertex q (Space ι) → ℝ}
    (hg : ∀ U p Q, 0 ≤ g U p Q) : 0 ≤ outerInnerExp inst β q k g :=
  Probability.avgOn_nonneg_of_nonneg _ _ fun U _ =>
    innerExp_nonneg h0 h1 q U fun p _ Q _ => hg U p Q

omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- `Λ` is monotone. -/
theorem outerInnerExp_le_outerInnerExp {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) {q k : ℕ}
    {g h : (U : Finset E) → (∀ e ∈ U, Option ι) → GrVertex q (Space ι) → ℝ}
    (hgh : ∀ U p Q, g U p Q ≤ h U p Q) :
    outerInnerExp inst β q k g ≤ outerInnerExp inst β q k h :=
  avgOn_le_avgOn _ fun U _ => innerExp_le_innerExp h0 h1 q U fun p _ Q _ => hgh U p Q

omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- **Cauchy–Schwarz for `Λ`.**  The composed three-stage average is a positive linear functional,
so the discriminant argument applies verbatim.  With `g` the indicator of `{N > 0}` this is
Chung–Erdős, `Λ(1_{N>0}) ≥ Λ(N)²/Λ(N²)`, the step two-term Bonferroni cannot supply. -/
theorem sq_outerInnerExp_le {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) {q k : ℕ}
    (f g : (U : Finset E) → (∀ e ∈ U, Option ι) → GrVertex q (Space ι) → ℝ) :
    (outerInnerExp inst β q k fun U p Q => f U p Q * g U p Q) ^ 2
      ≤ (outerInnerExp inst β q k fun U p Q => f U p Q ^ 2)
        * outerInnerExp inst β q k fun U p Q => g U p Q ^ 2 := by
  refine sq_le_mul_of_quadratic_nonneg
    (outerInnerExp_nonneg h0 h1 fun U p Q => sq_nonneg _) fun t => ?_
  have hnn : 0 ≤ outerInnerExp inst β q k (fun U p Q => (f U p Q - t * g U p Q) ^ 2) :=
    outerInnerExp_nonneg h0 h1 fun U p Q => sq_nonneg _
  have hpt : (fun (U : Finset E) (p : ∀ e ∈ U, Option ι) (Q : GrVertex q (Space ι)) =>
        (f U p Q - t * g U p Q) ^ 2)
      = fun U p Q => f U p Q ^ 2 + ((-(2 * t)) * (f U p Q * g U p Q) + t ^ 2 * g U p Q ^ 2) := by
    funext U p Q
    ring
  rw [hpt, outerInnerExp_add, outerInnerExp_add, outerInnerExp_const_mul,
    outerInnerExp_const_mul] at hnn
  linarith

open Boolean Grassmann
omit [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
/-- The indicator of `{N > 0}` is dominated by the rejection indicator. -/
theorem singledCountPos_le_reject {β : ℝ} {q : ℕ}
    (s₁ : Finset E → GrVertex q (Space ι) → Space ι)
    (s₂ : Finset ι → GrVertex q (Space ι) → Space ι) (U : Finset E)
    (p : ∀ e ∈ U, Option ι) (Q : GrVertex q (Space ι)) :
    (if 0 < singledCount inst β q s₁ s₂ U p Q then (1 : ℝ) else 0)
      ≤ if outerAccepts inst U (restrVars inst U p) (s₁ U Q) (s₂ (restrVars inst U p) Q)
          then (0 : ℝ) else 1 := by
  classical
  by_cases hN : 0 < singledCount inst β q s₁ s₂ U p Q
  · rw [ite_eq_left hN, ite_eq_right (outerAccepts_false_of_singledCount_pos hN)]
  · rw [ite_eq_right hN]
    split <;> norm_num

open Grassmann
omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
/-- **Chung–Erdős for the outer game**: `Λ(N)² ≤ Λ(N²)·Pr[reject]`.  Cauchy–Schwarz against the
support `{N > 0}`, whose indicator is dominated by the rejection indicator. -/
theorem sq_outerInnerExp_singledCount_le {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) {q k : ℕ}
    (s₁ : Finset E → GrVertex q (Space ι) → Space ι)
    (s₂ : Finset ι → GrVertex q (Space ι) → Space ι) :
    (outerInnerExp inst β q k fun U p Q => singledCount inst β q s₁ s₂ U p Q) ^ 2
      ≤ (outerInnerExp inst β q k fun U p Q => singledCount inst β q s₁ s₂ U p Q ^ 2)
        * outerRejectExp inst β q k s₁ s₂ := by
  classical
  have hCS := sq_outerInnerExp_le (inst := inst) (β := β) (q := q) (k := k) h0 h1
    (fun U p Q => singledCount inst β q s₁ s₂ U p Q)
    (fun U p Q => if 0 < singledCount inst β q s₁ s₂ U p Q then (1 : ℝ) else 0)
  have hprod : (fun (U : Finset E) (p : ∀ e ∈ U, Option ι) (Q : GrVertex q (Space ι)) =>
        singledCount inst β q s₁ s₂ U p Q
          * (if 0 < singledCount inst β q s₁ s₂ U p Q then (1 : ℝ) else 0))
      = fun U p Q => singledCount inst β q s₁ s₂ U p Q := by
    funext U p Q
    by_cases hN : 0 < singledCount inst β q s₁ s₂ U p Q
    · rw [ite_eq_left hN, mul_one]
    · rw [ite_eq_right hN, mul_zero]
      have hge := singledCount_nonneg (inst := inst) (β := β) s₁ s₂ U p Q
      linarith
  have hsq : (fun (U : Finset E) (p : ∀ e ∈ U, Option ι) (Q : GrVertex q (Space ι)) =>
        (if 0 < singledCount inst β q s₁ s₂ U p Q then (1 : ℝ) else 0) ^ 2)
      = fun U p Q => if 0 < singledCount inst β q s₁ s₂ U p Q then (1 : ℝ) else 0 := by
    funext U p Q
    split <;> norm_num
  rw [hprod, hsq] at hCS
  refine le_trans hCS (mul_le_mul_of_nonneg_left ?_
    (outerInnerExp_nonneg h0 h1 fun U p Q => sq_nonneg _))
  rw [outerRejectExp_eq_outerInnerExp]
  exact outerInnerExp_le_outerInnerExp h0 h1 fun U p Q => singledCountPos_le_reject s₁ s₂ U p Q

open Grassmann
omit [Fintype (Space ι)] in
open Classical in
/-- **The first moment at the `Λ` level**: `Λ(N) ≥ (1-s)y/12`.  This is `le_avgOn_sum_T` with the
`e₀`-sum moved inside the average by `innerExp_sum`. -/
theorem le_outerInnerExp_singledCount {s β : ℝ} (hs1 : s < 1) (h0 : 0 ≤ β) (h1 : β ≤ 1)
    {q k : ℕ} (hqk : q < k) (hne : (legitTuples inst k).Nonempty) (hreg : inst.IsRegular)
    (hsat : ∀ x : Space ι, inst.satFrac x ≤ s)
    (hsize : (482 : ℝ) * k ≤ (1 - s) * Fintype.card E)
    (s₁ : Finset E → GrVertex q (Space ι) → Space ι)
    (s₂ : Finset ι → GrVertex q (Space ι) → Space ι) :
    β / 3 / 2 ^ (q + 1) * ((1 - s) / 2 * k)
      ≤ outerInnerExp inst β q k (fun U p Q => singledCount inst β q s₁ s₂ U p Q) := by
  classical
  refine le_trans (le_avgOn_sum_T hs1 h0 h1 hqk hne hreg hsat hsize s₁ s₂) (le_of_eq ?_)
  simp only [outerInnerExp]
  exact avgOn_congr _ fun U _ =>
    (innerExp_sum β q U U (fun e₀ p Q => singledHiddenRejectInd inst β q s₁ s₂ U p Q e₀)).symm

open Boolean Grassmann
omit [Fintype (Space ι)] in
open Classical in
/-- **The second moment at the `Λ` level**: `Λ(N²) ≤ kβ2^{-q} + k²β²2^{-2q} = y + y²`. -/
theorem outerInnerExp_singledCount_sq_le {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) {q k : ℕ}
    (s₁ : Finset E → GrVertex q (Space ι) → Space ι)
    (s₂ : Finset ι → GrVertex q (Space ι) → Space ι) :
    outerInnerExp inst β q k (fun U p Q => singledCount inst β q s₁ s₂ U p Q ^ 2)
      ≤ (k : ℝ) * (β * (1 / 2 ^ q)) + (k : ℝ) ^ 2 * (β ^ 2 * (1 / 2 ^ (2 * q))) := by
  classical
  have hc : (0 : ℝ) ≤ (k : ℝ) * (β * (1 / 2 ^ q)) + (k : ℝ) ^ 2 * (β ^ 2 * (1 / 2 ^ (2 * q))) :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg k) (mul_nonneg h0 (by positivity)))
      (mul_nonneg (by positivity) (mul_nonneg (sq_nonneg β) (by positivity)))
  simp only [outerInnerExp]
  exact avgOn_le_const hc fun U hU => innerExp_singledCount_sq_le h0 h1 s₁ s₂ hU

omit [DecidableEq ι] [Fintype ι] [DecidableEq E] [Fintype E] [Fintype (Space ι)]
  [Module.Finite F2 (Space ι)] in
/-- The Chung–Erdős algebra in the bounded regime `y ≤ 1`. -/
theorem le_of_sq_le_mul_of_le_one {s y R : ℝ} (hy : 0 < y) (hy1 : y ≤ 1) (hR0 : 0 ≤ R)
    (h : ((1 - s) * y / 12) ^ 2 ≤ (y + y ^ 2) * R) :
    (1 - s) ^ 2 / 864 * y ≤ R := by
  have hstep : (y + y ^ 2) * R ≤ 2 * y * R := by
    nlinarith [mul_nonneg (mul_nonneg hy.le (sub_nonneg.2 hy1)) hR0]
  have h5 : y * ((1 - s) ^ 2 * y / 144) ≤ y * (2 * R) := by nlinarith [h, hstep]
  have h6 := le_of_mul_le_mul_left h5 hy
  have hX : 0 ≤ (1 - s) ^ 2 * y := mul_nonneg (sq_nonneg _) hy.le
  linarith

omit [DecidableEq ι] [Fintype ι] [DecidableEq E] [Fintype E] [Fintype (Space ι)]
  [Module.Finite F2 (Space ι)] in
/-- The Chung–Erdős algebra in the saturated regime `y > 1`, where the bound must not degrade —
the regime plain Bonferroni cannot reach. -/
theorem le_of_sq_le_mul_of_one_le {s y R : ℝ} (hy1 : 1 < y) (hR0 : 0 ≤ R)
    (h : ((1 - s) * y / 12) ^ 2 ≤ (y + y ^ 2) * R) :
    (1 - s) ^ 2 / 864 ≤ R := by
  have hy : 0 < y := lt_trans zero_lt_one hy1
  have hsq : (0 : ℝ) < y ^ 2 := by positivity
  have hstep : (y + y ^ 2) * R ≤ 2 * y ^ 2 * R := by
    nlinarith [mul_nonneg (mul_nonneg hy.le (sub_nonneg.2 hy1.le)) hR0]
  have h5 : y ^ 2 * ((1 - s) ^ 2 / 144) ≤ y ^ 2 * (2 * R) := by nlinarith [h, hstep]
  have h6 := le_of_mul_le_mul_left h5 hsq
  linarith

omit [DecidableEq ι] [Fintype ι] [DecidableEq E] [Fintype E] [Fintype (Space ι)]
  [Module.Finite F2 (Space ι)] in
/-- **The Chung–Erdős algebra, both regimes.**  `y/(2+4y) ≥ min 1 y / 6`: the bound saturates
instead of turning negative, which is what makes `outerRejectConst` uniform in `y = βk/2^q`. -/
theorem outerRejectConst_mul_min_le_of_sq_le {s y R : ℝ} (hy0 : 0 ≤ y) (hR0 : 0 ≤ R)
    (h : ((1 - s) * y / 12) ^ 2 ≤ (y + y ^ 2) * R) :
    outerRejectConst s * min 1 y ≤ R := by
  have hmin0 : (0 : ℝ) ≤ min 1 y := le_min zero_le_one hy0
  have hconst : outerRejectConst s ≤ (1 - s) ^ 2 / 864 := min_le_right _ _
  have hkey : (1 - s) ^ 2 / 864 * min 1 y ≤ R := by
    rcases eq_or_lt_of_le hy0 with hy | hy
    · rw [← hy, min_eq_right zero_le_one]
      simpa using hR0
    · rcases le_or_gt y 1 with hy1 | hy1
      · rw [min_eq_right hy1]
        exact le_of_sq_le_mul_of_le_one hy hy1 hR0 h
      · rw [min_eq_left hy1.le]
        simpa using le_of_sq_le_mul_of_one_le hy1 hR0 h
  exact le_trans (mul_le_mul_of_nonneg_right hconst hmin0) hkey

-- Chung–Erdős gives the accumulation bound for the count N = singledCount of coordinates
-- that are singled out, hidden from the advice, and rejecting. Let y = βk/2^q and let Λ
-- be the composed outerInnerExp average. Then:
--   * le_outerInnerExp_singledCount gives Λ(N) ≥ (1-s)y/12;
--   * outerInnerExp_singledCount_sq_le gives Λ(N²) ≤ y+y²;
--   * sq_outerInnerExp_singledCount_le gives Λ(N)² ≤ Λ(N²) * Pr[reject].
-- The diagonal second-moment terms use codimension-one advice density and restriction
-- mass β; the off-diagonal terms use codimension-two density and joint mass β².
-- Legitimacy makes the two singled-out variables distinct. Both density bounds specialize
-- avgOn_zoom_below_le. Cauchy–Schwarz applies against {N > 0}, whose indicator is bounded
-- by the rejection indicator, using the positivity and linearity of Λ.
--
-- The algebraic bound y/(1+y) ≥ min 1 y / 2 yields the uniform constant
-- outerRejectConst s = min 1 ((1-s)²/864). A two-term Bonferroni estimate of the form
-- c₁y-c₂y² cannot give this uniform conclusion: y is unbounded under the hypotheses, and
-- that expression becomes negative. The separate Bonferroni lemmas retain their finite-sum
-- and diagonal-collapse identities, but do not supply the accumulation bound here.
-- The Chung–Erdős argument does not use hmany. The size-based theorem also retains the
-- single-coordinate estimate, which is sharper in its small-k branch.
open Grassmann Boolean
omit [Fintype (Space ι)] in
open Classical in
/-- **The accumulation, in the regime `(1-s)k > 72`.**  Chung–Erdős applied to the count `N` of
coordinates that are singled out, hidden from the advice and rejecting:

* the first moment `Λ(N) ≥ (1-s)y/12` is `le_outerInnerExp_singledCount` (i.e. `le_avgOn_sum_T`);
* the second moment `Λ(N²) ≤ y + y²` is `outerInnerExp_singledCount_sq_le`, the diagonal from the
  codimension-`1` advice density and the one-coordinate marginal, the off-diagonal from the
  codimension-`2` density and the two-coordinate marginal;
* `sq_outerInnerExp_singledCount_le` is Cauchy–Schwarz against the support `{N > 0}`, whose
  indicator is dominated by the rejection indicator, giving `Λ(N)² ≤ Λ(N²)·Pr[reject]`;
* `outerRejectConst_mul_min_le_of_sq_le` is the resulting algebra
  `y/(1+y) ≥ min 1 y / 2`, which saturates rather than degrading as `y = βk/2^q` grows.

The hypothesis `hmany` is not used by this argument: the bound holds in both regimes. -/
theorem le_outerRejectExp_of_satFrac_le_of_size_of_many {s β : ℝ} (hs1 : s < 1) (h0 : 0 ≤ β)
    (h1 : β ≤ 1) {q k : ℕ} (hqk : q < k) (hne : (legitTuples inst k).Nonempty)
    (hreg : inst.IsRegular) (hsat : ∀ x : Space ι, inst.satFrac x ≤ s)
    (hsize : (482 : ℝ) * k ≤ (1 - s) * Fintype.card E) (_hmany : 72 < (1 - s) * k)
    (s₁ : Finset E → GrVertex q (Space ι) → Space ι)
    (s₂ : Finset ι → GrVertex q (Space ι) → Space ι) :
    outerRejectConst s * min 1 (β * k / 2 ^ q) ≤ outerRejectExp inst β q k s₁ s₂ := by
  classical
  have hy0 : (0 : ℝ) ≤ β * k / 2 ^ q :=
    div_nonneg (mul_nonneg h0 (Nat.cast_nonneg k)) (by positivity)
  have hR0 : 0 ≤ outerRejectExp inst β q k s₁ s₂ := by
    rw [outerRejectExp_eq_outerInnerExp]
    exact outerInnerExp_nonneg h0 h1 fun U p Q => by split <;> norm_num
  have hfirst := le_outerInnerExp_singledCount hs1 h0 h1 hqk hne hreg hsat hsize s₁ s₂
  have hsecond := outerInnerExp_singledCount_sq_le (inst := inst) (β := β) h0 h1 (k := k) s₁ s₂
  have hCE := sq_outerInnerExp_singledCount_le (inst := inst) (β := β) h0 h1 (k := k) s₁ s₂
  have hLeq : β / 3 / 2 ^ (q + 1) * ((1 - s) / 2 * k) = (1 - s) * (β * k / 2 ^ q) / 12 := by
    rw [pow_succ]
    field_simp
    ring
  have hMeq : (k : ℝ) * (β * (1 / 2 ^ q)) + (k : ℝ) ^ 2 * (β ^ 2 * (1 / 2 ^ (2 * q)))
      = β * k / 2 ^ q + (β * k / 2 ^ q) ^ 2 := by
    rw [two_mul, pow_add]
    field_simp
  rw [hLeq] at hfirst
  rw [hMeq] at hsecond
  have hL0 : (0 : ℝ) ≤ (1 - s) * (β * k / 2 ^ q) / 12 := by
    have hs0 : (0 : ℝ) < 1 - s := by linarith
    positivity
  have hsq : ((1 - s) * (β * k / 2 ^ q) / 12) ^ 2
      ≤ (outerInnerExp inst β q k fun U p Q => singledCount inst β q s₁ s₂ U p Q) ^ 2 :=
    pow_le_pow_left₀ hL0 hfirst 2
  have hkey : ((1 - s) * (β * k / 2 ^ q) / 12) ^ 2
      ≤ (β * k / 2 ^ q + (β * k / 2 ^ q) ^ 2) * outerRejectExp inst β q k s₁ s₂ :=
    le_trans hsq (le_trans hCE (mul_le_mul_of_nonneg_right hsecond hR0))
  exact outerRejectConst_mul_min_le_of_sq_le hy0 hR0 hkey

-- The case split below is not forced: `le_outerRejectExp_of_satFrac_le_of_size_of_many` alone
-- covers both regimes (Chung–Erdős on `singledCount`, second moment from the codimension-`1`/`2`
-- advice densities and the one-/two-coordinate marginals of `restrictionWeight`).  It is kept
-- because `le_outerRejectExp_single_coord` (the `k`-free bound
-- `β(1-s)/(12·2^q) ≤ outerRejectExp`, which `outerRejectConst_mul_min_le_single` shows already
-- dominates the target when `(1-s)k ≤ 72`) is the sharper statement there.
omit [Fintype (Space ι)] in
/-- **KMS step 1**, with the instance-size clause `hsize` made explicit.  See the notes at
`le_avgOn_sum_singledFailProb` (why `hsize` is needed and where it is free) and on
`outerRejectConst` (why the constant is not `(1-s)/3`). -/
theorem le_outerRejectExp_of_satFrac_le_of_size {s β : ℝ} (hs1 : s < 1) (h0 : 0 ≤ β) (h1 : β ≤ 1)
    {q k : ℕ} (hqk : q < k) (hne : (legitTuples inst k).Nonempty) (hreg : inst.IsRegular)
    (hsat : ∀ x : Space ι, inst.satFrac x ≤ s)
    (hsize : (482 : ℝ) * k ≤ (1 - s) * Fintype.card E)
    (s₁ : Finset E → GrVertex q (Space ι) → Space ι)
    (s₂ : Finset ι → GrVertex q (Space ι) → Space ι) :
    outerRejectConst s * min 1 (β * k / 2 ^ q) ≤ outerRejectExp inst β q k s₁ s₂ := by
  rcases le_or_gt ((1 - s) * k) 72 with hsmall | hmany
  · exact le_trans
      (outerRejectConst_mul_min_le_single (nonneg_of_satFrac_le hsat) hs1 h0 hsmall)
      (le_outerRejectExp_single_coord hs1 h0 h1 hqk hne hreg hsat hsize s₁ s₂)
  · exact le_outerRejectExp_of_satFrac_le_of_size_of_many hs1 h0 h1 hqk hne hreg hsat hsize
      hmany s₁ s₂

-- `RigidRegimeClaim` records the rejection bound in the
-- complementary regime `(1-s)|E| < 482k`, which is not proved. It is not asserted and not used
-- by the soundness proof, and may be false.
--
-- Nonempty legitimate tuples and regularity give only 5k ≤ |E|: legitimacy gives
-- 3k ≤ |ι|, and regularity gives 3|E| = 5|ι|. They do not imply the stronger bound
-- 482k ≤ (1-s)|E|, particularly when the unsatisfied fraction is of order 1/|E|.
-- The proved rejection theorem below explicitly assumes that stronger size bound.
--
-- The local counting argument bounds the equations that both fail a singled-out
-- assignment and legitimately extend the remaining tuple by (1-s)|E| - 241k.
-- This lower bound can be nonpositive in the rigid regime. Legitimacy could then
-- exclude all equations failed by that assignment. The nonregular ceInst example below
-- exhibits this mechanism, but is not a counterexample under regularity. A constant
-- conflict-degree bound alone does not absorb an additive O(k/|E|) loss when the gap
-- 1-s has that same order. The proposition therefore requires a different argument or
-- a regular-instance counterexample to settle it.
omit [Fintype (Space ι)] in
/-- Unproved KMS step-1 rejection claim in the rigid regime `(1-s)|E| < 482k`.
It retains regularity, nonempty legitimate tuples, `q < k`, the probability restrictions,
and the satisfaction bound. This proposition is not used by the soundness proof;
its truth is open and may fail. The definition records the question without asserting it. -/
def RigidRegimeClaim : Prop :=
  ∀ {s β : ℝ}, s < 1 → 0 ≤ β → β ≤ 1 →
  ∀ {q k : ℕ}, q < k → (legitTuples inst k).Nonempty → inst.IsRegular →
  (∀ x : Space ι, inst.satFrac x ≤ s) →
  (1 - s) * Fintype.card E < 482 * k →
  ∀ (s₁ : Finset E → GrVertex q (Space ι) → Space ι)
    (s₂ : Finset ι → GrVertex q (Space ι) → Space ι),
  outerRejectConst s * min 1 (β * k / 2 ^ q) ≤ outerRejectExp inst β q k s₁ s₂

-- KMS step 1 uses regularity and the size condition to control the distribution of an
-- equation after conditioning on the rest of a legitimate tuple. Without these controls,
-- legitimacy can remove all equations failed by a singled-out assignment.
--
-- The nonregular example ceInst below has variables a₁,a₂,a₃,b₁,b₂,b₃,d₁,d₂,z and equations
--   e₀ = {a₁,a₂,a₃} (rhs 0), e₁ = {b₁,b₂,b₃} (rhs 0),
--   e₂ = {a₁,d₁,d₂} (rhs 0), e₃ = {a₁,d₁,d₂} (rhs 1), e₄ = {d₁,b₁,z} (rhs 0).
-- Opposite right-hand sides on e₂ and e₃ imply satFrac ≤ 4/5. The pair {e₀,e₁} is
-- legitimate, but e₃ belongs to no legitimate pair: it overlaps e₀, e₂ and e₄, while
-- {e₁,e₃} violates LegitB because b₁ and d₁ occur together in e₄. Every equation in a
-- legitimate pair has rhs 0. Thus zero strategies have outerValue = 1 at β = 1, q = 1,
-- k = 2. This refutes an unguarded positive-rejection claim; it does not refute the
-- regular, size-restricted theorem below.
omit [Fintype (Space ι)] in
/-- KMS step-1 rejection bound on a regular instance, specialized from
`le_outerRejectExp_of_satFrac_le_of_size`.

The conclusion uses `outerRejectConst s = min 1 ((1-s)²/864)` and requires nonempty
legitimate tuples, `0 ≤ β ≤ 1`, `q < k`, the satisfaction bound at `s < 1`, and
`482 * k ≤ (1-s) * |E|`. Empty averaging alone cannot give a positive rejection bound:
`Probability.avgOn ∅ = 0`. The size condition is not implied by nonempty legitimate tuples
and regularity, which give only `5k ≤ |E|`; the gap `1-s` can be much smaller than one.

`size_clause_of_sq_le_card` derives the linear size premise from a squared-size regime
and a sufficiently large lower bound on `k` depending on `s`. The complementary
rigid-regime proposition above (`RigidRegimeClaim`) is not used in this proof. -/
theorem le_outerRejectExp_of_satFrac_le {s β : ℝ} (hs1 : s < 1) (h0 : 0 ≤ β) (h1 : β ≤ 1)
    {q k : ℕ} (hqk : q < k) (hne : (legitTuples inst k).Nonempty) (hreg : inst.IsRegular)
    (hsat : ∀ x : Space ι, inst.satFrac x ≤ s)
    (hsize : (482 : ℝ) * k ≤ (1 - s) * Fintype.card E)
    (s₁ : Finset E → GrVertex q (Space ι) → Space ι)
    (s₂ : Finset ι → GrVertex q (Space ι) → Space ι) :
    outerRejectConst s * min 1 (β * k / 2 ^ q) ≤ outerRejectExp inst β q k s₁ s₂ :=
  le_outerRejectExp_of_satFrac_le_of_size hs1 h0 h1 hqk hne hreg hsat hsize s₁ s₂

-- The singled-variable argument uses the global assignment
-- singledAssign s₂ V₀ Q : y ↦ s₂ (insert y V₀) Q y. On an equation failed by this
-- assignment, either the equation player's answer already violates the equation or
-- at least one of its three coordinates disagrees. The uniform singled coordinate
-- detects such a disagreement with probability at least 1/3.
-- For a nonzero coordinate in a space of dimension |V|, the hidden-advice density is
-- (2^(|V|-q)-1)/(2^|V|-1), at least 2^(-(q+1)) when q < |V| and strictly below 2^(-q)
-- when q ≥ 1. Legitimacy and q < k ensure the needed dimension inequality.
-- The first/second-moment accumulation above converts these local estimates into the
-- k-coordinate bound with outerRejectConst; it is not a lossless sum of local events.
/-- KMS step-1 acceptance bound accumulated over the `k` coordinates.
For `s < 1`, choose `a = outerRejectConst s`, uniformly before the instance and parameters.
Under the stated probability, dimension, regularity, satisfaction and size hypotheses,
acceptance is at most `1 - a * min 1 (β * k / 2^q)`.

In the nonempty-tuple case the proof combines `le_outerRejectExp_of_satFrac_le` with
`outerValue_add_outerRejectExp`. In the empty case `outerValue_of_legitTuples_eq_empty`
gives zero acceptance directly. -/
theorem outerValue_le_one_sub_linear (s : ℝ) (hs1 : s < 1) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧
      ∀ {ι E : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq E] [Fintype E]
        [Fintype (Space ι)] [Module.Finite F2 (Space ι)]
        (inst : ThreeLin ι E) (β : ℝ) (q k : ℕ), 0 ≤ β → β ≤ 1 → q < k →
        inst.IsRegular → (∀ x : Space ι, inst.satFrac x ≤ s) →
        (482 : ℝ) * k ≤ (1 - s) * Fintype.card E →
        ∀ (s₁ : Finset E → GrVertex q (Space ι) → Space ι)
          (s₂ : Finset ι → GrVertex q (Space ι) → Space ι),
          outerValue inst β q k s₁ s₂ ≤ 1 - a * min 1 (β * k / 2 ^ q) := by
  refine ⟨outerRejectConst s, outerRejectConst_pos hs1, outerRejectConst_le_one s, ?_⟩
  intro ι E _ _ _ _ _ _ inst β q k h0 h1 hqk hreg hsat hsize s₁ s₂
  have ha0 : (0 : ℝ) < outerRejectConst s := outerRejectConst_pos hs1
  have ha1 : outerRejectConst s ≤ 1 := outerRejectConst_le_one s
  have hm0 : (0 : ℝ) ≤ min 1 (β * k / 2 ^ q) :=
    le_min zero_le_one (div_nonneg (mul_nonneg h0 (Nat.cast_nonneg k)) (by positivity))
  have hm1 : min 1 (β * k / 2 ^ q) ≤ 1 := min_le_left _ _
  rcases (legitTuples inst k).eq_empty_or_nonempty with hemp | hne
  · rw [outerValue_of_legitTuples_eq_empty β q k hemp s₁ s₂]
    nlinarith
  · have hsplit := outerValue_add_outerRejectExp h0 h1 hne hqk.le s₁ s₂
    have hbr := le_outerRejectExp_of_satFrac_le (inst := inst) hs1 h0 h1 hqk hne hreg hsat hsize
      s₁ s₂
    linarith

/-! ### Counterexample to an unguarded positive-rejection bound

`ceInst` has nine variables and five equations. Its only legitimate pair is `{e₀,e₁}`,
and both equations have rhs 0. All-zero strategies therefore win at `β = 1`, `q = 1`,
`k = 2`, although every assignment has satisfaction fraction at most `4/5`.
The instance is nonregular and does not meet the size premise of the theorem above.
The results below refute the forms that omit those controls. -/

/-- The five equations: `{a₁,a₂,a₃}`, `{b₁,b₂,b₃}`, `{a₁,d₁,d₂}`, `{a₁,d₁,d₂}`, `{d₁,b₁,z}`. -/
def ceVars : Fin 5 → Finset (Fin 9) :=
  ![{0, 1, 2}, {3, 4, 5}, {0, 6, 7}, {0, 6, 7}, {6, 3, 8}]

/-- Only the fourth equation has right-hand side `1`; it conflicts with the third. -/
def ceRhs : Fin 5 → F2 := ![0, 0, 0, 1, 0]

/-- The counterexample instance. -/
def ceInst : ThreeLin (Fin 9) (Fin 5) where
  vars := ceVars
  card_vars := by decide
  rhs := ceRhs

/-- `Legit`, in a form the kernel can evaluate: `Disjoint` on `Finset`s is not an instance. -/
theorem ce_legit_iff (U : Finset (Fin 5)) :
    ceInst.Legit U ↔ ∀ e ∈ U, ∀ e' ∈ U, e ≠ e' → ceVars e ∩ ceVars e' = ∅ := by
  simp only [ThreeLin.Legit, Finset.disjoint_iff_inter_eq_empty]
  exact Iff.rfl

/-- `LegitB`, unfolded so that instance search sees the decidable quantifiers. -/
theorem ce_legitB_iff (U : Finset (Fin 5)) :
    ceInst.LegitB U ↔ ∀ e ∈ U, ∀ e' ∈ U, e ≠ e' → ∀ x ∈ ceVars e, ∀ y ∈ ceVars e',
      ∀ f : Fin 5, x ∈ ceVars f → y ∈ ceVars f → False :=
  Iff.rfl

/-- **The conflicting equation `e₃` can be in no legitimate pair.**  It shares `a₁` with `e₀`,
shares everything with `e₂`, shares `d₁` with `e₄`, and is variable-disjoint from `e₁` only at
the price of `LegitB` (`b₁ ∈ vars e₁` and `d₁ ∈ vars e₃` co-occur in `e₄`). -/
theorem ce_three_blocked (e' : Fin 5) (hne : e' ≠ 3) :
    ¬((ceVars 3 ∩ ceVars e' = ∅) ∧ (∀ x ∈ ceVars 3, ∀ y ∈ ceVars e', ∀ f : Fin 5,
      x ∈ ceVars f → y ∈ ceVars f → False)) := by
  revert hne
  revert e'
  decide

/-- Every equation other than `e₃` has right-hand side `0`. -/
theorem ce_rhs_eq_zero_of_ne (e : Fin 5) (h : e ≠ 3) : ceInst.rhs e = 0 := by
  revert h
  revert e
  decide

theorem ce_mem_legitTuples : ({0, 1} : Finset (Fin 5)) ∈ legitTuples ceInst 2 :=
  mem_legitTuples.2 ⟨by decide, (ce_legit_iff _).2 (by decide), (ce_legitB_iff _).2 (by decide)⟩

theorem ce_legitTuples_nonempty : (legitTuples ceInst 2).Nonempty :=
  ⟨_, ce_mem_legitTuples⟩

/-- **Every equation of a legitimate pair has right-hand side `0`.** -/
theorem ce_rhs_eq_zero_of_mem_legitTuples {U : Finset (Fin 5)} (hU : U ∈ legitTuples ceInst 2)
    {e : Fin 5} (he : e ∈ U) : ceInst.rhs e = 0 := by
  obtain ⟨hcard, hlegit, hlegitB⟩ := mem_legitTuples.1 hU
  by_cases h3 : e = 3
  · subst h3
    exfalso
    obtain ⟨e', he', hne⟩ : ∃ e' ∈ U, e' ≠ 3 := by
      by_contra hcon
      push Not at hcon
      have hsub : U ⊆ {3} := fun x hx => Finset.mem_singleton.2 (hcon x hx)
      have := Finset.card_le_card hsub
      rw [hcard, Finset.card_singleton] at this
      omega
    refine ce_three_blocked e' hne ⟨(ce_legit_iff U).1 hlegit 3 he e' he' (Ne.symm hne), ?_⟩
    exact (ce_legitB_iff U).1 hlegitB 3 he e' he' (Ne.symm hne)
  · exact ce_rhs_eq_zero_of_ne e h3

/-- The two copies of `{a₁,d₁,d₂}` carry different right-hand sides, so no assignment can
satisfy both. -/
theorem ce_not_satisfies_both (x : Space (Fin 9)) :
    ¬(ceInst.Satisfies x 2 ∧ ceInst.Satisfies x 3) := by
  rintro ⟨h2, h3⟩
  have h2' : dotFun x (ceInst.eqVec 2) = ceInst.rhs 2 := h2
  have h3' : dotFun x (ceInst.eqVec 3) = ceInst.rhs 3 := h3
  have hv : ceInst.eqVec 2 = ceInst.eqVec 3 := by
    have hvars : ceInst.vars 2 = ceInst.vars 3 := by decide
    funext i
    simp only [ThreeLin.eqVec_apply, hvars]
  have hc : ceInst.rhs (2 : Fin 5) = ceInst.rhs (3 : Fin 5) := by
    rw [← h2', ← h3', hv]
  exact absurd hc (by decide)

/-- **No assignment satisfies more than four of the five equations.** -/
theorem ce_satFrac_le (x : Space (Fin 9)) : ceInst.satFrac x ≤ 4 / 5 := by
  classical
  have hcard : (Finset.univ.filter fun e => ceInst.Satisfies x e).card ≤ 4 := by
    by_contra hc
    push Not at hc
    have hall : (Finset.univ.filter fun e => ceInst.Satisfies x e) = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      have hle := Finset.card_filter_le (Finset.univ : Finset (Fin 5))
        fun e => ceInst.Satisfies x e
      simp only [Finset.card_univ, Fintype.card_fin] at hle ⊢
      omega
    have h2 : (2 : Fin 5) ∈ Finset.univ.filter fun e => ceInst.Satisfies x e := by
      rw [hall]; exact Finset.mem_univ _
    have h3 : (3 : Fin 5) ∈ Finset.univ.filter fun e => ceInst.Satisfies x e := by
      rw [hall]; exact Finset.mem_univ _
    exact ce_not_satisfies_both x ⟨(Finset.mem_filter.1 h2).2, (Finset.mem_filter.1 h3).2⟩
  have hcardR : ((Finset.univ.filter fun e => ceInst.Satisfies x e).card : ℝ) ≤ 4 := by
    exact_mod_cast hcard
  rw [ThreeLin.satFrac]
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  linarith

/-- The all-zero assignment satisfies every equation with right-hand side `0`. -/
theorem ce_satisfies_zero {e : Fin 5} (h : ceInst.rhs e = 0) :
    ceInst.Satisfies (0 : Space (Fin 9)) e := by
  show dotFun (0 : Space (Fin 9)) (ceInst.eqVec e) = ceInst.rhs e
  rw [h, dotFun_apply]
  simp

/-- **The players win outright.**  At `β = 1`, `q = 1`, `k = 2` (so `q < k`), the all-zero pair of
strategies is accepted on every legitimate tuple, because the only legitimate tuple's two
equations both have right-hand side `0`. -/
theorem ce_outerValue_eq_one :
    outerValue ceInst 1 1 2 (fun _ _ => 0) (fun _ _ => 0) = 1 := by
  classical
  rw [outerValue]
  rw [outerExp_congr (inst := ceInst) 1 1 2 (g := fun _ _ _ => (1 : ℝ)) ?_]
  · exact outerExp_const zero_le_one le_rfl ce_legitTuples_nonempty (by norm_num) 1
  · intro U hU V Q
    refine ite_eq_left ⟨fun i _ => rfl, fun e he => ?_⟩
    exact ce_satisfies_zero (ce_rhs_eq_zero_of_mem_legitTuples hU he)

/-- **`outerValue_le_one_sub_linear` without regularity is false.**  This shows that
`inst.IsRegular` (hypothesis H1 of `UniqueGames/DKKMS/ERRATA.md` E2) is *needed*: the statement below is
`outerValue_le_one_sub_linear` with `inst.IsRegular` removed, and it is refuted.  Instantiating
it at `s = 4/5`, `inst = ceInst`, `β = 1`, `q = 1`, `k = 2` and the all-zero strategies would
give `1 ≤ 1 - a` for a positive `a`.

`outerValue_le_one_sub_linear` above carries `inst.IsRegular`, which `ceInst` does not satisfy
(`ce_not_isRegular`), so this refutation does not touch it. -/
theorem outerValue_le_one_sub_linear_counterexample :
    ¬ ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧
      ∀ {ι E : Type} [DecidableEq ι] [Fintype ι] [DecidableEq E] [Fintype E]
        [Fintype (Space ι)] [Module.Finite F2 (Space ι)]
        (inst : ThreeLin ι E) (β : ℝ) (q k : ℕ), 0 ≤ β → β ≤ 1 → q < k →
        (∀ x : Space ι, inst.satFrac x ≤ 4 / 5) →
        ∀ (s₁ : Finset E → GrVertex q (Space ι) → Space ι)
          (s₂ : Finset ι → GrVertex q (Space ι) → Space ι),
          outerValue inst β q k s₁ s₂ ≤ 1 - a * min 1 (β * k / 2 ^ q) := by
  rintro ⟨a, ha0, -, hbound⟩
  have h := hbound ceInst 1 1 2 zero_le_one le_rfl (by norm_num) ce_satFrac_le
    (fun _ _ => 0) (fun _ _ => 0)
  rw [ce_outerValue_eq_one] at h
  have hmin : min (1 : ℝ) ((1 : ℝ) * ((2 : ℕ) : ℝ) / 2 ^ (1 : ℕ)) = 1 := by norm_num
  rw [hmin, mul_one] at h
  linarith

/-- **The players win outright inside the `k ≤ q` band too.**  Exactly the same all-zero pair of
strategies as in `ce_outerValue_eq_one`, now at `β = 1`, `q = k = 2`.  Only the *normalization*
input changes: `outerExp_const` needs `q ≤ k`, and `2 ≤ 2` still holds, because legitimacy forces
`|V| ≥ |U| = k = q` so the advice window `Gr(X_V, 2)` is nonempty.

At `q = k` and `β = 1` the window is in fact a *singleton* — every coordinate keeps a single
variable, so `dim X_V = |V| = k = q` — which is the degeneracy described at
`outerValue_le_exp_of_dim_le_counterexample`: the advice hands `V` to the equation player.  Here
the players do not even need to use it. -/
theorem ce_outerValue_band_eq_one :
    outerValue ceInst 1 2 2 (fun _ _ => 0) (fun _ _ => 0) = 1 := by
  classical
  rw [outerValue]
  rw [outerExp_congr (inst := ceInst) 1 2 2 (g := fun _ _ _ => (1 : ℝ)) ?_]
  · exact outerExp_const zero_le_one le_rfl ce_legitTuples_nonempty (by norm_num) 1
  · intro U hU V Q
    refine ite_eq_left ⟨fun i _ => rfl, fun e he => ?_⟩
    exact ce_satisfies_zero (ce_rhs_eq_zero_of_mem_legitTuples hU he)

/-- **`outer_soundness` without `q < k` is false in the range `k ≤ q`.**  This shows that
`q < k` (hypothesis H2 of `UniqueGames/DKKMS/ERRATA.md` E2) is *needed*.  Instantiate the statement without it at
`c = 1`, `inst = ceInst`, `β = 1`, `q = k = 2` — inside the band `k ≤ q ≤ 3k`, outside which
`outerValue_eq_zero_of_three_mul_lt` makes the value `0` — and the all-zero strategies:
`ce_outerValue_band_eq_one` gives `1 ≤ exp(-2/e²) < 1`.

This is a *different* defect from `outerValue_le_one_sub_linear_counterexample`, and regularity
does not repair it: at `β = 1` and `q = k` the advice window is a singleton for **every**
instance — each coordinate keeps a single variable, so `dim X_V = |V| = k = q` and
`Gr(X_V, q) = {X_V}` — and it therefore hands `V` to the equation player, who can satisfy the
(variable-disjoint) equations of `U` while agreeing with the variable player on `V`.  `ceInst`
merely lets the all-zero pair do that job without any decoding.

It is also not a defect in KMS, whose advice is `q` i.i.d. *points* of `℘(V)`, for which "the
advice reveals nothing" has probability `2^{-q}` whatever `|V|` is; DKKMS's restatement as a
uniform `Q ∈ Gr(X_V, q)` (§5.2) is what degenerates at `|V| = q`.  Since DKKMS's own regime has
`1/k ≪ β ≪ 1/√k` with `q` fixed, `q < k` is implicit there.  `outer_soundness` carries `q < k`,
so this refutation does not touch it. -/
theorem outerValue_le_exp_of_dim_le_counterexample :
    ¬ ∀ (c : ℝ), 0 < c →
      ∀ {ι E : Type} [DecidableEq ι] [Fintype ι] [DecidableEq E] [Fintype E]
        [Fintype (Space ι)] [Module.Finite F2 (Space ι)]
        (inst : ThreeLin ι E) (β : ℝ) (q k : ℕ), 0 ≤ β → β ≤ 1 → k ≤ q →
        ∀ (s₁ : Finset E → GrVertex q (Space ι) → Space ι)
          (s₂ : Finset ι → GrVertex q (Space ι) → Space ι),
          outerValue inst β q k s₁ s₂ ≤ Real.exp (-(c * β * k) / Real.exp q) := by
  intro hbound
  have h := hbound 1 one_pos ceInst 1 2 2 zero_le_one le_rfl le_rfl
    (fun _ _ => 0) (fun _ _ => 0)
  rw [ce_outerValue_band_eq_one] at h
  have hneg : -((1 : ℝ) * 1 * ((2 : ℕ) : ℝ)) / Real.exp ((2 : ℕ) : ℝ) < 0 := by
    have hpos : (0 : ℝ) < Real.exp ((2 : ℕ) : ℝ) := Real.exp_pos _
    rw [div_neg_iff]
    right
    exact ⟨by norm_num, hpos⟩
  have hlt := Real.exp_lt_one_iff.mpr hneg
  linarith

/-! ### A counterexample to `exists_outerBlockGame` without regularity

`ceInst` refutes the block-game statement as well, and for the same reason: the outer game at
`β = 1`, `q = 1`, `k = 2` is won *outright* (`ce_outerValue_eq_one`), so a dominating `G` would
have `(G^2).value = 1`; but a projection game whose two-fold repetition is won outright is won
outright at *every* repetition length (`one_le_parallelRepeat_value_of_two`), so no such `G` can
have a gap at length `outerBlockLen 1 1`.

`ceInst` is not regular (`ce_not_isRegular`: the variable `z` occurs in one equation, not five), so
the defect is confined to the non-regular case, which the statements exclude:
`exists_outerBlockGame` carries `inst.IsRegular` and is exactly
`exists_outerBlockGame_of_isRegular`, the content of KMS step 2. -/

/-- **Winning two coordinates outright is inherited by every repetition length.**  `n` blocks of
two coordinates give `(G^2).value ^ n ≤ (G^(n·2)).value`
(`Games.ProjectionGame.parallelRepeat_value_pow_le_parallelRepeat_mul_value`), and
dropping the surplus `n` coordinates only helps (`parallelRepeat_value_antitone`). -/
theorem one_le_parallelRepeat_value_of_two
    {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B]
    (G : ProjectionGame X Y A B) (h : 1 ≤ (G.parallelRepeat 2).value) (n : ℕ) :
    1 ≤ (G.parallelRepeat n).value := by
  have hpow : (G.parallelRepeat 2).value ^ n ≤ (G.parallelRepeat (n * 2)).value :=
    G.parallelRepeat_value_pow_le_parallelRepeat_mul_value n 2
  have hanti : (G.parallelRepeat (n * 2)).value ≤ (G.parallelRepeat n).value :=
    parallelRepeat_value_antitone G (by omega)
  have h1 : (1 : ℝ) ≤ (G.parallelRepeat 2).value ^ n := one_le_pow₀ h
  linarith

/-- **The counterexample instance is not regular.**  The variable `z` (index `8`) occurs in the
single equation `e₄`, whereas `IsRegular.degree` demands five. -/
theorem ce_not_isRegular : ¬ ceInst.IsRegular := by
  intro h
  have hz := h.degree 8
  revert hz
  decide

/-- **No single-shot game can serve as `ceInst`'s block game.**  Domination forces
`(G^2).value = 1`, which propagates to every repetition length and contradicts the gap. -/
theorem ce_no_outerBlockGame {ε₀ : ℝ} (hε0 : 0 < ε₀)
    (G : ProjectionGame (OuterVarQ (Fin 9) 1) (OuterEqQ (Fin 9) (Fin 5) 1)
      (Space (Fin 9)) (Space (Fin 9)))
    (hgap : (G.parallelRepeat (outerBlockLen 1 1)).value ≤ 1 - ε₀) :
    ¬ outerValue ceInst 1 1 2 (fun _ _ => 0) (fun _ _ => 0) ≤ (G.parallelRepeat 2).value := by
  intro hdom
  rw [ce_outerValue_eq_one] at hdom
  have h3 := one_le_parallelRepeat_value_of_two G hdom (outerBlockLen 1 1)
  linarith

/-- **`exists_outerBlockGame` without regularity is false.**  A second witness for hypothesis H1
of `UniqueGames/DKKMS/ERRATA.md` E2.  Instantiating the statement without `inst.IsRegular` at `s = 4/5`,
`inst = ceInst`, `β = 1`, `q = 1`, `k = 2` (so `0 < β ≤ 1` and `q < k`, i.e. this is *not* the H2
degeneracy) and the all-zero strategies would produce a game that is both won outright and has a
gap.  The missing hypothesis is `inst.IsRegular`; `ceInst` does not have it
(`ce_not_isRegular`), so `exists_outerBlockGame` is untouched by this. -/
theorem exists_outerBlockGame_counterexample :
    ¬ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧
      ∀ {ι E : Type} [DecidableEq ι] [Fintype ι] [DecidableEq E] [Fintype E]
        [Fintype (Space ι)] [Module.Finite F2 (Space ι)]
        (inst : ThreeLin ι E) (β : ℝ) (q k : ℕ), 0 < β → β ≤ 1 → q < k →
        (∀ x : Space ι, inst.satFrac x ≤ 4 / 5) →
        ∀ (s₁ : Finset E → GrVertex q (Space ι) → Space ι)
          (s₂ : Finset ι → GrVertex q (Space ι) → Space ι),
          ∃ G : ProjectionGame (OuterVarQ ι q) (OuterEqQ ι E q) (Space ι) (Space ι),
            (G.parallelRepeat (outerBlockLen β q)).value ≤ 1 - ε₀ ∧
            outerValue inst β q k s₁ s₂ ≤ (G.parallelRepeat k).value := by
  rintro ⟨ε₀, hε0, -, h⟩
  obtain ⟨G, hgap, hdom⟩ :=
    h ceInst 1 1 2 one_pos le_rfl (by norm_num) ce_satFrac_le (fun _ _ => 0) (fun _ _ => 0)
  exact ce_no_outerBlockGame hε0 G hgap hdom

/-! ### KMS step 2, sub-obligation (a): the projection encoding

`ProjectionGame.wins x y a b := a = G.proj x y b`, so the *variable* player is the `A` side and
the *equation* player the `B` side, matching `outerAccepts inst U V a b`'s asymmetry (`s₁` must
satisfy every equation of `U`, `s₂` is only compared on `V`).  The projection corrects the
equation player's answer at the distinguished variable `inst.repr e` and then restricts it to
`V`.  Advice shared by both players does not break the projection property, because
`ProjectionGame.q : FDist (X × Y)` is an arbitrary joint law. -/

open Boolean Grassmann
open Classical in
/-- Correct `b` at the distinguished variable `inst.repr e` so that it satisfies `e`.  Over `F₂`
flipping any single variable of a `3`-Lin equation repairs it, and `inst.repr e` is a variable of
`e` by `ThreeLin.repr_mem`. -/
def fixEq (inst : ThreeLin ι E) (e : E) (b : Space ι) : Space ι :=
  if inst.Satisfies b e then b else b + unitVec (inst.repr e)

omit [DecidableEq E] [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- `fixEq` is the identity on assignments that already satisfy `e`. -/
theorem fixEq_eq_self_of_satisfies {e : E} {b : Space ι} (h : inst.Satisfies b e) :
    fixEq inst e b = b := by
  classical
  rw [fixEq, ite_eq_left h]

omit [DecidableEq E] [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- `fixEq` lands in the satisfying assignments of `e`. -/
theorem fixEq_satisfies (inst : ThreeLin ι E) (e : E) (b : Space ι) :
    inst.Satisfies (fixEq inst e b) e := by
  classical
  rw [fixEq]
  split
  · assumption
  · rename_i h
    rw [satisfies_iff]
    have hsum : ∑ i ∈ inst.vars e, (b + unitVec (inst.repr e)) i
        = (∑ i ∈ inst.vars e, b i) + ∑ i ∈ inst.vars e, unitVec (inst.repr e) i := by
      simp [Pi.add_apply, Finset.sum_add_distrib]
    have hunit : ∑ i ∈ inst.vars e, unitVec (inst.repr e) i = 1 := by
      rw [Finset.sum_eq_single (inst.repr e) (fun i _ hi => by simp [unitVec, hi])
        (fun hcon => absurd (inst.repr_mem e) hcon)]
      simp [unitVec]
    rw [hsum, hunit]
    -- in `F₂` two distinct elements differ by `1` (the argument of `f2_add_one_of_ne`, inlined
    -- here because that lemma is not imported)
    have hne : (∑ i ∈ inst.vars e, b i) ≠ inst.rhs e := fun hc => h (satisfies_iff.2 hc)
    rcases f2_eq_zero_or_one (∑ i ∈ inst.vars e, b i) with hb | hb <;>
      rcases f2_eq_zero_or_one (inst.rhs e) with hr | hr <;>
        rw [hb, hr] at hne ⊢ <;> first | exact absurd rfl hne | decide

omit [DecidableEq E] [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- **The encoding is value-preserving, not a relaxation**: the range of `fixEq inst e` is exactly
the set of assignments satisfying `e`.  `⊆` is `fixEq_satisfies`, `⊇` is
`fixEq_eq_self_of_satisfies`. -/
theorem range_fixEq (inst : ThreeLin ι E) (e : E) :
    Set.range (fixEq inst e) = {x : Space ι | inst.Satisfies x e} := by
  ext x
  constructor
  · rintro ⟨b, rfl⟩
    exact fixEq_satisfies inst e b
  · intro hx
    exact ⟨x, fixEq_eq_self_of_satisfies hx⟩

open Boolean Grassmann
open Classical in
/-- The projection of the single-shot outer game `G_{β,q}`: repair the equation player's answer at
`e`, then restrict it to the variable player's retained set `V`.  The degenerate `none` branches
exist only because `GrVertex q (Space ι)` can be empty. -/
def outerProj (inst : ThreeLin ι E) (q : ℕ) :
    OuterVarQ ι q → OuterEqQ ι E q → Space ι → Space ι
  | some (V, _), some (e, _), b => fun i => if i ∈ V then fixEq inst e b i else 0
  | _, _, _ => 0

omit [DecidableEq E] [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- **Outer acceptance implies projection acceptance.**  This is the direction the second conjunct
of `exists_outerBlockGame_of_isRegular` (`outerValue ≤ (G^k).value`) needs, and it uses only
`fixEq_eq_self_of_satisfies`. -/
theorem outerProj_of_outerAccepts {q : ℕ} {V : Finset ι} {e : E}
    {Q Q' : GrVertex q (Space ι)} {a b : Space ι} (hacc : outerAccepts inst {e} V a b) :
    (fun i => if i ∈ V then b i else 0) = outerProj inst q (some (V, Q)) (some (e, Q')) a := by
  classical
  funext i
  simp only [outerProj, fixEq_eq_self_of_satisfies (hacc.2 e (Finset.mem_singleton_self e))]
  by_cases hi : i ∈ V
  · rw [ite_eq_left hi, ite_eq_left hi]
    exact (hacc.1 i hi).symm
  · rw [ite_eq_right hi, ite_eq_right hi]

omit [DecidableEq E] [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- **Projection acceptance implies outer acceptance**, after replacing the equation player's
answer by its repair.  This is the direction the first conjunct (`(G^m).value ≤ 1 - ε₀`) needs,
and it uses only `fixEq_satisfies`. -/
theorem outerAccepts_of_outerProj {q : ℕ} {V : Finset ι} {e : E}
    {Q Q' : GrVertex q (Space ι)} {a b : Space ι}
    (h : a = outerProj inst q (some (V, Q)) (some (e, Q')) b) :
    outerAccepts inst {e} V (fixEq inst e b) (fun i => if i ∈ V then a i else 0) := by
  classical
  subst h
  refine ⟨fun i hi => ?_, fun f hf => ?_⟩
  · simp only [outerProj, ite_eq_left hi]
  · rw [Finset.mem_singleton] at hf
    subst hf
    exact fixEq_satisfies inst _ b

/-! ### KMS step 2, sub-obligation (b): span-vs-points counting

The two statements below compare the span of `q` i.i.d. uniform points with the uniform law on a
Grassmannian.  By themselves they do not give the block game, because the obstruction is
*factorization*, not simulation: `parallelRepeat` draws the `k` question pairs i.i.d.
(`FDist.iid`), while the outer game's single advice `Q` is uniform on `Gr(X_V, q)` with
`V = restrVars inst U p` the union over **all** `k` coordinates.  `q` i.i.d. *points* of `X_V`
do factor over the coordinates — that is what makes KMS's outer game a parallel
repetition — but spans do not, and the per-coordinate span cannot even be typed as a
`GrVertex q (Space ι)` for `q ≥ 4` (a coordinate keeps `|V_j| ∈ {1,3}` variables).

The block game is therefore built in the KMS points model
(`UniqueGames.DKKMS.Soundness.OuterBlockGame`).  The two counting statements below are the content
of the alternative approach mentioned in `UniqueGames/DKKMS/ERRATA.md` E2. -/

omit [DecidableEq ι] [Fintype ι] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- A `q`-tuple of vectors of a `q`-dimensional subspace `L` whose span is all of `L` is linearly
independent: the span of the family has rank `q`, which is the size of the family, so
`linearIndependent_iff_card_eq_finrank_span` applies to the family of ambient vectors, and
`LinearIndependent.of_comp` transports independence back through `L.subtype`. -/
theorem linearIndependent_of_span_range_eq {q : ℕ} {L : Submodule F2 (Space ι)}
    (hfr : Module.finrank F2 L = q) (v : Fin q → L)
    (hv : Submodule.span F2 (Set.range fun i => ((v i : Space ι))) = L) :
    LinearIndependent F2 v := by
  have hli : LinearIndependent F2 fun i => ((v i : Space ι)) := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, hv, hfr, Fintype.card_fin]
  exact LinearIndependent.of_comp L.subtype hli

omit [DecidableEq ι] [Fintype ι] [Fintype (Space ι)] in
/-- Conversely, a linearly independent `q`-tuple of a `q`-dimensional subspace `L` spans `L`: its
span sits inside `L` and has rank `q = finrank L`, so `Submodule.eq_of_le_of_finrank_eq` closes
the gap. -/
theorem span_range_eq_of_linearIndependent {q : ℕ} {L : Submodule F2 (Space ι)}
    (hfr : Module.finrank F2 L = q) {v : Fin q → L} (hv : LinearIndependent F2 v) :
    Submodule.span F2 (Set.range fun i => ((v i : Space ι))) = L := by
  have hli : LinearIndependent F2 fun i => ((v i : Space ι)) :=
    hv.map' L.subtype (Submodule.ker_subtype L)
  have hle : Submodule.span F2 (Set.range fun i => ((v i : Space ι))) ≤ L := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact (v i).2
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  have hcard := linearIndependent_iff_card_eq_finrank_span.mp hli
  rw [Fintype.card_fin, Set.finrank] at hcard
  rw [← hcard, hfr]

/-- The bijection behind `natCard_spanning_tuples`: the `q`-tuples of `W` whose span is a fixed
`q`-dimensional `L ≤ W` are exactly the ordered bases of `L`. -/
def spanningTuplesEquiv {q : ℕ} (W : Submodule F2 (Space ι)) (L : GrVertex q (Space ι))
    (hL : (L : Submodule F2 (Space ι)) ≤ W) :
    {v : Fin q → W // Submodule.span F2 (Set.range fun i => ((v i : Space ι)))
        = (L : Submodule F2 (Space ι))}
      ≃ {s : Fin q → (L : Submodule F2 (Space ι)) // LinearIndependent F2 s} where
  toFun v :=
    ⟨fun i => ⟨(v.1 i : Space ι), by
        have hmem : ((v.1 i : Space ι))
            ∈ Submodule.span F2 (Set.range fun j => ((v.1 j : Space ι))) :=
          Submodule.subset_span ⟨i, rfl⟩
        rwa [v.2] at hmem⟩,
      linearIndependent_of_span_range_eq L.2 _ v.2⟩
  invFun s :=
    ⟨fun i => ⟨((s.1 i : Space ι)), hL (s.1 i).2⟩,
      span_range_eq_of_linearIndependent L.2 s.2⟩
  left_inv v := by ext i; rfl
  right_inv s := by ext i; rfl

omit [DecidableEq ι] [Fintype (Space ι)] in
/-- **Span-vs-points, first half.**  Conditioned on independence, the span of `q` i.i.d. uniform
points of `W` is exactly uniform on `Gr(W, q)`: every `q`-dimensional `L ≤ W` is the span of the
same number `∏_{i<q} (2^q - 2^i)` of ordered `q`-tuples, namely its ordered bases.

Proved by `spanningTuplesEquiv` (the spanning tuples of `L` *are* its ordered bases) followed by
mathlib's `card_linearIndependent`, which counts the linearly independent `k`-tuples of a
finite-dimensional space over a finite field.  See the section note above: by itself this does
not give `exists_outerBlockGame_of_isRegular`, whose obstruction is coordinate factorization. -/
theorem natCard_spanning_tuples {q : ℕ} (W : Submodule F2 (Space ι)) (L : GrVertex q (Space ι))
    (hL : (L : Submodule F2 (Space ι)) ≤ W) :
    Nat.card {v : Fin q → W //
        Submodule.span F2 (Set.range fun i => ((v i : Space ι)))
          = (L : Submodule F2 (Space ι))}
      = ∏ i ∈ Finset.range q, (2 ^ q - 2 ^ i) := by
  classical
  have hfr : Module.finrank F2 (L : Submodule F2 (Space ι)) = q := L.2
  rw [Nat.card_congr (spanningTuplesEquiv W L hL),
    card_linearIndependent (K := F2) (V := (L : Submodule F2 (Space ι))) (le_of_eq hfr.symm),
    hfr, ZMod.card, Fin.prod_univ_eq_prod_range (fun i => 2 ^ q - 2 ^ i) q]

omit [DecidableEq ι] in
/-- The span of `n` vectors of a finite `F₂`-vector space has at most `2^n` elements: a spanning
set of size `n` has rank at most `n` (`finrank_range_le_card`), and a subspace of rank `r` has
`2^r` elements (`card_submodule_eq`). -/
theorem natCard_span_range_le {V : Type*} [AddCommGroup V] [Module F2 V] [Fintype V]
    {n : ℕ} (u : Fin n → V) :
    Nat.card (Submodule.span F2 (Set.range u)) ≤ 2 ^ n := by
  have hrank : Module.finrank F2 (Submodule.span F2 (Set.range u)) ≤ n := by
    have h := finrank_range_le_card (R := F2) u
    rwa [Set.finrank, Fintype.card_fin] at h
  calc Nat.card (Submodule.span F2 (Set.range u))
      = 2 ^ Module.finrank F2 (Submodule.span F2 (Set.range u)) := card_submodule_eq _
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hrank

omit [DecidableEq ι] [Fintype ι] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- **Cardinality step for `natCard_dependent_tuples_le`, base case.**  There are no dependent
`0`-tuples: the empty family is vacuously linearly independent. -/
theorem natCard_dependent_tuples_zero (W : Submodule F2 (Space ι)) :
    Nat.card {v : Fin 0 → W // ¬ LinearIndependent F2 fun i => v i} = 0 := by
  have hempty : IsEmpty {v : Fin 0 → W // ¬ LinearIndependent F2 fun i => v i} :=
    ⟨fun v => v.2 linearIndependent_empty_type⟩
  exact Nat.card_eq_zero.mpr (Or.inl hempty)

omit [DecidableEq ι] [Module.Finite F2 (Space ι)] in
/-- **Cardinality step for `natCard_dependent_tuples_le`, inductive case.**  Splitting a
dependent `(n+1)`-tuple `v` on whether `Fin.init v` is already dependent
(`linearIndependent_finSucc'`) embeds the dependent `(n+1)`-tuples, via
`v ↦ (Fin.init v, v (Fin.last n))`, into the disjoint union of `{dependent n-tuples} × W` and
`Σ u, span(range u)`, giving the additive bound below. -/
theorem natCard_dependent_tuples_succ_le (n : ℕ) (W : Submodule F2 (Space ι)) :
    Nat.card {v : Fin (n + 1) → W // ¬ LinearIndependent F2 fun i => v i}
      ≤ Nat.card {u : Fin n → W // ¬ LinearIndependent F2 fun i => u i} * Nat.card W
          + Nat.card (Fin n → W) * 2 ^ n := by
  classical
  -- `e2 v = (Fin.init v, v (Fin.last n))`, a bijection `(Fin (n+1) → W) ≃ (Fin n → W) × W`.
  set e2 : (Fin (n + 1) → W) ≃ (Fin n → W) × W :=
    (Fin.snocEquiv (fun _ => W)).symm.trans (Equiv.prodComm W (Fin n → W)) with he2
  have he2_apply : ∀ v : Fin (n + 1) → W, e2 v = (Fin.init v, v (Fin.last n)) := by
    intro v; rw [he2]; simp [Fin.snocEquiv_symm_apply]
  set T1 : Type _ := {u : Fin n → W // ¬ LinearIndependent F2 fun i => u i} × W with hT1
  set T2 : Type _ := {p : (Fin n → W) × W // p.2 ∈ Submodule.span F2 (Set.range fun i => p.1 i)}
    with hT2
  have hinj : Function.Injective
      (fun a : {v : Fin (n + 1) → W // ¬ LinearIndependent F2 fun i => v i} =>
        (if h1 : ¬ LinearIndependent F2 (fun i => (e2 a.1).1 i) then
          (Sum.inl (⟨(e2 a.1).1, h1⟩, (e2 a.1).2) : T1 ⊕ T2)
        else
          Sum.inr ⟨e2 a.1, by
            have hLI : LinearIndependent F2 fun i => (e2 a.1).1 i := not_not.mp h1
            by_contra hnot
            rw [he2_apply] at hLI hnot
            exact a.2 (linearIndependent_finSucc'.2 ⟨hLI, hnot⟩)⟩)) := by
    rintro ⟨v, hv⟩ ⟨v', hv'⟩ h
    dsimp only at h
    have hpair : e2 v = e2 v' := by
      by_cases h1 : ¬ LinearIndependent F2 (fun i => (e2 v).1 i) <;>
        by_cases h1' : ¬ LinearIndependent F2 (fun i => (e2 v').1 i)
      · rw [dite_eq_left h1, dite_eq_left h1', Sum.inl.injEq, Prod.mk.injEq] at h
        exact Prod.ext (congrArg Subtype.val h.1) h.2
      · rw [dite_eq_left h1, dite_eq_right h1'] at h; simp at h
      · rw [dite_eq_right h1, dite_eq_left h1'] at h; simp at h
      · rw [dite_eq_right h1, dite_eq_right h1', Sum.inr.injEq] at h
        exact congrArg Subtype.val h
    have : v = v' := e2.injective hpair
    exact Subtype.ext this
  have hT2le : Nat.card T2 ≤ Nat.card (Fin n → W) * 2 ^ n := by
    have hcongr : Nat.card T2
        = Nat.card (Σ _u : Fin n → W, {w : W //
            w ∈ Submodule.span F2 (Set.range fun i => _u i)}) := by
      rw [hT2]
      exact Nat.card_congr
        (Equiv.subtypeProdEquivSigmaSubtype
          (fun (u : Fin n → W) (w : W) => w ∈ Submodule.span F2 (Set.range fun i => u i)))
    have hfib : ∀ u : Fin n → W,
        Nat.card {w : W // w ∈ Submodule.span F2 (Set.range fun i => u i)}
          ≤ 2 ^ n := fun u => natCard_span_range_le _
    have hsum : Nat.card (Σ _u : Fin n → W,
          {w : W // w ∈ Submodule.span F2 (Set.range fun i => _u i)})
        ≤ ∑ _u : Fin n → W, 2 ^ n := by
      rw [Nat.card_sigma]
      exact Finset.sum_le_sum fun u _ => hfib u
    rw [hcongr]
    calc Nat.card (Σ _u : Fin n → W,
          {w : W // w ∈ Submodule.span F2 (Set.range fun i => _u i)})
        ≤ ∑ _u : Fin n → W, 2 ^ n := hsum
      _ = Nat.card (Fin n → W) * 2 ^ n := by
          rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul]
  calc Nat.card {v : Fin (n + 1) → W // ¬ LinearIndependent F2 fun i => v i}
      ≤ Nat.card (T1 ⊕ T2) := Nat.card_le_card_of_injective _ hinj
    _ = Nat.card T1 + Nat.card T2 := Nat.card_sum
    _ = Nat.card {u : Fin n → W // ¬ LinearIndependent F2 fun i => u i} * Nat.card W
          + Nat.card T2 := by rw [hT1, Nat.card_prod]
    _ ≤ Nat.card {u : Fin n → W // ¬ LinearIndependent F2 fun i => u i} * Nat.card W
          + Nat.card (Fin n → W) * 2 ^ n := by gcongr

-- Sub-obligation (b), second half: the induction below is the union bound over `i < q` of
-- "the `i`-th point lies in the span of the earlier ones", each of probability `≤ 2^{i-d}`.
omit [DecidableEq ι] [Module.Finite F2 (Space ι)] in
/-- **Span-vs-points, second half.**  The independence event is nearly certain: `q` i.i.d. uniform
points of a `d`-dimensional `W` are dependent with probability at most `2^{q-d}`. -/
theorem natCard_dependent_tuples_le {q : ℕ} (W : Submodule F2 (Space ι)) :
    Nat.card {v : Fin q → W // ¬ LinearIndependent F2 fun i => v i}
        * 2 ^ Module.finrank F2 W
      ≤ 2 ^ q * Nat.card (Fin q → W) := by
  classical
  induction q with
  | zero =>
    rw [natCard_dependent_tuples_zero]
    simp
  | succ n ih =>
    have hW : Nat.card W = 2 ^ Module.finrank F2 W := card_submodule_eq W
    have hcardFin : ∀ m : ℕ, Nat.card (Fin m → W) = (2 ^ Module.finrank F2 W) ^ m := by
      intro m
      rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
        ← Nat.card_eq_fintype_card, hW]
    have hbound := natCard_dependent_tuples_succ_le n W
    rw [hW] at hbound
    calc Nat.card {v : Fin (n + 1) → W // ¬ LinearIndependent F2 fun i => v i}
          * 2 ^ Module.finrank F2 W
        ≤ (Nat.card {u : Fin n → W // ¬ LinearIndependent F2 fun i => u i}
              * 2 ^ Module.finrank F2 W + Nat.card (Fin n → W) * 2 ^ n)
            * 2 ^ Module.finrank F2 W := by gcongr
      _ ≤ (2 ^ n * Nat.card (Fin n → W) + Nat.card (Fin n → W) * 2 ^ n)
            * 2 ^ Module.finrank F2 W := by gcongr
      _ = 2 ^ (n + 1) * Nat.card (Fin (n + 1) → W) := by
          rw [hcardFin n, hcardFin (n + 1)]; ring

-- The comparison of the two advice models and KMS step 2 are carried out in
-- `UniqueGames.DKKMS.Soundness.OuterBlockGame`, which imports
-- this file and the KMS point-advice modules. The resulting game is
-- `pointBaseProjectionGame`; its variable-player questions contain a variable set and
-- q points, and its equation-player questions contain an equation and q points.
-- Projection encoding corrects the equation player's answer to satisfy its equation.
-- `pointBaseGame_parallelRepeat_value_eq_projection` preserves the game value exactly.
--
-- Shared Grassmann advice does not factor across the coordinates of a repeated game:
-- every coordinate sees the same subspace of the joint restricted-variable space.
-- In contrast, q independent uniform points on the disjoint coordinate sets of a
-- legitimate tuple do factor coordinatewise. Passing from independent point lists to
-- their spans uses `adviceAvg_independent_span_ambient` in `UniqueGames.KMS.Outer.Points`.
-- The dependent-list density is at most 2^q / 2^k because each legitimate restriction
-- keeps at least k variables. The span comparison therefore retains an advice-loss
-- factor; it does not identify the two question laws directly.
--
-- Legitimacy is also a joint condition, not an independent per-coordinate restriction.
-- The regularity hypothesis bounds equation conflicts. The mass estimates here and in
-- `UniqueGames.KMS.Outer.LegitimateMass` bound the discarded mass by
--   η = legitimacyLoss k |E| = 241 * k * (k - 1) / (2 * |E|).
-- The linear size condition 241 * k ≤ |E| supplies legitimate tuples and the mass bound.
-- Making η small requires |E| large relative to k²; the linear condition alone does not
-- provide that stronger conclusion. For a nonnegative integrand, conditioning is
-- controlled by the legitimacy mass, as in `avgOn_legitTuples_le_avgOn_powersetCard`.
--
-- `exists_outerBlockGame_of_isRegular` combines the two comparisons in the form
--   (1 - η) * ((1 - 2^q / 2^k) * outerValue) ≤ (G.parallelRepeat k).value + η.
-- This multiplicative form needs no assumption η < 1. Its hypotheses include regularity,
-- the satisfaction bound at s < 1, 0 < β ≤ 1, q < k, and 241 * k ≤ |E|.
-- The hard-coordinate estimate gives a uniform positive gap after outerBlockLen β q
-- repetitions. Subsequent soundness bounds retain η explicitly and control it through
-- the choice of instance size; they do not use a lossless domination of outerValue.
--
-- The empty-instance counterexample below explains why a statement without a size or
-- non-degeneracy condition cannot provide this gap. In the subspace-question model,
-- q above the ambient dimension also leaves no q-dimensional advice windows. Neither
-- issue justifies treating a shared Grassmann window as independent coordinate advice.

/-- A projection game whose prover-1 answer type is a subsingleton has value `1`: the winning
predicate is `a = proj x y b`, which is then unconditionally true. -/
theorem ProjectionGame.value_eq_one_of_subsingleton {X Y A B : Type*} [Fintype X] [Fintype Y]
    [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] [Subsingleton A]
    (G : ProjectionGame X Y A B) : G.value = 1 := by
  classical
  refine le_antisymm
    (ProjectionGame.value_le_of_forall_strategy G (fun σ => G.winProb_le_one σ)) ?_
  obtain ⟨a⟩ := ‹Nonempty A›
  obtain ⟨b⟩ := ‹Nonempty B›
  have hσ : ProjectionGame.winProb G (⟨fun _ => a, fun _ => b⟩) = 1 := by
    unfold ProjectionGame.winProb
    rw [show (G.q.prob fun xy => ProjectionGame.wins G xy.1 xy.2 a b)
        = G.q.prob (fun _ => True) by
      congr 1
      funext xy
      simp [ProjectionGame.wins, Subsingleton.elim a (G.proj xy.1 xy.2 b)]]
    exact G.q.prob_true
  exact hσ ▸ ProjectionGame.strategyValue_le_value G _

/-- The empty `3`-Lin instance on `ι = E = Fin 0`.  It is regular vacuously, and every assignment
satisfies a `0/0 = 0` fraction of its (nonexistent) equations. -/
def emptyThreeLin : ThreeLin (Fin 0) (Fin 0) where
  vars := fun e => e.elim0
  card_vars := fun e => e.elim0
  rhs := fun e => e.elim0

theorem emptyThreeLin_isRegular : emptyThreeLin.IsRegular where
  thin := fun e _ _ => e.elim0
  degree := fun i => i.elim0

theorem emptyThreeLin_satFrac (x : Space (Fin 0)) : emptyThreeLin.satFrac x ≤ 0 := by
  simp [ThreeLin.satFrac]

/-- Counterexample to the outer-block-game statement without a size or non-degeneracy condition.

Take `s = 0`, `inst = emptyThreeLin` (`ι = E = Fin 0`), `β = 1`, and `q = 0 < 1 = k`.
Regularity and the satisfaction bound hold, but `Space (Fin 0)` is a singleton. Both answer
spaces of every candidate projection game are therefore subsingletons, so every repetition
has value `1` by `ProjectionGame.value_eq_one_of_subsingleton`. No positive gap is possible.

The negated statement below uses the subspace-question types `OuterVarQ` and `OuterEqQ`
and assumes neither nonempty legitimate tuples nor an instance-size bound. The theorem
`exists_outerBlockGame_of_isRegular` in `UniqueGames.DKKMS.Soundness.OuterBlockGame` instead uses
point-advice questions, retains both comparison losses, and requires `241 * k ≤ Fintype.card E`.
That size condition excludes this empty-instance example. -/
theorem exists_outerBlockGame_of_isRegular_degenerate_counterexample :
    ¬ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧
      ∀ {ι E : Type} [DecidableEq ι] [Fintype ι] [DecidableEq E] [Fintype E]
        [Fintype (Space ι)] [Module.Finite F2 (Space ι)]
        (inst : ThreeLin ι E) (β : ℝ) (q k : ℕ), 0 < β → β ≤ 1 → q < k →
        inst.IsRegular → (∀ x : Space ι, inst.satFrac x ≤ 0) →
        ∀ (s₁ : Finset E → GrVertex q (Space ι) → Space ι)
          (s₂ : Finset ι → GrVertex q (Space ι) → Space ι),
          ∃ G : ProjectionGame (OuterVarQ ι q) (OuterEqQ ι E q) (Space ι) (Space ι),
            (G.parallelRepeat (outerBlockLen β q)).value ≤ 1 - ε₀ ∧
            outerValue inst β q k s₁ s₂ ≤ (G.parallelRepeat k).value := by
  classical
  rintro ⟨ε₀, hε0, -, h⟩
  obtain ⟨G, hgap, -⟩ :=
    h emptyThreeLin 1 0 1 one_pos le_rfl Nat.zero_lt_one emptyThreeLin_isRegular
      emptyThreeLin_satFrac (fun _ _ => 0) (fun _ _ => 0)
  rw [ProjectionGame.value_eq_one_of_subsingleton] at hgap
  linarith


end OuterGameBridge
