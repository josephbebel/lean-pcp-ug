import Hardness.Feige.BaseGame.TwoProver
import Hardness.FourToOne.Games.LabelCoverDefs
import Hardness.FourToOne.AppendixA.GameProfile

/-!
# From Feige's §2.2 game to a label-cover instance with the Theorem A.2 profile

This file connects `Hardness.Feige.twoProverGame_value_eq_one_sub_unsatFrac` (Proposition 2.2.1 of
Feige, *A threshold of ln n for approximating set cover*, in `Hardness.Feige.BaseGame.TwoProver`)
to the shape that `Hardness.FourToOne.TheoremA2Slice.theoremA2_profile` takes as input (the
parallel-repetition part of Theorem A.2 of *On the Hardness of 4-to-1 Games with Perfect
Completeness*, TR26-179), in three steps.

1. **The alphabet fold to seven letters.**  `Hardness.HastadKhot.twoProverGame` gives `P₁` the
   alphabet `Fin 3 → Bool` (eight letters) and folds the clause check into `Clause3.repair`.
   Theorem A.2's profile wants seven — the satisfying assignments of a 3-clause.  A 3-clause is
   *unsatisfied* by exactly one of the eight assignments (the pointwise negation of `C.val`), so the
   satisfying ones are canonically indexed by the seven nonzero three-bit patterns:
   `sevenAnswer C j` agrees with `C.val` exactly on the positions where `patternOf j` is `true`.
   `sevenGame` is the resulting game and `sevenGame_value_eq` proves the fold is value-preserving,
   so Proposition 2.2.1 transfers verbatim (`sevenGame_value_eq_one_sub_unsatFrac`).

2. **The question law.**  `incidence φ` is the clause–variable incidence set.  `uniformOn_incidence`
   proves the verifier's question distribution is *uniform* on it — which needs `Clause3.var_inj`,
   since it is injectivity of `(k, i) ↦ (var k i, k)` that makes each incidence pair arise from
   exactly one (clause, position) draw — and `card_incidence` gives `3·numClauses` edges.
   `isBiregularOn_incidence` is the biregularity, and *this* is where 3CNF-**5** is used: the
   variable degree is `5` by `IsThreeCNF5`'s occurrence count, the clause degree `3` by `var_inj`.
   Proposition 2.2.1 itself needed neither.

3. **The label-cover instance.**  `feigeLabelCover` is `sevenGame` read through
   `Hardness.FourToOne.toLabelCoverInstance`, and `val_feigeLabelCover` transports Proposition
   2.2.1 to `Hardness.FourToOne.val`.  `feigeLabelCover_yes` / `feigeLabelCover_no` are the two
   sides of the gap in exactly the shape of `UniqueGames.DKKMS.BundledGame.Yes` / `.No`.

## The orientation

`Games.ProjectionGame X Y A B` has `proj : X → Y → B → A`, so it is the **`Y`/`B`
side whose answer determines the other's**.  In the clause–variable game the clause answer
determines the variable answer, so the clause side is `Y` with alphabet `B = Fin 7`, and the
variable side is `X` with alphabet `A = Bool`.  Edges therefore live in `Var × Fin numClauses`, and
biregularity comes out as `IsBiregularOn (incidence φ) 5 3` — variable degree `5` first, clause
degree `3` second.

`FourToOne.TheoremA2Slice` writes the profile the other way round (`IsBiregularOn E 3 5`, alphabets
`|A| = 7`, `|B| = 2`), i.e. with the clause side as `X`/`A`.  That orientation is *not* realisable
by a `ProjectionGame` for this game — `proj` would have to reconstruct a seven-letter clause label
from a single variable bit — and indeed `TheoremA2Slice.exampleGame` is only a shape witness whose
`proj` goes `Fin 2 → Fin 7`, the direction no clause–variable game has.  This is consistent:
`theoremA2_profile` never constrains `proj`, and it multiplies whatever `(d₀, d₁, |A|, |B|)` it is
given, so feeding it this game returns the profile `(5^u, 3^u, 2^u, 7^u)` — the transpose of the
way Theorem A.2 writes `(3^u, 5^u, 7^u, 2^u)`. `Hardness.Feige.BaseGame.Shape` reconciles these
orientations using `Games.LabelCover.transpose`, then uses `Games.LabelCover.congr` to put the
vertices and alphabets over `Fin`. Its `feigeBundled_isBaseGameShape` gives the `(3, 5, 7, 2)` base
profile.
-/

namespace Hardness.Feige

open Games HastadKhot
open scoped BigOperators
open Probability

noncomputable section

variable {Var : Type*}

/-! ## 1. The seven satisfying assignments of a 3-clause -/

/-- The seven nonzero three-bit patterns, indexed by `Fin 7`: the binary expansion of `j + 1`. -/
def patternOf (j : Fin 7) : Fin 3 → Bool := fun i => (j.val + 1).testBit i.val

theorem patternOf_ne_zero (j : Fin 7) : ∃ i, patternOf j i = true := by
  revert j
  decide

theorem patternOf_injective : Function.Injective patternOf := by decide

theorem exists_patternOf_eq {d : Fin 3 → Bool} (h : ∃ i, d i = true) :
    ∃ j, patternOf j = d := by
  revert h
  revert d
  decide

/-- **The `j`-th satisfying assignment of the clause `C`**: agree with `C.val` exactly on the
positions where `patternOf j` is `true`.

A 3-clause is unsatisfied by exactly one of the eight position assignments — the pointwise negation
of `C.val`, which is the pattern `0` — so this enumerates the seven satisfying ones without
repetition (`satBy_sevenAnswer`, `sevenAnswer_injective`, `exists_sevenAnswer_eq`). -/
def sevenAnswer (C : Clause3 Var) (j : Fin 7) : Fin 3 → Bool :=
  fun i => if patternOf j i then C.val i else !C.val i

theorem satBy_sevenAnswer (C : Clause3 Var) (j : Fin 7) : C.SatBy (sevenAnswer C j) := by
  obtain ⟨i, hi⟩ := patternOf_ne_zero j
  exact ⟨i, by simp [sevenAnswer, hi]⟩

theorem sevenAnswer_injective (C : Clause3 Var) : Function.Injective (sevenAnswer C) := by
  intro j j' h
  refine patternOf_injective (funext fun i => ?_)
  have hi := congrFun h i
  simp only [sevenAnswer] at hi
  revert hi
  generalize patternOf j i = p
  generalize patternOf j' i = p'
  generalize C.val i = v
  revert p p' v
  decide

theorem exists_sevenAnswer_eq (C : Clause3 Var) {b : Fin 3 → Bool} (h : C.SatBy b) :
    ∃ j, sevenAnswer C j = b := by
  obtain ⟨i₀, hi₀⟩ := h
  obtain ⟨j, hj⟩ := exists_patternOf_eq (d := fun i => decide (b i = C.val i))
    ⟨i₀, by simp [hi₀]⟩
  refine ⟨j, funext fun i => ?_⟩
  have hp : patternOf j i = decide (b i = C.val i) := congrFun hj i
  simp only [sevenAnswer, hp]
  generalize b i = x
  generalize C.val i = v
  revert x v
  decide

/-! ## The seven-letter game -/

variable [Fintype Var] [DecidableEq Var]

/-- **The clause–variable game with `P₁`'s alphabet folded to seven letters.**  Same verifier as
`Hardness.HastadKhot.twoProverGame`; `P₁` now names one of the seven satisfying assignments of its
clause directly, so the clause check is discharged by the alphabet instead of by `Clause3.repair`.
-/
def sevenGame (φ : CNF3 Var) [NeZero φ.numClauses] :
    ProjectionGame Var (Fin φ.numClauses) Bool (Fin 7) where
  q := questionDist φ
  proj := fun x k j => sevenAnswer (φ.clause k) j ((φ.clause k).posOf x)

omit [DecidableEq Var] in
/-- Two strategies whose clause answers agree — one in the eight-letter alphabet after repair, one
in the seven-letter alphabet — have the same acceptance probability.  The question distributions
are literally the same `FDist`, and the two acceptance predicates are then pointwise equal. -/
theorem winProb_transfer (φ : CNF3 Var) [NeZero φ.numClauses] (a : Var → Bool)
    (b₈ : Fin φ.numClauses → (Fin 3 → Bool)) (b₇ : Fin φ.numClauses → Fin 7)
    (h : ∀ k, (φ.clause k).repair (b₈ k) = sevenAnswer (φ.clause k) (b₇ k)) :
    (twoProverGame φ).winProb (a, b₈) = (sevenGame φ).winProb (a, b₇) := by
  classical
  show (questionDist φ).prob _ = (questionDist φ).prob _
  refine FDist.prob_congr _ fun xy => ?_
  show (a xy.1 = (φ.clause xy.2).repair (b₈ xy.2) ((φ.clause xy.2).posOf xy.1))
    ↔ (a xy.1 = sevenAnswer (φ.clause xy.2) (b₇ xy.2) ((φ.clause xy.2).posOf xy.1))
  rw [h xy.2]

omit [DecidableEq Var] in
/-- **The fold is value-preserving.**  `repair` is onto the satisfying assignments and the identity
on them, and `sevenAnswer` enumerates exactly those, so the two games have the same effective
strategy space. -/
theorem sevenGame_value_eq (φ : CNF3 Var) [NeZero φ.numClauses] :
    (sevenGame φ).value = (twoProverGame φ).value := by
  classical
  refine le_antisymm ?_ ?_
  · refine ProjectionGame.value_le_of_forall_strategy _ fun σ => ?_
    obtain ⟨a, b₇⟩ := σ
    have hrep : ∀ k, (φ.clause k).repair (sevenAnswer (φ.clause k) (b₇ k))
        = sevenAnswer (φ.clause k) (b₇ k) :=
      fun k => (φ.clause k).repair_of_satBy (satBy_sevenAnswer _ _)
    rw [← winProb_transfer φ a (fun k => sevenAnswer (φ.clause k) (b₇ k)) b₇ hrep]
    exact ProjectionGame.strategyValue_le_value _ _
  · refine ProjectionGame.value_le_of_forall_strategy _ fun σ => ?_
    obtain ⟨a, b₈⟩ := σ
    choose b₇ hb₇ using fun k =>
      exists_sevenAnswer_eq (φ.clause k) ((φ.clause k).satBy_repair (b₈ k))
    rw [winProb_transfer φ a b₈ b₇ fun k => (hb₇ k).symm]
    exact ProjectionGame.strategyValue_le_value _ _

/-- **Proposition 2.2.1 for the seven-letter game.** -/
theorem sevenGame_value_eq_one_sub_unsatFrac (φ : CNF3 Var) [NeZero φ.numClauses] :
    (sevenGame φ).value = 1 - unsatFrac φ / 3 := by
  rw [sevenGame_value_eq, twoProverGame_value_eq_one_sub_unsatFrac]

/-! ## 2. The question law: uniform on the clause–variable incidence set -/

/-- The clause–variable incidence set: the pairs `(x, k)` with `x` a variable of clause `k`.
The order is `Var × Fin numClauses` because that is `X × Y` for `sevenGame`; see the orientation
note in the module docstring. -/
def incidence (φ : CNF3 Var) : Finset (Var × Fin φ.numClauses) :=
  Finset.univ.filter fun e => ∃ i, (φ.clause e.2).var i = e.1

theorem mem_incidence {φ : CNF3 Var} {e : Var × Fin φ.numClauses} :
    e ∈ incidence φ ↔ ∃ i, (φ.clause e.2).var i = e.1 := by
  rw [incidence, Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ _)

theorem incidence_nonempty (φ : CNF3 Var) [NeZero φ.numClauses] : (incidence φ).Nonempty := by
  have hk : 0 < φ.numClauses := Nat.pos_of_ne_zero (NeZero.ne φ.numClauses)
  exact ⟨((φ.clause ⟨0, hk⟩).var 0, ⟨0, hk⟩), mem_incidence.2 ⟨0, rfl⟩⟩

/-- **The incidence set has `3·numClauses` elements**: three distinct variables per clause, which
is `Clause3.var_inj`. -/
theorem card_incidence (φ : CNF3 Var) : (incidence φ).card = 3 * φ.numClauses := by
  classical
  have hbij : (Finset.univ : Finset (Fin φ.numClauses × Fin 3)).card = (incidence φ).card := by
    refine Finset.card_bij' (fun p _ => ((φ.clause p.1).var p.2, p.1))
      (fun e _ => (e.2, (φ.clause e.2).posOf e.1)) ?_ ?_ ?_ ?_
    · intro p _
      exact mem_incidence.2 ⟨p.2, rfl⟩
    · intro e _
      exact Finset.mem_univ _
    · intro p _
      exact Prod.ext rfl (Clause3.posOf_var _ _)
    · intro e he
      exact Prod.ext ((φ.clause e.2).var_posOf (mem_incidence.1 he)) rfl
  rw [← hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Nat.mul_comm]

/-- The fibre of the question map over `(x, k)`: one (clause, position) draw if `x` occurs in
clause `k`, none otherwise.  Uniqueness is `Clause3.var_inj` again, through `Clause3.posOf_var`. -/
theorem card_questionFiber (φ : CNF3 Var) (x : Var) (k : Fin φ.numClauses) :
    (Finset.univ.filter fun p : Fin φ.numClauses × Fin 3 =>
        ((φ.clause p.1).var p.2, p.1) = (x, k)).card
      = if (x, k) ∈ incidence φ then 1 else 0 := by
  classical
  by_cases hmem : (x, k) ∈ incidence φ
  · rw [ite_eq_left hmem]
    have hset : (Finset.univ.filter fun p : Fin φ.numClauses × Fin 3 =>
        ((φ.clause p.1).var p.2, p.1) = (x, k)) = {(k, (φ.clause k).posOf x)} := by
      ext p
      rw [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨-, hp⟩
        obtain ⟨hvar, hfst⟩ := Prod.mk.injEq .. ▸ hp
        subst hfst
        refine Prod.ext rfl ?_
        rw [← hvar, Clause3.posOf_var]
      · rintro rfl
        exact ⟨Finset.mem_univ _,
          Prod.ext ((φ.clause k).var_posOf (mem_incidence.1 hmem)) rfl⟩
    rw [hset, Finset.card_singleton]
  · rw [ite_eq_right hmem, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro p -
    rintro hp
    obtain ⟨hvar, hfst⟩ := Prod.mk.injEq .. ▸ hp
    exact hmem (mem_incidence.2 ⟨p.2, by rw [← hfst] at *; exact hvar⟩)

/-- **The verifier asks a uniformly random incidence pair.**  This is the hypothesis both
`Hardness.FourToOne.projectionGame_value_eq_val` and
`Hardness.FourToOne.TheoremA2Slice.theoremA2_profile` need; the two predicates are definitionally
equal, so one proof serves both. -/
theorem uniformOn_incidence (φ : CNF3 Var) [NeZero φ.numClauses] :
    FourToOne.IsUniformOn (questionDist φ) (incidence φ) := by
  classical
  rintro ⟨x, k⟩
  have hcard : ((incidence φ).card : NNReal) = ((φ.numClauses * 3 : ℕ) : NNReal) := by
    rw [card_incidence, Nat.mul_comm]
  show ((FDist.uniform (Fin φ.numClauses × Fin 3)).map
      fun p => ((φ.clause p.1).var p.2, p.1)).p (x, k) = _
  rw [FDist.map_apply, FDist.probNNReal, ← Finset.sum_filter]
  have hconst : ∀ p ∈ (Finset.univ.filter fun p : Fin φ.numClauses × Fin 3 =>
      ((φ.clause p.1).var p.2, p.1) = (x, k)),
      (FDist.uniform (Fin φ.numClauses × Fin 3)).p p
        = ((φ.numClauses * 3 : ℕ) : NNReal)⁻¹ := by
    intro p _
    rw [FDist.uniform_apply, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_questionFiber, hcard, nsmul_eq_mul]
  by_cases hmem : (x, k) ∈ incidence φ
  · rw [ite_eq_left hmem, ite_eq_left hmem, Nat.cast_one, one_mul]
  · rw [ite_eq_right hmem, ite_eq_right hmem, Nat.cast_zero, zero_mul]

theorem uniformQuestions_incidence (φ : CNF3 Var) [NeZero φ.numClauses] :
    FourToOne.TheoremA2Slice.UniformQuestions (sevenGame φ).q (incidence φ) :=
  uniformOn_incidence φ

/-! ### Biregularity: this is where 3CNF-5 is used -/

/-- **The incidence set is `(5, 3)`-biregular** for a 3CNF-5 formula: every variable occurs in
exactly five clauses (`IsThreeCNF5`), every clause has exactly three distinct variables
(`Clause3.var_inj`).

The order `5, 3` is `(X-degree, Y-degree)` with `X = Var`; see the orientation note in the module
docstring for why the clause side cannot be `X`. -/
theorem isBiregularOn_incidence (φ : CNF3 Var) (h5 : IsThreeCNF5 φ) :
    FourToOne.TheoremA2Slice.IsBiregularOn (incidence φ) 5 3 := by
  classical
  constructor
  · intro x
    have hbij : ((incidence φ).filter fun e => e.1 = x).card = (occurrences φ x).card := by
      refine Finset.card_bij' (fun e _ => e.2) (fun k _ => (x, k)) ?_ ?_ ?_ ?_
      · intro e he
        obtain ⟨hmem, hfst⟩ := Finset.mem_filter.1 he
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hfst ▸ mem_incidence.1 hmem⟩
      · intro k hk
        obtain ⟨-, hk'⟩ := Finset.mem_filter.1 hk
        exact Finset.mem_filter.2 ⟨mem_incidence.2 hk', rfl⟩
      · intro e he
        exact (Prod.ext (Finset.mem_filter.1 he).2.symm rfl)
      · intro k _; rfl
    rw [hbij, h5.2 x]
  · intro k
    have hbij : (Finset.univ : Finset (Fin 3)).card
        = ((incidence φ).filter fun e => e.2 = k).card := by
      refine Finset.card_bij' (fun i _ => ((φ.clause k).var i, k))
        (fun e _ => (φ.clause k).posOf e.1) ?_ ?_ ?_ ?_
      · intro i _
        exact Finset.mem_filter.2 ⟨mem_incidence.2 ⟨i, rfl⟩, rfl⟩
      · intro e _
        exact Finset.mem_univ _
      · intro i _
        exact Clause3.posOf_var _ _
      · intro e he
        obtain ⟨hmem, hsnd⟩ := Finset.mem_filter.1 he
        have h' : ∃ i, (φ.clause k).var i = e.1 := by
          rw [← hsnd]
          exact mem_incidence.1 hmem
        exact Prod.ext ((φ.clause k).var_posOf h') hsnd.symm
    rw [← hbij, Finset.card_univ, Fintype.card_fin]

/-! ## 3. The label-cover instance -/

/-- **Feige's §2.2 game as a label-cover instance.**  `A`-side: the variables, alphabet `Bool`.
`B`-side: the clauses, alphabet `Fin 7`.  Constraint on an incidence pair: the clause label,
restricted to that variable, is the variable label. -/
def feigeLabelCover (φ : CNF3 Var) [NeZero φ.numClauses] :
    FourToOne.LabelCoverInstance Var (Fin φ.numClauses) Bool (Fin 7) :=
  FourToOne.toLabelCoverInstance (sevenGame φ) (incidence φ) (incidence_nonempty φ)

/-- Every constraint is a projection constraint, in the `ProjectionGame` direction: the clause
label (seven letters) determines the variable label (two letters).  This is the `L`/`R`-swapped
reading of Definition 1.1 that `Hardness.FourToOne.toLabelCoverInstance` produces. -/
theorem feigeLabelCover_isProjection (φ : CNF3 Var) [NeZero φ.numClauses] :
    ∀ e ∈ (feigeLabelCover φ).edges,
      ∃ f : Fin 7 → Bool, ∀ a b, (a, b) ∈ (feigeLabelCover φ).constraint e ↔ f b = a :=
  FourToOne.toLabelCoverInstance_isProjectionGame (sevenGame φ) (incidence φ)
    (incidence_nonempty φ)

/-- **Proposition 2.2.1 at the label-cover level.** -/
theorem val_feigeLabelCover (φ : CNF3 Var) [NeZero φ.numClauses] :
    FourToOne.val (feigeLabelCover φ) = 1 - unsatFrac φ / 3 := by
  show FourToOne.val (FourToOne.toLabelCoverInstance (sevenGame φ) (incidence φ)
      (incidence_nonempty φ)) = 1 - unsatFrac φ / 3
  rw [← FourToOne.projectionGame_value_eq_val (sevenGame φ) (incidence φ)
    (incidence_nonempty φ) (uniformOn_incidence φ)]
  exact sevenGame_value_eq_one_sub_unsatFrac φ

/-- **The NO side**, in the shape of `UniqueGames.DKKMS.BundledGame.No`: no assignment beats
`1 - ε/3`. -/
theorem feigeLabelCover_no (φ : CNF3 Var) [NeZero φ.numClauses]
    (c : LabelCover.Assignment (feigeLabelCover φ)) :
    (feigeLabelCover φ).value c ≤ 1 - unsatFrac φ / 3 := by
  show LabelCover.value (FourToOne.toLabelCoverInstance (sevenGame φ) (incidence φ)
      (incidence_nonempty φ)) c ≤ 1 - unsatFrac φ / 3
  rw [← FourToOne.winProb_eq_value_toLabelCoverInstance (sevenGame φ) (incidence φ)
    (incidence_nonempty φ) (uniformOn_incidence φ) c,
    ← sevenGame_value_eq_one_sub_unsatFrac φ]
  exact ProjectionGame.strategyValue_le_value _ _

/-- **The YES side**, in the shape of `UniqueGames.DKKMS.BundledGame.Yes`: a satisfying assignment
of `φ` gives a label-cover assignment of value `1`.  `P₂` plays `τ`, `P₁` names the satisfying
assignment of its clause that `τ` induces. -/
theorem feigeLabelCover_yes (φ : CNF3 Var) [NeZero φ.numClauses]
    {τ : Var → Bool} (hτ : φ.SatBy τ) :
    ∃ c : LabelCover.Assignment (feigeLabelCover φ), 1 ≤ (feigeLabelCover φ).value c := by
  classical
  choose b₇ hb₇ using fun k =>
    exists_sevenAnswer_eq (φ.clause k) (h := hτ k)
  refine ⟨⟨τ, b₇⟩, ?_⟩
  show (1 : ℝ) ≤ LabelCover.value (FourToOne.toLabelCoverInstance (sevenGame φ) (incidence φ)
      (incidence_nonempty φ)) ⟨τ, b₇⟩
  rw [← FourToOne.winProb_eq_value_toLabelCoverInstance (sevenGame φ) (incidence φ)
    (incidence_nonempty φ) (uniformOn_incidence φ) ⟨τ, b₇⟩]
  have hrep : ∀ k, (φ.clause k).repair (fun i => τ ((φ.clause k).var i))
      = sevenAnswer (φ.clause k) (b₇ k) := by
    intro k
    rw [(φ.clause k).repair_of_satBy (hτ k)]
    exact (hb₇ k).symm
  rw [← winProb_transfer φ τ (fun k i => τ ((φ.clause k).var i)) b₇ hrep]
  exact le_of_eq (twoProverGame_winProb_honest φ hτ).symm

/-! ## The repeated profile, run on Feige's game

`Hardness.FourToOne.TheoremA2Slice.theoremA2_profile` applied to `sevenGame`, with every hypothesis
supplied by the results above: the Theorem A.2 profile of the clause–variable game of a 3CNF-5
formula. -/

/-- **Theorem A.2's profile, on Feige's game.**  For every `u` there is an `α > 0` such that the
`u`-fold repetition of the clause–variable game of a 3CNF-5 formula `φ` asks a uniformly random
edge of a nonempty `(5^u, 3^u)`-biregular edge set over alphabets of sizes `2^u` and `7^u`; it has
value `1` if `φ` is satisfiable; and if `ε = unsatFrac φ > 0` its value is at most
`(1 - ε/6)^⌊α · (ε/3) · u⌋`, the exponential decay of the gap `ε/3` of Proposition 2.2.1 by
Rao's parallel repetition theorem. -/
theorem feige_repeated_profile (φ : CNF3 Var) [NeZero φ.numClauses] (h5 : IsThreeCNF5 φ) (u : ℕ) :
    ∃ α : ℝ, 0 < α ∧
      (FourToOne.TheoremA2Slice.repeatEdges (incidence φ) u).Nonempty ∧
      FourToOne.TheoremA2Slice.UniformQuestions ((sevenGame φ).parallelRepeat u).q
        (FourToOne.TheoremA2Slice.repeatEdges (incidence φ) u) ∧
      FourToOne.TheoremA2Slice.IsBiregularOn
        (FourToOne.TheoremA2Slice.repeatEdges (incidence φ) u) (5 ^ u) (3 ^ u) ∧
      Fintype.card (Fin u → Bool) = 2 ^ u ∧
      Fintype.card (Fin u → Fin 7) = 7 ^ u ∧
      ((∃ τ, φ.SatBy τ) → ((sevenGame φ).parallelRepeat u).value = 1) ∧
      (0 < unsatFrac φ →
        ((sevenGame φ).parallelRepeat u).value
          ≤ (1 - unsatFrac φ / 6) ^ ⌊α * (unsatFrac φ / 3) * (u : ℝ)⌋₊) := by
  obtain ⟨α, hα, hprofile⟩ := FourToOne.TheoremA2Slice.theoremA2_profile
  refine ⟨α, hα, ?_⟩
  by_cases hpos : 0 < unsatFrac φ
  · obtain ⟨h1, h2, h3, h4, h5', h6, h7⟩ :=
      hprofile (sevenGame φ) (incidence φ) 5 3 u (ε := unsatFrac φ / 3)
        (incidence_nonempty φ) (uniformQuestions_incidence φ) (isBiregularOn_incidence φ h5)
        (by linarith)
    refine ⟨h1, h2, h3, by rw [h4]; norm_num, by rw [h5']; norm_num, ?_, ?_⟩
    · rintro ⟨τ, hτ⟩
      exact h6 (by
        rw [sevenGame_value_eq_one_sub_unsatFrac φ,
          unsatFrac_eq_zero_of_satisfiable φ hτ]
        norm_num)
    · intro _
      have hval : (sevenGame φ).value ≤ 1 - unsatFrac φ / 3 :=
        le_of_eq (sevenGame_value_eq_one_sub_unsatFrac φ)
      have := h7 hval
      calc ((sevenGame φ).parallelRepeat u).value
          ≤ (1 - unsatFrac φ / 3 / 2) ^ ⌊α * (unsatFrac φ / 3) * (u : ℝ)⌋₊ := this
        _ = (1 - unsatFrac φ / 6) ^ ⌊α * (unsatFrac φ / 3) * (u : ℝ)⌋₊ := by ring_nf
  · obtain ⟨h1, h2, h3, h4, h5', h6, -⟩ :=
      hprofile (sevenGame φ) (incidence φ) 5 3 u (ε := 1)
        (incidence_nonempty φ) (uniformQuestions_incidence φ) (isBiregularOn_incidence φ h5)
        one_pos
    refine ⟨h1, h2, h3, by rw [h4]; norm_num, by rw [h5']; norm_num, ?_, ?_⟩
    · rintro ⟨τ, hτ⟩
      exact h6 (by
        rw [sevenGame_value_eq_one_sub_unsatFrac φ,
          unsatFrac_eq_zero_of_satisfiable φ hτ]
        norm_num)
    · intro hc; exact absurd hc hpos

/-! ## Examples: the construction on concrete formulas -/

/-- The 3CNF-5 witness has `3 · 5 = 15` incidence pairs. -/
theorem threeCNF5Example_card_incidence : (incidence threeCNF5Example).card = 15 := by decide

/-- Biregularity of the witness, checked by `decide`; `isBiregularOn_incidence` derives it from
`IsThreeCNF5`. -/
theorem threeCNF5Example_biregular_decide :
    FourToOne.TheoremA2Slice.IsBiregularOn (incidence threeCNF5Example) 5 3 := by
  constructor <;> decide

theorem threeCNF5Example_biregular :
    FourToOne.TheoremA2Slice.IsBiregularOn (incidence threeCNF5Example) 5 3 :=
  isBiregularOn_incidence threeCNF5Example threeCNF5Example_isThreeCNF5

/-- The label cover of the satisfiable 3CNF-5 witness has value `1`. -/
theorem threeCNF5Example_val : FourToOne.val (feigeLabelCover threeCNF5Example) = 1 := by
  rw [val_feigeLabelCover,
    unsatFrac_eq_zero_of_satisfiable threeCNF5Example threeCNF5Example_satBy]
  norm_num

/-- **The gap survives the construction.**  `gapExample` has `ε = 1/8`, so its label-cover
instance has `val` exactly `23/24 < 1`: the fold to seven letters, the uniform question law and the
label-cover transport all preserve Proposition 2.2.1's constant.  (`gapExample` is not 5-regular,
but none of `sevenGame`, `incidence` or `feigeLabelCover` uses 5-regularity; only biregularity
does.) -/
theorem gapExample_val : FourToOne.val (feigeLabelCover gapExample) = 23 / 24 := by
  rw [val_feigeLabelCover, gapExample_unsatFrac]
  norm_num

/-- The seven-letter game of `gapExample` also has value `23/24`: the alphabet fold does not raise
it to `1`. -/
theorem gapExample_sevenGame_value : (sevenGame gapExample).value = 23 / 24 := by
  rw [sevenGame_value_eq]
  exact gapExample_value

/-! ## From this instance to `IsBaseGameShape` and the reduction

`Hardness.Feige.BaseGame.Shape` constructs `feigeBundled` by transposing `feigeLabelCover` and
transporting `Var` and `Bool` to finite indices with `Games.LabelCover.congr`. For a 3CNF-5 formula,
`feigeBundled_isBaseGameShape` proves the required `(3, 5)` biregularity and projection direction
`Fin 7 → Fin 2`. Its YES/NO theorems transport the value gap as well.

These transports are statements about games, not bit strings.  The bit-level polynomial-time
reduction is `Hardness.FourToOne.AppendixA.gapBaseGame_npHard`. -/

end

end Hardness.Feige
