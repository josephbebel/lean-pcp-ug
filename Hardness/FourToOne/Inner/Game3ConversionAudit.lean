import Games.General.Basic

/-!
# No value-preserving conversion to an exactly 4-to-1 game

TR26-179 (Fei, Minzer and Wang, "On the Hardness of 4-to-1 Games with Perfect Completeness")
says after Definition 6.29 that its "at most 4-to-1" game can be turned into an exactly 4-to-1
game, without giving the construction (`Hardness/FourToOne/ERRATA.md` E85). This file states the
value-preserving form of that claim as an unasserted proposition,
`AtMostFourToOneConversionClaim`, and refutes it (`not_atMostFourToOneConversionClaim`). The game
`Game3` and its completeness proof are in `Hardness.FourToOne.Inner.Game3`.
-/

namespace Hardness.FourToOne.Inner

open Probability Games

noncomputable section

/-! ### Games with an explicit answer alphabet -/

/-- A two-prover game whose answer alphabets are part of the data.  Used only to state the
conversion of an "at most 4-to-1" game into an exactly 4-to-1 game, whose alphabet TR26-179 does
not specify. -/
structure AnswerAlphabetGame (X Y : Type u) [Fintype X] [Fintype Y] where
  /-- The answer alphabet of the `X`/`A` prover (Bob, in this development). -/
  answerA : Type u
  /-- The answer alphabet of the `Y`/`B` prover (Alice). -/
  answerB : Type u
  /-- The `A`-alphabet is finite (`Games.Game` requires it). -/
  fintypeA : Fintype answerA
  /-- The `B`-alphabet is finite. -/
  fintypeB : Fintype answerB
  /-- The `A`-alphabet is nonempty (`Games.Game.value` requires it). -/
  nonemptyA : Nonempty answerA
  /-- The `B`-alphabet is nonempty. -/
  nonemptyB : Nonempty answerB
  /-- The game itself. -/
  game : @Game X Y answerA answerB inferInstance inferInstance fintypeA fintypeB

attribute [instance] AnswerAlphabetGame.fintypeA AnswerAlphabetGame.fintypeB
  AnswerAlphabetGame.nonemptyA AnswerAlphabetGame.nonemptyB

/-- The value of an `AnswerAlphabetGame`. -/
def AnswerAlphabetGame.value {X Y : Type u} [Fintype X] [Fintype Y]
    (G : AnswerAlphabetGame X Y) : ℝ :=
  G.game.value

/-- Definition 1.1's `4`-to-`1` condition, read on a two-prover game: for every question pair of
positive probability and every answer of the `B`-prover, exactly four answers of the `A`-prover are
accepted. -/
def AnswerAlphabetGame.IsFourToOne {X Y : Type u} [Fintype X] [Fintype Y]
    (G : AnswerAlphabetGame X Y) : Prop :=
  ∀ x y, G.game.q.p (x, y) ≠ 0 →
    ∀ b : G.answerB, Nat.card {a : G.answerA // G.game.accept x y a b} = 4

/-! ### The value-preserving conversion claim

TR26-179 says, right after Definition 6.29: "It is not difficult to turn this 'at most 4-to-1' game
into an actual 4-to-1 game as per Definition 1.1, and we will include that in the full version of
the paper."  No construction is given. The natural reading, for an arbitrary game, is: from a
game in which every `B`-answer has at most four accepted `A`-answers, build a game on the same
questions, with the same value, in which every `B`-answer has exactly four.

That statement is false, so it is stated here as an unasserted `def` together with its refutation
(`not_atMostFourToOneConversionClaim`). The obstruction is the exact preservation of the value: an
exactly 4-to-1 verifier accepts some answer against every `B`-answer at every supported question,
so on a single supported question pair its value is `1`, while the input game may have value `0`
(`value_emptyGame`).

A correct form of the conversion is
`Hardness.FourToOne.Normalization.exists_fourToOne_normalization`. It differs from the false claim
in three ways:

1. It concludes `val(G) ≤ val(Ĝ) ≤ val(G) + η` rather than `val(Ĝ) = val(G)`; by
   `not_atMostFourToOneConversionClaim` an additive loss is unavoidable. Perfect completeness
   (`val(G) = 1 ⟹ val(Ĝ) = 1`) is preserved exactly.
2. The output is a `UniqueGames.DKKMS.WeightedGame` whose edges carry multiplicity, not a
   `Games.Game` on the same questions. The construction replaces one edge by several parallel
   constraints whose completion shift is seen by neither prover; the `accept` of a `Games.Game` is
   a function of the question pair alone, so it cannot represent such a family. (Neither can a
   `Games.LabelCover`, whose `edges : Finset (A × B)` is a set of endpoint pairs.)
3. The hypothesis is `Normalization.IsPartialProjFour`, which is stronger than the fibre bound `h4`
   below: each `B`-label also has at most one compatible `A`-label, so the edge relation is a
   partial projection from Bob to Alice.

For `Game3` itself neither statement applies: the at-most-4-to-1 property fails for the literal
comparison of Definition 6.29 (`Hardness.FourToOne.Inner.Game3Counterexample`,
`Hardness/FourToOne/ERRATA.md` E84). The game satisfying `IsPartialProjFour` is the corrected game
`gameSq` of `Hardness.FourToOne.Inner.CorrectedGame`, whose fibre bounds are
`partialProjection_fibers_le_four` and `card_correctedBobFiber_le_four`. -/

/-- The value-preserving conversion claim: for every game in which every `B`-answer has at most
four accepted `A`-answers, there is a game on the same questions with the same value in which every
`B`-answer has exactly four.

This is an unasserted `Prop`; `not_atMostFourToOneConversionClaim` refutes it. -/
def AtMostFourToOneConversionClaim : Prop :=
  ∀ (X Y A B : Type) [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (G : Game X Y A B),
    (∀ x y, G.q.p (x, y) ≠ 0 → ∀ b : B, Nat.card {a : A // G.accept x y a b} ≤ 4) →
    ∃ G' : AnswerAlphabetGame X Y,
      G'.game.q = G.q ∧ G'.value = G.value ∧ G'.IsFourToOne

/-- The refuting game: one question pair, carrying all the mass, and a verifier that accepts
nothing. -/
def emptyGame : Game Unit Unit Unit Unit where
  q := ⟨fun _ => 1, by simp⟩
  accept _ _ _ _ := False

/-- `emptyGame`'s single question pair is supported. -/
theorem emptyGame_q_p (x y : Unit) : emptyGame.q.p (x, y) = 1 := rfl

/-- `emptyGame` satisfies the hypothesis of `AtMostFourToOneConversionClaim`: every fibre is
empty, so certainly of size at most four. -/
theorem atMostFourToOne_emptyGame :
    ∀ x y : Unit, emptyGame.q.p (x, y) ≠ 0 →
      ∀ b : Unit, Nat.card {a : Unit // emptyGame.accept x y a b} ≤ 4 := by
  intro x y _ b
  have : IsEmpty {a : Unit // emptyGame.accept x y a b} := ⟨fun t => t.2⟩
  simp [Nat.card_of_isEmpty]

/-- `emptyGame` has value `0`: its verifier never accepts. -/
theorem value_emptyGame : emptyGame.value = 0 := by
  classical
  refine le_antisymm (Game.value_le_of_forall_strategy _ fun σ => ?_) (Game.value_nonneg _)
  have : emptyGame.winProb σ = 0 := by
    unfold Game.winProb
    simp [Game.wins, emptyGame, FDist.prob, FDist.probNNReal]
  exact le_of_eq this

/-- **An exactly-4-to-1 game on a single supported question pair has value `1`.**  Fix any
`B`-answer `b`; the fibre over `b` has exactly four elements, hence is nonempty, and both provers
see only one question, so answering `(a, b)` for an accepted `a` wins with probability one. -/
theorem one_le_value_of_isFourToOne (G' : AnswerAlphabetGame Unit Unit)
    (hsupp : G'.game.q.p ((), ()) ≠ 0) (h4 : G'.IsFourToOne) : 1 ≤ G'.value := by
  classical
  obtain ⟨b⟩ := (inferInstance : Nonempty G'.answerB)
  have hcard : Nat.card {a : G'.answerA // G'.game.accept () () a b} = 4 := h4 () () hsupp b
  have hne : Nonempty {a : G'.answerA // G'.game.accept () () a b} := by
    by_contra hcon
    rw [not_nonempty_iff] at hcon
    rw [Nat.card_of_isEmpty] at hcard
    exact absurd hcard (by norm_num)
  obtain ⟨a, ha⟩ := hne
  have hall : ∀ z : Unit × Unit,
      G'.game.wins z.1 z.2 ((fun _ => a) z.1) ((fun _ => b) z.2) := fun _ => ha
  have hwin : G'.game.winProb ((fun _ => a), (fun _ => b)) = 1 := by
    unfold Game.winProb
    rw [FDist.prob_congr _ fun z => iff_of_true (hall z) trivial]
    exact FDist.prob_true _
  have := Game.strategyValue_le_value G'.game ((fun _ => a), (fun _ => b))
  rw [hwin] at this
  exact this

/-- The value-preserving conversion claim is false. Applied to `emptyGame` it would produce a
game with the same single supported question pair, value `0`, and exactly four accepted
`A`-answers against every `B`-answer; the last two properties contradict
`one_le_value_of_isFourToOne`.

Accordingly `Hardness.FourToOne.Normalization.exists_fourToOne_normalization` concludes
`val(G) ≤ val(Ĝ) ≤ val(G) + η` rather than an equality. -/
theorem not_atMostFourToOneConversionClaim : ¬ AtMostFourToOneConversionClaim := by
  intro h
  obtain ⟨G', hq, hval, h4⟩ := h Unit Unit Unit Unit emptyGame atMostFourToOne_emptyGame
  have hsupp : G'.game.q.p ((), ()) ≠ 0 := by
    rw [hq, emptyGame_q_p]
    exact one_ne_zero
  have h1 : (1 : ℝ) ≤ G'.value := one_le_value_of_isFourToOne G' hsupp h4
  rw [hval, value_emptyGame] at h1
  norm_num at h1


end

end Hardness.FourToOne.Inner
