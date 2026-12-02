import PCP.Hastad.Composition.RaoGap

/-!
# What the Unique Games Conjecture buys: the Max-3-Lin gap

## Where the conjecture itself is stated

The Unique Games Conjecture (UGC) is not restated here. It is stated in the `UniqueGames.DKKMS`
component:

* `UniqueGames.DKKMS.UniqueGamesConjecture` (module `UniqueGames.DKKMS.Statements`) states it as in
  Section 1.1 of the paper of Dinur, Khot, Kindler, Minzer and Safra, phrased through
  `UniqueGames.DKKMS.GapReduces`. That notion requires no computability of the reduction, and
  `UniqueGames.DKKMS.gapReduces_of_degenerate` proves it is therefore discharged by a map with two
  constant outputs. As phrased through `GapReduces`, that `Prop` is a theorem, not a
  formalization of the conjecture.
* `UniqueGames.DKKMS.UniqueGamesConjecturePoly` (module `UniqueGames.DKKMS.ConjecturePoly`)
  quantifies over reductions certified by CSLib Frontier's `ComputableInPolyTime`.

## What this file adds

The conjecture's *consequences* are reductions, and the mathematical content of a reduction is the
pointwise transfer of value, not an unconstrained existential over maps. The `PCP.Hastad`
component proves that content for Håstad's linear-equations test applied to a unique game, in
`unique_foldedMax3Lin_parallelRepeat_bitGap_correct`, which takes as a hypothesis `houter` the Rao
decay bound relating the repetition count to `ρ` and `δ`.
`PCP.Hastad.exists_rao_repetition_count_for_hastad_outer` supplies such an `n`.

`uniqueGames_max3Lin_gap` below combines the two, so that the repetition count is existentially
quantified and the statement reads as a gap theorem: *there is a number of repetitions after which
Håstad's test turns the unique-games gap into the Max-3-Lin gap `1/2 + (1/2 − ρ)(1 − nη)` versus
`1/2 + δ`.*

It says nothing about NP-hardness: no computational model appears, and the map is not claimed to
be efficient (module `UniqueGames.DKKMS.PolyReduction` describes what that would take). Nor is it
conditional on UGC in any formal sense: it is an unconditional theorem about the reduction, which
is what one composes *with* UGC to obtain hardness.
-/

namespace UniqueGames

open PCP PCP.Hastad Games

open scoped BigOperators

noncomputable section

variable {X Y S : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
variable [Fintype S] [DecidableEq S] [Nonempty S]

/-- **Håstad's test turns a unique-games gap into a Max-3-Lin gap.**

For every noise parameter `ρ ∈ (0, 1/2]` and every `ε ∈ (0, 1]`, `δ > 0` there is a repetition
count `n` such that, for every unique game `G` and every `η`:

* if `G` has value at least `1 − η`, then Håstad's folded linear-equations test on the `n`-fold
  parallel repetition of `G` has value at least `1/2 + (1/2 − ρ)(1 − nη)`;
* if `G` has value at most `1 − ε`, then that test has value at most `1/2 + δ`.

Taking `η` small compared with `1/n` makes the first threshold nearly `1 − ρ`, so the two
thresholds are nearly `1` and `1/2`, the factor `2 − o(1)` that a random assignment achieves.

The value bounds are proved in the `PCP.Hastad` component; this theorem replaces the Rao decay
hypothesis there by an existential repetition count. -/
theorem uniqueGames_max3Lin_gap
    (ρ : NNReal) (hρ : ρ ≤ 1) (hρpos : 0 < (ρ : ℝ)) (hρhalf : (ρ : ℝ) ≤ 1 / 2)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) :
    ∃ n : ℕ, ∀ (G : UniqueGame X Y S) (η : ℝ),
      (1 - η ≤ G.value →
          1 / 2 + (1 / 2 - (ρ : ℝ)) * (1 - (n : ℝ) * η) ≤
            (foldedMax3Lin (G.parallelRepeat n).toProjectionGame ρ hρ).bitValue) ∧
      (G.value ≤ 1 - ε →
          (foldedMax3Lin (G.parallelRepeat n).toProjectionGame ρ hρ).bitValue ≤ 1 / 2 + δ) := by
  obtain ⟨n, hn, houter⟩ :=
    exists_rao_repetition_count_for_hastad_outer hε0 hε1 hρpos hδ0
  refine ⟨n, fun G η => ?_⟩
  exact unique_foldedMax3Lin_parallelRepeat_bitGap_correct G ρ hρ hρpos hρhalf
    (le_of_lt hδ0) hε0 hε1 hn houter

end

end UniqueGames
