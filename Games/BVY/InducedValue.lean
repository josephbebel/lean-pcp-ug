import Games.BVY.ConcatBridge
import Games.BVY.PR2

/-!
# Values of concatenated games versus their inner games

This file collects the classical half of Proposition 2.6 of Bavarian–Vidick–Yuen, *Parallel
repetition via fortification: analytic view and the quantum case* (arXiv:1603.05349).  The entangled
half is not formalized.

The proposition has three parts, proved in other files of this component; this file states them
together (`val_inequality_classical`) and adds the version of the first part for a deterministic
outer strategy.

| Paper | Here |
|---|---|
| `val(G', f, g) = val(G, f, g)` for the induced substrategy | `ConcatData.valSubE_game` |
| the same, for a deterministic outer strategy | `winProb_game_eq_valSub_induced` |
| `val(G') ≤ val(G)` | `value_game_le` |
| `val(G') = val(G)` | `value_concatDataOfIncidence` |

The last part needs more than an abstract `ConcatData`: `val(G') ≥ val(G)` is proved by having
Alice label *every* inner question in her neighbourhood according to an optimal inner strategy,
which presupposes that her outer answer alphabet is a set of neighbourhood labellings.  That is
the setting of `Games.Fortification.Incidence`, so the equality is stated there
(`Games.Fortification.value_concatGame`) and, for the `ConcatData` presentation, as
`value_concatDataOfIncidence`.  For a general `ConcatData` only the inequality `val(G') ≤ val(G)`
holds.

## References

* [BVY] M. Bavarian, T. Vidick, H. Yuen, *Parallel repetition via fortification: analytic view
  and the quantum case*, arXiv:1603.05349.
-/

namespace Games.BVY

open Games Games.Fortification
open scoped BigOperators

noncomputable section

section Induced

variable {X Y A B R₁ R₂ W Z A' B' : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable [Fintype R₁] [Fintype R₂] [Fintype W] [Fintype Z] [Fintype A'] [Fintype B']
variable [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
variable [DecidableEq A'] [DecidableEq B'] [Nonempty A] [Nonempty B]

omit [DecidableEq X] [DecidableEq Y] [Nonempty A] [Nonempty B] in
/-- **The value identity of Proposition 2.6 of [BVY], for a deterministic outer strategy.**  The
win probability of a strategy in the concatenated game is the value of the **inner** game against
the induced substrategy pair, in which each player picks a random neighbour of their inner
question and answers as the outer strategy labels it. -/
theorem winProb_game_eq_valSub_induced (c : ConcatData X Y A B R₁ R₂ W Z A' B')
    (G : Game X Y A B) (p : W → A') (r : Z → B') :
    (c.game G).winProb (p, r) =
      valSub G (c.collapseSub (pureSub p)) (c.collapseSub' (pureSub r)) := by
  rw [← valSubE_pureSub (c.game G) p r]
  exact c.valSubE_game G (pureSub p) (pureSub r)

variable [Nonempty A'] [Nonempty B']

/-- **Proposition 2.6 of [BVY], classical half.**

Every outer strategy scores exactly what its induced inner substrategy scores, and consequently
the value of the concatenated game is at most that of its inner game.

The equality `val(G') = val(G)` is `Games.BVY.value_concatDataOfIncidence`; it needs the outer
answers to be neighbourhood labellings, which an abstract `ConcatData` does not record. -/
theorem val_inequality_classical (c : ConcatData X Y A B R₁ R₂ W Z A' B') (G : Game X Y A B) :
    (∀ (p : W → A') (r : Z → B'),
        (c.game G).winProb (p, r) =
          valSub G (c.collapseSub (pureSub p)) (c.collapseSub' (pureSub r))) ∧
      (c.game G).value ≤ G.value :=
  ⟨fun p r => winProb_game_eq_valSub_induced c G p r, value_game_le c G⟩

end Induced

end

end Games.BVY
