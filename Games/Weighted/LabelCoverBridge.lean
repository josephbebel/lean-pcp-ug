import Probability.FDist.UniformOn
import Games.General.Basic
import Games.LabelCover.Basic

/-!
# `LabelCover` is the uniform case of `Games.Game`

`Games.LabelCover.Basic` stores `edges : Finset (A × B)` and defines `value` as the *uniform*
fraction of satisfied edges.  A `Finset` has no multiplicities, so a verifier that samples
question pairs from an arbitrary distribution, as every noise-based long-code test does, is not
expressible with it.

`Games.Game X Y A B` carries `q : FDist (X × Y)`, an arbitrary finite question distribution,
together with an arbitrary acceptance predicate `accept : X → Y → A → B → Prop`.  Comparing field
by field:

| | `LabelCover A B LA LB` | `Game A B LA LB` |
|---|---|---|
| question sampling | uniform on `edges : Finset (A × B)` | arbitrary `q : FDist (A × B)` |
| constraint | `Finset (LA × LB)` per pair | `Prop` per pair and answer pair |
| value of an assignment | `numSatisfied / edges.card` | `q.prob (accept …)` |

The constraint data matches (one constraint per *pair* of endpoints, in both), the alphabets are
non-dependent in both, and the only difference is uniform versus weighted sampling.  So `Game` is
the weighted generalisation of `LabelCover`, and this file gives a translation `toGame` together
with the agreement theorem `winProb_toGame`, rather than a new structure.

`Games.Weighted.EdgeGameBridge` relates these to `UniqueGames.DKKMS.WeightedGame`, the
library's other weighted notion, which additionally supports *parallel* edges (the same endpoint
pair carrying several independently weighted constraints).  The `FDist`-based notions are the
ones a noise-based test is written against; `UniqueGames.DKKMS.WeightedGame` is the one in which
the gap statements of the Dinur–Khot–Kindler–Minzer–Safra formalization (`UniqueGames.DKKMS`) and
of the rich 2-to-1 games formalization (`UniqueGames.RichGames`) are stated, and
`EGame.toWeightedGame` converts from the former to the latter.

## Implementation notes

* `uniformOn` needs `edges.Nonempty`; `Games.LabelCover.edges_nonempty` supplies it, and without
  it the candidate masses would sum to `0`, not `1`.  So the weights never sum to zero:
  `FDist.mass_one` rules it out by construction.
* `value_toGame` needs `[Nonempty LA] [Nonempty LB]`.  With `LA` empty and `A` nonempty the type
  `Games.LabelCover.Assignment G` is empty and `optValue = ⨆ (c : ∅), … = 0`
  (`Real.sSup ∅ = 0`), while `Game.value` is not even defined.  The agreement theorem is false
  without the hypothesis, not merely unprovable.
* Edges of weight `0` are impossible under `uniformOn` (every element of `edges` gets mass
  `(edges.card)⁻¹ > 0`), but `Game.q` in general may assign mass `0` to a pair; nothing below
  assumes otherwise.
-/

namespace Games

open Games

open scoped BigOperators
open Probability

noncomputable section

variable {A B LA LB : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] [Fintype LA] [Fintype LB]
    [DecidableEq LA] [DecidableEq LB]

/-- A `LabelCover` viewed as a finite two-prover game: the verifier samples an edge uniformly and
accepts when the two labels satisfy the edge's constraint. -/
def toGame (G : LabelCover A B LA LB) : Game A B LA LB where
  q := FDist.uniformOn G.edges G.edges_nonempty
  accept := fun u v a b => (a, b) ∈ G.constraint (u, v)

@[simp]
theorem toGame_q (G : LabelCover A B LA LB) :
    (toGame G).q = FDist.uniformOn G.edges G.edges_nonempty := rfl

@[simp]
theorem toGame_accept (G : LabelCover A B LA LB) (u : A) (v : B) (a : LA) (b : LB) :
    (toGame G).accept u v a b ↔ (a, b) ∈ G.constraint (u, v) := Iff.rfl

/-- The strategy corresponding to a `LabelCover` assignment. -/
def toStrategy {G : LabelCover A B LA LB} (c : LabelCover.Assignment G) :
    Strategy A B LA LB :=
  (c.labelA, c.labelB)

/-- The assignment corresponding to a strategy. -/
def ofStrategy (G : LabelCover A B LA LB) (σ : Strategy A B LA LB) :
    LabelCover.Assignment G :=
  { labelA := σ.1, labelB := σ.2 }

@[simp]
theorem toStrategy_ofStrategy (G : LabelCover A B LA LB) (σ : Strategy A B LA LB) :
    toStrategy (ofStrategy G σ) = σ := rfl

@[simp]
theorem ofStrategy_toStrategy {G : LabelCover A B LA LB} (c : LabelCover.Assignment G) :
    ofStrategy G (toStrategy c) = c := rfl

/-- Assignments and strategies are the same data. -/
def assignmentEquivStrategy (G : LabelCover A B LA LB) :
    LabelCover.Assignment G ≃ Strategy A B LA LB where
  toFun := toStrategy
  invFun := ofStrategy G
  left_inv := ofStrategy_toStrategy
  right_inv := toStrategy_ofStrategy G

/-- The game's win event at an edge is exactly the `LabelCover` satisfaction predicate. -/
theorem wins_toGame_iff (G : LabelCover A B LA LB) (c : LabelCover.Assignment G) (e : A × B) :
    (toGame G).wins e.1 e.2 ((toStrategy c).1 e.1) ((toStrategy c).2 e.2) ↔ G.satisfies c e := by
  obtain ⟨u, v⟩ := e
  rfl

/-! ## The agreement theorem -/

/-- **Agreement.**  The weighted acceptance probability of the translated game, at the strategy
corresponding to an assignment, equals the uniform `LabelCover` value of that assignment. -/
theorem winProb_toGame (G : LabelCover A B LA LB) (c : LabelCover.Assignment G) :
    (toGame G).winProb (toStrategy c) = G.value c := by
  classical
  have hev : (toGame G).winProb (toStrategy c)
      = (FDist.uniformOn G.edges G.edges_nonempty).prob fun e => G.satisfies c e := by
    unfold Game.winProb
    congr 1
  rw [hev, FDist.uniformOn_prob]
  rfl

/-- The same statement read from the strategy side. -/
theorem winProb_toGame' (G : LabelCover A B LA LB) (σ : Strategy A B LA LB) :
    (toGame G).winProb σ = G.value (ofStrategy G σ) := by
  simpa using winProb_toGame G (ofStrategy G σ)

/-! ## Agreement of the optimal values -/

instance instFiniteAssignment (G : LabelCover A B LA LB) :
    Finite (LabelCover.Assignment G) :=
  Finite.of_equiv _ (assignmentEquivStrategy G).symm

theorem value_le_optValue (G : LabelCover A B LA LB) (c : LabelCover.Assignment G) :
    G.value c ≤ G.optValue :=
  le_ciSup (f := fun c : LabelCover.Assignment G => G.value c)
    (Finite.bddAbove_range _) c

theorem optValue_le_of_forall {G : LabelCover A B LA LB} [Nonempty LA] [Nonempty LB] {t : ℝ}
    (h : ∀ c : LabelCover.Assignment G, G.value c ≤ t) : G.optValue ≤ t := by
  have : Nonempty (LabelCover.Assignment G) := ⟨{ labelA := fun _ => Classical.arbitrary LA
                                                  labelB := fun _ => Classical.arbitrary LB }⟩
  exact ciSup_le h

/-- **Agreement of the optima.**  The deterministic value of the translated game equals the
`LabelCover` optimal value.  See the module docstring for why the nonemptiness hypotheses cannot
be dropped. -/
theorem value_toGame (G : LabelCover A B LA LB) [Nonempty LA] [Nonempty LB] :
    (toGame G).value = G.optValue := by
  refine le_antisymm ?_ ?_
  · refine Game.value_le_of_forall_strategy _ ?_
    intro σ
    rw [winProb_toGame' G σ]
    exact value_le_optValue G _
  · refine optValue_le_of_forall ?_
    intro c
    rw [← winProb_toGame G c]
    exact Game.strategyValue_le_value _ _

end

end Games
