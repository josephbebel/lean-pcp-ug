import Games.Weighted.LabelCoverBridge
import Games.Fortification.EdgeGame
import UniqueGames.DKKMS.Weighted.Game

/-!
# Connecting the three weighted game notions

Three structures in the library carry a *weighted* question law.

| structure | module | weight | edges | constraint |
|---|---|---|---|---|
| `Games.Game X Y A B` | `Games.General.Basic` | `q : FDist (X × Y)` | question *pairs* | per pair |
| `Games.Fortification.EGame Ω X Y A B` | `Games.Fortification.EdgeGame` | `q : FDist Ω` | abstract, with `left`/`right` | per edge |
| `UniqueGames.DKKMS.WeightedGame A B Ed LA LB` | `UniqueGames.DKKMS.Weighted.Game` | `weight : Ed → ℝ` | abstract, with `left`/`right` | per edge, dependent alphabets |

The third is the weighted game of the formalization of Dinur–Khot–Kindler–Minzer–Safra (DKKMS).
`Games.Fortification` provides `EGame.ofGame` and `EGame.value_ofGame`, which link the first two.
This file adds the third link, `EGame.toWeightedGame`, and composes it with
`Games.Weighted.LabelCoverBridge` to obtain the agreement theorem

> `weightedGameOfLabelCover_value` : the `UniqueGames.DKKMS.WeightedGame` value of a `LabelCover`,
> computed from its `FDist` question law, equals `Games.LabelCover.value`.

`EGame` is built on the `FDist` monad, so noise-based tests are constructed there (`bind`, `pi`,
`prod`, the `ρ`-correlated law of `Probability.FDist.Noise`).
`UniqueGames.DKKMS.WeightedGame` is the form in which the gap statements are stated
(`UniqueGames.DKKMS.WeightedBundledGame`, `UniqueGames.DKKMS.WeightedGame.IsUniqueGame`,
`value_ge_of_bad_weight`).  `toWeightedGame` maps the first to the second.

## Implementation notes

* `UniqueGames.DKKMS.WeightedGame.weight` is an unconstrained `ℝ`-valued field restricted only on
  `edges`; taking `edges := Finset.univ` and `weight := fun e => (q.p e : ℝ)` makes
  `weight_nonneg` and `weight_total` provable from `FDist.mass_one`.  In particular the weights
  never sum to zero on the image of this map.
* Edges of weight `0` are not excluded: `Finset.univ` lists every `ω`, including those with
  `q.p ω = 0`.  Both `value` and `winProb` ignore them, which is why the agreement theorem holds
  with `edges = univ` rather than with the support.
* The alphabets are taken *constant* (`fun _ => A`).  `UniqueGames.DKKMS.WeightedGame` allows
  dependent alphabets, which `EGame` does not; the map is therefore not surjective.
-/

namespace Games

open Games Games.Fortification

open scoped BigOperators
open Probability

noncomputable section

variable {Ω X Y A B : Type*}
variable [Fintype Ω] [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-! ## From an edge-sampled `FDist` game to a `UniqueGames.DKKMS.WeightedGame` -/

/-- An edge-sampled game as a `UniqueGames.DKKMS.WeightedGame`.  Every edge is listed, with
weight its `FDist` probability. -/
def toWeightedGame (E : EGame Ω X Y A B) :
    UniqueGames.DKKMS.WeightedGame X Y Ω (fun _ => A) (fun _ => B) where
  edges := Finset.univ
  weight := fun ω => (E.q.p ω : ℝ)
  left := E.left
  right := E.right
  accepts := fun ω a b => E.accept ω a b
  weight_nonneg := fun ω _ => NNReal.coe_nonneg (E.q.p ω)
  weight_total := by
    have h : ∑ ω : Ω, (E.q.p ω : ℝ) = ((∑ ω : Ω, E.q.p ω : NNReal) : ℝ) := by
      rw [NNReal.coe_sum]
    rw [h, E.q.mass_one, NNReal.coe_one]

@[simp]
theorem toWeightedGame_weight (E : EGame Ω X Y A B) (ω : Ω) :
    (toWeightedGame E).weight ω = (E.q.p ω : ℝ) := rfl

/-- The `WeightedGame` assignment given by a two-prover strategy: Alice's and Bob's answer
functions as the two labelings. -/
def toWeightedAssignment (E : EGame Ω X Y A B) (σ : Strategy X Y A B) :
    (toWeightedGame E).Assignment where
  labelA := σ.1
  labelB := σ.2

/-- The strategy given by a `WeightedGame` assignment. -/
def ofWeightedAssignment (E : EGame Ω X Y A B)
    (c : (toWeightedGame E).Assignment) : Strategy X Y A B :=
  (c.labelA, c.labelB)

theorem satisfies_toWeightedAssignment (E : EGame Ω X Y A B) (σ : Strategy X Y A B)
    (ω : Ω) :
    (toWeightedGame E).Satisfies (toWeightedAssignment E σ) ω ↔
      E.accept ω (σ.1 (E.left ω)) (σ.2 (E.right ω)) :=
  Iff.rfl

/-- **Agreement of the `FDist` and weighted values.**  The weighted value of
`toWeightedGame E` at the assignment of `σ` equals the win probability of `σ` in `E`. -/
theorem value_toWeightedGame (E : EGame Ω X Y A B) (σ : Strategy X Y A B) :
    (toWeightedGame E).value (toWeightedAssignment E σ) = E.winProb σ := by
  classical
  unfold UniqueGames.DKKMS.WeightedGame.value UniqueGames.DKKMS.wexp EGame.winProb FDist.prob FDist.probNNReal
  rw [NNReal.coe_sum]
  refine Finset.sum_congr rfl ?_
  intro ω _hω
  by_cases hacc : E.accept ω (σ.1 (E.left ω)) (σ.2 (E.right ω))
  · have h1 : (toWeightedGame E).Satisfies (toWeightedAssignment E σ) ω := hacc
    simp [h1, hacc]
  · have h1 : ¬ (toWeightedGame E).Satisfies (toWeightedAssignment E σ) ω := hacc
    simp [h1, hacc]

/-! ## The composite: `LabelCover` as a weighted game -/

variable {LA LB : Type*} [DecidableEq X] [DecidableEq Y] [Fintype LA] [Fintype LB]
    [DecidableEq LA] [DecidableEq LB]

/-- A `LabelCover` as a `UniqueGames.DKKMS.WeightedGame`, through `toGame` and `EGame.ofGame`:
the edges are question pairs, each edge of the label cover having weight `(edges.card)⁻¹` and
every other pair weight `0`. -/
def weightedGameOfLabelCover (G : LabelCover X Y LA LB) :
    UniqueGames.DKKMS.WeightedGame X Y (X × Y) (fun _ => LA) (fun _ => LB) :=
  toWeightedGame (EGame.ofGame (toGame G))

/-- **The agreement theorem.**  For every assignment `c`, the weighted value of
`weightedGameOfLabelCover G` at the corresponding assignment equals the uniform
`Games.LabelCover.value` of `c`.  So on the uniform weights coming from a `Finset` of edges, the
weighted notion agrees with the uniform one. -/
theorem weightedGameOfLabelCover_value (G : LabelCover X Y LA LB)
    (c : LabelCover.Assignment G) :
    (weightedGameOfLabelCover G).value
        (toWeightedAssignment (EGame.ofGame (toGame G)) (toStrategy c))
      = G.value c := by
  show (toWeightedGame (EGame.ofGame (toGame G))).value
      (toWeightedAssignment (EGame.ofGame (toGame G)) (toStrategy c)) = G.value c
  rw [value_toWeightedGame, EGame.winProb_ofGame, winProb_toGame]

end

end Games
