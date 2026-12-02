import UniqueGames.DKKMS.Reduction.Weight
import Games.LabelCover.Basic

/-!
# `LabelCover` is the uniform case of `WeightedGame`

`Games.LabelCover.value` is `numSatisfied / edges.card`: a uniform average over `edges`, which is a
`Finset (A × B)`. This file proves that it equals the weighted value with uniform weights
(`value_eq_wexp_uniform`), and that the uniform weights form a probability weight
(`isProbWeight_uniform`).

The edge distribution of the Dinur–Khot–Kindler–Minzer–Safra reduction ("Towards a proof of the
2-to-1 Games Conjecture?", Section 4.2) is not uniform, so packaging `ThreeLin.foldedGame` (a
`WeightedGame`) as a `BundledGame` would change its value. Rational weights cannot be realized by
parallel edges either, since `edges` is a `Finset` and a repeated edge contributes once. Realizing
the weights by replacing each vertex with copies is not value-preserving in general, because an
assignment of the blown-up graph may label two copies of a vertex differently: completeness is
preserved (label every copy alike), but soundness needs an argument. For this reason the target of
the main theorem is `WeightedBundledGame` (`UniqueGames.DKKMS.Weighted.Bundled`); the transfer to
`BundledGame`, with an additive soundness loss, is
`UniqueGames.DKKMS.exists_bundledGame_of_weightedBundled` in
`UniqueGames.DKKMS.Applications.Unweighted`.
-/

noncomputable section

namespace UniqueGames.DKKMS

open scoped BigOperators

namespace LabelCoverBridge
open Games

variable {A B LA LB : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  [Fintype LA] [Fintype LB] [DecidableEq LA] [DecidableEq LB]

open Classical in
/-- **`Games.LabelCover.value` is the uniform weighted value**: the value of an assignment is the
weighted expectation of satisfaction with weight `1 / |edges|` on every edge. -/
theorem value_eq_wexp_uniform (G : LabelCover A B LA LB)
    (c : LabelCover.Assignment G) :
    G.value c
      = wexp G.edges (fun _ => ((G.edges.card : ℝ))⁻¹)
          (fun e => if G.satisfies c e then (1 : ℝ) else 0) := by
  classical
  rw [LabelCover.value, LabelCover.numSatisfied, wexp, ← Finset.mul_sum, Finset.sum_boole,
    div_eq_mul_inv, mul_comm]

open Classical in
/-- The uniform weights `1 / |edges|` form a probability weight on `edges`. -/
theorem isProbWeight_uniform (G : LabelCover A B LA LB) :
    IsProbWeight G.edges (fun _ => ((G.edges.card : ℝ))⁻¹) := by
  classical
  have hpos : (0 : ℝ) < (G.edges.card : ℝ) := by
    exact_mod_cast Finset.card_pos.2 G.edges_nonempty
  refine ⟨fun _ _ => by positivity, ?_⟩
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_inv_cancel₀ (ne_of_gt hpos)

end LabelCoverBridge

end UniqueGames.DKKMS
