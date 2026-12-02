import Probability.FDist.SpanningTuple
import Grassmann.MZ.RestrictionReduction
import Grassmann.Graph.StarPseudorandom

/-!
# Lemma A.17 of Minzer–Zheng: spanning-tuple probabilities

Lower bounds on the probability that `b` random vectors, pushed through a surjective linear map
`g : E → J`, span `J`: at least `1/2` when `dim J < b` and at least `1/4` when `dim J ≤ b`. These
are the loss factors in the row-conditioning step of Lemma A.17 of Minzer–Zheng, *Near optimal
alphabet-soundness tradeoff PCPs*.
-/

noncomputable section

namespace Grassmann.MZ

export ForMathlib (card_spanning_tuples_top_eq geometric_product_quarter
  independent_row_probability_quarter)

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
variable {E J : Type*} [AddCommGroup E] [Module K E] [AddCommGroup J] [Module K J]

export Probability.FDist (spanning_tuple_probability_eq)

theorem spanning_tuple_probability_half [Fintype E] [Fintype J]
    (g : E →ₗ[K] J) (hgsurj : Function.Surjective g) {b : ℕ}
    (hjb : Module.finrank K J < b) :
    (1 / 2 : ℝ) ≤
      (Nat.card {t : Fin b → E //
        Submodule.span K (Set.range (fun k => g (t k))) = ⊤} : ℝ) /
        (Nat.card E : ℝ) ^ b := by
  rw [spanning_tuple_probability_eq g hgsurj]
  exact independent_row_probability_half hjb

theorem spanning_tuple_probability_quarter [Fintype E] [Fintype J]
    (g : E →ₗ[K] J) (hgsurj : Function.Surjective g) {b : ℕ}
    (hjb : Module.finrank K J ≤ b) :
    (1 / 4 : ℝ) ≤
      (Nat.card {t : Fin b → E //
        Submodule.span K (Set.range (fun k => g (t k))) = ⊤} : ℝ) /
        (Nat.card E : ℝ) ^ b := by
  rw [spanning_tuple_probability_eq g hgsurj]
  exact independent_row_probability_quarter hjb

end Grassmann.MZ
