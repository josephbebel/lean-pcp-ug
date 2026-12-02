import Invariance.Mossel.MIST.Recursive.ProductInfluence
import Invariance.Mossel.MIST.Recursive.Iteration

/-!
# Product influence estimates for lists of functions

The product-influence lemma (Lemma 6.5 of Mossel, *Gaussian bounds for noise correlation of
functions*) is proved in `Invariance.Mossel.MIST.Recursive.ProductInfluence` for a family indexed
by `Fin k`. The induction on the number of functions in the proof of Proposition 6.4 works with
lists, so this file states the lemma for `listPointwiseProduct`: for a list of `k` functions with
values in `[0,1]`, the influence of their product is at most `k` times the sum of their
influences, and at most `k² τ` if each has influence at most `τ`.
-/

namespace Invariance.Mossel

open scoped BigOperators
open Probability

noncomputable section

namespace FiniteProbabilityMass

variable {Base Fiber : Type*}

/-- A list pointwise product is the same product indexed by `Fin F.length`. -/
theorem listPointwiseProduct_eq_finProd_get
    (F : List (Base × Fiber → ℝ)) :
    listPointwiseProduct F =
      fun z : Base × Fiber => ∏ j : Fin F.length, F.get j z := by
  funext z
  change (F.map fun f => f z).prod = ∏ j : Fin F.length, F.get j z
  rw [← List.ofFn_getElem_eq_map F (fun f => f z)]
  exact (List.prod_ofFn (f := fun j : Fin F.length => F.get j z))

/--
Lemma 6.5 for lists: `Inf_i(∏ f_j) ≤ k ∑_j Inf_i(f_j)` for a list of `k` functions with values in
`[0,1]`.
-/
theorem coordinateInfluence_listPointwiseProduct_le_length_mul_sum_coordinateInfluence
    [Fintype Base] [Fintype Fiber]
    (Pbase : FiniteProbabilityMass Base)
    (Pfiber : FiniteProbabilityMass Fiber)
    (F : List (Base × Fiber → ℝ))
    (hF : listFunctionsMemIcc F) :
    coordinateInfluence Pbase Pfiber (listPointwiseProduct F)
      ≤
    (F.length : ℝ) *
      ∑ j : Fin F.length, coordinateInfluence Pbase Pfiber (F.get j) := by
  have hFin :
      ∀ j : Fin F.length, ∀ z : Base × Fiber,
        0 ≤ F.get j z ∧ F.get j z ≤ 1 := by
    intro j z
    exact listFunctionsMemIcc_of_mem hF (List.get_mem F j) z
  have h :=
    coordinateInfluence_prod_le_card_mul_sum_coordinateInfluence
      Pbase Pfiber (fun j : Fin F.length => F.get j) hFin
  simpa [listPointwiseProduct_eq_finProd_get F] using h

/--
If each of the `k` functions in the list takes values in `[0,1]` and has influence at most `τ`,
then their product has influence at most `k² τ`.
-/
theorem coordinateInfluence_listPointwiseProduct_le_length_sq_mul_of_uniform_coordinateInfluence
    [Fintype Base] [Fintype Fiber]
    (Pbase : FiniteProbabilityMass Base)
    (Pfiber : FiniteProbabilityMass Fiber)
    (F : List (Base × Fiber → ℝ))
    (hF : listFunctionsMemIcc F)
    {τ : ℝ}
    (hτ : ∀ f ∈ F, coordinateInfluence Pbase Pfiber f ≤ τ) :
    coordinateInfluence Pbase Pfiber (listPointwiseProduct F)
      ≤ (F.length : ℝ) ^ (2 : ℕ) * τ := by
  have hFin :
      ∀ j : Fin F.length, ∀ z : Base × Fiber,
        0 ≤ F.get j z ∧ F.get j z ≤ 1 := by
    intro j z
    exact listFunctionsMemIcc_of_mem hF (List.get_mem F j) z
  have hτFin :
      ∀ j : Fin F.length,
        coordinateInfluence Pbase Pfiber (F.get j) ≤ τ := by
    intro j
    exact hτ (F.get j) (List.get_mem F j)
  have h :=
    coordinateInfluence_prod_le_card_sq_mul_of_uniform_coordinateInfluence
      Pbase Pfiber (fun j : Fin F.length => F.get j) hFin hτFin
  simpa [listPointwiseProduct_eq_finProd_get F] using h

end FiniteProbabilityMass

end

end Invariance.Mossel
