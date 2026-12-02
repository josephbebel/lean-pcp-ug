import Probability.Average.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Product averages of finite random functions

For a uniformly random function `f`, the average of a product `∏ x, w x (f x)` factors as the
product of the coordinate averages, for both ordinary and dependent function types.
-/

noncomputable section

namespace Probability

open scoped BigOperators

variable {V F : Type*}

/-- Product observables of a uniformly random finite function factor by coordinate. -/
theorem avg_randomFunction_prod_eq_prod_avg
    [Fintype V] [DecidableEq V] [Fintype F] [Nonempty F]
    (w : V → F → ℝ) :
    Probability.avg (fun f : V → F => ∏ x : V, w x (f x)) =
      ∏ x : V, Probability.avg (w x) := by
  classical
  unfold Probability.avg
  have hsum :
      (∑ f : V → F, ∏ x : V, w x (f x)) =
        ∏ x : V, ∑ a : F, w x a := by
    simpa using
      (Finset.sum_prod_piFinset (ι := V) (κ := F) (R := ℝ)
        (s := (Finset.univ : Finset F)) (g := w))
  rw [hsum]
  simp [Fintype.card_pi, Finset.prod_div_distrib]

/-- Product observables of a uniformly random finite dependent function factor
by coordinate.  Unlike `avg_randomFunction_prod_eq_prod_avg`, each coordinate
may range over its own finite nonempty type. -/
theorem avg_dependentFunction_prod_eq_prod_avg
    {I : Type*} {Q : I → Type*} [Fintype I] [DecidableEq I]
    [∀ i, Fintype (Q i)] [∀ i, Nonempty (Q i)]
    (w : (i : I) → Q i → ℝ) :
    Probability.avg (fun S : (i : I) → Q i => ∏ i : I, w i (S i)) =
      ∏ i : I, Probability.avg (w i) := by
  classical
  unfold Probability.avg
  have hsum :
      (∑ S : (i : I) → Q i, ∏ i : I, w i (S i)) =
        ∏ i : I, ∑ y : Q i, w i y := by
    simpa using
      (Finset.prod_univ_sum
        (t := fun i : I => (Finset.univ : Finset (Q i))) w).symm
  rw [hsum]
  simp [Fintype.card_pi, Finset.prod_div_distrib]

end Probability
