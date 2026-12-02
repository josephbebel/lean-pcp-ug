import Slice.SymmetricGroup.AnalyticContraction

/-!
# Vanishing of singleton patterns below the support threshold

A row avoiding a singleton class must fit entirely in the other classes.
When the whole pattern has at most `d` classes, one row repeats a
coordinate, and the raw coefficient product vanishes.
-/

namespace Slice.SymmetricGroup

open Finset
open scoped BigOperators
open Slice.SymmetricGroup.AnalyticContraction

noncomputable section

theorem degree_lt_quotient_card_of_singleton_of_injective_rows {d : ℕ}
    (p : Setoid (Fin 4 × Fin d)) {r₀ : Fin 4} {j₀ : Fin d}
    (hsingleton : ∀ r j, Quotient.mk p (r, j) = Quotient.mk p (r₀, j₀) → r = r₀ ∧ j = j₀)
    (hinj : ∀ r : Fin 4, Function.Injective (fun j : Fin d => Quotient.mk p (r, j))) :
    d < Fintype.card (Quotient p) := by
  obtain ⟨r, hr⟩ := exists_ne r₀
  have hmiss : ¬ Function.Surjective (fun j : Fin d => Quotient.mk p (r, j)) := by
    intro hsurj
    obtain ⟨j, hj⟩ := hsurj (Quotient.mk p (r₀, j₀))
    exact hr (hsingleton r j hj).1
  simpa only [Fintype.card_fin] using
    Fintype.card_lt_of_injective_not_surjective _ (hinj r) hmiss

/-- A singleton pattern with at most `d` classes contributes zero for
every coefficient array. -/
theorem singleton_pattern_contribution_eq_zero_of_card_le_degree {d n : ℕ}
    (a : CoefficientArray d n) (p : Setoid (Fin 4 × Fin d))
    (hp : Fintype.card (Quotient p) ≤ d)
    {r₀ : Fin 4} {j₀ : Fin d}
    (hsingleton : ∀ r j, Quotient.mk p (r, j) = Quotient.mk p (r₀, j₀) → r = r₀ ∧ j = j₀) :
    (∑ u : Quotient p ↪ Fin n, ∑ v : Quotient p ↪ Fin n, ∏ r : Fin 4,
      rawCoefficient a (fun j => u (Quotient.mk p (r, j)))
        (fun j => v (Quotient.mk p (r, j)))) = 0 := by
  classical
  have hrows : ¬ ∀ r : Fin 4, Function.Injective (fun j : Fin d => Quotient.mk p (r, j)) :=
    fun hinj => (not_lt_of_ge hp)
      (degree_lt_quotient_card_of_singleton_of_injective_rows p hsingleton hinj)
  obtain ⟨r, hr⟩ := not_forall.mp hrows
  have hzero (u v : Quotient p ↪ Fin n) :
      (∏ t : Fin 4, rawCoefficient a (fun j => u (Quotient.mk p (t, j)))
        (fun j => v (Quotient.mk p (t, j)))) = 0 := by
    apply prod_eq_zero (mem_univ r)
    have hbad : ¬ Function.Injective (fun j : Fin d => u (Quotient.mk p (r, j))) :=
      fun h => hr (fun j j' hj => h (congrArg u hj))
    simp [rawCoefficient, hbad]
  simp_rw [hzero, sum_const_zero]

end

end Slice.SymmetricGroup
