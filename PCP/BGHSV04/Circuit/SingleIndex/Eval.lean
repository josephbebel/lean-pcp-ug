import PCP.BGHSV04.Circuit.SingleIndex.Basic
import PCP.BGHSV04.Circuit.SingleIndex.Support

/-!
# Evaluation depends only on the support

A node of a `Circuit` evaluates the same under two assignments that agree on its support
(`eval_eq_of_agree_on_support`, and the predicate form `eval_eq_of_eq_on_support`).
-/

namespace PCP.BGHSV04.SingleIndex
set_option linter.unusedVariables false

open scoped Nat
open Finset
open Circuit

/-- If two assignments agree on the support of a node, the node evaluates the same under both.

The proof is by induction on the number of coordinates where the assignments differ: pick a
differing coordinate `i`, which cannot lie in the support, and switch it from `σ₁ i` to `σ₂ i`.
By the definition of `support`, switching a coordinate outside the support does not change the
value. -/
lemma eval_eq_of_agree_on_support {n : ℕ} {C : Circuit n}
    {g : Fin n} {σ₁ σ₂ : Fin n → Bool}
    (h_agree : ∀ i ∈ supportSet C g, σ₁ i = σ₂ i) :
    eval C σ₁ g = eval C σ₂ g := by

  -- Some coordinate `i` has `σ₁ i ≠ σ₂ i`; it must lie in the support.
  by_contra h_diff

  have h_exist_diff : ∃ i, σ₁ i ≠ σ₂ i := by
    by_contra h_all_same
    push Not at h_all_same
    have : σ₁ = σ₂ := funext h_all_same
    rw [this] at h_diff
    exact h_diff rfl

  obtain ⟨i, hi_diff⟩ := h_exist_diff

  have hi_in_support : i ∈ supportSet C g := by
    by_contra h_not_in_support

    let σ₁' := fun j => if j = i then σ₂ i else σ₁ j

    have h_σ₁'_agree : ∀ j ≠ i, σ₁' j = σ₁ j := by
      intro j hj
      simp [σ₁', ite_eq_right hj]

    -- Switch coordinate `i` of `σ₁` to its `σ₂` value.
    let σ_mix := fun j => if j = i then σ₂ j else σ₁ j

    have h_mix_diff : ∀ j, j ≠ i → σ_mix j = σ₁ j := by
      intro j hj
      simp [σ_mix, ite_eq_right hj]

    -- `i ∉ supportSet C g`, so the switch does not change the value.
    have h_same_eval : eval C σ₁ g = eval C σ_mix g := by
      by_contra h_ne
      have : support C g i := ⟨σ₁, σ_mix, fun j hj => (h_mix_diff j hj).symm, h_ne⟩
      have : i ∈ supportSet C g := by
        simp [supportSet]
        exact this
      exact h_not_in_support this

    have h_mix_i : σ_mix i = σ₂ i := by simp [σ_mix]

    have h_mix_σ₂_agree : ∀ j ∈ supportSet C g, σ_mix j = σ₂ j := by
      intro j hj
      by_cases hji : j = i
      · subst hji
        exact absurd hj h_not_in_support
      · rw [h_mix_diff j hji]
        exact h_agree j hj

    -- The switched assignment differs from `σ₂` in fewer coordinates: recurse.
    have h_same_eval2 : eval C σ_mix g = eval C σ₂ g :=
      eval_eq_of_agree_on_support h_mix_σ₂_agree

    rw [h_same_eval, h_same_eval2] at h_diff
    exact h_diff rfl

  have : σ₁ i = σ₂ i := h_agree i hi_in_support
  exact hi_diff this
termination_by (Finset.univ.filter (fun j => σ₁ j ≠ σ₂ j)).card
decreasing_by
  simp_wf
  -- The switched assignment agrees with `σ₂` at `i`, so the set of differing coordinates shrinks.
  apply Finset.card_lt_card
  constructor
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hj.2
  · intro h_rev
    have hi_in_rhs : i ∈ Finset.univ.filter (fun j => ¬σ₁ j = σ₂ j) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hi_diff
    have hi_in_lhs := h_rev hi_in_rhs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_true_eq_false, false_and] at hi_in_lhs

/-- If two assignments agree on every variable in the support of `g`, then `g` evaluates the same
under both. -/
lemma eval_eq_of_eq_on_support {n : ℕ} {C : Circuit n} {g : Fin n} {σ₁ σ₂ : Fin n → Bool}
    (h_agree : ∀ i, support C g i → σ₁ i = σ₂ i) :
    C.eval σ₁ g = C.eval σ₂ g := by
  have h_agree' : ∀ i ∈ supportSet C g, σ₁ i = σ₂ i := by
    intro i hi
    simp [supportSet] at hi
    exact h_agree i hi
  exact eval_eq_of_agree_on_support h_agree'

end PCP.BGHSV04.SingleIndex
