import Slice.LowDegreeTest.Section8.Claim85Agreement

namespace Slice.LowDegreeTest

open scoped BigOperators

noncomputable section

/-!
# The coefficient-agreement direction of TR26-152 Claim 8.3

For a fixed overlap `V`, setting the coordinates outside `V ∪ D` to `false`
removes precisely the outer supports which are not contained in `V`.  This is
the restriction operation used in the proof of Claim 8.3 of TR26-152. The main result,
`claim83_restrictedEval_eq_of_coefficient_agreement`, shows that two nested evaluations whose
coefficient polynomials agree on the supports inside `S₁ ∩ S₂` agree after this restriction.
-/

/-- Extend an assignment of the coordinates in `V ∪ D` to all of `α` by `false`. -/
def claim83_liftAssignment
    {α : Type*} [DecidableEq α]
    (V D : Finset α) (x : (↥(V ∪ D)) → Bool) : α → Bool :=
  fun i => if hi : i ∈ V ∪ D then x ⟨i, hi⟩ else false

lemma claim83_nestedEval_restrict_to_subset
    {α G : Type*} [AddCommGroup G] [DecidableEq α]
    (D S V : Finset α) (d : ℕ)
    (hV : V ⊆ S) (hSD : Disjoint S D)
    (coeff : Finset α → GroupPolynomial D G)
    (x : (↥(V ∪ D)) → Bool) :
    claim85_nestedEval D
        (S.powerset.filter (fun C => C.card ≤ d)) coeff
        (claim83_liftAssignment V D x) =
      claim85_nestedEval D
        (V.powerset.filter (fun C => C.card ≤ d)) coeff
        (claim83_liftAssignment V D x) := by
  unfold claim85_nestedEval
  symm
  apply Finset.sum_subset
  · intro C hC
    have hCV : C ⊆ V := Finset.mem_powerset.mp (Finset.mem_filter.mp hC).1
    have hCd : C.card ≤ d := (Finset.mem_filter.mp hC).2
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_powerset.mpr (hCV.trans hV), hCd⟩
  · intro C hC hCV
    have hCS : C ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hC).1
    have hCd : C.card ≤ d := (Finset.mem_filter.mp hC).2
    have hCnotV : ¬ C ⊆ V := by
      intro hsub
      exact hCV (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hCd⟩)
    obtain ⟨i, hiC, hiV⟩ := Finset.not_subset.mp hCnotV
    have hiS : i ∈ S := hCS hiC
    have hiD : i ∉ D := by
      intro hiD
      exact (Finset.disjoint_left.mp hSD) hiS hiD
    have hguard : ¬ ∀ j ∈ C, claim83_liftAssignment V D x j = true := by
      intro h
      have hi := h i hiC
      simp [claim83_liftAssignment, hiV, hiD] at hi
    simp [hguard]

/-- If the coefficient polynomials `coeff₁ C` and `coeff₂ C` agree as functions for every
`C ⊆ S₁ ∩ S₂` with `|C| ≤ d`, then the nested evaluations over `S₁` and over `S₂` agree at every
point that is `false` outside `(S₁ ∩ S₂) ∪ D`. -/
lemma claim83_restrictedEval_eq_of_coefficient_agreement
    {α G : Type*} [AddCommGroup G] [DecidableEq α]
    (D S₁ S₂ : Finset α) (d : ℕ)
    (hS₁D : Disjoint S₁ D) (hS₂D : Disjoint S₂ D)
    (coeff₁ coeff₂ : Finset α → GroupPolynomial D G)
    (x : (↥((S₁ ∩ S₂) ∪ D)) → Bool)
    (hcoeff :
      ∀ C ∈ (S₁ ∩ S₂).powerset.filter (fun C => C.card ≤ d), ∀ y : D → Bool,
        GroupPolynomial.eval (coeff₁ C) (fun z v => z v) y =
          GroupPolynomial.eval (coeff₂ C) (fun z v => z v) y) :
    claim85_nestedEval D
        (S₁.powerset.filter (fun C => C.card ≤ d)) coeff₁
        (claim83_liftAssignment (S₁ ∩ S₂) D x) =
      claim85_nestedEval D
        (S₂.powerset.filter (fun C => C.card ≤ d)) coeff₂
        (claim83_liftAssignment (S₁ ∩ S₂) D x) := by
  rw [claim83_nestedEval_restrict_to_subset D S₁ (S₁ ∩ S₂) d
      (Finset.inter_subset_left) hS₁D coeff₁ x]
  rw [claim83_nestedEval_restrict_to_subset D S₂ (S₁ ∩ S₂) d
      (Finset.inter_subset_right) hS₂D coeff₂ x]
  exact claim85_nestedEval_eq_of_coeff_eval_eq D
    ((S₁ ∩ S₂).powerset.filter (fun C => C.card ≤ d)) coeff₁ coeff₂ hcoeff
      (claim83_liftAssignment (S₁ ∩ S₂) D x)

end
end Slice.LowDegreeTest
