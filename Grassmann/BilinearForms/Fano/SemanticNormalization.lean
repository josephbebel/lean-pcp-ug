import Grassmann.BilinearForms.Fano.ProfileClassification

/-!
# Semantic row normalization of generalized-cross presentations

A generalized-cross function can have a presentation carrying a nonzero row
direction even when the same function has a rowless presentation.  This file
removes that representation dependence: whenever a rowless extensionally
equal cross exists, it selects one; otherwise it leaves the original cross
unchanged.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

namespace Cross

/-- `H` is a rowless presentation of the same sign function as `G`. -/
def IsRowlessPresentationOf {p q : ℕ} (G H : Cross p q) : Prop :=
  H.rowDirection? = none ∧ ∀ T, H T = G T

/-- Replace a cross by an extensionally equal rowless presentation whenever
one exists. -/
def semanticRowNormalize {p q : ℕ} (G : Cross p q) : Cross p q := by
  classical
  exact if h : ∃ H, IsRowlessPresentationOf G H then Classical.choose h else G

/-- Semantic row normalization preserves the represented sign function
pointwise. -/
@[simp] theorem semanticRowNormalize_apply {p q : ℕ} (G : Cross p q)
    (T : MatrixSpace p q) :
    G.semanticRowNormalize T = G T := by
  classical
  unfold semanticRowNormalize
  split_ifs with h
  · exact (Classical.choose_spec h).2 T
  · rfl

/-- If a rowless presentation exists, the semantic normalization is rowless. -/
theorem semanticRowNormalize_rowDirection?_eq_none_of_exists
    {p q : ℕ} (G : Cross p q)
    (h : ∃ H, IsRowlessPresentationOf G H) :
    G.semanticRowNormalize.rowDirection? = none := by
  classical
  unfold semanticRowNormalize
  rw [dite_eq_left h]
  exact (Classical.choose_spec h).1

/-- Semantic normalization is rowless exactly when the represented function
admits some rowless cross presentation. -/
theorem semanticRowNormalize_rowDirection?_eq_none_iff
    {p q : ℕ} (G : Cross p q) :
    G.semanticRowNormalize.rowDirection? = none ↔
      ∃ H, IsRowlessPresentationOf G H := by
  constructor
  · intro hnormal
    refine ⟨G.semanticRowNormalize, hnormal, ?_⟩
    intro T
    exact semanticRowNormalize_apply G T
  · exact semanticRowNormalize_rowDirection?_eq_none_of_exists G

/-- A nonzero row direction surviving semantic normalization certifies that
the represented function has no rowless generalized-cross presentation. -/
theorem not_exists_rowlessPresentation_of_semanticRowDirection
    {p q : ℕ} (G : Cross p q) (u : NonzeroVector p)
    (hrow : G.semanticRowNormalize.rowDirection? = some u) :
    ¬∃ H, IsRowlessPresentationOf G H := by
  intro hexists
  have hnone := semanticRowNormalize_rowDirection?_eq_none_of_exists G hexists
  rw [hrow] at hnone
  cases hnone

end Cross

end
end Grassmann.BilinearForms
