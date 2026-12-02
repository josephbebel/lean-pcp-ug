import Slice.YoungBasis.QuadraticGraph.InOut
open Finset

namespace Slice

open BigOperators

/-!
# Vertices of in-degree one

Vertices of in-degree one in quadratic-product graphs.

In the graph of the product `χ_{A₁,B₁} · χ_{A₂,B₂}`, a vertex has in-degree one if it is the head
of an edge of exactly one of the two matchings. If `B₁ ≠ B₂`, such a vertex exists
(`inDegOneSet_nonempty_of_ne`), and hence there is a largest one (`exists_max_inDegOne_of_ne`).
-/

section InDegreeOne

variable {n : ℕ} [DecidableEq (Fin n)]

/-- `x` has in-degree one: it is the head of an edge in exactly one of `E₁` and `E₂`. -/
def inDegOne (x : Fin n) (E₁ E₂ : Finset (LabeledEdge n)) : Prop :=
  Xor (inIncidentLabel (n := n) x E₁) (inIncidentLabel (n := n) x E₂)

-- `inDegOne` is in fact decidable, but deriving that instance drags the ambient
-- `[DecidableEq (Fin n)]` section variable into the signature of `inDegOneSet` (and hence of every
-- lemma below, which `omit`s it).  Since `inDegOneSet` is noncomputable anyway, keep the filter
-- classical, confining `Classical.propDecidable` to this declaration.
open scoped Classical in
/-- The vertices of in-degree one with respect to `E₁` and `E₂`. -/
noncomputable def inDegOneSet (E₁ E₂ : Finset (LabeledEdge n)) : Finset (Fin n) :=
  (Finset.univ.filter fun x => inDegOne (n := n) x E₁ E₂)

omit [DecidableEq (Fin n)] in
lemma mem_inDegOneSet_iff {E₁ E₂ : Finset (LabeledEdge n)} {x : Fin n} :
    x ∈ inDegOneSet (n := n) E₁ E₂ ↔ inDegOne (n := n) x E₁ E₂ := by
  classical
  simp [inDegOneSet]

omit [DecidableEq (Fin n)] in
lemma inDegOne_of_only_first {E₁ E₂ : Finset (LabeledEdge n)} {x : Fin n}
    (h₁ : inIncidentLabel (n := n) x E₁) (h₂ : ¬ inIncidentLabel (n := n) x E₂) :
    inDegOne (n := n) x E₁ E₂ := by
  exact Or.inl ⟨h₁, h₂⟩

omit [DecidableEq (Fin n)] in
lemma inDegOne_of_only_second {E₁ E₂ : Finset (LabeledEdge n)} {x : Fin n}
    (h₂ : inIncidentLabel (n := n) x E₂) (h₁ : ¬ inIncidentLabel (n := n) x E₁) :
    inDegOne (n := n) x E₁ E₂ := by
  exact Or.inr ⟨h₂, h₁⟩

lemma exists_inIncidentLabel_only_first_of_not_subset
    {A₁ B₁ A₂ B₂ : Finset (Fin n)}
    (hcard₁ : A₁.card = B₁.card) (hcard₂ : A₂.card = B₂.card)
    (hBnot : ¬ B₁ ⊆ B₂) :
    ∃ x : Fin n,
      inIncidentLabel (n := n) x
          (labeledEdgeSet (n := n) A₁ B₁ hcard₁ EdgeLabel.first) ∧
        ¬ inIncidentLabel (n := n) x
            (labeledEdgeSet (n := n) A₂ B₂ hcard₂ EdgeLabel.second) := by
  classical
  rcases (Finset.not_subset.mp hBnot) with ⟨x, hxB₁, hxB₂⟩
  refine ⟨x, ?_, ?_⟩
  · -- incoming edge for label 1
    exact (inIncidentLabel_labeledEdgeSet_iff_mem_right
      (n := n) (A := A₁) (B := B₁) hcard₁ EdgeLabel.first).2 hxB₁
  · -- no incoming edge for label 2
    intro hx
    have : x ∈ B₂ :=
      (inIncidentLabel_labeledEdgeSet_iff_mem_right
        (n := n) (A := A₂) (B := B₂) hcard₂ EdgeLabel.second).1 hx
    exact (hxB₂ this).elim

lemma exists_inIncidentLabel_only_second_of_not_subset
    {A₁ B₁ A₂ B₂ : Finset (Fin n)}
    (hcard₁ : A₁.card = B₁.card) (hcard₂ : A₂.card = B₂.card)
    (hBnot : ¬ B₂ ⊆ B₁) :
    ∃ x : Fin n,
      inIncidentLabel (n := n) x
          (labeledEdgeSet (n := n) A₂ B₂ hcard₂ EdgeLabel.second) ∧
        ¬ inIncidentLabel (n := n) x
            (labeledEdgeSet (n := n) A₁ B₁ hcard₁ EdgeLabel.first) := by
  classical
  rcases (Finset.not_subset.mp hBnot) with ⟨x, hxB₂, hxB₁⟩
  refine ⟨x, ?_, ?_⟩
  · exact (inIncidentLabel_labeledEdgeSet_iff_mem_right
      (n := n) (A := A₂) (B := B₂) hcard₂ EdgeLabel.second).2 hxB₂
  · intro hx
    have : x ∈ B₁ :=
      (inIncidentLabel_labeledEdgeSet_iff_mem_right
        (n := n) (A := A₁) (B := B₁) hcard₁ EdgeLabel.first).1 hx
    exact (hxB₁ this).elim

lemma exists_inIncidentLabel_unique_in_quadratic_of_ne
    {A₁ B₁ A₂ B₂ : Finset (Fin n)}
    (hcard₁ : A₁.card = B₁.card) (hcard₂ : A₂.card = B₂.card)
    (hBne : B₁ ≠ B₂) :
    ∃ x : Fin n,
      inIncidentLabel (n := n) x
          (quadraticEdgeSet (n := n) A₁ B₁ A₂ B₂ hcard₁ hcard₂) ∧
        ¬ (inIncidentLabel (n := n) x
            (labeledEdgeSet (n := n) A₁ B₁ hcard₁ EdgeLabel.first) ∧
           inIncidentLabel (n := n) x
            (labeledEdgeSet (n := n) A₂ B₂ hcard₂ EdgeLabel.second)) := by
  classical
  by_cases hsub : B₁ ⊆ B₂
  · have hsub' : ¬ B₂ ⊆ B₁ := by
      intro hsub'
      exact hBne (Finset.Subset.antisymm hsub hsub')
    rcases exists_inIncidentLabel_only_second_of_not_subset
      (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂) hcard₁ hcard₂ hsub'
      with ⟨x, hx2, hx1⟩
    refine ⟨x, ?_, ?_⟩
    · exact (inIncidentLabel_quadratic_iff (n := n) (A₁ := A₁) (B₁ := B₁)
        (A₂ := A₂) (B₂ := B₂) hcard₁ hcard₂).2 (Or.inr hx2)
    · intro hboth
      exact hx1 hboth.1
  · rcases exists_inIncidentLabel_only_first_of_not_subset
      (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂) hcard₁ hcard₂ hsub
      with ⟨x, hx1, hx2⟩
    refine ⟨x, ?_, ?_⟩
    · exact (inIncidentLabel_quadratic_iff (n := n) (A₁ := A₁) (B₁ := B₁)
        (A₂ := A₂) (B₂ := B₂) hcard₁ hcard₂).2 (Or.inl hx1)
    · intro hboth
      exact hx2 hboth.2

/-- If `B₁ ≠ B₂`, the quadratic-product graph has a vertex of in-degree one. -/
lemma inDegOneSet_nonempty_of_ne
    {A₁ B₁ A₂ B₂ : Finset (Fin n)}
    (hcard₁ : A₁.card = B₁.card) (hcard₂ : A₂.card = B₂.card)
    (hBne : B₁ ≠ B₂) :
    (inDegOneSet (n := n)
        (labeledEdgeSet (n := n) A₁ B₁ hcard₁ EdgeLabel.first)
        (labeledEdgeSet (n := n) A₂ B₂ hcard₂ EdgeLabel.second)).Nonempty := by
  classical
  rcases exists_inIncidentLabel_unique_in_quadratic_of_ne
    (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂) hcard₁ hcard₂ hBne with
    ⟨x, hx, hnot⟩
  have hx' :
      inDegOne (n := n) x
        (labeledEdgeSet (n := n) A₁ B₁ hcard₁ EdgeLabel.first)
        (labeledEdgeSet (n := n) A₂ B₂ hcard₂ EdgeLabel.second) := by
    -- x is incoming for exactly one of the two labels.
    rcases (inIncidentLabel_quadratic_iff (n := n) (A₁ := A₁) (B₁ := B₁)
      (A₂ := A₂) (B₂ := B₂) hcard₁ hcard₂).1 hx with hx | hx
    · have hnot2 : ¬ inIncidentLabel (n := n) x
          (labeledEdgeSet (n := n) A₂ B₂ hcard₂ EdgeLabel.second) := by
        intro h2
        exact hnot ⟨hx, h2⟩
      exact inDegOne_of_only_first (n := n) (E₁ := _ ) (E₂ := _) hx hnot2
    · have hnot1 : ¬ inIncidentLabel (n := n) x
          (labeledEdgeSet (n := n) A₁ B₁ hcard₁ EdgeLabel.first) := by
        intro h1
        exact hnot ⟨h1, hx⟩
      exact inDegOne_of_only_second (n := n) (E₁ := _ ) (E₂ := _) hx hnot1
  exact ⟨x, (mem_inDegOneSet_iff (n := n) (E₁ := _) (E₂ := _)).2 hx'⟩

lemma exists_max_inDegOne_of_ne
    {A₁ B₁ A₂ B₂ : Finset (Fin n)}
    (hcard₁ : A₁.card = B₁.card) (hcard₂ : A₂.card = B₂.card)
    (hBne : B₁ ≠ B₂) :
    ∃ x : Fin n,
      x ∈ inDegOneSet (n := n)
        (labeledEdgeSet (n := n) A₁ B₁ hcard₁ EdgeLabel.first)
        (labeledEdgeSet (n := n) A₂ B₂ hcard₂ EdgeLabel.second) ∧
        ∀ y ∈ inDegOneSet (n := n)
          (labeledEdgeSet (n := n) A₁ B₁ hcard₁ EdgeLabel.first)
          (labeledEdgeSet (n := n) A₂ B₂ hcard₂ EdgeLabel.second), y ≤ x := by
  classical
  let S :=
    inDegOneSet (n := n)
      (labeledEdgeSet (n := n) A₁ B₁ hcard₁ EdgeLabel.first)
      (labeledEdgeSet (n := n) A₂ B₂ hcard₂ EdgeLabel.second)
  have hS : S.Nonempty :=
    inDegOneSet_nonempty_of_ne (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
      hcard₁ hcard₂ hBne
  refine ⟨S.max' hS, ?_, ?_⟩
  · exact Finset.max'_mem S hS
  · intro y hy
    exact Finset.le_max' S y hy

end InDegreeOne

end Slice
