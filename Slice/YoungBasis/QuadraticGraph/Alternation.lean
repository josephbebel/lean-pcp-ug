import Slice.YoungBasis.QuadraticGraph.Degree
open Finset

namespace Slice

open BigOperators

/-!
# Label alternation

In the quadratic graph of two matchings `(A₁, B₁)` and `(A₂, B₂)`, whose edges are labelled
`first` or `second` by the matching they come from, each vertex is incident to at most one edge
of each label (`card_incidentEdgesLabeled_labeledEdgeSet_le_one`). Hence two distinct edges at the
same vertex have different labels (`incidentEdgesLabeled_quadratic_labels_distinct`): along a path
of the quadratic graph the labels alternate.
-/

section Alternation

variable {n : ℕ} [DecidableEq (Fin n)]

lemma label_of_mem_labeledEdgeSet {A B : Finset (Fin n)} (hcard : A.card = B.card)
    (lab : EdgeLabel) {e : LabeledEdge n}
    (he : e ∈ labeledEdgeSet (n := n) A B hcard lab) :
    e.2 = lab := by
  classical
  rcases (mem_labeledEdgeSet_iff (n := n) (A := A) (B := B) hcard lab).1 he with ⟨i, rfl⟩
  rfl

/-- A vertex is incident to at most one edge of a single matching. -/
lemma card_incidentEdgesLabeled_labeledEdgeSet_le_one
    {A B : Finset (Fin n)} (hcard : A.card = B.card) (hdisj : Disjoint A B)
    (lab : EdgeLabel) (x : Fin n) :
    (incidentEdgesLabeled (n := n) x
        (labeledEdgeSet (n := n) A B hcard lab)).card ≤ 1 := by
  classical
  -- Reduce to the unlabeled incidence bound.
  have h' :
      (incidentEdges (n := n) x (edgeSet (n := n) A B hcard)).card ≤ 1 :=
    card_incidentEdges_edgeSet_le_one (n := n) (A := A) (B := B) hcard hdisj x
  -- Show labeled incidence is an image of the unlabeled incidence.
  have hinj : Function.Injective (fun e : Fin n × Fin n => (e, lab)) := by
    intro e₁ e₂ h
    cases e₁; cases e₂
    simpa using congrArg Prod.fst h
  have hfilter :
      incidentEdgesLabeled (n := n) x (labeledEdgeSet (n := n) A B hcard lab) =
        (incidentEdges (n := n) x (edgeSet (n := n) A B hcard)).image
          (fun e : Fin n × Fin n => (e, lab)) := by
    apply Finset.ext
    intro e
    constructor
    · intro he
      rcases Finset.mem_filter.mp he with ⟨heE, hx⟩
      rcases Finset.mem_image.mp heE with ⟨e', he', rfl⟩
      have hx' : e'.1 = x ∨ e'.2 = x := by
        simpa using hx
      exact Finset.mem_image.mpr ⟨e', (mem_incidentEdges_iff (n := n) (x := x)
        (E := edgeSet (n := n) A B hcard)).2 ⟨he', hx'⟩, rfl⟩
    · intro he
      rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
      rcases (mem_incidentEdges_iff (n := n) (x := x)
        (E := edgeSet (n := n) A B hcard)).1 he' with ⟨heE, hx⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨e', heE, rfl⟩, by simpa using hx⟩
  have hcard :
      (incidentEdgesLabeled (n := n) x (labeledEdgeSet (n := n) A B hcard lab)).card =
        (incidentEdges (n := n) x (edgeSet (n := n) A B hcard)).card := by
    simpa [hfilter] using
      (Finset.card_image_of_injective
        (s := incidentEdges (n := n) x (edgeSet (n := n) A B hcard))
        (f := fun e : Fin n × Fin n => (e, lab)) hinj)
  exact hcard ▸ h'

/-- Two edges of the quadratic graph at the same vertex with the same label are equal. -/
lemma incidentEdgesLabeled_quadratic_label_unique
    {A₁ B₁ A₂ B₂ : Finset (Fin n)}
    (hcard₁ : A₁.card = B₁.card) (hcard₂ : A₂.card = B₂.card)
    (hdisj₁ : Disjoint A₁ B₁) (hdisj₂ : Disjoint A₂ B₂)
    {x : Fin n} {e₁ e₂ : LabeledEdge n}
    (he₁ : e₁ ∈ incidentEdgesLabeled (n := n) x
        (quadraticEdgeSet (n := n) A₁ B₁ A₂ B₂ hcard₁ hcard₂))
    (he₂ : e₂ ∈ incidentEdgesLabeled (n := n) x
        (quadraticEdgeSet (n := n) A₁ B₁ A₂ B₂ hcard₁ hcard₂))
    (hlab : e₁.2 = e₂.2) :
    e₁ = e₂ := by
  classical
  -- Split on the common label of `e₁` and `e₂`.
  by_cases hfirst : e₁.2 = EdgeLabel.first
  · have hsecond : e₂.2 = EdgeLabel.first := by simpa [hfirst] using hlab.symm
    have hmem₁ :
        e₁ ∈ incidentEdgesLabeled (n := n) x
          (labeledEdgeSet (n := n) A₁ B₁ hcard₁ EdgeLabel.first) := by
      rcases Finset.mem_filter.mp he₁ with ⟨heE, hx⟩
      rcases Finset.mem_union.mp heE with heE | heE
      · exact Finset.mem_filter.mpr ⟨heE, hx⟩
      · have hlabel :
            e₁.2 = EdgeLabel.second :=
          label_of_mem_labeledEdgeSet (n := n) (A := A₂) (B := B₂) hcard₂ EdgeLabel.second heE
        have : EdgeLabel.first = EdgeLabel.second := by
          simp [hfirst] at hlabel
        cases this
    have hmem₂ :
        e₂ ∈ incidentEdgesLabeled (n := n) x
          (labeledEdgeSet (n := n) A₁ B₁ hcard₁ EdgeLabel.first) := by
      rcases Finset.mem_filter.mp he₂ with ⟨heE, hx⟩
      rcases Finset.mem_union.mp heE with heE | heE
      · exact Finset.mem_filter.mpr ⟨heE, hx⟩
      · have hlabel :
            e₂.2 = EdgeLabel.second :=
          label_of_mem_labeledEdgeSet (n := n) (A := A₂) (B := B₂) hcard₂ EdgeLabel.second heE
        have : EdgeLabel.first = EdgeLabel.second := by
          simp [hsecond] at hlabel
        cases this
    have hcard :=
      card_incidentEdgesLabeled_labeledEdgeSet_le_one (n := n)
        (A := A₁) (B := B₁) hcard₁ hdisj₁ EdgeLabel.first x
    have huniq := (Finset.card_le_one).1 hcard
    exact huniq _ hmem₁ _ hmem₂
  · -- Otherwise the label is `second`.
    have hsecond : e₁.2 = EdgeLabel.second := by
      cases hlabel : e₁.2 with
      | first =>
          exact (False.elim (hfirst hlabel))
      | second =>
          simp
    have hsecond' : e₂.2 = EdgeLabel.second := by
      simpa [hsecond] using hlab.symm
    have hmem₁ :
        e₁ ∈ incidentEdgesLabeled (n := n) x
          (labeledEdgeSet (n := n) A₂ B₂ hcard₂ EdgeLabel.second) := by
      rcases Finset.mem_filter.mp he₁ with ⟨heE, hx⟩
      rcases Finset.mem_union.mp heE with heE | heE
      · have hlabel :
            e₁.2 = EdgeLabel.first :=
          label_of_mem_labeledEdgeSet (n := n) (A := A₁) (B := B₁) hcard₁ EdgeLabel.first heE
        have : EdgeLabel.second = EdgeLabel.first := by
          simp [hsecond] at hlabel
        cases this
      · exact Finset.mem_filter.mpr ⟨heE, hx⟩
    have hmem₂ :
        e₂ ∈ incidentEdgesLabeled (n := n) x
          (labeledEdgeSet (n := n) A₂ B₂ hcard₂ EdgeLabel.second) := by
      rcases Finset.mem_filter.mp he₂ with ⟨heE, hx⟩
      rcases Finset.mem_union.mp heE with heE | heE
      · have hlabel :
            e₂.2 = EdgeLabel.first :=
          label_of_mem_labeledEdgeSet (n := n) (A := A₁) (B := B₁) hcard₁ EdgeLabel.first heE
        have : EdgeLabel.second = EdgeLabel.first := by
          simp [hsecond'] at hlabel
        cases this
      · exact Finset.mem_filter.mpr ⟨heE, hx⟩
    have hcard :=
      card_incidentEdgesLabeled_labeledEdgeSet_le_one (n := n)
        (A := A₂) (B := B₂) hcard₂ hdisj₂ EdgeLabel.second x
    have huniq := (Finset.card_le_one).1 hcard
    exact huniq _ hmem₁ _ hmem₂

/-- Two distinct edges of the quadratic graph at the same vertex have different labels. -/
lemma incidentEdgesLabeled_quadratic_labels_distinct
    {A₁ B₁ A₂ B₂ : Finset (Fin n)}
    (hcard₁ : A₁.card = B₁.card) (hcard₂ : A₂.card = B₂.card)
    (hdisj₁ : Disjoint A₁ B₁) (hdisj₂ : Disjoint A₂ B₂)
    {x : Fin n} {e₁ e₂ : LabeledEdge n}
    (he₁ : e₁ ∈ incidentEdgesLabeled (n := n) x
        (quadraticEdgeSet (n := n) A₁ B₁ A₂ B₂ hcard₁ hcard₂))
    (he₂ : e₂ ∈ incidentEdgesLabeled (n := n) x
        (quadraticEdgeSet (n := n) A₁ B₁ A₂ B₂ hcard₁ hcard₂))
    (hne : e₁ ≠ e₂) :
    e₁.2 ≠ e₂.2 := by
  intro h
  exact hne (incidentEdgesLabeled_quadratic_label_unique
    (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
    hcard₁ hcard₂ hdisj₁ hdisj₂ he₁ he₂ h)

end Alternation

end Slice
