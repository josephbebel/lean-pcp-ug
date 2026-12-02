import Slice.YoungBasis.QuadraticGraph.Labels
open Finset

namespace Slice

open BigOperators

/-!
# Incoming and outgoing incidence

Incoming and outgoing incidence of a vertex in a set of directed (possibly labelled) edges.

For the matching `edgeSet A B`, whose edges go from `A` to `B`, a vertex has an incoming edge
exactly when it lies in `B` and an outgoing edge exactly when it lies in `A`; the same holds for
the labelled copies `labeledEdgeSet A B`, and incidence in the union `quadraticEdgeSet` is
incidence in one of its two labelled matchings.
-/

section InOut

variable {n : ℕ} [DecidableEq (Fin n)]

/-- `x` is the head of some edge of `E`. -/
def inIncident (x : Fin n) (E : Finset (Fin n × Fin n)) : Prop :=
  ∃ e ∈ E, e.2 = x

/-- `x` is the tail of some edge of `E`. -/
def outIncident (x : Fin n) (E : Finset (Fin n × Fin n)) : Prop :=
  ∃ e ∈ E, e.1 = x

/-- `x` is the head of some labelled edge of `E`. -/
def inIncidentLabel (x : Fin n) (E : Finset (LabeledEdge n)) : Prop :=
  ∃ e ∈ E, e.1.2 = x

/-- `x` is the tail of some labelled edge of `E`. -/
def outIncidentLabel (x : Fin n) (E : Finset (LabeledEdge n)) : Prop :=
  ∃ e ∈ E, e.1.1 = x

lemma inIncident_edgeSet_iff_mem_right {A B : Finset (Fin n)} (hcard : A.card = B.card)
    {x : Fin n} :
    inIncident (n := n) x (edgeSet (n := n) A B hcard) ↔ x ∈ B := by
  classical
  constructor
  · rintro ⟨e, he, hx⟩
    have : e.2 ∈ B := edgeSet_snd_mem_right (n := n) (A := A) (B := B) hcard he
    simpa [hx] using this
  · intro hx
    -- pick the unique index for x in B
    let i : Fin A.card := (B.orderIsoOfFin hcard.symm).symm ⟨x, hx⟩
    have hx' : B.orderEmbOfFin hcard.symm i = x := by
      have hsymm := (B.orderIsoOfFin hcard.symm).apply_symm_apply ⟨x, hx⟩
      have hval := congrArg Subtype.val hsymm
      -- `Finset.coe_orderIsoOfFin_apply` is `rfl`, so `hval` already *is* the goal.
      exact hval
    have hmem :
        (A.orderEmbOfFin rfl i, B.orderEmbOfFin hcard.symm i) ∈
          edgeSet (n := n) A B hcard := by
      exact (mem_edgeSet_iff (n := n) (A := A) (B := B) hcard).2 ⟨i, rfl⟩
    exact ⟨(A.orderEmbOfFin rfl i, B.orderEmbOfFin hcard.symm i), hmem, hx'⟩

lemma outIncident_edgeSet_iff_mem_left {A B : Finset (Fin n)} (hcard : A.card = B.card)
    {x : Fin n} :
    outIncident (n := n) x (edgeSet (n := n) A B hcard) ↔ x ∈ A := by
  classical
  constructor
  · rintro ⟨e, he, hx⟩
    have : e.1 ∈ A := edgeSet_fst_mem_left (n := n) (A := A) (B := B) hcard he
    simpa [hx] using this
  · intro hx
    let i : Fin A.card := (A.orderIsoOfFin rfl).symm ⟨x, hx⟩
    have hx' : A.orderEmbOfFin rfl i = x := by
      have hsymm := (A.orderIsoOfFin rfl).apply_symm_apply ⟨x, hx⟩
      have hval := congrArg Subtype.val hsymm
      -- `Finset.coe_orderIsoOfFin_apply` is `rfl`, so `hval` already *is* the goal.
      exact hval
    have hmem :
        (A.orderEmbOfFin rfl i, B.orderEmbOfFin hcard.symm i) ∈
          edgeSet (n := n) A B hcard := by
      exact (mem_edgeSet_iff (n := n) (A := A) (B := B) hcard).2 ⟨i, rfl⟩
    exact ⟨(A.orderEmbOfFin rfl i, B.orderEmbOfFin hcard.symm i), hmem, hx'⟩

lemma inIncidentLabel_labeledEdgeSet_iff_mem_right
    {A B : Finset (Fin n)} (hcard : A.card = B.card) (lab : EdgeLabel) {x : Fin n} :
    inIncidentLabel (n := n) x (labeledEdgeSet (n := n) A B hcard lab) ↔ x ∈ B := by
  classical
  constructor
  · rintro ⟨e, he, hx⟩
    rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
    have hx' : e'.2 = x := by
      simpa using hx
    have : e'.2 ∈ B := edgeSet_snd_mem_right (n := n) (A := A) (B := B) hcard he'
    simpa [hx'] using this
  · intro hx
    have h : inIncident (n := n) x (edgeSet (n := n) A B hcard) :=
      (inIncident_edgeSet_iff_mem_right (n := n) (A := A) (B := B) hcard).2 hx
    rcases h with ⟨e, he, hx'⟩
    exact ⟨(e, lab), Finset.mem_image.mpr ⟨e, he, rfl⟩, by simp [hx']⟩

lemma outIncidentLabel_labeledEdgeSet_iff_mem_left
    {A B : Finset (Fin n)} (hcard : A.card = B.card) (lab : EdgeLabel) {x : Fin n} :
    outIncidentLabel (n := n) x (labeledEdgeSet (n := n) A B hcard lab) ↔ x ∈ A := by
  classical
  constructor
  · rintro ⟨e, he, hx⟩
    rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
    have hx' : e'.1 = x := by
      simpa using hx
    have : e'.1 ∈ A := edgeSet_fst_mem_left (n := n) (A := A) (B := B) hcard he'
    simpa [hx'] using this
  · intro hx
    have h : outIncident (n := n) x (edgeSet (n := n) A B hcard) :=
      (outIncident_edgeSet_iff_mem_left (n := n) (A := A) (B := B) hcard).2 hx
    rcases h with ⟨e, he, hx'⟩
    exact ⟨(e, lab), Finset.mem_image.mpr ⟨e, he, rfl⟩, by simp [hx']⟩

lemma inIncidentLabel_quadratic_iff
    {A₁ B₁ A₂ B₂ : Finset (Fin n)}
    (hcard₁ : A₁.card = B₁.card) (hcard₂ : A₂.card = B₂.card) {x : Fin n} :
    inIncidentLabel (n := n) x (quadraticEdgeSet (n := n) A₁ B₁ A₂ B₂ hcard₁ hcard₂) ↔
      inIncidentLabel (n := n) x (labeledEdgeSet (n := n) A₁ B₁ hcard₁ EdgeLabel.first) ∨
        inIncidentLabel (n := n) x (labeledEdgeSet (n := n) A₂ B₂ hcard₂ EdgeLabel.second) := by
  classical
  constructor
  · rintro ⟨e, he, hx⟩
    rcases Finset.mem_union.mp he with he | he
    · exact Or.inl ⟨e, he, hx⟩
    · exact Or.inr ⟨e, he, hx⟩
  · intro hx
    rcases hx with hx | hx
    · rcases hx with ⟨e, he, hx⟩
      exact ⟨e, Finset.mem_union.mpr (Or.inl he), hx⟩
    · rcases hx with ⟨e, he, hx⟩
      exact ⟨e, Finset.mem_union.mpr (Or.inr he), hx⟩

lemma outIncidentLabel_quadratic_iff
    {A₁ B₁ A₂ B₂ : Finset (Fin n)}
    (hcard₁ : A₁.card = B₁.card) (hcard₂ : A₂.card = B₂.card) {x : Fin n} :
    outIncidentLabel (n := n) x (quadraticEdgeSet (n := n) A₁ B₁ A₂ B₂ hcard₁ hcard₂) ↔
      outIncidentLabel (n := n) x (labeledEdgeSet (n := n) A₁ B₁ hcard₁ EdgeLabel.first) ∨
        outIncidentLabel (n := n) x (labeledEdgeSet (n := n) A₂ B₂ hcard₂ EdgeLabel.second) := by
  classical
  constructor
  · rintro ⟨e, he, hx⟩
    rcases Finset.mem_union.mp he with he | he
    · exact Or.inl ⟨e, he, hx⟩
    · exact Or.inr ⟨e, he, hx⟩
  · intro hx
    rcases hx with hx | hx
    · rcases hx with ⟨e, he, hx⟩
      exact ⟨e, Finset.mem_union.mpr (Or.inl he), hx⟩
    · rcases hx with ⟨e, he, hx⟩
      exact ⟨e, Finset.mem_union.mpr (Or.inr he), hx⟩

end InOut

end Slice
