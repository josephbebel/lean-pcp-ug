import Slice.YoungBasis.QuadraticGraph.Labels
import Slice.YoungBasis.Involution.Basic
open Finset

namespace Slice

open BigOperators

/-!
# Degree bounds

Degree bounds for quadratic-product graphs.

Each vertex is incident to at most one edge of a single matching `edgeSet A B`
(`card_incidentEdges_edgeSet_le_one`), and hence to at most two edges of the labelled union
`quadraticEdgeSet` (`card_incidentEdgesLabeled_quadratic_le_two`).
-/

section DegreeBounds

variable {n : ℕ} [DecidableEq (Fin n)]

/-- The edges of `E` having `x` as an endpoint. -/
def incidentEdges (x : Fin n) (E : Finset (Fin n × Fin n)) : Finset (Fin n × Fin n) :=
  E.filter (fun e => e.1 = x ∨ e.2 = x)

lemma mem_incidentEdges_iff {x : Fin n} {E : Finset (Fin n × Fin n)} {e : Fin n × Fin n} :
    e ∈ incidentEdges (n := n) x E ↔ e ∈ E ∧ (e.1 = x ∨ e.2 = x) := by
  classical
  simp [incidentEdges, ]

lemma incidentEdges_subset_edgeSet {x : Fin n} {E : Finset (Fin n × Fin n)} :
    incidentEdges (n := n) x E ⊆ E := by
  intro e he
  exact (mem_incidentEdges_iff (n := n) (x := x) (E := E)).1 he |>.1

lemma incidentEdges_edgeSet_eq_empty_of_not_mem_union
    {A B : Finset (Fin n)} (hcard : A.card = B.card) {x : Fin n}
    (hx : x ∉ A ∪ B) :
    incidentEdges (n := n) x (edgeSet (n := n) A B hcard) = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e he
  rcases (mem_incidentEdges_iff (n := n) (x := x) (E := edgeSet (n := n) A B hcard)).1 he
    with ⟨heE, hxE⟩
  have hx' : x ∈ A ∪ B := by
    rcases hxE with hxE | hxE
    · have : e.1 ∈ A := edgeSet_fst_mem_left (n := n) (A := A) (B := B) hcard heE
      simpa [hxE] using (Finset.mem_union.mpr (Or.inl this))
    · have : e.2 ∈ B := edgeSet_snd_mem_right (n := n) (A := A) (B := B) hcard heE
      simpa [hxE] using (Finset.mem_union.mpr (Or.inr this))
  exact (hx hx').elim

lemma incidentEdges_edgeSet_eq_singleton_left
    {A B : Finset (Fin n)} (hcard : A.card = B.card) (hdisj : Disjoint A B)
    {x : Fin n} (hx : x ∈ A) :
    incidentEdges (n := n) x (edgeSet (n := n) A B hcard) =
      {(x, partnerAB (n := n) A B hcard x)} := by
  classical
  -- The unique incident edge is the paired edge.
  apply Finset.ext
  intro e
  constructor
  · intro he
    rcases (mem_incidentEdges_iff (n := n) (x := x) (E := edgeSet (n := n) A B hcard)).1 he
      with ⟨heE, hxE⟩
    rcases (mem_edgeSet_iff (n := n) (A := A) (B := B) hcard).1 heE with ⟨i, rfl⟩
    have hx_eq : A.orderEmbOfFin rfl i = x := by
      rcases hxE with hxE | hxE
      · simpa using hxE
      · -- if endpoint is on the right, then x ∈ B, contradict disjointness
        have hxB : x ∈ B := by
          cases hxE
          exact Finset.orderEmbOfFin_mem (s := B) (h := hcard.symm) i
        exact False.elim ((Finset.disjoint_left.mp hdisj) hx hxB)
    have hpartner : partnerAB (n := n) A B hcard x =
        B.orderEmbOfFin hcard.symm i := by
      have hidx :
          (A.orderIsoOfFin rfl).symm ⟨x, hx⟩ = i := by
        have hA :
            (A.orderIsoOfFin rfl) i = ⟨x, hx⟩ := by
          apply Subtype.ext
          simp [Finset.coe_orderIsoOfFin_apply, hx_eq]
        simpa [hA] using (A.orderIsoOfFin rfl).symm_apply_apply i
      simp [partnerAB, hx, hidx]
    simp [hx_eq, hpartner]
  · intro he
    rcases Finset.mem_singleton.mp he with rfl
    -- show the paired edge belongs to incidentEdges
    have hxA : x ∈ A := hx
    have hmem :
        (x, partnerAB (n := n) A B hcard x) ∈ edgeSet (n := n) A B hcard := by
      -- recover the index of x in A
      let i : Fin A.card := (A.orderIsoOfFin rfl).symm ⟨x, hxA⟩
      have hx_eq : A.orderEmbOfFin rfl i = x := by
        have hsymm := (A.orderIsoOfFin rfl).apply_symm_apply ⟨x, hxA⟩
        have hval := congrArg Subtype.val hsymm
        -- `Finset.coe_orderIsoOfFin_apply` is `rfl`, so `hval` already *is* the goal.
        exact hval
      have hpartner : partnerAB (n := n) A B hcard x =
          B.orderEmbOfFin hcard.symm i := by
        simp [partnerAB, hxA, i]
      exact (mem_edgeSet_iff (n := n) (A := A) (B := B) hcard).2 ⟨i, by simp [hx_eq, hpartner]⟩
    exact (mem_incidentEdges_iff (n := n) (x := x) (E := edgeSet (n := n) A B hcard)).2
      ⟨hmem, Or.inl rfl⟩

lemma incidentEdges_edgeSet_eq_singleton_right
    {A B : Finset (Fin n)} (hcard : A.card = B.card) (hdisj : Disjoint A B)
    {x : Fin n} (hx : x ∈ B) :
    incidentEdges (n := n) x (edgeSet (n := n) A B hcard) =
      {(partnerAB (n := n) A B hcard x, x)} := by
  classical
  -- Symmetric to the left case.
  apply Finset.ext
  intro e
  constructor
  · intro he
    rcases (mem_incidentEdges_iff (n := n) (x := x) (E := edgeSet (n := n) A B hcard)).1 he
      with ⟨heE, hxE⟩
    rcases (mem_edgeSet_iff (n := n) (A := A) (B := B) hcard).1 heE with ⟨i, rfl⟩
    have hx_eq : B.orderEmbOfFin hcard.symm i = x := by
      rcases hxE with hxE | hxE
      · -- if endpoint is on the left, then x ∈ A, contradict disjointness
        have hxA : x ∈ A := by
          cases hxE
          exact Finset.orderEmbOfFin_mem (s := A) (h := rfl) i
        exact False.elim ((Finset.disjoint_left.mp hdisj) hxA hx)
      · simpa using hxE
    have hpartner : partnerAB (n := n) A B hcard x =
        A.orderEmbOfFin rfl i := by
      have hxA' : x ∉ A := by
        intro hxA'
        exact (Finset.disjoint_left.mp hdisj) hxA' hx
      have hidx :
          (B.orderIsoOfFin hcard.symm).symm ⟨x, hx⟩ = i := by
        have hB :
            (B.orderIsoOfFin hcard.symm) i = ⟨x, hx⟩ := by
          apply Subtype.ext
          simp [Finset.coe_orderIsoOfFin_apply, hx_eq]
        simpa [hB] using (B.orderIsoOfFin hcard.symm).symm_apply_apply i
      simp [partnerAB, hxA', hx, hidx]
    simp [hx_eq, hpartner]
  · intro he
    rcases Finset.mem_singleton.mp he with rfl
    have hmem :
        (partnerAB (n := n) A B hcard x, x) ∈ edgeSet (n := n) A B hcard := by
      let i : Fin A.card := (B.orderIsoOfFin hcard.symm).symm ⟨x, hx⟩
      have hx_eq : B.orderEmbOfFin hcard.symm i = x := by
        have hsymm := (B.orderIsoOfFin hcard.symm).apply_symm_apply ⟨x, hx⟩
        have hval := congrArg Subtype.val hsymm
        -- `Finset.coe_orderIsoOfFin_apply` is `rfl`, so `hval` already *is* the goal.
        exact hval
      have hpartner : partnerAB (n := n) A B hcard x =
          A.orderEmbOfFin rfl i := by
        have hxA' : x ∉ A := by
          intro hxA'
          exact (Finset.disjoint_left.mp hdisj) hxA' hx
        simp [partnerAB, hxA', hx, i]
      exact (mem_edgeSet_iff (n := n) (A := A) (B := B) hcard).2 ⟨i, by simp [hx_eq, hpartner]⟩
    exact (mem_incidentEdges_iff (n := n) (x := x) (E := edgeSet (n := n) A B hcard)).2
      ⟨hmem, Or.inr rfl⟩

/-- A vertex is incident to at most one edge of the matching `edgeSet A B`. -/
lemma card_incidentEdges_edgeSet_le_one
    {A B : Finset (Fin n)} (hcard : A.card = B.card) (hdisj : Disjoint A B) (x : Fin n) :
    (incidentEdges (n := n) x (edgeSet (n := n) A B hcard)).card ≤ 1 := by
  classical
  by_cases hxA : x ∈ A
  · have h := incidentEdges_edgeSet_eq_singleton_left (n := n) (A := A) (B := B) hcard hdisj hxA
    simp [h]
  · by_cases hxB : x ∈ B
    · have h := incidentEdges_edgeSet_eq_singleton_right (n := n) (A := A) (B := B) hcard hdisj hxB
      simp [h]
    · have hx : x ∉ A ∪ B := by
        intro hx
        rcases Finset.mem_union.mp hx with hx | hx
        · exact (hxA hx).elim
        · exact (hxB hx).elim
      have h := incidentEdges_edgeSet_eq_empty_of_not_mem_union (n := n) (A := A) (B := B) hcard hx
      simp [h]

/-! ### Degree bound for the quadratic union -/

/-- The labelled edges of `E` having `x` as an endpoint. -/
def incidentEdgesLabeled (x : Fin n) (E : Finset (LabeledEdge n)) : Finset (LabeledEdge n) :=
  E.filter (fun e => e.1.1 = x ∨ e.1.2 = x)

/-- Every vertex is incident to at most two edges of the quadratic-product edge set
`quadraticEdgeSet A₁ B₁ A₂ B₂`, one from each matching. -/
lemma card_incidentEdgesLabeled_quadratic_le_two
    {A₁ B₁ A₂ B₂ : Finset (Fin n)}
    (hcard₁ : A₁.card = B₁.card) (hcard₂ : A₂.card = B₂.card)
    (hdisj₁ : Disjoint A₁ B₁) (hdisj₂ : Disjoint A₂ B₂) (x : Fin n) :
    (incidentEdgesLabeled (n := n) x
        (quadraticEdgeSet (n := n) A₁ B₁ A₂ B₂ hcard₁ hcard₂)).card ≤ 2 := by
  classical
  -- Split by membership in each matching; each contributes at most one edge.
  have h1 :
      (incidentEdgesLabeled (n := n) x
          (labeledEdgeSet (n := n) A₁ B₁ hcard₁ EdgeLabel.first)).card ≤ 1 := by
    -- map to unlabeled incidence
    have h1' :
        (incidentEdges (n := n) x (edgeSet (n := n) A₁ B₁ hcard₁)).card ≤ 1 :=
      card_incidentEdges_edgeSet_le_one (n := n) (A := A₁) (B := B₁) hcard₁ hdisj₁ x
    -- labeled incidence has the same cardinality
    have hcard :
        (incidentEdgesLabeled (n := n) x
            (labeledEdgeSet (n := n) A₁ B₁ hcard₁ EdgeLabel.first)).card =
          (incidentEdges (n := n) x (edgeSet (n := n) A₁ B₁ hcard₁)).card := by
      -- Labelling is injective on edges and commutes with the incidence filter.
      have hinj :
          Function.Injective (fun e : Fin n × Fin n => (e, EdgeLabel.first)) := by
        intro e₁ e₂ h
        cases e₁; cases e₂
        simpa using congrArg Prod.fst h
      -- rewrite both incident sets as images of the same filter.
      have hfilter :
          incidentEdgesLabeled (n := n) x
              (labeledEdgeSet (n := n) A₁ B₁ hcard₁ EdgeLabel.first) =
            (incidentEdges (n := n) x (edgeSet (n := n) A₁ B₁ hcard₁)).image
              (fun e : Fin n × Fin n => (e, EdgeLabel.first)) := by
        apply Finset.ext
        intro e
        constructor
        · intro he
          rcases Finset.mem_filter.mp he with ⟨heE, hx⟩
          rcases Finset.mem_image.mp heE with ⟨e', he', rfl⟩
          have hx' : e'.1 = x ∨ e'.2 = x := by
            simpa using hx
          exact Finset.mem_image.mpr ⟨e', (mem_incidentEdges_iff (n := n) (x := x)
            (E := edgeSet (n := n) A₁ B₁ hcard₁)).2 ⟨he', hx'⟩, rfl⟩
        · intro he
          rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
          rcases (mem_incidentEdges_iff (n := n) (x := x)
            (E := edgeSet (n := n) A₁ B₁ hcard₁)).1 he' with ⟨heE, hx⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨e', heE, rfl⟩, by simpa using hx⟩
      simpa [hfilter] using
        (Finset.card_image_of_injective (s := incidentEdges (n := n) x (edgeSet (n := n) A₁ B₁ hcard₁))
          (f := fun e : Fin n × Fin n => (e, EdgeLabel.first)) hinj)
    exact hcard ▸ h1'
  have h2 :
      (incidentEdgesLabeled (n := n) x
          (labeledEdgeSet (n := n) A₂ B₂ hcard₂ EdgeLabel.second)).card ≤ 1 := by
    have h2' :
        (incidentEdges (n := n) x (edgeSet (n := n) A₂ B₂ hcard₂)).card ≤ 1 :=
      card_incidentEdges_edgeSet_le_one (n := n) (A := A₂) (B := B₂) hcard₂ hdisj₂ x
    have hcard :
        (incidentEdgesLabeled (n := n) x
            (labeledEdgeSet (n := n) A₂ B₂ hcard₂ EdgeLabel.second)).card =
          (incidentEdges (n := n) x (edgeSet (n := n) A₂ B₂ hcard₂)).card := by
      have hinj :
          Function.Injective (fun e : Fin n × Fin n => (e, EdgeLabel.second)) := by
        intro e₁ e₂ h
        cases e₁; cases e₂
        simpa using congrArg Prod.fst h
      have hfilter :
          incidentEdgesLabeled (n := n) x
              (labeledEdgeSet (n := n) A₂ B₂ hcard₂ EdgeLabel.second) =
            (incidentEdges (n := n) x (edgeSet (n := n) A₂ B₂ hcard₂)).image
              (fun e : Fin n × Fin n => (e, EdgeLabel.second)) := by
        apply Finset.ext
        intro e
        constructor
        · intro he
          rcases Finset.mem_filter.mp he with ⟨heE, hx⟩
          rcases Finset.mem_image.mp heE with ⟨e', he', rfl⟩
          have hx' : e'.1 = x ∨ e'.2 = x := by
            simpa using hx
          exact Finset.mem_image.mpr ⟨e', (mem_incidentEdges_iff (n := n) (x := x)
            (E := edgeSet (n := n) A₂ B₂ hcard₂)).2 ⟨he', hx'⟩, rfl⟩
        · intro he
          rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
          rcases (mem_incidentEdges_iff (n := n) (x := x)
            (E := edgeSet (n := n) A₂ B₂ hcard₂)).1 he' with ⟨heE, hx⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨e', heE, rfl⟩, by simpa using hx⟩
      simpa [hfilter] using
        (Finset.card_image_of_injective (s := incidentEdges (n := n) x (edgeSet (n := n) A₂ B₂ hcard₂))
          (f := fun e : Fin n × Fin n => (e, EdgeLabel.second)) hinj)
    exact hcard ▸ h2'
  -- Combine the two labeled sets via union.
  have hunion :
      incidentEdgesLabeled (n := n) x
          (quadraticEdgeSet (n := n) A₁ B₁ A₂ B₂ hcard₁ hcard₂) ⊆
        incidentEdgesLabeled (n := n) x
            (labeledEdgeSet (n := n) A₁ B₁ hcard₁ EdgeLabel.first) ∪
          incidentEdgesLabeled (n := n) x
            (labeledEdgeSet (n := n) A₂ B₂ hcard₂ EdgeLabel.second) := by
    intro e he
    rcases Finset.mem_filter.mp he with ⟨heE, hx⟩
    rcases Finset.mem_union.mp heE with heE | heE
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨heE, hx⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨heE, hx⟩))
  have hcard_le :
      (incidentEdgesLabeled (n := n) x
          (quadraticEdgeSet (n := n) A₁ B₁ A₂ B₂ hcard₁ hcard₂)).card ≤
        (incidentEdgesLabeled (n := n) x
            (labeledEdgeSet (n := n) A₁ B₁ hcard₁ EdgeLabel.first)).card +
          (incidentEdgesLabeled (n := n) x
            (labeledEdgeSet (n := n) A₂ B₂ hcard₂ EdgeLabel.second)).card := by
    have hsubset := Finset.card_le_card hunion
    exact le_trans hsubset (Finset.card_union_le _ _)
  have hsum : (incidentEdgesLabeled (n := n) x
        (labeledEdgeSet (n := n) A₁ B₁ hcard₁ EdgeLabel.first)).card +
      (incidentEdgesLabeled (n := n) x
        (labeledEdgeSet (n := n) A₂ B₂ hcard₂ EdgeLabel.second)).card ≤ 2 := by
    linarith
  exact le_trans hcard_le hsum

end DegreeBounds

end Slice
