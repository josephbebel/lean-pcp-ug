import Slice.YoungBasis.QuadraticGraph.Degree
import Slice.YoungBasis.QuadraticGraph.Adj
import Slice.YoungBasis.QuadraticGraph.SimpleGraph
open Finset

namespace Slice

open BigOperators

/-!
# Degree bounds for the simple graph

Degree bounds for the simple-graph view of quadratic-product graphs: every vertex of
`quadraticGraph A₁ B₁ A₂ B₂` has at most two neighbours (`card_neighborsFinset_quadratic_le_two`).
-/

section DegreeSimple

variable {n : ℕ} [DecidableEq (Fin n)]

-- `G.Adj` carries no `Decidable` instance for a bare `SimpleGraph`, so the filter below needs
-- classical decidability.  Keep the `open scoped Classical` confined to this declaration.
open scoped Classical in
/-- The neighbours of `x` in `G`, as a finset. -/
noncomputable def neighborsFinset (G : SimpleGraph (Fin n)) (x : Fin n) : Finset (Fin n) :=
  (Finset.univ.filter fun y => G.Adj x y)

omit [DecidableEq (Fin n)] in
lemma mem_neighborsFinset_iff {G : SimpleGraph (Fin n)} {x y : Fin n} :
    y ∈ neighborsFinset (n := n) G x ↔ G.Adj x y := by
  classical
  simp [neighborsFinset]

lemma neighborsFinset_subset_of_incident
    {A₁ B₁ A₂ B₂ : Finset (Fin n)}
    (hcard₁ : A₁.card = B₁.card) (hcard₂ : A₂.card = B₂.card)
    {x y : Fin n}
    (hxy : adjacentIn (n := n) x y
      (quadraticEdgeSet (n := n) A₁ B₁ A₂ B₂ hcard₁ hcard₂)) :
    ∃ e ∈ incidentEdgesLabeled (n := n) x
        (quadraticEdgeSet (n := n) A₁ B₁ A₂ B₂ hcard₁ hcard₂),
      (e.1.1 = x ∧ e.1.2 = y) ∨ (e.1.1 = y ∧ e.1.2 = x) := by
  classical
  rcases hxy with ⟨e, he, hxy⟩
  have hx : e.1.1 = x ∨ e.1.2 = x := by
    rcases hxy with hxy | hxy
    · exact Or.inl hxy.1
    · exact Or.inr hxy.2
  have hx' : e ∈ incidentEdgesLabeled (n := n) x
      (quadraticEdgeSet (n := n) A₁ B₁ A₂ B₂ hcard₁ hcard₂) := by
    exact Finset.mem_filter.mpr ⟨he, hx⟩
  exact ⟨e, hx', hxy⟩

lemma neighborsFinset_subset_image_incidentEdgesLabeled
    {A₁ B₁ A₂ B₂ : Finset (Fin n)}
    (hcard₁ : A₁.card = B₁.card) (hcard₂ : A₂.card = B₂.card)
    (hdisj₁ : Disjoint A₁ B₁) (hdisj₂ : Disjoint A₂ B₂)
    (x : Fin n) :
    neighborsFinset (n := n)
        (quadraticGraph (n := n) A₁ B₁ A₂ B₂ hcard₁ hcard₂ hdisj₁ hdisj₂)
        x ⊆
      (incidentEdgesLabeled (n := n) x
          (quadraticEdgeSet (n := n) A₁ B₁ A₂ B₂ hcard₁ hcard₂)).image
        (fun e => if e.1.1 = x then e.1.2 else e.1.1) := by
  classical
  intro y hy
  have hxy : adjacentIn (n := n) x y
      (quadraticEdgeSet (n := n) A₁ B₁ A₂ B₂ hcard₁ hcard₂) := by
    exact (mem_neighborsFinset_iff (n := n)
      (G := quadraticGraph (n := n) A₁ B₁ A₂ B₂ hcard₁ hcard₂ hdisj₁ hdisj₂)
      (x := x) (y := y)).1 hy
  rcases neighborsFinset_subset_of_incident (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
    hcard₁ hcard₂ hxy with ⟨e, he, hxy'⟩
  refine Finset.mem_image.mpr ?_
  refine ⟨e, he, ?_⟩
  rcases hxy' with hxy' | hxy'
  · simp [hxy'.1, hxy'.2]
  ·
    by_cases h : y = x
    · simp [h, hxy'.1, hxy'.2]
    · simp [h, hxy'.1]

/-- Every vertex of the quadratic-product graph has at most two neighbours. -/
lemma card_neighborsFinset_quadratic_le_two
    {A₁ B₁ A₂ B₂ : Finset (Fin n)}
    (hcard₁ : A₁.card = B₁.card) (hcard₂ : A₂.card = B₂.card)
    (hdisj₁ : Disjoint A₁ B₁) (hdisj₂ : Disjoint A₂ B₂)
    (x : Fin n) :
    (neighborsFinset (n := n)
        (quadraticGraph (n := n) A₁ B₁ A₂ B₂ hcard₁ hcard₂ hdisj₁ hdisj₂) x).card ≤ 2 := by
  classical
  -- bound by incident labeled edges
  have hle :
      (neighborsFinset (n := n)
          (quadraticGraph (n := n) A₁ B₁ A₂ B₂ hcard₁ hcard₂ hdisj₁ hdisj₂) x).card ≤
        (Finset.image (fun e => if e.1.1 = x then e.1.2 else e.1.1)
          (incidentEdgesLabeled (n := n) x
            (quadraticEdgeSet (n := n) A₁ B₁ A₂ B₂ hcard₁ hcard₂))).card := by
    -- neighbors ⊆ image of incident edges
    have hsubset :
        neighborsFinset (n := n)
            (quadraticGraph (n := n) A₁ B₁ A₂ B₂ hcard₁ hcard₂ hdisj₁ hdisj₂) x ⊆
          (incidentEdgesLabeled (n := n) x
              (quadraticEdgeSet (n := n) A₁ B₁ A₂ B₂ hcard₁ hcard₂)).image
            (fun e => if e.1.1 = x then e.1.2 else e.1.1) := by
      intro y hy
      have hxy : adjacentIn (n := n) x y
          (quadraticEdgeSet (n := n) A₁ B₁ A₂ B₂ hcard₁ hcard₂) := by
        exact (mem_neighborsFinset_iff (n := n)
          (G := quadraticGraph (n := n) A₁ B₁ A₂ B₂ hcard₁ hcard₂ hdisj₁ hdisj₂)
          (x := x) (y := y)).1 hy
      rcases neighborsFinset_subset_of_incident (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hxy with ⟨e, he, hxy'⟩
      refine Finset.mem_image.mpr ?_
      refine ⟨e, he, ?_⟩
      rcases hxy' with hxy' | hxy'
      · simp [hxy'.1, hxy'.2]
      ·
        by_cases h : y = x
        · simp [h, hxy'.1, hxy'.2]
        · simp [h, hxy'.1]
    exact Finset.card_le_card hsubset
  have hcard_image :
      (Finset.image (fun e => if e.1.1 = x then e.1.2 else e.1.1)
        (incidentEdgesLabeled (n := n) x
          (quadraticEdgeSet (n := n) A₁ B₁ A₂ B₂ hcard₁ hcard₂))).card ≤
        (incidentEdgesLabeled (n := n) x
          (quadraticEdgeSet (n := n) A₁ B₁ A₂ B₂ hcard₁ hcard₂)).card := by
    exact Finset.card_image_le
  have hcard :
      (incidentEdgesLabeled (n := n) x
          (quadraticEdgeSet (n := n) A₁ B₁ A₂ B₂ hcard₁ hcard₂)).card ≤ 2 :=
    card_incidentEdgesLabeled_quadratic_le_two (n := n)
      (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
      hcard₁ hcard₂ hdisj₁ hdisj₂ x
  exact le_trans (le_trans hle hcard_image) hcard

end DegreeSimple

end Slice
