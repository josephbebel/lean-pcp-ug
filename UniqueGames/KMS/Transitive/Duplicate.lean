import UniqueGames.KMS.BiasedLongCode.GlobalColoring

/-!
# Duplicated vertices in the transitive Khot–Minzer–Safra game

Section 4 of Khot–Minzer–Safra (KMS) indexes blocks by ordered legitimate tuples of equations.
When all game data depends only on the underlying set of equations, every vertex appears the same
finite number of times. This file defines `duplicateGame` (every vertex replaced by `r` copies)
and `reindexGame` (transport along an equivalence of vertex types), and proves that neither
changes whether the game has a `(j, δ)` list coloring `GlobalColoring.JDeltaColoring`, whose
density is measured against the whole vertex set (`reindex_hasJDeltaColoring_iff`,
`duplicate_hasJDeltaColoring_iff`).
-/

open scoped BigOperators
open Finset

namespace UniqueGames.KMS
namespace TransitiveGame

noncomputable section

/-- Replace every vertex by `r` copies, pulling each edge back along the second projection. -/
def duplicateGame {α : Type*} {n t r : ℕ} (G : Game α n t) :
    Game (Fin r × α) n t where
  edge u v := G.edge u.2 v.2
  valid_edge := by
    intro u v c h
    exact G.valid_edge h
  diagonal := by
    intro u
    exact G.diagonal u.2
  symmetric := by
    intro u v c h
    obtain ⟨c', hedge, hkind, hiff⟩ := G.symmetric h
    exact ⟨c', hedge, hkind, hiff⟩
  transitive := by
    intro u v w σ c hσ hc
    obtain ⟨c', hedge, hkind, htrans⟩ := G.transitive hσ hc
    exact ⟨c', hedge, hkind, htrans⟩

/-- Transport a game along an equivalence `e : α ≃ β` of vertex types. -/
def reindexGame {α β : Type*} {n t : ℕ} (e : α ≃ β) (G : Game α n t) :
    Game β n t where
  edge u v := G.edge (e.symm u) (e.symm v)
  valid_edge := by
    intro u v c h
    exact G.valid_edge h
  diagonal := by
    intro u
    exact G.diagonal (e.symm u)
  symmetric := by
    intro u v c h
    obtain ⟨c', hedge, hkind, hiff⟩ := G.symmetric h
    exact ⟨c', hedge, hkind, hiff⟩
  transitive := by
    intro u v w σ c hσ hc
    obtain ⟨c', hedge, hkind, htrans⟩ := G.transitive hσ hc
    exact ⟨c', hedge, hkind, htrans⟩

/-- A `(j, δ)` list coloring of `G` pushes forward along `e` to one of `reindexGame e G`. -/
theorem jDeltaColoring_reindex_push
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {n t j : ℕ} {δ : ℝ} (e : α ≃ β) (G : Game α n t)
    (X : Finset α) (A : α → Finset (Fin n))
    (h : GlobalColoring.JDeltaColoring G X A j δ) :
    GlobalColoring.JDeltaColoring (reindexGame e G)
      (X.map e.toEmbedding) (fun y => A (e.symm y)) j δ := by
  classical
  rcases h with ⟨hdensity, hcard, htwo, hone⟩
  have hcardeq : Fintype.card α = Fintype.card β := Fintype.card_congr e
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [Finset.card_map, hcardeq] using hdensity
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    simpa using hcard x hx
  · intro y hy z hz π₁ π₂ hedge
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hz
    have hedge' : G.edge x w = some (.twoToTwo π₁ π₂) := by
      simpa [reindexGame] using hedge
    obtain ⟨a, ha, b, hb, hab⟩ := htwo x hx w hw π₁ π₂ hedge'
    exact ⟨a, by simpa using ha, b, by simpa using hb, hab⟩
  · intro y hy z hz σ hedge a
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hz
    have hedge' : G.edge x w = some (.oneToOne σ) := by
      simpa [reindexGame] using hedge
    simpa using hone x hx w hw σ hedge' a

/-- Reindexing along an equivalence preserves the existence of a `(j, δ)` list coloring. -/
theorem reindex_hasJDeltaColoring_iff
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {n t j : ℕ} {δ : ℝ} (e : α ≃ β) (G : Game α n t) :
    (∃ X : Finset β, ∃ A : β → Finset (Fin n),
      GlobalColoring.JDeltaColoring (reindexGame e G) X A j δ) ↔
    (∃ X : Finset α, ∃ A : α → Finset (Fin n),
      GlobalColoring.JDeltaColoring G X A j δ) := by
  constructor
  · rintro ⟨X, A, h⟩
    have h' := jDeltaColoring_reindex_push e.symm (reindexGame e G) X A h
    refine ⟨X.map e.symm.toEmbedding, (fun x => A (e x)), ?_⟩
    simpa [reindexGame] using h'
  · rintro ⟨X, A, h⟩
    have h' := jDeltaColoring_reindex_push e G X A h
    exact ⟨X.map e.toEmbedding, (fun y => A (e.symm y)), h'⟩

/-- For `0 < r`, duplicating every vertex `r` times preserves the existence of a `(j, δ)` list
coloring.

The forward direction projects a support to its image: its cardinality is at most `r` times the
image's, and one representative list per projected vertex satisfies every edge constraint. The
reverse direction lifts the support to all copies, which multiplies both the support size and the
number of vertices by `r`.
-/
theorem duplicate_hasJDeltaColoring_iff
    {α : Type*} [DecidableEq α] [Fintype α]
    {n t r j : ℕ} {δ : ℝ}
    (G : Game α n t) (hr : 0 < r) :
    (∃ X : Finset (Fin r × α),
      ∃ A : Fin r × α → Finset (Fin n),
        GlobalColoring.JDeltaColoring (duplicateGame G) X A j δ) ↔
    (∃ X : Finset α,
      ∃ A : α → Finset (Fin n),
        GlobalColoring.JDeltaColoring G X A j δ) := by
  classical
  constructor
  · rintro ⟨X, A, hA⟩
    let Y : Finset α := Finset.univ.filter (fun x => ∃ c : Fin r, (c, x) ∈ X)
    let copyOf : α → Fin r := fun x =>
      if hx : ∃ c : Fin r, (c, x) ∈ X then Classical.choose hx else ⟨0, hr⟩
    have copyOf_spec {x : α} (hx : x ∈ Y) : (copyOf x, x) ∈ X := by
      dsimp [copyOf]
      have hex : ∃ c : Fin r, (c, x) ∈ X := (Finset.mem_filter.mp hx).2
      rw [dite_eq_left hex]
      exact Classical.choose_spec hex
    let B : α → Finset (Fin n) := fun x => A (copyOf x, x)
    rcases hA with ⟨hdensity, hcard, htwo, hone⟩
    refine ⟨Y, B, ?_⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hsubset : X ⊆ Finset.univ.product Y := by
        intro p hp
        refine Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨p.1, hp⟩⟩
      have hcardX : X.card ≤ r * Y.card := by
        calc
          X.card ≤ (Finset.univ.product Y).card := Finset.card_le_card hsubset
          _ = r * Y.card := by simp
      have hden :
          (r : ℝ) * (δ * (Fintype.card α : ℝ)) ≤ (X.card : ℝ) := by
        simpa [Fintype.card_prod, Fintype.card_fin, mul_assoc, mul_left_comm, mul_comm]
          using hdensity
      have hbound : (X.card : ℝ) ≤ (r : ℝ) * (Y.card : ℝ) := by
        exact_mod_cast hcardX
      have hscaled := hden.trans hbound
      have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
      exact (mul_le_mul_iff_of_pos_left hrR).1 hscaled
    · intro x hx
      exact hcard (copyOf x, x) (copyOf_spec hx)
    · intro x hx y hy π₁ π₂ hedge
      have hxe := copyOf_spec hx
      have hye := copyOf_spec hy
      have hedge' : G.edge x y = some (.twoToTwo π₁ π₂) := by
        simpa [duplicateGame] using hedge
      obtain ⟨a, ha, b, hb, hab⟩ :=
        htwo (copyOf x, x) hxe (copyOf y, y) hye π₁ π₂ hedge'
      exact ⟨a, ha, b, hb, hab⟩
    · intro x hx y hy σ hedge a
      have hxe := copyOf_spec hx
      have hye := copyOf_spec hy
      have hedge' : G.edge x y = some (.oneToOne σ) := by
        simpa [duplicateGame] using hedge
      exact hone (copyOf x, x) hxe (copyOf y, y) hye σ hedge' a
  · rintro ⟨X, A, hA⟩
    let Z : Finset (Fin r × α) := Finset.univ.product X
    let B : Fin r × α → Finset (Fin n) := fun p => A p.2
    rcases hA with ⟨hdensity, hcard, htwo, hone⟩
    refine ⟨Z, B, ?_⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hscaled :
          (r : ℝ) * (δ * (Fintype.card α : ℝ)) ≤
            (r : ℝ) * (X.card : ℝ) :=
        mul_le_mul_of_nonneg_left hdensity (by positivity)
      simpa [Z, Fintype.card_prod, Fintype.card_fin, mul_assoc, mul_left_comm, mul_comm]
        using hscaled
    · intro p hp
      have hp' : p.2 ∈ X := (Finset.mem_product.mp hp).2
      exact hcard p.2 hp'
    · intro p hp q hq π₁ π₂ hedge
      have hp' : p.2 ∈ X := (Finset.mem_product.mp hp).2
      have hq' : q.2 ∈ X := (Finset.mem_product.mp hq).2
      have hedge' : G.edge p.2 q.2 = some (.twoToTwo π₁ π₂) := by
        simpa [duplicateGame] using hedge
      obtain ⟨a, ha, b, hb, hab⟩ := htwo p.2 hp' q.2 hq' π₁ π₂ hedge'
      exact ⟨a, ha, b, hb, hab⟩
    · intro p hp q hq σ hedge a
      have hp' : p.2 ∈ X := (Finset.mem_product.mp hp).2
      have hq' : q.2 ∈ X := (Finset.mem_product.mp hq).2
      have hedge' : G.edge p.2 q.2 = some (.oneToOne σ) := by
        simpa [duplicateGame] using hedge
      exact hone p.2 hp' q.2 hq' σ hedge' a

end
end TransitiveGame
end UniqueGames.KMS
