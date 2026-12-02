import Grassmann.Pseudorandom.AppendixA.GraphNormalForm

/-!
# Restricting a product submodule to its projection coordinates

The proof of Lemma A.3 in Appendix A of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph
have near-perfect expansion* (ECCC TR18-006) first discards unused ambient coordinates and works
inside the two projection spaces `W_P` and `W_Q` (the projections of `W ⊆ P ⊕ Q` onto `P` and
`Q`).  This file formalizes that reduction: any product submodule `C ≤ A × B` is linearly
equivalent to a submodule of `productFstRange C × productSndRange C`, in those restricted
coordinates both projections are onto, and disjointness from either coordinate axis is unchanged.
-/

noncomputable section

namespace Grassmann.Pseudorandom

universe u v w

variable {R : Type u} {A : Type v} {B : Type w}
variable [Ring R] [AddCommGroup A] [AddCommGroup B]
variable [Module R A] [Module R B]

/--
The submodule `C ≤ A × B` viewed inside `productFstRange C × productSndRange C`: the pairs
`(a, b)` of the two projection ranges with `(a, b) ∈ C`.
-/
def productProjectionCoordinates (C : Submodule R (A × B)) :
    Submodule R (productFstRange C × productSndRange C) where
  carrier := {x | ((x.1 : A), (x.2 : B)) ∈ C}
  zero_mem' := by
    change (((0 : productFstRange C) : A), ((0 : productSndRange C) : B)) ∈ C
    change ((0 : A), (0 : B)) ∈ C
    exact C.zero_mem
  add_mem' hx hy := by
    change (((_ : productFstRange C) : A), ((_ : productSndRange C) : B)) ∈ C
    simpa using C.add_mem hx hy
  smul_mem' c x hx := by
    change (((_ : productFstRange C) : A), ((_ : productSndRange C) : B)) ∈ C
    simpa using C.smul_mem c hx

/-- The inclusion `productFstRange C × productSndRange C → A × B`. -/
def productProjectionCoordinateLift (C : Submodule R (A × B)) :
    productFstRange C × productSndRange C →ₗ[R] A × B :=
  ((productFstRange C).subtype.comp
      (LinearMap.fst R (productFstRange C) (productSndRange C))).prod
    ((productSndRange C).subtype.comp
      (LinearMap.snd R (productFstRange C) (productSndRange C)))

@[simp] theorem productProjectionCoordinateLift_apply (C : Submodule R (A × B))
    (x : productFstRange C × productSndRange C) :
    productProjectionCoordinateLift C x = ((x.1 : A), (x.2 : B)) :=
  rfl

/-- The restricted-coordinate submodule maps onto the original product submodule. -/
theorem map_productProjectionCoordinates_eq (C : Submodule R (A × B)) :
    (productProjectionCoordinates C).map (productProjectionCoordinateLift C) = C := by
  ext x
  constructor
  · rintro ⟨coord, hcoord, rfl⟩
    exact hcoord
  · intro hx
    let coord : productFstRange C × productSndRange C :=
      (⟨x.1, (mem_productFstRange_iff C x.1).mpr ⟨x.2, hx⟩⟩,
        ⟨x.2, (mem_productSndRange_iff C x.2).mpr ⟨x.1, hx⟩⟩)
    refine ⟨coord, ?_, ?_⟩
    · exact hx
    · rfl

/-- The inclusion into `A × B`, as a linear map from `productProjectionCoordinates C` to `C`. -/
def productProjectionCoordinatesToSubmodule (C : Submodule R (A × B)) :
    productProjectionCoordinates C →ₗ[R] C :=
  ((productProjectionCoordinateLift C).comp (productProjectionCoordinates C).subtype).codRestrict C
    fun x => x.2

@[simp] theorem productProjectionCoordinatesToSubmodule_apply
    (C : Submodule R (A × B)) (x : productProjectionCoordinates C) :
    ((productProjectionCoordinatesToSubmodule C x : C) : A × B) =
      ((x.1.1 : A), (x.1.2 : B)) :=
  rfl

/--
The inclusion `productProjectionCoordinates C → C` is a linear equivalence.
-/
def productProjectionCoordinatesEquivSubmodule (C : Submodule R (A × B)) :
    productProjectionCoordinates C ≃ₗ[R] C :=
  LinearEquiv.ofBijective (productProjectionCoordinatesToSubmodule C) ⟨by
    intro x y hxy
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      exact congrArg Prod.fst (congrArg Subtype.val hxy)
    · apply Subtype.ext
      exact congrArg Prod.snd (congrArg Subtype.val hxy),
  by
    intro x
    let coord : productFstRange C × productSndRange C :=
      (productFstToRange C x, productSndToRange C x)
    have hcoord : coord ∈ productProjectionCoordinates C := by
      change ((productFstToRange C x : A), (productSndToRange C x : B)) ∈ C
      simp
    refine ⟨⟨coord, hcoord⟩, ?_⟩
    apply Subtype.ext
    rfl⟩

@[simp] theorem productProjectionCoordinatesEquivSubmodule_apply
    (C : Submodule R (A × B)) (x : productProjectionCoordinates C) :
    ((productProjectionCoordinatesEquivSubmodule C x : C) : A × B) =
      ((x.1.1 : A), (x.1.2 : B)) :=
  rfl

/--
After restricting to projection coordinates, the first projection is onto its
whole ambient coordinate space.
-/
theorem productFstRange_productProjectionCoordinates_eq_top (C : Submodule R (A × B)) :
    productFstRange (productProjectionCoordinates C) = ⊤ := by
  ext a
  constructor
  · intro _ha
    trivial
  · intro _ha
    rcases a.2 with ⟨x, hx⟩
    rw [mem_productFstRange_iff]
    refine ⟨productSndToRange C x, ?_⟩
    change ((a : A), (productSndToRange C x : B)) ∈ C
    rw [← hx]
    exact x.2

/--
After restricting to projection coordinates, the second projection is onto its
whole ambient coordinate space.
-/
theorem productSndRange_productProjectionCoordinates_eq_top (C : Submodule R (A × B)) :
    productSndRange (productProjectionCoordinates C) = ⊤ := by
  ext b
  constructor
  · intro _hb
    trivial
  · intro _hb
    rcases b.2 with ⟨x, hx⟩
    rw [mem_productSndRange_iff]
    refine ⟨productFstToRange C x, ?_⟩
    change ((productFstToRange C x : A), (b : B)) ∈ C
    rw [← hx]
    exact x.2

/--
The projection-coordinate form of `C` meets the axis `0 × productSndRange C` trivially exactly when
`C` meets `0 × B` trivially.
-/
theorem disjoint_productProjectionCoordinates_range_inr_iff (C : Submodule R (A × B)) :
    Disjoint (productProjectionCoordinates C)
        (LinearMap.range
          (LinearMap.inr R (productFstRange C) (productSndRange C))) ↔
      Disjoint C (LinearMap.range (LinearMap.inr R A B)) := by
  constructor
  · intro hcoord
    rw [Submodule.disjoint_def] at hcoord ⊢
    intro x hxC hxInr
    rcases hxInr with ⟨b, rfl⟩
    have hbRange : b ∈ productSndRange C :=
      (mem_productSndRange_iff C b).mpr ⟨0, hxC⟩
    let coord : productFstRange C × productSndRange C := (0, ⟨b, hbRange⟩)
    have hcoordMem : coord ∈ productProjectionCoordinates C := by
      change ((0 : A), b) ∈ C
      exact hxC
    have hcoordInr :
        coord ∈
          LinearMap.range
            (LinearMap.inr R (productFstRange C) (productSndRange C)) :=
      ⟨⟨b, hbRange⟩, rfl⟩
    have hzero := hcoord coord hcoordMem hcoordInr
    have hb0 : b = 0 := congrArg Subtype.val (congrArg Prod.snd hzero)
    ext <;> simp [hb0]
  · intro horig
    rw [Submodule.disjoint_def] at horig ⊢
    intro coord hcoordMem hcoordInr
    rcases hcoordInr with ⟨b, hb⟩
    have hambientInr :
        ((coord.1 : A), (coord.2 : B)) ∈ LinearMap.range (LinearMap.inr R A B) := by
      rw [← hb]
      exact ⟨(b : B), rfl⟩
    have hzero := horig ((coord.1 : A), (coord.2 : B)) hcoordMem hambientInr
    apply Prod.ext
    · apply Subtype.ext
      exact congrArg Prod.fst hzero
    · apply Subtype.ext
      exact congrArg Prod.snd hzero

/--
The projection-coordinate form of `C` meets the axis `productFstRange C × 0` trivially exactly when
`C` meets `A × 0` trivially.
-/
theorem disjoint_productProjectionCoordinates_range_inl_iff (C : Submodule R (A × B)) :
    Disjoint (productProjectionCoordinates C)
        (LinearMap.range
          (LinearMap.inl R (productFstRange C) (productSndRange C))) ↔
      Disjoint C (LinearMap.range (LinearMap.inl R A B)) := by
  constructor
  · intro hcoord
    rw [Submodule.disjoint_def] at hcoord ⊢
    intro x hxC hxInl
    rcases hxInl with ⟨a, rfl⟩
    have haRange : a ∈ productFstRange C :=
      (mem_productFstRange_iff C a).mpr ⟨0, hxC⟩
    let coord : productFstRange C × productSndRange C := (⟨a, haRange⟩, 0)
    have hcoordMem : coord ∈ productProjectionCoordinates C := by
      change (a, (0 : B)) ∈ C
      exact hxC
    have hcoordInl :
        coord ∈
          LinearMap.range
            (LinearMap.inl R (productFstRange C) (productSndRange C)) :=
      ⟨⟨a, haRange⟩, rfl⟩
    have hzero := hcoord coord hcoordMem hcoordInl
    have ha0 : a = 0 := congrArg Subtype.val (congrArg Prod.fst hzero)
    ext <;> simp [ha0]
  · intro horig
    rw [Submodule.disjoint_def] at horig ⊢
    intro coord hcoordMem hcoordInl
    rcases hcoordInl with ⟨a, ha⟩
    have hambientInl :
        ((coord.1 : A), (coord.2 : B)) ∈ LinearMap.range (LinearMap.inl R A B) := by
      rw [← ha]
      exact ⟨(a : A), rfl⟩
    have hzero := horig ((coord.1 : A), (coord.2 : B)) hcoordMem hambientInl
    apply Prod.ext
    · apply Subtype.ext
      exact congrArg Prod.fst hzero
    · apply Subtype.ext
      exact congrArg Prod.snd hzero

end Grassmann.Pseudorandom
