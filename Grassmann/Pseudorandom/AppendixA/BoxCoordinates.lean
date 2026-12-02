import Mathlib.LinearAlgebra.Dimension.Finrank
import Grassmann.Pseudorandom.AppendixA.ProjectionCoordinates
import Grassmann.Pseudorandom.AppendixA.MixedComplement

/-!
# Restricting product submodules to a coordinate box

The proof of Lemma A.3 (Appendix A) of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph
have near-perfect expansion* (ECCC TR18-006), which gives the basis of `W ⊆ P ⊕ Q` used in §5.4
for the families `A₈, …, A₁₁` of the basis (19), repeatedly replaces a product submodule
`C ≤ A × B` by its intersection with a smaller box `A₀ × B₀` (`A₀ ≤ A`, `B₀ ≤ B`). This file
defines that restriction both as a submodule of `A × B` (`productBoxRestriction`) and as a
submodule of `A₀ × B₀` (`productBoxCoordinates`), gives the linear equivalence between the two,
and shows that projection ranges, pure-coordinate parts and disjointness from the coordinate
axes correspond under it.
-/

noncomputable section

namespace Grassmann.Pseudorandom

universe u v w

variable {R : Type u} {A : Type v} {B : Type w}
variable [DivisionRing R] [AddCommGroup A] [AddCommGroup B]
variable [Module R A] [Module R B]

/-- The restriction of `C ≤ A × B` to the box `A₀ × B₀`, as a submodule of `A₀ × B₀`: the pairs
`(a, b)` with `a ∈ A₀`, `b ∈ B₀` and `(a, b) ∈ C`. -/
def productBoxCoordinates (C : Submodule R (A × B)) (A₀ : Submodule R A)
    (B₀ : Submodule R B) : Submodule R (A₀ × B₀) where
  carrier := {x | ((x.1 : A), (x.2 : B)) ∈ C}
  zero_mem' := by
    change (((0 : A₀) : A), ((0 : B₀) : B)) ∈ C
    change ((0 : A), (0 : B)) ∈ C
    exact C.zero_mem
  add_mem' hx hy := by
    change (((_ : A₀) : A), ((_ : B₀) : B)) ∈ C
    simpa using C.add_mem hx hy
  smul_mem' c x hx := by
    change (((_ : A₀) : A), ((_ : B₀) : B)) ∈ C
    simpa using C.smul_mem c hx

/-- The inclusion `A₀ × B₀ → A × B`. -/
def productBoxCoordinateLift (A₀ : Submodule R A) (B₀ : Submodule R B) :
    A₀ × B₀ →ₗ[R] A × B :=
  (A₀.subtype.comp (LinearMap.fst R A₀ B₀)).prod
    (B₀.subtype.comp (LinearMap.snd R A₀ B₀))

@[simp] theorem productBoxCoordinateLift_apply
    (A₀ : Submodule R A) (B₀ : Submodule R B) (x : A₀ × B₀) :
    productBoxCoordinateLift A₀ B₀ x = ((x.1 : A), (x.2 : B)) :=
  rfl

/-- The restriction `C ⊓ (A₀ × B₀)` of `C` to the box `A₀ × B₀`, as a submodule of `A × B`. -/
def productBoxRestriction (C : Submodule R (A × B)) (A₀ : Submodule R A)
    (B₀ : Submodule R B) : Submodule R (A × B) :=
  C ⊓ A₀.prod B₀

@[simp] theorem mem_productBoxRestriction_iff
    (C : Submodule R (A × B)) (A₀ : Submodule R A) (B₀ : Submodule R B)
    (x : A × B) :
    x ∈ productBoxRestriction C A₀ B₀ ↔ x ∈ C ∧ x.1 ∈ A₀ ∧ x.2 ∈ B₀ := by
  rfl

/--
Taking the box to be the two projection ranges of `C` gives `productProjectionCoordinates C`.
-/
@[simp] theorem productBoxCoordinates_projectionRanges_eq (C : Submodule R (A × B)) :
    productBoxCoordinates C (productFstRange C) (productSndRange C) =
      productProjectionCoordinates C := by
  rfl

/--
Restricting a product submodule to its own projection-range box does not change
the ambient submodule.
-/
@[simp] theorem productBoxRestriction_projectionRanges_eq (C : Submodule R (A × B)) :
    productBoxRestriction C (productFstRange C) (productSndRange C) = C := by
  ext x
  constructor
  · intro hx
    exact hx.1
  · intro hx
    exact ⟨hx, (mem_productFstRange_iff C x.1).2 ⟨x.2, hx⟩,
      (mem_productSndRange_iff C x.2).2 ⟨x.1, hx⟩⟩

/--
Two successive box restrictions are the same as one restriction to the intersection of the boxes.
-/
theorem productBoxRestriction_productBoxRestriction_eq_inf
    (C : Submodule R (A × B)) (A₀ A₁ : Submodule R A) (B₀ B₁ : Submodule R B) :
    productBoxRestriction (productBoxRestriction C A₀ B₀) A₁ B₁ =
      productBoxRestriction C (A₀ ⊓ A₁) (B₀ ⊓ B₁) := by
  ext x
  rw [mem_productBoxRestriction_iff, mem_productBoxRestriction_iff,
    mem_productBoxRestriction_iff]
  constructor
  · rintro ⟨⟨hxC, hxA₀, hxB₀⟩, hxA₁, hxB₁⟩
    exact ⟨hxC, ⟨hxA₀, hxA₁⟩, ⟨hxB₀, hxB₁⟩⟩
  · rintro ⟨hxC, ⟨hxA₀, hxA₁⟩, ⟨hxB₀, hxB₁⟩⟩
    exact ⟨⟨hxC, hxA₀, hxB₀⟩, hxA₁, hxB₁⟩

/--
If the second box is contained in the first, restricting first to the larger box and then to the
smaller box is just the smaller restriction.
-/
theorem productBoxRestriction_productBoxRestriction_eq_of_le
    {C : Submodule R (A × B)} {A₀ A₁ : Submodule R A} {B₀ B₁ : Submodule R B}
    (hA : A₁ ≤ A₀) (hB : B₁ ≤ B₀) :
    productBoxRestriction (productBoxRestriction C A₀ B₀) A₁ B₁ =
      productBoxRestriction C A₁ B₁ := by
  rw [productBoxRestriction_productBoxRestriction_eq_inf]
  congr 2
  · exact inf_eq_right.mpr hA
  · exact inf_eq_right.mpr hB

/-- The inclusion `A₀ × B₀ → A × B` maps `productBoxCoordinates` onto `productBoxRestriction`. -/
theorem map_productBoxCoordinates_eq (C : Submodule R (A × B))
    (A₀ : Submodule R A) (B₀ : Submodule R B) :
    (productBoxCoordinates C A₀ B₀).map (productBoxCoordinateLift A₀ B₀) =
      productBoxRestriction C A₀ B₀ := by
  ext x
  constructor
  · rintro ⟨coord, hcoord, rfl⟩
    exact ⟨hcoord, coord.1.2, coord.2.2⟩
  · rintro ⟨hxC, hxA, hxB⟩
    let coord : A₀ × B₀ := (⟨x.1, hxA⟩, ⟨x.2, hxB⟩)
    refine ⟨coord, ?_, ?_⟩
    · exact hxC
    · rfl

/-- The inclusion `A₀ × B₀ → A × B`, as a map from `productBoxCoordinates` to
`productBoxRestriction`. -/
def productBoxCoordinatesToRestriction (C : Submodule R (A × B))
    (A₀ : Submodule R A) (B₀ : Submodule R B) :
    productBoxCoordinates C A₀ B₀ →ₗ[R] productBoxRestriction C A₀ B₀ :=
  ((productBoxCoordinateLift A₀ B₀).comp (productBoxCoordinates C A₀ B₀).subtype).codRestrict
    (productBoxRestriction C A₀ B₀) fun x => by
      change (((x.1.1 : A₀) : A), ((x.1.2 : B₀) : B)) ∈ productBoxRestriction C A₀ B₀
      exact ⟨x.2, x.1.1.2, x.1.2.2⟩

@[simp] theorem productBoxCoordinatesToRestriction_apply
    (C : Submodule R (A × B)) (A₀ : Submodule R A) (B₀ : Submodule R B)
    (x : productBoxCoordinates C A₀ B₀) :
    ((productBoxCoordinatesToRestriction C A₀ B₀ x : productBoxRestriction C A₀ B₀) :
        A × B) =
      ((x.1.1 : A), (x.1.2 : B)) :=
  rfl

/--
The box restriction in box coordinates is linearly equivalent to the box restriction in `A × B`.
-/
def productBoxCoordinatesEquivRestriction (C : Submodule R (A × B))
    (A₀ : Submodule R A) (B₀ : Submodule R B) :
    productBoxCoordinates C A₀ B₀ ≃ₗ[R] productBoxRestriction C A₀ B₀ :=
  LinearEquiv.ofBijective (productBoxCoordinatesToRestriction C A₀ B₀) ⟨by
    intro x y hxy
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      exact congrArg Prod.fst (congrArg Subtype.val hxy)
    · apply Subtype.ext
      exact congrArg Prod.snd (congrArg Subtype.val hxy),
  by
    intro x
    let coord : A₀ × B₀ := (⟨x.1.1, x.2.2.1⟩, ⟨x.1.2, x.2.2.2⟩)
    have hcoord : coord ∈ productBoxCoordinates C A₀ B₀ := by
      change (x.1.1, x.1.2) ∈ C
      exact x.2.1
    refine ⟨⟨coord, hcoord⟩, ?_⟩
    apply Subtype.ext
    rfl⟩

@[simp] theorem productBoxCoordinatesEquivRestriction_apply
    (C : Submodule R (A × B)) (A₀ : Submodule R A) (B₀ : Submodule R B)
    (x : productBoxCoordinates C A₀ B₀) :
    ((productBoxCoordinatesEquivRestriction C A₀ B₀ x : productBoxRestriction C A₀ B₀) :
        A × B) =
      ((x.1.1 : A), (x.1.2 : B)) :=
  rfl

/-- The two forms of the box restriction have the same finrank. -/
theorem finrank_productBoxCoordinates (C : Submodule R (A × B))
    (A₀ : Submodule R A) (B₀ : Submodule R B) :
    Module.finrank R (productBoxCoordinates C A₀ B₀) =
      Module.finrank R (productBoxRestriction C A₀ B₀) := by
  exact LinearEquiv.finrank_eq (productBoxCoordinatesEquivRestriction C A₀ B₀)

/--
The first projection range of `productBoxCoordinates C A₀ B₀`, included into `A`, is the first
projection range of `productBoxRestriction C A₀ B₀`.
-/
theorem map_productFstRange_productBoxCoordinates
    (C : Submodule R (A × B)) (A₀ : Submodule R A) (B₀ : Submodule R B) :
    (productFstRange (productBoxCoordinates C A₀ B₀)).map A₀.subtype =
      productFstRange (productBoxRestriction C A₀ B₀) := by
  ext a
  rw [mem_productFstRange_iff]
  constructor
  · rintro ⟨a₀, ha₀, ha⟩
    rcases (mem_productFstRange_iff (productBoxCoordinates C A₀ B₀) a₀).1 ha₀ with
      ⟨b₀, hb₀⟩
    rw [← ha]
    exact ⟨(b₀ : B), ⟨hb₀, a₀.2, b₀.2⟩⟩
  · rintro ⟨b, hb⟩
    rcases hb with ⟨hbC, haA, hbB⟩
    refine ⟨⟨a, haA⟩, ?_, rfl⟩
    exact (mem_productFstRange_iff (productBoxCoordinates C A₀ B₀) ⟨a, haA⟩).2
      ⟨⟨b, hbB⟩, hbC⟩

/--
The first projection of the box coordinates is onto `A₀` exactly when the box restriction projects
onto `A₀`.
-/
theorem productFstRange_productBoxCoordinates_eq_top_iff
    (C : Submodule R (A × B)) (A₀ : Submodule R A) (B₀ : Submodule R B) :
    productFstRange (productBoxCoordinates C A₀ B₀) = ⊤ ↔
      productFstRange (productBoxRestriction C A₀ B₀) = A₀ := by
  constructor
  · intro htop
    rw [← map_productFstRange_productBoxCoordinates, htop]
    ext a
    constructor
    · rintro ⟨a₀, _ha₀, ha⟩
      rw [← ha]
      exact a₀.2
    · intro ha
      exact ⟨⟨a, ha⟩, trivial, rfl⟩
  · intro hamb
    ext a₀
    constructor
    · intro _ha₀
      trivial
    · intro _ha₀
      have ha :
          (a₀ : A) ∈ productFstRange (productBoxRestriction C A₀ B₀) := by
        rw [hamb]
        exact a₀.2
      rcases (mem_productFstRange_iff (productBoxRestriction C A₀ B₀) (a₀ : A)).1 ha with
        ⟨b, hb⟩
      rw [mem_productBoxRestriction_iff] at hb
      rcases hb with ⟨hbC, _haA, hbB⟩
      exact (mem_productFstRange_iff (productBoxCoordinates C A₀ B₀) a₀).2
        ⟨⟨b, hbB⟩, hbC⟩

/--
The second projection range of `productBoxCoordinates C A₀ B₀`, included into `B`, is the second
projection range of `productBoxRestriction C A₀ B₀`.
-/
theorem map_productSndRange_productBoxCoordinates
    (C : Submodule R (A × B)) (A₀ : Submodule R A) (B₀ : Submodule R B) :
    (productSndRange (productBoxCoordinates C A₀ B₀)).map B₀.subtype =
      productSndRange (productBoxRestriction C A₀ B₀) := by
  ext b
  rw [mem_productSndRange_iff]
  constructor
  · rintro ⟨b₀, hb₀, hb⟩
    rcases (mem_productSndRange_iff (productBoxCoordinates C A₀ B₀) b₀).1 hb₀ with
      ⟨a₀, ha₀⟩
    rw [← hb]
    exact ⟨(a₀ : A), ⟨ha₀, a₀.2, b₀.2⟩⟩
  · rintro ⟨a, ha⟩
    rcases ha with ⟨haC, haA, hbB⟩
    refine ⟨⟨b, hbB⟩, ?_, rfl⟩
    exact (mem_productSndRange_iff (productBoxCoordinates C A₀ B₀) ⟨b, hbB⟩).2
      ⟨⟨a, haA⟩, haC⟩

/--
The second projection of the box coordinates is onto `B₀` exactly when the box restriction projects
onto `B₀`.
-/
theorem productSndRange_productBoxCoordinates_eq_top_iff
    (C : Submodule R (A × B)) (A₀ : Submodule R A) (B₀ : Submodule R B) :
    productSndRange (productBoxCoordinates C A₀ B₀) = ⊤ ↔
      productSndRange (productBoxRestriction C A₀ B₀) = B₀ := by
  constructor
  · intro htop
    rw [← map_productSndRange_productBoxCoordinates, htop]
    ext b
    constructor
    · rintro ⟨b₀, _hb₀, hb⟩
      rw [← hb]
      exact b₀.2
    · intro hb
      exact ⟨⟨b, hb⟩, trivial, rfl⟩
  · intro hamb
    ext b₀
    constructor
    · intro _hb₀
      trivial
    · intro _hb₀
      have hb :
          (b₀ : B) ∈ productSndRange (productBoxRestriction C A₀ B₀) := by
        rw [hamb]
        exact b₀.2
      rcases (mem_productSndRange_iff (productBoxRestriction C A₀ B₀) (b₀ : B)).1 hb with
        ⟨a, ha⟩
      rw [mem_productBoxRestriction_iff] at ha
      rcases ha with ⟨haC, haA, _hbB⟩
      exact (mem_productSndRange_iff (productBoxCoordinates C A₀ B₀) b₀).2
        ⟨⟨a, haA⟩, haC⟩

/--
The left pure-coordinate part of the box coordinates, included into `A`, is the left
pure-coordinate part of the box restriction.
-/
theorem map_productPureLeftCoord_productBoxCoordinates
    (C : Submodule R (A × B)) (A₀ : Submodule R A) (B₀ : Submodule R B) :
    (productPureLeftCoord (productBoxCoordinates C A₀ B₀)).map A₀.subtype =
      productPureLeftCoord (productBoxRestriction C A₀ B₀) := by
  ext a
  constructor
  · rintro ⟨a₀, ha₀, ha⟩
    rw [← ha]
    change ((a₀ : A), (0 : B)) ∈ productBoxRestriction C A₀ B₀
    rw [mem_productBoxRestriction_iff]
    change (a₀, (0 : B₀)) ∈ productBoxCoordinates C A₀ B₀ at ha₀
    exact ⟨ha₀, a₀.2, (0 : B₀).2⟩
  · intro ha
    change (a, 0) ∈ productBoxRestriction C A₀ B₀ at ha
    rw [mem_productBoxRestriction_iff] at ha
    rcases ha with ⟨haC, haA, _h0B⟩
    refine ⟨⟨a, haA⟩, ?_, rfl⟩
    change (⟨a, haA⟩, (0 : B₀)) ∈ productBoxCoordinates C A₀ B₀
    exact haC

/--
The left pure-coordinate part of the box coordinates is all of `A₀` exactly when the box
restriction contains `(a, 0)` for every `a ∈ A₀`.
-/
theorem productPureLeftCoord_productBoxCoordinates_eq_top_iff
    (C : Submodule R (A × B)) (A₀ : Submodule R A) (B₀ : Submodule R B) :
    productPureLeftCoord (productBoxCoordinates C A₀ B₀) = ⊤ ↔
      productPureLeftCoord (productBoxRestriction C A₀ B₀) = A₀ := by
  constructor
  · intro htop
    rw [← map_productPureLeftCoord_productBoxCoordinates, htop]
    ext a
    constructor
    · rintro ⟨a₀, _ha₀, ha⟩
      rw [← ha]
      exact a₀.2
    · intro ha
      exact ⟨⟨a, ha⟩, trivial, rfl⟩
  · intro hamb
    ext a₀
    constructor
    · intro _ha₀
      trivial
    · intro _ha₀
      have ha :
          (a₀ : A) ∈ productPureLeftCoord (productBoxRestriction C A₀ B₀) := by
        rw [hamb]
        exact a₀.2
      change ((a₀ : A), (0 : B)) ∈ productBoxRestriction C A₀ B₀ at ha
      rw [mem_productBoxRestriction_iff] at ha
      exact ha.1

/--
The right pure-coordinate part of the box coordinates, included into `B`, is the right
pure-coordinate part of the box restriction.
-/
theorem map_productPureRightCoord_productBoxCoordinates
    (C : Submodule R (A × B)) (A₀ : Submodule R A) (B₀ : Submodule R B) :
    (productPureRightCoord (productBoxCoordinates C A₀ B₀)).map B₀.subtype =
      productPureRightCoord (productBoxRestriction C A₀ B₀) := by
  ext b
  constructor
  · rintro ⟨b₀, hb₀, hb⟩
    rw [← hb]
    change ((0 : A), (b₀ : B)) ∈ productBoxRestriction C A₀ B₀
    rw [mem_productBoxRestriction_iff]
    change ((0 : A₀), b₀) ∈ productBoxCoordinates C A₀ B₀ at hb₀
    exact ⟨hb₀, (0 : A₀).2, b₀.2⟩
  · intro hb
    change (0, b) ∈ productBoxRestriction C A₀ B₀ at hb
    rw [mem_productBoxRestriction_iff] at hb
    rcases hb with ⟨hbC, _h0A, hbB⟩
    refine ⟨⟨b, hbB⟩, ?_, rfl⟩
    change ((0 : A₀), ⟨b, hbB⟩) ∈ productBoxCoordinates C A₀ B₀
    exact hbC

/--
The right pure-coordinate part of the box coordinates is all of `B₀` exactly when the box
restriction contains `(0, b)` for every `b ∈ B₀`.
-/
theorem productPureRightCoord_productBoxCoordinates_eq_top_iff
    (C : Submodule R (A × B)) (A₀ : Submodule R A) (B₀ : Submodule R B) :
    productPureRightCoord (productBoxCoordinates C A₀ B₀) = ⊤ ↔
      productPureRightCoord (productBoxRestriction C A₀ B₀) = B₀ := by
  constructor
  · intro htop
    rw [← map_productPureRightCoord_productBoxCoordinates, htop]
    ext b
    constructor
    · rintro ⟨b₀, _hb₀, hb⟩
      rw [← hb]
      exact b₀.2
    · intro hb
      exact ⟨⟨b, hb⟩, trivial, rfl⟩
  · intro hamb
    ext b₀
    constructor
    · intro _hb₀
      trivial
    · intro _hb₀
      have hb :
          (b₀ : B) ∈ productPureRightCoord (productBoxRestriction C A₀ B₀) := by
        rw [hamb]
        exact b₀.2
      change ((0 : A), (b₀ : B)) ∈ productBoxRestriction C A₀ B₀ at hb
      rw [mem_productBoxRestriction_iff] at hb
      exact hb.1

/--
The box coordinates meet the axis `0 × B₀` trivially exactly when the box restriction meets the
axis `0 × B` trivially.
-/
theorem disjoint_productBoxCoordinates_range_inr_iff
    (C : Submodule R (A × B)) (A₀ : Submodule R A) (B₀ : Submodule R B) :
    Disjoint (productBoxCoordinates C A₀ B₀)
        (LinearMap.range (LinearMap.inr R A₀ B₀)) ↔
      Disjoint (productBoxRestriction C A₀ B₀)
        (LinearMap.range (LinearMap.inr R A B)) := by
  constructor
  · intro hbox
    rw [Submodule.disjoint_def] at hbox ⊢
    intro x hxRest hxInr
    rcases hxInr with ⟨b, rfl⟩
    rw [mem_productBoxRestriction_iff] at hxRest
    rcases hxRest with ⟨hxC, _hA, hbB⟩
    let b₀ : B₀ := ⟨b, hbB⟩
    have hboxMem : (0, b₀) ∈ productBoxCoordinates C A₀ B₀ := by
      change ((0 : A), (b₀ : B)) ∈ C
      simpa using hxC
    have hboxAxis : (0, b₀) ∈ LinearMap.range (LinearMap.inr R A₀ B₀) :=
      ⟨b₀, rfl⟩
    have hzero := hbox (0, b₀) hboxMem hboxAxis
    have hb0 : b = 0 := congrArg Subtype.val (congrArg Prod.snd hzero)
    ext <;> simp [hb0]
  · intro hrest
    rw [Submodule.disjoint_def] at hrest ⊢
    intro x hxBox hxInr
    rcases hxInr with ⟨b₀, rfl⟩
    have hxRest :
        ((0 : A), (b₀ : B)) ∈ productBoxRestriction C A₀ B₀ := by
      rw [mem_productBoxRestriction_iff]
      exact ⟨hxBox, (0 : A₀).2, b₀.2⟩
    have hxAxis : ((0 : A), (b₀ : B)) ∈ LinearMap.range (LinearMap.inr R A B) :=
      ⟨(b₀ : B), rfl⟩
    have hzero := hrest ((0 : A), (b₀ : B)) hxRest hxAxis
    have hb0 : (b₀ : B) = 0 := congrArg Prod.snd hzero
    ext <;> simp [hb0]

/--
If `C` meets the axis `0 × B` trivially, so do its box coordinates (in `A₀ × B₀`).
-/
theorem disjoint_productBoxCoordinates_range_inr_of_disjoint
    {C : Submodule R (A × B)} {A₀ : Submodule R A} {B₀ : Submodule R B}
    (hC : Disjoint C (LinearMap.range (LinearMap.inr R A B))) :
    Disjoint (productBoxCoordinates C A₀ B₀)
      (LinearMap.range (LinearMap.inr R A₀ B₀)) := by
  rw [Submodule.disjoint_def] at hC ⊢
  intro x hxC hxInr
  rcases hxInr with ⟨b, rfl⟩
  have hambC : ((0 : A), (b : B)) ∈ C := hxC
  have hambAxis : ((0 : A), (b : B)) ∈ LinearMap.range (LinearMap.inr R A B) :=
    ⟨(b : B), rfl⟩
  have hzero := hC ((0 : A), (b : B)) hambC hambAxis
  have hb0 : (b : B) = 0 := congrArg Prod.snd hzero
  ext <;> simp [hb0]

/--
The box coordinates meet the axis `A₀ × 0` trivially exactly when the box restriction meets the
axis `A × 0` trivially.
-/
theorem disjoint_productBoxCoordinates_range_inl_iff
    (C : Submodule R (A × B)) (A₀ : Submodule R A) (B₀ : Submodule R B) :
    Disjoint (productBoxCoordinates C A₀ B₀)
        (LinearMap.range (LinearMap.inl R A₀ B₀)) ↔
      Disjoint (productBoxRestriction C A₀ B₀)
        (LinearMap.range (LinearMap.inl R A B)) := by
  constructor
  · intro hbox
    rw [Submodule.disjoint_def] at hbox ⊢
    intro x hxRest hxInl
    rcases hxInl with ⟨a, rfl⟩
    rw [mem_productBoxRestriction_iff] at hxRest
    rcases hxRest with ⟨hxC, haA, _hB⟩
    let a₀ : A₀ := ⟨a, haA⟩
    have hboxMem : (a₀, 0) ∈ productBoxCoordinates C A₀ B₀ := by
      change ((a₀ : A), (0 : B)) ∈ C
      simpa using hxC
    have hboxAxis : (a₀, 0) ∈ LinearMap.range (LinearMap.inl R A₀ B₀) :=
      ⟨a₀, rfl⟩
    have hzero := hbox (a₀, 0) hboxMem hboxAxis
    have ha0 : a = 0 := congrArg Subtype.val (congrArg Prod.fst hzero)
    ext <;> simp [ha0]
  · intro hrest
    rw [Submodule.disjoint_def] at hrest ⊢
    intro x hxBox hxInl
    rcases hxInl with ⟨a₀, rfl⟩
    have hxRest :
        ((a₀ : A), (0 : B)) ∈ productBoxRestriction C A₀ B₀ := by
      rw [mem_productBoxRestriction_iff]
      exact ⟨hxBox, a₀.2, (0 : B₀).2⟩
    have hxAxis : ((a₀ : A), (0 : B)) ∈ LinearMap.range (LinearMap.inl R A B) :=
      ⟨(a₀ : A), rfl⟩
    have hzero := hrest ((a₀ : A), (0 : B)) hxRest hxAxis
    have ha0 : (a₀ : A) = 0 := congrArg Prod.fst hzero
    ext <;> simp [ha0]

/--
If `C` meets the axis `A × 0` trivially, so do its box coordinates (in `A₀ × B₀`).
-/
theorem disjoint_productBoxCoordinates_range_inl_of_disjoint
    {C : Submodule R (A × B)} {A₀ : Submodule R A} {B₀ : Submodule R B}
    (hC : Disjoint C (LinearMap.range (LinearMap.inl R A B))) :
    Disjoint (productBoxCoordinates C A₀ B₀)
      (LinearMap.range (LinearMap.inl R A₀ B₀)) := by
  rw [Submodule.disjoint_def] at hC ⊢
  intro x hxC hxInl
  rcases hxInl with ⟨a, rfl⟩
  have hambC : ((a : A), (0 : B)) ∈ C := hxC
  have hambAxis : ((a : A), (0 : B)) ∈ LinearMap.range (LinearMap.inl R A B) :=
    ⟨(a : A), rfl⟩
  have hzero := hC ((a : A), (0 : B)) hambC hambAxis
  have ha0 : (a : A) = 0 := congrArg Prod.fst hzero
  ext <;> simp [ha0]

end Grassmann.Pseudorandom
