import Grassmann.Pseudorandom.AppendixA.ProjectionCoordinates
import Grassmann.Pseudorandom.AppendixA.BoxCoordinates
import Grassmann.Pseudorandom.AppendixA.MixedComplement

/-!
# Transporting product submodules across coordinate equivalences

The proof of Lemma A.3 in Appendix A of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph
have near-perfect expansion* (ECCC TR18-006), repeatedly changes matched bases in two coordinate
spaces. This file shows that the image of a product submodule `C ≤ A × B` under `eA × eB`, for
linear equivalences `eA : A ≃ A'` and `eB : B ≃ B'`, has the corresponding projection ranges, pure
coordinate parts, finrank, and disjointness from the coordinate axes `A × 0` (horizontal) and
`0 × B` (vertical); it also combines this with restriction to projection coordinates and to a box
`A₀ × B₀`.
-/

noncomputable section

namespace Grassmann.Pseudorandom

universe u v w x y

variable {K : Type u} {A : Type v} {B : Type w} {A' : Type x} {B' : Type y}
variable [DivisionRing K] [AddCommGroup A] [AddCommGroup B] [AddCommGroup A'] [AddCommGroup B']
variable [Module K A] [Module K B] [Module K A'] [Module K B']

/-- The image of `C ≤ A × B` under the product equivalence `eA × eB : A × B ≃ A' × B'`. -/
def productSubmoduleMap (eA : A ≃ₗ[K] A') (eB : B ≃ₗ[K] B')
    (C : Submodule K (A × B)) : Submodule K (A' × B') :=
  C.map
    ((LinearEquiv.prodCongr eA eB : (A × B) ≃ₗ[K] (A' × B')) :
      (A × B) →ₗ[K] (A' × B'))

@[simp] theorem mem_productSubmoduleMap_iff
    (eA : A ≃ₗ[K] A') (eB : B ≃ₗ[K] B')
    (C : Submodule K (A × B)) (x : A' × B') :
    x ∈ productSubmoduleMap eA eB C ↔ (eA.symm x.1, eB.symm x.2) ∈ C := by
  constructor
  · rintro ⟨y, hy, hyx⟩
    rw [← hyx]
    simpa using hy
  · intro hx
    refine ⟨(eA.symm x.1, eB.symm x.2), hx, ?_⟩
    ext <;> simp

/--
The product coordinate transport restricts to a linear equivalence from the
original submodule to the transported submodule.
-/
def productSubmoduleMapEquiv (eA : A ≃ₗ[K] A') (eB : B ≃ₗ[K] B')
    (C : Submodule K (A × B)) : C ≃ₗ[K] productSubmoduleMap eA eB C :=
  (LinearEquiv.prodCongr eA eB).ofSubmodules C (productSubmoduleMap eA eB C) rfl

@[simp] theorem productSubmoduleMapEquiv_apply
    (eA : A ≃ₗ[K] A') (eB : B ≃ₗ[K] B')
    (C : Submodule K (A × B)) (x : C) :
    ((productSubmoduleMapEquiv eA eB C x : productSubmoduleMap eA eB C) : A' × B') =
      (eA x.1.1, eB x.1.2) := by
  rfl

@[simp] theorem productSubmoduleMapEquiv_symm_apply
    (eA : A ≃ₗ[K] A') (eB : B ≃ₗ[K] B')
    (C : Submodule K (A × B)) (x : productSubmoduleMap eA eB C) :
    (((productSubmoduleMapEquiv eA eB C).symm x : C) : A × B) =
      (eA.symm x.1.1, eB.symm x.1.2) := by
  rfl

/--
First projection ranges commute with product coordinate transport.
-/
theorem productFstRange_productSubmoduleMap
    (eA : A ≃ₗ[K] A') (eB : B ≃ₗ[K] B') (C : Submodule K (A × B)) :
    productFstRange (productSubmoduleMap eA eB C) =
      (productFstRange C).map (eA : A →ₗ[K] A') := by
  ext a'
  rw [mem_productFstRange_iff]
  constructor
  · rintro ⟨b', hb'⟩
    rw [mem_productSubmoduleMap_iff] at hb'
    refine ⟨eA.symm a', ?_, ?_⟩
    · exact (mem_productFstRange_iff C (eA.symm a')).2 ⟨eB.symm b', hb'⟩
    · simp
  · rintro ⟨a, ha, ha'⟩
    rcases (mem_productFstRange_iff C a).1 ha with ⟨b, hb⟩
    rw [← ha']
    refine ⟨eB b, ?_⟩
    rw [mem_productSubmoduleMap_iff]
    simp [hb]

/--
Second projection ranges commute with product coordinate transport.
-/
theorem productSndRange_productSubmoduleMap
    (eA : A ≃ₗ[K] A') (eB : B ≃ₗ[K] B') (C : Submodule K (A × B)) :
    productSndRange (productSubmoduleMap eA eB C) =
      (productSndRange C).map (eB : B →ₗ[K] B') := by
  ext b'
  rw [mem_productSndRange_iff]
  constructor
  · rintro ⟨a', ha'⟩
    rw [mem_productSubmoduleMap_iff] at ha'
    refine ⟨eB.symm b', ?_, ?_⟩
    · exact (mem_productSndRange_iff C (eB.symm b')).2 ⟨eA.symm a', ha'⟩
    · simp
  · rintro ⟨b, hb, hb'⟩
    rcases (mem_productSndRange_iff C b).1 hb with ⟨a, ha⟩
    rw [← hb']
    refine ⟨eA a, ?_⟩
    rw [mem_productSubmoduleMap_iff]
    simp [ha]

/--
Mapping a submodule across a linear equivalence gives the whole codomain exactly
when the original submodule was the whole domain.
-/
theorem map_linearEquiv_eq_top_iff
    (e : A ≃ₗ[K] A') (S : Submodule K A) :
    S.map (e : A →ₗ[K] A') = ⊤ ↔ S = ⊤ := by
  constructor
  · intro hmap
    ext a
    constructor
    · intro ha
      trivial
    · intro _ha
      have hmem : e a ∈ S.map (e : A →ₗ[K] A') := by
        rw [hmap]
        trivial
      rcases hmem with ⟨a0, ha0S, haeq⟩
      have ha0 : a0 = a := by
        apply e.injective
        exact haeq
      rw [← ha0]
      exact ha0S
  · intro hS
    ext a'
    constructor
    · intro _ha
      trivial
    · intro _ha
      refine ⟨e.symm a', ?_, ?_⟩
      · rw [hS]
        trivial
      · simp

/-- First projection surjectivity is preserved and reflected by product coordinate transport. -/
theorem productFstRange_productSubmoduleMap_eq_top_iff
    (eA : A ≃ₗ[K] A') (eB : B ≃ₗ[K] B') (C : Submodule K (A × B)) :
    productFstRange (productSubmoduleMap eA eB C) = ⊤ ↔
      productFstRange C = ⊤ := by
  rw [productFstRange_productSubmoduleMap]
  exact map_linearEquiv_eq_top_iff eA (productFstRange C)

/-- Second projection surjectivity is preserved and reflected by product coordinate transport. -/
theorem productSndRange_productSubmoduleMap_eq_top_iff
    (eA : A ≃ₗ[K] A') (eB : B ≃ₗ[K] B') (C : Submodule K (A × B)) :
    productSndRange (productSubmoduleMap eA eB C) = ⊤ ↔
      productSndRange C = ⊤ := by
  rw [productSndRange_productSubmoduleMap]
  exact map_linearEquiv_eq_top_iff eB (productSndRange C)

/-- Product coordinate transport preserves the finrank of the transported submodule. -/
theorem finrank_productSubmoduleMap
    (eA : A ≃ₗ[K] A') (eB : B ≃ₗ[K] B') (C : Submodule K (A × B)) :
    Module.finrank K (productSubmoduleMap eA eB C) = Module.finrank K C := by
  unfold productSubmoduleMap
  exact LinearEquiv.finrank_map_eq (LinearEquiv.prodCongr eA eB) C

/--
After restricting a product submodule to its projection coordinates and then
changing coordinates by equivalences, the first projection is onto.
-/
theorem productFstRange_productSubmoduleMap_projectionCoordinates_eq_top
    (C : Submodule K (A × B))
    (eFst : productFstRange C ≃ₗ[K] A') (eSnd : productSndRange C ≃ₗ[K] B') :
    productFstRange (productSubmoduleMap eFst eSnd (productProjectionCoordinates C)) = ⊤ := by
  rw [productFstRange_productSubmoduleMap_eq_top_iff]
  exact productFstRange_productProjectionCoordinates_eq_top C

/--
After restricting a product submodule to its projection coordinates and then
changing coordinates by equivalences, the second projection is onto.
-/
theorem productSndRange_productSubmoduleMap_projectionCoordinates_eq_top
    (C : Submodule K (A × B))
    (eFst : productFstRange C ≃ₗ[K] A') (eSnd : productSndRange C ≃ₗ[K] B') :
    productSndRange (productSubmoduleMap eFst eSnd (productProjectionCoordinates C)) = ⊤ := by
  rw [productSndRange_productSubmoduleMap_eq_top_iff]
  exact productSndRange_productProjectionCoordinates_eq_top C

/--
Restricting to projection coordinates and then changing coordinates preserves
the finrank of the original product submodule.
-/
theorem finrank_productSubmoduleMap_projectionCoordinates
    (C : Submodule K (A × B))
    (eFst : productFstRange C ≃ₗ[K] A') (eSnd : productSndRange C ≃ₗ[K] B') :
    Module.finrank K (productSubmoduleMap eFst eSnd (productProjectionCoordinates C)) =
      Module.finrank K C := by
  calc
    Module.finrank K (productSubmoduleMap eFst eSnd (productProjectionCoordinates C)) =
        Module.finrank K (productProjectionCoordinates C) := by
          exact finrank_productSubmoduleMap eFst eSnd (productProjectionCoordinates C)
    _ = Module.finrank K C := by
          exact LinearEquiv.finrank_eq (productProjectionCoordinatesEquivSubmodule C)

/--
After restricting to a box `A₀ × B₀` and changing coordinates by `eFst × eSnd`, the first
projection is onto exactly when the box restriction projects onto `A₀`.
-/
theorem productFstRange_productSubmoduleMap_boxCoordinates_eq_top_iff
    (C : Submodule K (A × B)) (A₀ : Submodule K A) (B₀ : Submodule K B)
    (eFst : A₀ ≃ₗ[K] A') (eSnd : B₀ ≃ₗ[K] B') :
    productFstRange (productSubmoduleMap eFst eSnd (productBoxCoordinates C A₀ B₀)) = ⊤ ↔
      productFstRange (productBoxRestriction C A₀ B₀) = A₀ := by
  rw [productFstRange_productSubmoduleMap_eq_top_iff,
    productFstRange_productBoxCoordinates_eq_top_iff]

/--
After restricting to a box `A₀ × B₀` and changing coordinates by `eFst × eSnd`, the second
projection is onto exactly when the box restriction projects onto `B₀`.
-/
theorem productSndRange_productSubmoduleMap_boxCoordinates_eq_top_iff
    (C : Submodule K (A × B)) (A₀ : Submodule K A) (B₀ : Submodule K B)
    (eFst : A₀ ≃ₗ[K] A') (eSnd : B₀ ≃ₗ[K] B') :
    productSndRange (productSubmoduleMap eFst eSnd (productBoxCoordinates C A₀ B₀)) = ⊤ ↔
      productSndRange (productBoxRestriction C A₀ B₀) = B₀ := by
  rw [productSndRange_productSubmoduleMap_eq_top_iff,
    productSndRange_productBoxCoordinates_eq_top_iff]

/--
Restricting to a box `A₀ × B₀` and then changing coordinates preserves the finrank of the box
restriction.
-/
theorem finrank_productSubmoduleMap_boxCoordinates
    (C : Submodule K (A × B)) (A₀ : Submodule K A) (B₀ : Submodule K B)
    (eFst : A₀ ≃ₗ[K] A') (eSnd : B₀ ≃ₗ[K] B') :
    Module.finrank K (productSubmoduleMap eFst eSnd (productBoxCoordinates C A₀ B₀)) =
      Module.finrank K (productBoxRestriction C A₀ B₀) := by
  calc
    Module.finrank K (productSubmoduleMap eFst eSnd (productBoxCoordinates C A₀ B₀)) =
        Module.finrank K (productBoxCoordinates C A₀ B₀) := by
          exact finrank_productSubmoduleMap eFst eSnd (productBoxCoordinates C A₀ B₀)
    _ = Module.finrank K (productBoxRestriction C A₀ B₀) := by
          exact finrank_productBoxCoordinates C A₀ B₀

/--
The transported restricted-coordinate submodule is linearly equivalent to the
original product submodule.
-/
def productSubmoduleMapProjectionCoordinatesEquivSubmodule
    (C : Submodule K (A × B))
    (eFst : productFstRange C ≃ₗ[K] A') (eSnd : productSndRange C ≃ₗ[K] B') :
    productSubmoduleMap eFst eSnd (productProjectionCoordinates C) ≃ₗ[K] C :=
  (productSubmoduleMapEquiv eFst eSnd (productProjectionCoordinates C)).symm.trans
    (productProjectionCoordinatesEquivSubmodule C)

@[simp] theorem productSubmoduleMapProjectionCoordinatesEquivSubmodule_apply
    (C : Submodule K (A × B))
    (eFst : productFstRange C ≃ₗ[K] A') (eSnd : productSndRange C ≃ₗ[K] B')
    (x : productSubmoduleMap eFst eSnd (productProjectionCoordinates C)) :
    ((productSubmoduleMapProjectionCoordinatesEquivSubmodule C eFst eSnd x : C) : A × B) =
      (((eFst.symm x.1.1 : productFstRange C) : A),
        (((eSnd.symm x.1.2 : productSndRange C) : B))) := by
  rfl

/--
The left pure-coordinate part commutes with product coordinate transport.
-/
theorem productPureLeftCoord_productSubmoduleMap
    (eA : A ≃ₗ[K] A') (eB : B ≃ₗ[K] B') (C : Submodule K (A × B)) :
    productPureLeftCoord (productSubmoduleMap eA eB C) =
      (productPureLeftCoord C).map (eA : A →ₗ[K] A') := by
  ext a'
  constructor
  · intro ha'
    change (a', 0) ∈ productSubmoduleMap eA eB C at ha'
    rw [mem_productSubmoduleMap_iff] at ha'
    refine ⟨eA.symm a', ?_, ?_⟩
    · change (eA.symm a', 0) ∈ C
      simpa using ha'
    · simp
  · rintro ⟨a, ha, ha'⟩
    change (a', 0) ∈ productSubmoduleMap eA eB C
    rw [← ha']
    rw [mem_productSubmoduleMap_iff]
    change (a, 0) ∈ C at ha
    simp [ha]

/-- Left pure-coordinate surjectivity is preserved and reflected by product coordinate transport. -/
theorem productPureLeftCoord_productSubmoduleMap_eq_top_iff
    (eA : A ≃ₗ[K] A') (eB : B ≃ₗ[K] B') (C : Submodule K (A × B)) :
    productPureLeftCoord (productSubmoduleMap eA eB C) = ⊤ ↔
      productPureLeftCoord C = ⊤ := by
  rw [productPureLeftCoord_productSubmoduleMap]
  exact map_linearEquiv_eq_top_iff eA (productPureLeftCoord C)

/--
The right pure-coordinate part commutes with product coordinate transport.
-/
theorem productPureRightCoord_productSubmoduleMap
    (eA : A ≃ₗ[K] A') (eB : B ≃ₗ[K] B') (C : Submodule K (A × B)) :
    productPureRightCoord (productSubmoduleMap eA eB C) =
      (productPureRightCoord C).map (eB : B →ₗ[K] B') := by
  ext b'
  constructor
  · intro hb'
    change (0, b') ∈ productSubmoduleMap eA eB C at hb'
    rw [mem_productSubmoduleMap_iff] at hb'
    refine ⟨eB.symm b', ?_, ?_⟩
    · change (0, eB.symm b') ∈ C
      simpa using hb'
    · simp
  · rintro ⟨b, hb, hb'⟩
    change (0, b') ∈ productSubmoduleMap eA eB C
    rw [← hb']
    rw [mem_productSubmoduleMap_iff]
    change (0, b) ∈ C at hb
    simp [hb]

/-- Right pure-coordinate surjectivity is preserved and reflected by product coordinate transport. -/
theorem productPureRightCoord_productSubmoduleMap_eq_top_iff
    (eA : A ≃ₗ[K] A') (eB : B ≃ₗ[K] B') (C : Submodule K (A × B)) :
    productPureRightCoord (productSubmoduleMap eA eB C) = ⊤ ↔
      productPureRightCoord C = ⊤ := by
  rw [productPureRightCoord_productSubmoduleMap]
  exact map_linearEquiv_eq_top_iff eB (productPureRightCoord C)

/--
After restricting to a box `A₀ × B₀` and changing coordinates, the left pure-coordinate part is
all of `A'` exactly when the box restriction contains `(a, 0)` for every `a ∈ A₀`.
-/
theorem productPureLeftCoord_productSubmoduleMap_boxCoordinates_eq_top_iff
    (C : Submodule K (A × B)) (A₀ : Submodule K A) (B₀ : Submodule K B)
    (eFst : A₀ ≃ₗ[K] A') (eSnd : B₀ ≃ₗ[K] B') :
    productPureLeftCoord (productSubmoduleMap eFst eSnd (productBoxCoordinates C A₀ B₀)) =
        ⊤ ↔
      productPureLeftCoord (productBoxRestriction C A₀ B₀) = A₀ := by
  rw [productPureLeftCoord_productSubmoduleMap_eq_top_iff,
    productPureLeftCoord_productBoxCoordinates_eq_top_iff]

/--
After restricting to a box `A₀ × B₀` and changing coordinates, the right pure-coordinate part is
all of `B'` exactly when the box restriction contains `(0, b)` for every `b ∈ B₀`.
-/
theorem productPureRightCoord_productSubmoduleMap_boxCoordinates_eq_top_iff
    (C : Submodule K (A × B)) (A₀ : Submodule K A) (B₀ : Submodule K B)
    (eFst : A₀ ≃ₗ[K] A') (eSnd : B₀ ≃ₗ[K] B') :
    productPureRightCoord (productSubmoduleMap eFst eSnd (productBoxCoordinates C A₀ B₀)) =
        ⊤ ↔
      productPureRightCoord (productBoxRestriction C A₀ B₀) = B₀ := by
  rw [productPureRightCoord_productSubmoduleMap_eq_top_iff,
    productPureRightCoord_productBoxCoordinates_eq_top_iff]

/-- Vertical-axis disjointness is preserved and reflected by product coordinate transport. -/
theorem disjoint_productSubmoduleMap_range_inr_iff
    (eA : A ≃ₗ[K] A') (eB : B ≃ₗ[K] B') (C : Submodule K (A × B)) :
    Disjoint (productSubmoduleMap eA eB C) (LinearMap.range (LinearMap.inr K A' B')) ↔
      Disjoint C (LinearMap.range (LinearMap.inr K A B)) := by
  constructor
  · intro hmap
    rw [Submodule.disjoint_def] at hmap ⊢
    intro x hxC hxInr
    rcases hxInr with ⟨b, rfl⟩
    have hmapMem : (0, eB b) ∈ productSubmoduleMap eA eB C := by
      rw [mem_productSubmoduleMap_iff]
      simpa using hxC
    have haxis : (0, eB b) ∈ LinearMap.range (LinearMap.inr K A' B') :=
      ⟨eB b, rfl⟩
    have hzero := hmap (0, eB b) hmapMem haxis
    have hb0 : b = 0 := by
      apply eB.injective
      simp [show eB b = 0 by simpa using congrArg Prod.snd hzero]
    ext <;> simp [hb0]
  · intro hC
    rw [Submodule.disjoint_def] at hC ⊢
    intro x hxMap hxInr
    rcases hxInr with ⟨b', rfl⟩
    rw [mem_productSubmoduleMap_iff] at hxMap
    have haxis : (0, eB.symm b') ∈ LinearMap.range (LinearMap.inr K A B) :=
      ⟨eB.symm b', rfl⟩
    have hzero := hC (0, eB.symm b') (by simpa using hxMap) haxis
    have hb0 : b' = 0 := by
      have hpre : eB.symm b' = 0 := by
        simpa using congrArg Prod.snd hzero
      simpa using congrArg eB hpre
    ext <;> simp [hb0]

/--
Restricting to projection coordinates and then changing coordinates preserves and
reflects vertical-axis disjointness back to the original product submodule.
-/
theorem disjoint_productSubmoduleMap_projectionCoordinates_range_inr_iff
    (C : Submodule K (A × B))
    (eFst : productFstRange C ≃ₗ[K] A') (eSnd : productSndRange C ≃ₗ[K] B') :
    Disjoint (productSubmoduleMap eFst eSnd (productProjectionCoordinates C))
        (LinearMap.range (LinearMap.inr K A' B')) ↔
      Disjoint C (LinearMap.range (LinearMap.inr K A B)) := by
  rw [disjoint_productSubmoduleMap_range_inr_iff,
    disjoint_productProjectionCoordinates_range_inr_iff]

/--
Restricting to a box `A₀ × B₀` and then changing coordinates preserves and reflects
vertical-axis disjointness of the box restriction.
-/
theorem disjoint_productSubmoduleMap_boxCoordinates_range_inr_iff
    (C : Submodule K (A × B)) (A₀ : Submodule K A) (B₀ : Submodule K B)
    (eFst : A₀ ≃ₗ[K] A') (eSnd : B₀ ≃ₗ[K] B') :
    Disjoint (productSubmoduleMap eFst eSnd (productBoxCoordinates C A₀ B₀))
        (LinearMap.range (LinearMap.inr K A' B')) ↔
      Disjoint (productBoxRestriction C A₀ B₀)
        (LinearMap.range (LinearMap.inr K A B)) := by
  rw [disjoint_productSubmoduleMap_range_inr_iff,
    disjoint_productBoxCoordinates_range_inr_iff]

/-- Horizontal-axis disjointness is preserved and reflected by product coordinate transport. -/
theorem disjoint_productSubmoduleMap_range_inl_iff
    (eA : A ≃ₗ[K] A') (eB : B ≃ₗ[K] B') (C : Submodule K (A × B)) :
    Disjoint (productSubmoduleMap eA eB C) (LinearMap.range (LinearMap.inl K A' B')) ↔
      Disjoint C (LinearMap.range (LinearMap.inl K A B)) := by
  constructor
  · intro hmap
    rw [Submodule.disjoint_def] at hmap ⊢
    intro x hxC hxInl
    rcases hxInl with ⟨a, rfl⟩
    have hmapMem : (eA a, 0) ∈ productSubmoduleMap eA eB C := by
      rw [mem_productSubmoduleMap_iff]
      simpa using hxC
    have haxis : (eA a, 0) ∈ LinearMap.range (LinearMap.inl K A' B') :=
      ⟨eA a, rfl⟩
    have hzero := hmap (eA a, 0) hmapMem haxis
    have ha0 : a = 0 := by
      apply eA.injective
      simp [show eA a = 0 by simpa using congrArg Prod.fst hzero]
    ext <;> simp [ha0]
  · intro hC
    rw [Submodule.disjoint_def] at hC ⊢
    intro x hxMap hxInl
    rcases hxInl with ⟨a', rfl⟩
    rw [mem_productSubmoduleMap_iff] at hxMap
    have haxis : (eA.symm a', 0) ∈ LinearMap.range (LinearMap.inl K A B) :=
      ⟨eA.symm a', rfl⟩
    have hzero := hC (eA.symm a', 0) (by simpa using hxMap) haxis
    have ha0 : a' = 0 := by
      have hpre : eA.symm a' = 0 := by
        simpa using congrArg Prod.fst hzero
      simpa using congrArg eA hpre
    ext <;> simp [ha0]

/--
Restricting to projection coordinates and then changing coordinates preserves and
reflects horizontal-axis disjointness back to the original product submodule.
-/
theorem disjoint_productSubmoduleMap_projectionCoordinates_range_inl_iff
    (C : Submodule K (A × B))
    (eFst : productFstRange C ≃ₗ[K] A') (eSnd : productSndRange C ≃ₗ[K] B') :
    Disjoint (productSubmoduleMap eFst eSnd (productProjectionCoordinates C))
        (LinearMap.range (LinearMap.inl K A' B')) ↔
      Disjoint C (LinearMap.range (LinearMap.inl K A B)) := by
  rw [disjoint_productSubmoduleMap_range_inl_iff,
    disjoint_productProjectionCoordinates_range_inl_iff]

/--
Restricting to a box `A₀ × B₀` and then changing coordinates preserves and reflects
horizontal-axis disjointness of the box restriction.
-/
theorem disjoint_productSubmoduleMap_boxCoordinates_range_inl_iff
    (C : Submodule K (A × B)) (A₀ : Submodule K A) (B₀ : Submodule K B)
    (eFst : A₀ ≃ₗ[K] A') (eSnd : B₀ ≃ₗ[K] B') :
    Disjoint (productSubmoduleMap eFst eSnd (productBoxCoordinates C A₀ B₀))
        (LinearMap.range (LinearMap.inl K A' B')) ↔
      Disjoint (productBoxRestriction C A₀ B₀)
        (LinearMap.range (LinearMap.inl K A B)) := by
  rw [disjoint_productSubmoduleMap_range_inl_iff,
    disjoint_productBoxCoordinates_range_inl_iff]

end Grassmann.Pseudorandom
