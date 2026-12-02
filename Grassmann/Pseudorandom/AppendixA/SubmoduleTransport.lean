import Grassmann.Pseudorandom.AppendixA.MixedComplement
import Grassmann.Subspace.DirectSum

/-!
# Transporting a submodule of a sum of subspaces into product coordinates

Lemma 4.6 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006), quotients so that two rowspaces are disjoint, then applies
Appendix A.1 to a third rowspace contained in their sum.  This file provides the change of
coordinates: a submodule `C ≤ A ⊔ B` is pulled back along the sum map `A × B → E` to a product
submodule of `A × B`, where the A.1 product lemmas apply, and when `A` and `B` are disjoint the
pullback is linearly equivalent to `C`.
-/

noncomputable section

namespace Grassmann.Pseudorandom

variable {K E : Type*} [DivisionRing K] [AddCommGroup E] [Module K E]

/--
The preimage of `C` under the sum map `A × B → E`, `(a, b) ↦ a + b`.
-/
def submodulePairCoordinates (A B C : Submodule K E) : Submodule K (↥A × ↥B) :=
  Submodule.comap (submodulePairSumMap A B) C

/--
If `C ≤ A ⊔ B`, then summing the product-coordinate version of `C` recovers
exactly `C`.
-/
theorem map_submodulePairCoordinates_eq_of_le_sup {A B C : Submodule K E}
    (hC : C ≤ A ⊔ B) :
    (submodulePairCoordinates A B C).map (submodulePairSumMap A B) = C := by
  ext x
  constructor
  · rintro ⟨coord, hcoord, rfl⟩
    exact hcoord
  · intro hxC
    have hxSup : x ∈ A ⊔ B := hC hxC
    rcases Submodule.mem_sup.mp hxSup with ⟨a, haA, b, hbB, hsum⟩
    refine ⟨(⟨a, haA⟩, ⟨b, hbB⟩), ?_, hsum⟩
    change a + b ∈ C
    rw [hsum]
    exact hxC

/--
The left pure-coordinate subspace of the transported product submodule is the
comap of `C` to `A`.
-/
theorem productPureLeftCoord_submodulePairCoordinates
    (A B C : Submodule K E) :
    productPureLeftCoord (submodulePairCoordinates A B C) = Submodule.comap A.subtype C := by
  ext a
  constructor
  · intro ha
    change submodulePairSumMap A B (a, 0) ∈ C at ha
    change (a : E) + (0 : E) ∈ C at ha
    simpa using ha
  · intro ha
    change submodulePairSumMap A B (a, 0) ∈ C
    change (a : E) + (0 : E) ∈ C
    simpa using ha

/--
The right pure-coordinate subspace of the transported product submodule is the
comap of `C` to `B`.
-/
theorem productPureRightCoord_submodulePairCoordinates
    (A B C : Submodule K E) :
    productPureRightCoord (submodulePairCoordinates A B C) = Submodule.comap B.subtype C := by
  ext b
  constructor
  · intro hb
    change submodulePairSumMap A B (0, b) ∈ C at hb
    change (0 : E) + (b : E) ∈ C at hb
    simpa using hb
  · intro hb
    change submodulePairSumMap A B (0, b) ∈ C
    change (0 : E) + (b : E) ∈ C
    simpa using hb

/-- The sum map `(a, b) ↦ a + b`, as a linear map from `submodulePairCoordinates A B C` to `C`. -/
def submodulePairCoordinatesToSubmodule (A B C : Submodule K E) :
    submodulePairCoordinates A B C →ₗ[K] C :=
  ((submodulePairSumMap A B).comp (submodulePairCoordinates A B C).subtype).codRestrict C
    fun x => x.2

@[simp] theorem submodulePairCoordinatesToSubmodule_apply
    (A B C : Submodule K E) (x : submodulePairCoordinates A B C) :
    ((submodulePairCoordinatesToSubmodule A B C x : C) : E) =
      (x.1.1 : E) + (x.1.2 : E) :=
  rfl

/--
When `A` and `B` are disjoint and `C ≤ A ⊔ B`, the product-coordinate version
of `C` is linearly equivalent to `C` itself.
-/
def submodulePairCoordinatesEquivSubmodule {A B C : Submodule K E}
    (hdis : Disjoint A B) (hC : C ≤ A ⊔ B) :
    submodulePairCoordinates A B C ≃ₗ[K] C :=
  LinearEquiv.ofBijective (submodulePairCoordinatesToSubmodule A B C) ⟨by
    intro x y hxy
    apply Subtype.ext
    apply submodulePairSumMap_injective hdis
    exact congrArg Subtype.val hxy,
  by
    intro c
    have hcSup : (c : E) ∈ A ⊔ B := hC c.2
    rcases Submodule.mem_sup.mp hcSup with ⟨a, haA, b, hbB, hsum⟩
    let coord : ↥A × ↥B := (⟨a, haA⟩, ⟨b, hbB⟩)
    have hcoord : coord ∈ submodulePairCoordinates A B C := by
      change submodulePairSumMap A B coord ∈ C
      change a + b ∈ C
      rw [hsum]
      exact c.2
    refine ⟨⟨coord, hcoord⟩, ?_⟩
    apply Subtype.ext
    exact hsum⟩

@[simp] theorem submodulePairCoordinatesEquivSubmodule_apply
    {A B C : Submodule K E} (hdis : Disjoint A B) (hC : C ≤ A ⊔ B)
    (x : submodulePairCoordinates A B C) :
    ((submodulePairCoordinatesEquivSubmodule hdis hC x : C) : E) =
      (x.1.1 : E) + (x.1.2 : E) :=
  rfl

end Grassmann.Pseudorandom

