import Grassmann.Subspace.ThreeRowNormalForm
import Grassmann.Pseudorandom.AppendixA.SubmoduleTransport

/-!
# Quotient-to-product transport for Lemma 4.6

Lemma 4.6 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006), quotients by `A ⊓ B`, making the images of `A` and `B` disjoint.
When `C ≤ A ⊔ B`, the image of `C` in this quotient is transported to a product submodule of
the quotient images of `A` and `B`, where Appendix Lemma A.1 applies. The file builds the
resulting first- and second-projection A.1 bases of the quotient image of `C` and, when
`A ⊓ B ⊓ C = ⊥`, pulls them back to bases of `C`.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Module

universe u v x y z

variable {K : Type u} {E : Type v} {ι : Type x} {κ : Type y} {τ : Type z}
variable [DivisionRing K] [AddCommGroup E] [Module K E]

/-- The image of the first rowspace after quotienting by `A ⊓ B`. -/
def quotientByInfFirstImage (A B : Submodule K E) : Submodule K (E ⧸ (A ⊓ B)) :=
  A.map (A ⊓ B).mkQ

/-- The image of the second rowspace after quotienting by `A ⊓ B`. -/
def quotientByInfSecondImage (A B : Submodule K E) : Submodule K (E ⧸ (A ⊓ B)) :=
  B.map (A ⊓ B).mkQ

/-- The image of a third rowspace after quotienting by `A ⊓ B`. -/
def quotientByInfThirdImage (A B C : Submodule K E) : Submodule K (E ⧸ (A ⊓ B)) :=
  C.map (A ⊓ B).mkQ

/-- Product ambient for the two quotient images of `A` and `B`. -/
abbrev quotientByInfPairAmbient (A B : Submodule K E) :=
  ↥(quotientByInfFirstImage A B) × ↥(quotientByInfSecondImage A B)

/-- The left coordinate axis in the quotient pair ambient. -/
def quotientByInfPairInlRange (A B : Submodule K E) :
    Submodule K (quotientByInfPairAmbient A B) :=
  LinearMap.range
    (LinearMap.inl K (↥(quotientByInfFirstImage A B)) (↥(quotientByInfSecondImage A B)))

/-- The right coordinate axis in the quotient pair ambient. -/
def quotientByInfPairInrRange (A B : Submodule K E) :
    Submodule K (quotientByInfPairAmbient A B) :=
  LinearMap.range
    (LinearMap.inr K (↥(quotientByInfFirstImage A B)) (↥(quotientByInfSecondImage A B)))

/-- The first two quotient images are disjoint. -/
theorem disjoint_quotientByInfFirstImage_second (A B : Submodule K E) :
    Disjoint (quotientByInfFirstImage A B) (quotientByInfSecondImage A B) := by
  rw [disjoint_iff]
  exact map_mkQ_inf_eq_bot A B

/-- Containment in `A ⊔ B` descends to containment in the quotient-image sum. -/
theorem quotientByInfThirdImage_le_sup {A B C : Submodule K E} (hC : C ≤ A ⊔ B) :
    quotientByInfThirdImage A B C ≤
      quotientByInfFirstImage A B ⊔ quotientByInfSecondImage A B :=
  map_mkQ_le_sup_of_le_sup hC

/--
The product-coordinate submodule for the quotient image of `C` inside the
disjoint sum of the quotient images of `A` and `B`.
-/
def quotientByInfThirdPairCoordinates (A B C : Submodule K E) :
    Submodule K (quotientByInfPairAmbient A B) :=
  submodulePairCoordinates (quotientByInfFirstImage A B) (quotientByInfSecondImage A B)
    (quotientByInfThirdImage A B C)

/-- Summing quotient product coordinates recovers the quotient image of `C`. -/
theorem map_quotientByInfThirdPairCoordinates_eq {A B C : Submodule K E}
    (hC : C ≤ A ⊔ B) :
    (quotientByInfThirdPairCoordinates A B C).map
        (submodulePairSumMap (quotientByInfFirstImage A B) (quotientByInfSecondImage A B)) =
      quotientByInfThirdImage A B C :=
  map_submodulePairCoordinates_eq_of_le_sup (quotientByInfThirdImage_le_sup hC)

/--
The quotient product-coordinate submodule is equivalent to the quotient image of
`C`.
-/
def quotientByInfThirdPairCoordinatesEquiv {A B C : Submodule K E} (hC : C ≤ A ⊔ B) :
    quotientByInfThirdPairCoordinates A B C ≃ₗ[K] quotientByInfThirdImage A B C :=
  submodulePairCoordinatesEquivSubmodule (disjoint_quotientByInfFirstImage_second A B)
    (quotientByInfThirdImage_le_sup hC)

/-- The quotient map from the third rowspace to its image. -/
def quotientByInfThirdToImage (A B C : Submodule K E) :
    C →ₗ[K] quotientByInfThirdImage A B C :=
  ((A ⊓ B).mkQ.comp C.subtype).codRestrict (quotientByInfThirdImage A B C) fun x => by
    change (A ⊓ B).mkQ (x : E) ∈ C.map (A ⊓ B).mkQ
    exact ⟨(x : E), x.2, rfl⟩

/--
If `A ⊓ B ⊓ C = ⊥`, quotienting by `A ⊓ B` is an equivalence from `C` to its
quotient image.
-/
def quotientByInfThirdEquivImage {A B C : Submodule K E}
    (hABC : A ⊓ B ⊓ C = ⊥) :
    C ≃ₗ[K] quotientByInfThirdImage A B C :=
  LinearEquiv.ofBijective (quotientByInfThirdToImage A B C) ⟨by
    intro x y hxy
    apply mkQ_intersection_injective_on_third hABC
    exact congrArg Subtype.val hxy,
  by
    intro y
    rcases y.2 with ⟨c, hcC, hcy⟩
    exact ⟨⟨c, hcC⟩, Subtype.ext hcy⟩⟩

@[simp] theorem quotientByInfThirdEquivImage_apply {A B C : Submodule K E}
    (hABC : A ⊓ B ⊓ C = ⊥) (x : C) :
    ((quotientByInfThirdEquivImage hABC x : quotientByInfThirdImage A B C) :
        E ⧸ (A ⊓ B)) =
      (A ⊓ B).mkQ (x : E) :=
  rfl

/--
Appendix A.1 first-projection family for the quotient image of `C`, transported
from product coordinates back to the quotient ambient space.
-/
def quotientByInfA1FstFamily {A B C : Submodule K E}
    (M : Submodule K (quotientByInfPairAmbient A B))
    (hMInr : Disjoint M (quotientByInfPairInrRange A B))
    (u : Basis ι K (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C)))
    (v : Basis κ K (productPureRightCoord (quotientByInfThirdPairCoordinates A B C)))
    (m : Basis τ K (productFstRange M)) : (ι ⊕ κ) ⊕ τ → E ⧸ (A ⊓ B) :=
  fun s => submodulePairSumMap (quotientByInfFirstImage A B) (quotientByInfSecondImage A B)
    (productA1FstFamily (quotientByInfThirdPairCoordinates A B C) M hMInr u v m s)

/--
The first-projection A.1 family as vectors of the quotient image of `C`, not
just as ambient quotient vectors.
-/
def quotientByInfA1FstImageFamily {A B C : Submodule K E}
    (M : Submodule K (quotientByInfPairAmbient A B))
    (hMle : M ≤ quotientByInfThirdPairCoordinates A B C)
    (hMInr : Disjoint M (quotientByInfPairInrRange A B))
    (u : Basis ι K (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C)))
    (v : Basis κ K (productPureRightCoord (quotientByInfThirdPairCoordinates A B C)))
    (m : Basis τ K (productFstRange M)) :
    (ι ⊕ κ) ⊕ τ → quotientByInfThirdImage A B C :=
  fun s =>
    ⟨quotientByInfA1FstFamily M hMInr u v m s, by
      change submodulePairSumMap (quotientByInfFirstImage A B) (quotientByInfSecondImage A B)
          (productA1FstFamily (quotientByInfThirdPairCoordinates A B C) M hMInr u v m s) ∈
        quotientByInfThirdImage A B C
      exact productA1FstFamily_mem_of_le hMle hMInr u v m s⟩

@[simp] theorem quotientByInfA1FstImageFamily_coe {A B C : Submodule K E}
    (M : Submodule K (quotientByInfPairAmbient A B))
    (hMle : M ≤ quotientByInfThirdPairCoordinates A B C)
    (hMInr : Disjoint M (quotientByInfPairInrRange A B))
    (u : Basis ι K (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C)))
    (v : Basis κ K (productPureRightCoord (quotientByInfThirdPairCoordinates A B C)))
    (m : Basis τ K (productFstRange M)) (s : (ι ⊕ κ) ⊕ τ) :
    ((quotientByInfA1FstImageFamily M hMle hMInr u v m s :
        quotientByInfThirdImage A B C) : E ⧸ (A ⊓ B)) =
      quotientByInfA1FstFamily M hMInr u v m s :=
  rfl

/--
The first-projection A.1 family pulled back from the quotient image to the
original third rowspace, under the triple-intersection injectivity hypothesis.
-/
def quotientByInfA1FstLiftFamily {A B C : Submodule K E}
    (hABC : A ⊓ B ⊓ C = ⊥)
    (M : Submodule K (quotientByInfPairAmbient A B))
    (hMle : M ≤ quotientByInfThirdPairCoordinates A B C)
    (hMInr : Disjoint M (quotientByInfPairInrRange A B))
    (u : Basis ι K (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C)))
    (v : Basis κ K (productPureRightCoord (quotientByInfThirdPairCoordinates A B C)))
    (m : Basis τ K (productFstRange M)) : (ι ⊕ κ) ⊕ τ → C :=
  fun s => (quotientByInfThirdEquivImage hABC).symm
    (quotientByInfA1FstImageFamily M hMle hMInr u v m s)

@[simp] theorem quotientByInfThirdEquivImage_fstLift {A B C : Submodule K E}
    (hABC : A ⊓ B ⊓ C = ⊥)
    (M : Submodule K (quotientByInfPairAmbient A B))
    (hMle : M ≤ quotientByInfThirdPairCoordinates A B C)
    (hMInr : Disjoint M (quotientByInfPairInrRange A B))
    (u : Basis ι K (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C)))
    (v : Basis κ K (productPureRightCoord (quotientByInfThirdPairCoordinates A B C)))
    (m : Basis τ K (productFstRange M)) (s : (ι ⊕ κ) ⊕ τ) :
    quotientByInfThirdEquivImage hABC
        (quotientByInfA1FstLiftFamily hABC M hMle hMInr u v m s) =
      quotientByInfA1FstImageFamily M hMle hMInr u v m s := by
  simp [quotientByInfA1FstLiftFamily]

/-- The transported first-projection A.1 family spans the quotient image of `C`. -/
theorem span_quotientByInfA1FstFamily {A B C : Submodule K E}
    (hC : C ≤ A ⊔ B)
    (M : Submodule K (quotientByInfPairAmbient A B))
    (hMInr : Disjoint M (quotientByInfPairInrRange A B))
    (hSup : productPurePart (quotientByInfThirdPairCoordinates A B C) ⊔ M =
      quotientByInfThirdPairCoordinates A B C)
    (u : Basis ι K (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C)))
    (v : Basis κ K (productPureRightCoord (quotientByInfThirdPairCoordinates A B C)))
    (m : Basis τ K (productFstRange M)) :
    Submodule.span K (Set.range (quotientByInfA1FstFamily M hMInr u v m)) =
      quotientByInfThirdImage A B C := by
  let sumMap := submodulePairSumMap (quotientByInfFirstImage A B) (quotientByInfSecondImage A B)
  let D := quotientByInfThirdPairCoordinates A B C
  calc
    Submodule.span K (Set.range (quotientByInfA1FstFamily M hMInr u v m)) =
        (Submodule.span K (Set.range (productA1FstFamily D M hMInr u v m))).map sumMap := by
          rw [Submodule.map_span]
          congr 1
          ext x
          constructor
          · rintro ⟨s, rfl⟩
            exact ⟨productA1FstFamily D M hMInr u v m s, ⟨s, rfl⟩, rfl⟩
          · rintro ⟨coord, ⟨s, rfl⟩, rfl⟩
            exact ⟨s, rfl⟩
    _ = D.map sumMap := by
          rw [span_productA1FstFamily hMInr hSup u v m]
    _ = quotientByInfThirdImage A B C := by
          exact map_quotientByInfThirdPairCoordinates_eq hC

/-- The first-projection A.1 family spans the whole quotient-image subtype. -/
theorem span_quotientByInfA1FstImageFamily_eq_top {A B C : Submodule K E}
    (hC : C ≤ A ⊔ B)
    (M : Submodule K (quotientByInfPairAmbient A B))
    (hMle : M ≤ quotientByInfThirdPairCoordinates A B C)
    (hMInr : Disjoint M (quotientByInfPairInrRange A B))
    (hSup : productPurePart (quotientByInfThirdPairCoordinates A B C) ⊔ M =
      quotientByInfThirdPairCoordinates A B C)
    (u : Basis ι K (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C)))
    (v : Basis κ K (productPureRightCoord (quotientByInfThirdPairCoordinates A B C)))
    (m : Basis τ K (productFstRange M)) :
    Submodule.span K (Set.range (quotientByInfA1FstImageFamily M hMle hMInr u v m)) =
      ⊤ := by
  let image := quotientByInfThirdImage A B C
  let imageFamily := quotientByInfA1FstImageFamily M hMle hMInr u v m
  let ambientFamily := quotientByInfA1FstFamily M hMInr u v m
  have hmap :
      (Submodule.span K (Set.range imageFamily)).map image.subtype = image := by
    calc
      (Submodule.span K (Set.range imageFamily)).map image.subtype =
          Submodule.span K (Set.range ambientFamily) := by
            rw [Submodule.map_span]
            congr 1
            ext x
            constructor
            · rintro ⟨y, ⟨s, rfl⟩, rfl⟩
              exact ⟨s, rfl⟩
            · rintro ⟨s, rfl⟩
              exact ⟨imageFamily s, ⟨s, rfl⟩, rfl⟩
      _ = image := span_quotientByInfA1FstFamily hC M hMInr hSup u v m
  apply le_antisymm le_top
  intro x _hx
  have hxmap : (x : E ⧸ (A ⊓ B)) ∈
      (Submodule.span K (Set.range imageFamily)).map image.subtype := by
    rw [hmap]
    exact x.2
  rcases hxmap with ⟨y, hy, hxy⟩
  have hyx : y = x := Subtype.ext hxy
  rw [← hyx]
  exact hy

/-- The transported first-projection A.1 family is linearly independent. -/
theorem linearIndependent_quotientByInfA1FstFamily {A B C : Submodule K E}
    (M : Submodule K (quotientByInfPairAmbient A B))
    (hMInr : Disjoint M (quotientByInfPairInrRange A B))
    (hPureDis : Disjoint (productPurePart (quotientByInfThirdPairCoordinates A B C)) M)
    (u : Basis ι K (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C)))
    (v : Basis κ K (productPureRightCoord (quotientByInfThirdPairCoordinates A B C)))
    (m : Basis τ K (productFstRange M)) :
    LinearIndependent K (quotientByInfA1FstFamily M hMInr u v m) := by
  let sumMap := submodulePairSumMap (quotientByInfFirstImage A B) (quotientByInfSecondImage A B)
  let D := quotientByInfThirdPairCoordinates A B C
  have hprod : LinearIndependent K (productA1FstFamily D M hMInr u v m) :=
    linearIndependent_productA1FstFamily hMInr hPureDis u v m
  have hker : LinearMap.ker sumMap = ⊥ :=
    ker_submodulePairSumMap_eq_bot (disjoint_quotientByInfFirstImage_second A B)
  have hmap : LinearIndependent K (sumMap ∘ productA1FstFamily D M hMInr u v m) :=
    LinearIndependent.map (R := K) (v := productA1FstFamily D M hMInr u v m) hprod
      (f := sumMap) (by
        rw [hker]
        exact disjoint_bot_right)
  have hfamily :
      quotientByInfA1FstFamily M hMInr u v m =
        sumMap ∘ productA1FstFamily D M hMInr u v m := by
    funext s
    rfl
  rw [hfamily]
  exact hmap

/-- The first-projection A.1 family is independent inside the quotient-image subtype. -/
theorem linearIndependent_quotientByInfA1FstImageFamily {A B C : Submodule K E}
    (M : Submodule K (quotientByInfPairAmbient A B))
    (hMle : M ≤ quotientByInfThirdPairCoordinates A B C)
    (hMInr : Disjoint M (quotientByInfPairInrRange A B))
    (hPureDis : Disjoint (productPurePart (quotientByInfThirdPairCoordinates A B C)) M)
    (u : Basis ι K (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C)))
    (v : Basis κ K (productPureRightCoord (quotientByInfThirdPairCoordinates A B C)))
    (m : Basis τ K (productFstRange M)) :
    LinearIndependent K (quotientByInfA1FstImageFamily M hMle hMInr u v m) := by
  let image := quotientByInfThirdImage A B C
  let imageFamily := quotientByInfA1FstImageFamily M hMle hMInr u v m
  have hambient : LinearIndependent K (fun s => image.subtype (imageFamily s)) := by
    simpa [imageFamily] using
      linearIndependent_quotientByInfA1FstFamily M hMInr hPureDis u v m
  exact LinearIndependent.of_comp image.subtype hambient

/-- The first-projection A.1 basis of the quotient image of `C`. -/
def quotientByInfA1FstImageBasis {A B C : Submodule K E}
    (hC : C ≤ A ⊔ B)
    (M : Submodule K (quotientByInfPairAmbient A B))
    (hMle : M ≤ quotientByInfThirdPairCoordinates A B C)
    (hMInr : Disjoint M (quotientByInfPairInrRange A B))
    (hPureDis : Disjoint (productPurePart (quotientByInfThirdPairCoordinates A B C)) M)
    (hSup : productPurePart (quotientByInfThirdPairCoordinates A B C) ⊔ M =
      quotientByInfThirdPairCoordinates A B C)
    (u : Basis ι K (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C)))
    (v : Basis κ K (productPureRightCoord (quotientByInfThirdPairCoordinates A B C)))
    (m : Basis τ K (productFstRange M)) :
    Basis ((ι ⊕ κ) ⊕ τ) K (quotientByInfThirdImage A B C) :=
  Basis.mk (linearIndependent_quotientByInfA1FstImageFamily M hMle hMInr hPureDis u v m)
    (by
      rw [span_quotientByInfA1FstImageFamily_eq_top hC M hMle hMInr hSup u v m])

/-- The pulled-back first-projection A.1 family spans the original third rowspace. -/
theorem span_quotientByInfA1FstLiftFamily_eq_top {A B C : Submodule K E}
    (hC : C ≤ A ⊔ B)
    (hABC : A ⊓ B ⊓ C = ⊥)
    (M : Submodule K (quotientByInfPairAmbient A B))
    (hMle : M ≤ quotientByInfThirdPairCoordinates A B C)
    (hMInr : Disjoint M (quotientByInfPairInrRange A B))
    (hSup : productPurePart (quotientByInfThirdPairCoordinates A B C) ⊔ M =
      quotientByInfThirdPairCoordinates A B C)
    (u : Basis ι K (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C)))
    (v : Basis κ K (productPureRightCoord (quotientByInfThirdPairCoordinates A B C)))
    (m : Basis τ K (productFstRange M)) :
    Submodule.span K (Set.range (quotientByInfA1FstLiftFamily hABC M hMle hMInr u v m)) =
      ⊤ := by
  let e := quotientByInfThirdEquivImage hABC
  let liftFamily := quotientByInfA1FstLiftFamily hABC M hMle hMInr u v m
  let imageFamily := quotientByInfA1FstImageFamily M hMle hMInr u v m
  have hmap :
      (Submodule.span K (Set.range liftFamily)).map e.toLinearMap =
        Submodule.span K (Set.range imageFamily) := by
    calc
      (Submodule.span K (Set.range liftFamily)).map e.toLinearMap =
          Submodule.span K (Set.range (fun s => e (liftFamily s))) := by
            rw [Submodule.map_span]
            congr 1
            ext x
            constructor
            · rintro ⟨y, ⟨s, rfl⟩, rfl⟩
              exact ⟨s, rfl⟩
            · rintro ⟨s, rfl⟩
              exact ⟨liftFamily s, ⟨s, rfl⟩, rfl⟩
      _ = Submodule.span K (Set.range imageFamily) := by
            congr 1
            ext x
            constructor
            · rintro ⟨s, rfl⟩
              exact ⟨s, (quotientByInfThirdEquivImage_fstLift hABC M hMle hMInr u v m s).symm⟩
            · rintro ⟨s, rfl⟩
              exact ⟨s, quotientByInfThirdEquivImage_fstLift hABC M hMle hMInr u v m s⟩
  have hmapTop : (Submodule.span K (Set.range liftFamily)).map e.toLinearMap = ⊤ := by
    rw [hmap, span_quotientByInfA1FstImageFamily_eq_top hC M hMle hMInr hSup u v m]
  apply le_antisymm le_top
  intro x _hx
  have hxmap : e x ∈ (Submodule.span K (Set.range liftFamily)).map e.toLinearMap := by
    rw [hmapTop]
    trivial
  rcases hxmap with ⟨y, hy, hxy⟩
  have hyx : y = x := e.injective hxy
  rw [← hyx]
  exact hy

/-- The pulled-back first-projection A.1 family is independent in the third rowspace. -/
theorem linearIndependent_quotientByInfA1FstLiftFamily {A B C : Submodule K E}
    (hABC : A ⊓ B ⊓ C = ⊥)
    (M : Submodule K (quotientByInfPairAmbient A B))
    (hMle : M ≤ quotientByInfThirdPairCoordinates A B C)
    (hMInr : Disjoint M (quotientByInfPairInrRange A B))
    (hPureDis : Disjoint (productPurePart (quotientByInfThirdPairCoordinates A B C)) M)
    (u : Basis ι K (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C)))
    (v : Basis κ K (productPureRightCoord (quotientByInfThirdPairCoordinates A B C)))
    (m : Basis τ K (productFstRange M)) :
    LinearIndependent K (quotientByInfA1FstLiftFamily hABC M hMle hMInr u v m) := by
  let e := quotientByInfThirdEquivImage hABC
  let liftFamily := quotientByInfA1FstLiftFamily hABC M hMle hMInr u v m
  have hcomp : LinearIndependent K (fun s => e (liftFamily s)) := by
    simpa [e, liftFamily] using
      linearIndependent_quotientByInfA1FstImageFamily M hMle hMInr hPureDis u v m
  exact LinearIndependent.of_comp e.toLinearMap hcomp

/-- The pulled-back first-projection A.1 basis of the original third rowspace. -/
def quotientByInfA1FstLiftBasis {A B C : Submodule K E}
    (hC : C ≤ A ⊔ B)
    (hABC : A ⊓ B ⊓ C = ⊥)
    (M : Submodule K (quotientByInfPairAmbient A B))
    (hMle : M ≤ quotientByInfThirdPairCoordinates A B C)
    (hMInr : Disjoint M (quotientByInfPairInrRange A B))
    (hPureDis : Disjoint (productPurePart (quotientByInfThirdPairCoordinates A B C)) M)
    (hSup : productPurePart (quotientByInfThirdPairCoordinates A B C) ⊔ M =
      quotientByInfThirdPairCoordinates A B C)
    (u : Basis ι K (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C)))
    (v : Basis κ K (productPureRightCoord (quotientByInfThirdPairCoordinates A B C)))
    (m : Basis τ K (productFstRange M)) :
    Basis ((ι ⊕ κ) ⊕ τ) K C :=
  Basis.mk (linearIndependent_quotientByInfA1FstLiftFamily hABC M hMle hMInr hPureDis u v m)
    (by
      rw [span_quotientByInfA1FstLiftFamily_eq_top hC hABC M hMle hMInr hSup u v m])

/--
Appendix A.1 second-projection family for the quotient image of `C`, transported
from product coordinates back to the quotient ambient space.
-/
def quotientByInfA1SndFamily {A B C : Submodule K E}
    (M : Submodule K (quotientByInfPairAmbient A B))
    (hMInl : Disjoint M (quotientByInfPairInlRange A B))
    (u : Basis ι K (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C)))
    (v : Basis κ K (productPureRightCoord (quotientByInfThirdPairCoordinates A B C)))
    (m : Basis τ K (productSndRange M)) : (ι ⊕ κ) ⊕ τ → E ⧸ (A ⊓ B) :=
  fun s => submodulePairSumMap (quotientByInfFirstImage A B) (quotientByInfSecondImage A B)
    (productA1SndFamily (quotientByInfThirdPairCoordinates A B C) M hMInl u v m s)

/--
The second-projection A.1 family as vectors of the quotient image of `C`, not
just as ambient quotient vectors.
-/
def quotientByInfA1SndImageFamily {A B C : Submodule K E}
    (M : Submodule K (quotientByInfPairAmbient A B))
    (hMle : M ≤ quotientByInfThirdPairCoordinates A B C)
    (hMInl : Disjoint M (quotientByInfPairInlRange A B))
    (u : Basis ι K (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C)))
    (v : Basis κ K (productPureRightCoord (quotientByInfThirdPairCoordinates A B C)))
    (m : Basis τ K (productSndRange M)) :
    (ι ⊕ κ) ⊕ τ → quotientByInfThirdImage A B C :=
  fun s =>
    ⟨quotientByInfA1SndFamily M hMInl u v m s, by
      change submodulePairSumMap (quotientByInfFirstImage A B) (quotientByInfSecondImage A B)
          (productA1SndFamily (quotientByInfThirdPairCoordinates A B C) M hMInl u v m s) ∈
        quotientByInfThirdImage A B C
      exact productA1SndFamily_mem_of_le hMle hMInl u v m s⟩

@[simp] theorem quotientByInfA1SndImageFamily_coe {A B C : Submodule K E}
    (M : Submodule K (quotientByInfPairAmbient A B))
    (hMle : M ≤ quotientByInfThirdPairCoordinates A B C)
    (hMInl : Disjoint M (quotientByInfPairInlRange A B))
    (u : Basis ι K (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C)))
    (v : Basis κ K (productPureRightCoord (quotientByInfThirdPairCoordinates A B C)))
    (m : Basis τ K (productSndRange M)) (s : (ι ⊕ κ) ⊕ τ) :
    ((quotientByInfA1SndImageFamily M hMle hMInl u v m s :
        quotientByInfThirdImage A B C) : E ⧸ (A ⊓ B)) =
      quotientByInfA1SndFamily M hMInl u v m s :=
  rfl

/--
The second-projection A.1 family pulled back from the quotient image to the
original third rowspace, under the triple-intersection injectivity hypothesis.
-/
def quotientByInfA1SndLiftFamily {A B C : Submodule K E}
    (hABC : A ⊓ B ⊓ C = ⊥)
    (M : Submodule K (quotientByInfPairAmbient A B))
    (hMle : M ≤ quotientByInfThirdPairCoordinates A B C)
    (hMInl : Disjoint M (quotientByInfPairInlRange A B))
    (u : Basis ι K (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C)))
    (v : Basis κ K (productPureRightCoord (quotientByInfThirdPairCoordinates A B C)))
    (m : Basis τ K (productSndRange M)) : (ι ⊕ κ) ⊕ τ → C :=
  fun s => (quotientByInfThirdEquivImage hABC).symm
    (quotientByInfA1SndImageFamily M hMle hMInl u v m s)

@[simp] theorem quotientByInfThirdEquivImage_sndLift {A B C : Submodule K E}
    (hABC : A ⊓ B ⊓ C = ⊥)
    (M : Submodule K (quotientByInfPairAmbient A B))
    (hMle : M ≤ quotientByInfThirdPairCoordinates A B C)
    (hMInl : Disjoint M (quotientByInfPairInlRange A B))
    (u : Basis ι K (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C)))
    (v : Basis κ K (productPureRightCoord (quotientByInfThirdPairCoordinates A B C)))
    (m : Basis τ K (productSndRange M)) (s : (ι ⊕ κ) ⊕ τ) :
    quotientByInfThirdEquivImage hABC
        (quotientByInfA1SndLiftFamily hABC M hMle hMInl u v m s) =
      quotientByInfA1SndImageFamily M hMle hMInl u v m s := by
  simp [quotientByInfA1SndLiftFamily]

/-- The transported second-projection A.1 family spans the quotient image of `C`. -/
theorem span_quotientByInfA1SndFamily {A B C : Submodule K E}
    (hC : C ≤ A ⊔ B)
    (M : Submodule K (quotientByInfPairAmbient A B))
    (hMInl : Disjoint M (quotientByInfPairInlRange A B))
    (hSup : productPurePart (quotientByInfThirdPairCoordinates A B C) ⊔ M =
      quotientByInfThirdPairCoordinates A B C)
    (u : Basis ι K (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C)))
    (v : Basis κ K (productPureRightCoord (quotientByInfThirdPairCoordinates A B C)))
    (m : Basis τ K (productSndRange M)) :
    Submodule.span K (Set.range (quotientByInfA1SndFamily M hMInl u v m)) =
      quotientByInfThirdImage A B C := by
  let sumMap := submodulePairSumMap (quotientByInfFirstImage A B) (quotientByInfSecondImage A B)
  let D := quotientByInfThirdPairCoordinates A B C
  calc
    Submodule.span K (Set.range (quotientByInfA1SndFamily M hMInl u v m)) =
        (Submodule.span K (Set.range (productA1SndFamily D M hMInl u v m))).map sumMap := by
          rw [Submodule.map_span]
          congr 1
          ext x
          constructor
          · rintro ⟨s, rfl⟩
            exact ⟨productA1SndFamily D M hMInl u v m s, ⟨s, rfl⟩, rfl⟩
          · rintro ⟨coord, ⟨s, rfl⟩, rfl⟩
            exact ⟨s, rfl⟩
    _ = D.map sumMap := by
          rw [span_productA1SndFamily hMInl hSup u v m]
    _ = quotientByInfThirdImage A B C := by
          exact map_quotientByInfThirdPairCoordinates_eq hC

/-- The second-projection A.1 family spans the whole quotient-image subtype. -/
theorem span_quotientByInfA1SndImageFamily_eq_top {A B C : Submodule K E}
    (hC : C ≤ A ⊔ B)
    (M : Submodule K (quotientByInfPairAmbient A B))
    (hMle : M ≤ quotientByInfThirdPairCoordinates A B C)
    (hMInl : Disjoint M (quotientByInfPairInlRange A B))
    (hSup : productPurePart (quotientByInfThirdPairCoordinates A B C) ⊔ M =
      quotientByInfThirdPairCoordinates A B C)
    (u : Basis ι K (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C)))
    (v : Basis κ K (productPureRightCoord (quotientByInfThirdPairCoordinates A B C)))
    (m : Basis τ K (productSndRange M)) :
    Submodule.span K (Set.range (quotientByInfA1SndImageFamily M hMle hMInl u v m)) =
      ⊤ := by
  let image := quotientByInfThirdImage A B C
  let imageFamily := quotientByInfA1SndImageFamily M hMle hMInl u v m
  let ambientFamily := quotientByInfA1SndFamily M hMInl u v m
  have hmap :
      (Submodule.span K (Set.range imageFamily)).map image.subtype = image := by
    calc
      (Submodule.span K (Set.range imageFamily)).map image.subtype =
          Submodule.span K (Set.range ambientFamily) := by
            rw [Submodule.map_span]
            congr 1
            ext x
            constructor
            · rintro ⟨y, ⟨s, rfl⟩, rfl⟩
              exact ⟨s, rfl⟩
            · rintro ⟨s, rfl⟩
              exact ⟨imageFamily s, ⟨s, rfl⟩, rfl⟩
      _ = image := span_quotientByInfA1SndFamily hC M hMInl hSup u v m
  apply le_antisymm le_top
  intro x _hx
  have hxmap : (x : E ⧸ (A ⊓ B)) ∈
      (Submodule.span K (Set.range imageFamily)).map image.subtype := by
    rw [hmap]
    exact x.2
  rcases hxmap with ⟨y, hy, hxy⟩
  have hyx : y = x := Subtype.ext hxy
  rw [← hyx]
  exact hy

/-- The transported second-projection A.1 family is linearly independent. -/
theorem linearIndependent_quotientByInfA1SndFamily {A B C : Submodule K E}
    (M : Submodule K (quotientByInfPairAmbient A B))
    (hMInl : Disjoint M (quotientByInfPairInlRange A B))
    (hPureDis : Disjoint (productPurePart (quotientByInfThirdPairCoordinates A B C)) M)
    (u : Basis ι K (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C)))
    (v : Basis κ K (productPureRightCoord (quotientByInfThirdPairCoordinates A B C)))
    (m : Basis τ K (productSndRange M)) :
    LinearIndependent K (quotientByInfA1SndFamily M hMInl u v m) := by
  let sumMap := submodulePairSumMap (quotientByInfFirstImage A B) (quotientByInfSecondImage A B)
  let D := quotientByInfThirdPairCoordinates A B C
  have hprod : LinearIndependent K (productA1SndFamily D M hMInl u v m) :=
    linearIndependent_productA1SndFamily hMInl hPureDis u v m
  have hker : LinearMap.ker sumMap = ⊥ :=
    ker_submodulePairSumMap_eq_bot (disjoint_quotientByInfFirstImage_second A B)
  have hmap : LinearIndependent K (sumMap ∘ productA1SndFamily D M hMInl u v m) :=
    LinearIndependent.map (R := K) (v := productA1SndFamily D M hMInl u v m) hprod
      (f := sumMap) (by
        rw [hker]
        exact disjoint_bot_right)
  have hfamily :
      quotientByInfA1SndFamily M hMInl u v m =
        sumMap ∘ productA1SndFamily D M hMInl u v m := by
    funext s
    rfl
  rw [hfamily]
  exact hmap

/-- The second-projection A.1 family is independent inside the quotient-image subtype. -/
theorem linearIndependent_quotientByInfA1SndImageFamily {A B C : Submodule K E}
    (M : Submodule K (quotientByInfPairAmbient A B))
    (hMle : M ≤ quotientByInfThirdPairCoordinates A B C)
    (hMInl : Disjoint M (quotientByInfPairInlRange A B))
    (hPureDis : Disjoint (productPurePart (quotientByInfThirdPairCoordinates A B C)) M)
    (u : Basis ι K (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C)))
    (v : Basis κ K (productPureRightCoord (quotientByInfThirdPairCoordinates A B C)))
    (m : Basis τ K (productSndRange M)) :
    LinearIndependent K (quotientByInfA1SndImageFamily M hMle hMInl u v m) := by
  let image := quotientByInfThirdImage A B C
  let imageFamily := quotientByInfA1SndImageFamily M hMle hMInl u v m
  have hambient : LinearIndependent K (fun s => image.subtype (imageFamily s)) := by
    simpa [imageFamily] using
      linearIndependent_quotientByInfA1SndFamily M hMInl hPureDis u v m
  exact LinearIndependent.of_comp image.subtype hambient

/-- The second-projection A.1 basis of the quotient image of `C`. -/
def quotientByInfA1SndImageBasis {A B C : Submodule K E}
    (hC : C ≤ A ⊔ B)
    (M : Submodule K (quotientByInfPairAmbient A B))
    (hMle : M ≤ quotientByInfThirdPairCoordinates A B C)
    (hMInl : Disjoint M (quotientByInfPairInlRange A B))
    (hPureDis : Disjoint (productPurePart (quotientByInfThirdPairCoordinates A B C)) M)
    (hSup : productPurePart (quotientByInfThirdPairCoordinates A B C) ⊔ M =
      quotientByInfThirdPairCoordinates A B C)
    (u : Basis ι K (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C)))
    (v : Basis κ K (productPureRightCoord (quotientByInfThirdPairCoordinates A B C)))
    (m : Basis τ K (productSndRange M)) :
    Basis ((ι ⊕ κ) ⊕ τ) K (quotientByInfThirdImage A B C) :=
  Basis.mk (linearIndependent_quotientByInfA1SndImageFamily M hMle hMInl hPureDis u v m)
    (by
      rw [span_quotientByInfA1SndImageFamily_eq_top hC M hMle hMInl hSup u v m])

/-- The pulled-back second-projection A.1 family spans the original third rowspace. -/
theorem span_quotientByInfA1SndLiftFamily_eq_top {A B C : Submodule K E}
    (hC : C ≤ A ⊔ B)
    (hABC : A ⊓ B ⊓ C = ⊥)
    (M : Submodule K (quotientByInfPairAmbient A B))
    (hMle : M ≤ quotientByInfThirdPairCoordinates A B C)
    (hMInl : Disjoint M (quotientByInfPairInlRange A B))
    (hSup : productPurePart (quotientByInfThirdPairCoordinates A B C) ⊔ M =
      quotientByInfThirdPairCoordinates A B C)
    (u : Basis ι K (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C)))
    (v : Basis κ K (productPureRightCoord (quotientByInfThirdPairCoordinates A B C)))
    (m : Basis τ K (productSndRange M)) :
    Submodule.span K (Set.range (quotientByInfA1SndLiftFamily hABC M hMle hMInl u v m)) =
      ⊤ := by
  let e := quotientByInfThirdEquivImage hABC
  let liftFamily := quotientByInfA1SndLiftFamily hABC M hMle hMInl u v m
  let imageFamily := quotientByInfA1SndImageFamily M hMle hMInl u v m
  have hmap :
      (Submodule.span K (Set.range liftFamily)).map e.toLinearMap =
        Submodule.span K (Set.range imageFamily) := by
    calc
      (Submodule.span K (Set.range liftFamily)).map e.toLinearMap =
          Submodule.span K (Set.range (fun s => e (liftFamily s))) := by
            rw [Submodule.map_span]
            congr 1
            ext x
            constructor
            · rintro ⟨y, ⟨s, rfl⟩, rfl⟩
              exact ⟨s, rfl⟩
            · rintro ⟨s, rfl⟩
              exact ⟨liftFamily s, ⟨s, rfl⟩, rfl⟩
      _ = Submodule.span K (Set.range imageFamily) := by
            congr 1
            ext x
            constructor
            · rintro ⟨s, rfl⟩
              exact ⟨s, (quotientByInfThirdEquivImage_sndLift hABC M hMle hMInl u v m s).symm⟩
            · rintro ⟨s, rfl⟩
              exact ⟨s, quotientByInfThirdEquivImage_sndLift hABC M hMle hMInl u v m s⟩
  have hmapTop : (Submodule.span K (Set.range liftFamily)).map e.toLinearMap = ⊤ := by
    rw [hmap, span_quotientByInfA1SndImageFamily_eq_top hC M hMle hMInl hSup u v m]
  apply le_antisymm le_top
  intro x _hx
  have hxmap : e x ∈ (Submodule.span K (Set.range liftFamily)).map e.toLinearMap := by
    rw [hmapTop]
    trivial
  rcases hxmap with ⟨y, hy, hxy⟩
  have hyx : y = x := e.injective hxy
  rw [← hyx]
  exact hy

/-- The pulled-back second-projection A.1 family is independent in the third rowspace. -/
theorem linearIndependent_quotientByInfA1SndLiftFamily {A B C : Submodule K E}
    (hABC : A ⊓ B ⊓ C = ⊥)
    (M : Submodule K (quotientByInfPairAmbient A B))
    (hMle : M ≤ quotientByInfThirdPairCoordinates A B C)
    (hMInl : Disjoint M (quotientByInfPairInlRange A B))
    (hPureDis : Disjoint (productPurePart (quotientByInfThirdPairCoordinates A B C)) M)
    (u : Basis ι K (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C)))
    (v : Basis κ K (productPureRightCoord (quotientByInfThirdPairCoordinates A B C)))
    (m : Basis τ K (productSndRange M)) :
    LinearIndependent K (quotientByInfA1SndLiftFamily hABC M hMle hMInl u v m) := by
  let e := quotientByInfThirdEquivImage hABC
  let liftFamily := quotientByInfA1SndLiftFamily hABC M hMle hMInl u v m
  have hcomp : LinearIndependent K (fun s => e (liftFamily s)) := by
    simpa [e, liftFamily] using
      linearIndependent_quotientByInfA1SndImageFamily M hMle hMInl hPureDis u v m
  exact LinearIndependent.of_comp e.toLinearMap hcomp

/-- The pulled-back second-projection A.1 basis of the original third rowspace. -/
def quotientByInfA1SndLiftBasis {A B C : Submodule K E}
    (hC : C ≤ A ⊔ B)
    (hABC : A ⊓ B ⊓ C = ⊥)
    (M : Submodule K (quotientByInfPairAmbient A B))
    (hMle : M ≤ quotientByInfThirdPairCoordinates A B C)
    (hMInl : Disjoint M (quotientByInfPairInlRange A B))
    (hPureDis : Disjoint (productPurePart (quotientByInfThirdPairCoordinates A B C)) M)
    (hSup : productPurePart (quotientByInfThirdPairCoordinates A B C) ⊔ M =
      quotientByInfThirdPairCoordinates A B C)
    (u : Basis ι K (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C)))
    (v : Basis κ K (productPureRightCoord (quotientByInfThirdPairCoordinates A B C)))
    (m : Basis τ K (productSndRange M)) :
    Basis ((ι ⊕ κ) ⊕ τ) K C :=
  Basis.mk (linearIndependent_quotientByInfA1SndLiftFamily hABC M hMle hMInl hPureDis u v m)
    (by
      rw [span_quotientByInfA1SndLiftFamily_eq_top hC hABC M hMle hMInl hSup u v m])

end Grassmann.Pseudorandom
