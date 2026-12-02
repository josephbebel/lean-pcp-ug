import Grassmann.DegreeOne.Polar.RankThreeForms
import Grassmann.DegreeOne.Polar.RankThreeReconstruction

/-!
# Coordinate codes for the basic sections

A valid coordinate code determines one of the three types of basic
sections. Disjointness and membership of their unions can be checked on
the numbered coordinate planes.
-/

namespace Grassmann.DegreeOne.Polar.RankThree

open Grassmann.Affine

inductive SectionCode
  | point (x : Coordinates)
  | hyperplane (w : Coordinates)
  | perpendicularMinusPoint (x : Coordinates)
  deriving DecidableEq

def SectionCode.Valid : SectionCode → Prop
  | .point x | .perpendicularMinusPoint x => x ≠ 0 ∧ quadratic x = 0
  | .hyperplane w => w ≠ 0

instance (c : SectionCode) : Decidable c.Valid := by
  cases c <;> unfold SectionCode.Valid <;> infer_instance

def normalOfPoint (x : Coordinates) : Coordinates := (x.2, x.1)

def SectionCode.containsPlane (c : SectionCode) (i : Fin 105) : Prop :=
  match c with
  | .point x => (keyAt i).contains x
  | .hyperplane w => (keyAt i).inSection w
  | .perpendicularMinusPoint x => (keyAt i).inSection (normalOfPoint x) ∧ ¬(keyAt i).contains x

instance (c : SectionCode) (i : Fin 105) : Decidable (c.containsPlane i) := by
  cases c <;> unfold SectionCode.containsPlane <;> infer_instance

lemma quadratic_add_pairing (x y : Coordinates) :
    quadratic (x + y) = quadratic x + quadratic y + pairing (normalOfPoint x) y := by
  simp [quadratic, normalOfPoint, pairing, dot, add_mul, mul_add]
  ring

universe u

variable {V : Type u} [AddCommGroup V] [Module (ZMod 2) V]
  {Q : QuadraticForm (ZMod 2) V}

lemma polarBilin_eq_pairing (e : V ≃ₗ[ZMod 2] Coordinates) (he : ∀ x, Q x = quadratic (e x))
    (x y : V) : Q.polarBilin x y = pairing (normalOfPoint (e x)) (e y) := by
  have h := QuadraticMap.map_add Q x y
  rw [he (x + y), he x, he y, e.map_add, quadratic_add_pairing] at h
  exact add_left_cancel h.symm

def pointOfCoordinate (e : V ≃ₗ[ZMod 2] Coordinates) (x : Coordinates) (hx : x ≠ 0) :
    LinFlat (ZMod 2) V 1 :=
  ⟨Submodule.span (ZMod 2) {e.symm x},
    finrank_span_singleton (fun h => hx (e.symm.injective (h.trans e.symm.map_zero.symm)))⟩

lemma pointOfCoordinate_isotropic (e : V ≃ₗ[ZMod 2] Coordinates) (he : ∀ x, Q x = quadratic (e x))
    (x : Coordinates) (hx : x ≠ 0) (hq : quadratic x = 0) :
    IsIsotropicSubmodule Q (pointOfCoordinate e x hx).carrier := by
  intro y hy
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
  rw [Q.map_smul, he, e.apply_symm_apply, hq, smul_zero]

lemma pointOfCoordinate_le_planeAt (e : V ≃ₗ[ZMod 2] Coordinates) (he : ∀ x, Q x = quadratic (e x))
    (x : Coordinates) (hx : x ≠ 0) (i : Fin 105) :
    (pointOfCoordinate e x hx).carrier ≤ (planeAt e he i).1.carrier ↔ (keyAt i).contains x := by
  change Submodule.span (ZMod 2) {e.symm x} ≤ (planeOfKey e he (keyAt i)).1.carrier ↔ _
  rw [Submodule.span_singleton_le_iff_mem, mem_planeOfKey, e.apply_symm_apply, or_iff_right hx]

lemma normalOfPoint_ne_zero {x : Coordinates} (hx : x ≠ 0) : normalOfPoint x ≠ 0 := by
  intro h
  exact hx (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))

lemma perpendicular_pointOfCoordinate [FiniteDimensional (ZMod 2) V]
    (hV : Module.finrank (ZMod 2) V = 6) (hQ : IsPlusType Q 3)
    (e : V ≃ₗ[ZMod 2] Coordinates) (he : ∀ x, Q x = quadratic (e x))
    (x : Coordinates) (hx : x ≠ 0) :
    pointPerpendicularFlat hV Q hQ (pointOfCoordinate e x hx) =
      normalHyperplane hV e (normalOfPoint x) (normalOfPoint_ne_zero hx) := by
  apply LinFlat.ext
  ext y
  change y ∈ LinearMap.BilinForm.orthogonal Q.polarBilin
      (Submodule.span (ZMod 2) {e.symm x}) ↔
    y ∈ LinearMap.ker ((linearPairing (normalOfPoint x)).comp e.toLinearMap)
  rw [LinearMap.BilinForm.mem_orthogonal_iff, LinearMap.mem_ker, LinearMap.comp_apply,
    LinearEquiv.coe_coe, linearPairing_apply]
  have hpolar := polarBilin_eq_pairing e he (e.symm x) y
  rw [e.apply_symm_apply] at hpolar
  constructor
  · intro h
    rw [← hpolar]
    exact h _ (Submodule.mem_span_singleton_self _)
  · intro h z hz
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
    rw [map_smul, LinearMap.smul_apply, hpolar, h, smul_zero]

variable [Fintype V]

open scoped Classical
noncomputable section

/-- Each valid code realizes a basic section with the specified membership. -/
theorem sectionCode_realizes (hV : Module.finrank (ZMod 2) V = 6) (hQ : IsPlusType Q 3)
    (e : V ≃ₗ[ZMod 2] Coordinates) (he : ∀ x, Q x = quadratic (e x))
    (c : SectionCode) (hc : c.Valid) :
    ∃ A : Finset (IsotropicSpace Q 2), IsBasicSection hV hQ A ∧
      ∀ i, planeAt e he i ∈ A ↔ c.containsPlane i := by
  cases c with
  | point x =>
    obtain ⟨hx, hq⟩ := hc
    exact ⟨pointFibre (pointOfCoordinate e x hx),
      Or.inl ⟨_, pointOfCoordinate_isotropic e he x hx hq, rfl⟩, fun i =>
        mem_pointFibre.trans (pointOfCoordinate_le_planeAt e he x hx i)⟩
  | hyperplane w =>
    have hw : w ≠ 0 := hc
    exact ⟨hyperplaneSection (normalHyperplane hV e w hw), Or.inr (Or.inl ⟨_, rfl⟩),
      fun i => mem_hyperplaneSection.trans (planeOfKey_le_normalHyperplane_iff hV e he w hw (keyAt i))⟩
  | perpendicularMinusPoint x =>
    obtain ⟨hx, hq⟩ := hc
    let p := pointOfCoordinate e x hx
    refine ⟨hyperplaneSection (pointPerpendicularFlat hV Q hQ p) \ pointFibre p,
      Or.inr (Or.inr ⟨p, pointOfCoordinate_isotropic e he x hx hq, rfl⟩), fun i => ?_⟩
    rw [show pointPerpendicularFlat hV Q hQ p =
      normalHyperplane hV e (normalOfPoint x) (normalOfPoint_ne_zero hx) from
        perpendicular_pointOfCoordinate hV hQ e he x hx]
    simp only [Finset.mem_sdiff, mem_hyperplaneSection, mem_pointFibre, SectionCode.containsPlane]
    exact and_congr (planeOfKey_le_normalHyperplane_iff hV e he _ _ (keyAt i))
      (not_congr (pointOfCoordinate_le_planeAt e he x hx i))

/-- A family of valid codes with disjoint supports on the indexed planes
realizes a disjoint union of basic sections in the polar space. -/
theorem sectionFamily_realizes (hV : Module.finrank (ZMod 2) V = 6) (hQ : IsPlusType Q 3)
    (e : V ≃ₗ[ZMod 2] Coordinates) (he : ∀ x, Q x = quadratic (e x))
    (C : Finset SectionCode) (hvalid : ∀ c ∈ C, c.Valid)
    (hdisj : (C : Set SectionCode).Pairwise fun a b =>
      ∀ i, ¬(a.containsPlane i ∧ b.containsPlane i)) :
    ∃ f : IsotropicSpace Q 2 → ℝ, IsDisjointUnionOfSections hV hQ f ∧
      ∀ i, f (planeAt e he i) = if ∃ c ∈ C, c.containsPlane i then 1 else 0 := by
  choose A hA hmatch using fun c : C => sectionCode_realizes hV hQ e he c.1 (hvalid c.1 c.2)
  let B := C.attach.image A
  let f (S : IsotropicSpace Q 2) : ℝ := if S ∈ B.biUnion id then 1 else 0
  have hmatch' (i : Fin 105) :
      planeAt e he i ∈ B.biUnion id ↔ ∃ c ∈ C, c.containsPlane i := by
    constructor
    · intro h
      obtain ⟨D, hD, hi⟩ := Finset.mem_biUnion.mp h
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hD
      exact ⟨c.1, c.2, (hmatch c i).mp hi⟩
    · rintro ⟨c, hc, hi⟩
      let v : C := ⟨c, hc⟩
      exact Finset.mem_biUnion.mpr
        ⟨A v, Finset.mem_image.mpr ⟨v, Finset.mem_attach C v, rfl⟩, (hmatch v i).mpr hi⟩
  refine ⟨f, ⟨B, ?_, ?_, fun _ => rfl⟩, ?_⟩
  · intro D hD
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hD
    exact hA c
  · intro D hD E hE hne
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hD
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hE
    apply Finset.disjoint_left.mpr
    intro S hSa hSb
    obtain ⟨i, rfl⟩ := planeAt_surjective e he S
    exact hdisj a.2 b.2 (fun eq => hne (congrArg A (Subtype.ext eq))) i
      ⟨(hmatch a i).mp hSa, (hmatch b i).mp hSb⟩
  · intro i
    simp only [f, hmatch' i]

/-- Matching the selected plane values with a disjoint section family
identifies the entire degree-one function. -/
theorem disjointUnionOfSections_of_matches_selected
    (hV : Module.finrank (ZMod 2) V = 6) (hQ : IsPlusType Q 3)
    (e : V ≃ₗ[ZMod 2] Coordinates) (he : ∀ x, Q x = quadratic (e x))
    (f : IsotropicSpace Q 2 → ℝ)
    (hf : IsBooleanDegreeOne
      (fun p : LinFlat (ZMod 2) V 1 =>
        GrassmannGraph.pointIndicator (k := 2) p ∘ toLinFlat (Q := Q) (k := 2)) f)
    (C : Finset SectionCode) (hvalid : ∀ c ∈ C, c.Valid)
    (hdisj : (C : Set SectionCode).Pairwise fun a b =>
      ∀ i, ¬(a.containsPlane i ∧ b.containsPlane i))
    (hmatch : ∀ j, f (planeAt e he (selectedIndex j)) =
      if ∃ c ∈ C, c.containsPlane (selectedIndex j) then 1 else 0) :
    IsDisjointUnionOfSections hV hQ f := by
  obtain ⟨g, hg, heval⟩ := sectionFamily_realizes hV hQ e he C hvalid hdisj
  have hfg : f = g := degreeOne_eq_of_selected_eq e he hf
    (isBooleanDegreeOne_of_disjointUnionOfSections hV hQ hg)
    (fun j => (hmatch j).trans (heval (selectedIndex j)).symm)
  exact hfg.symm ▸ hg

end

end Grassmann.DegreeOne.Polar.RankThree
