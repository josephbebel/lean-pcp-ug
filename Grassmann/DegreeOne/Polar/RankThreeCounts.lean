import Grassmann.DegreeOne.Polar.RankThreeGeometry

/-!
# Incidence counts for the split binary rank-three quadric
-/

namespace Grassmann.DegreeOne.Polar.RankThree

open Grassmann.Affine

def pairing (w x : Coordinates) : ZMod 2 := dot w.1 x.1 + dot w.2 x.2

def linearPairing : Coordinates →ₗ[ZMod 2] Coordinates →ₗ[ZMod 2] ZMod 2 :=
  LinearMap.mk₂ (ZMod 2) pairing
    (by intro a b x; simp [pairing, dot, add_mul]; ring)
    (by intro c a x; simp [pairing, dot, smul_eq_mul]; ring)
    (by intro a x y; simp [pairing, dot, mul_add]; ring)
    (by intro c a x; simp [pairing, dot, smul_eq_mul]; ring)

lemma linearPairing_apply (w x : Coordinates) : linearPairing w x = pairing w x := rfl

def PlaneKey.inSection (s : PlaneKey) (w : Coordinates) : Prop :=
  pairing w s.1.1 = 0 ∧ pairing w s.1.2 = 0

instance (s : PlaneKey) (w : Coordinates) : Decidable (s.inSection w) := by
  unfold PlaneKey.inSection
  infer_instance

def pointKeys (x : Coordinates) : Finset PlaneKey := Finset.univ.filter (fun s => s.contains x)

def sectionKeys (w : Coordinates) : Finset PlaneKey := Finset.univ.filter (fun s => s.inSection w)

def firstNormal : Coordinates := ((1, 0, 0), (1, 0, 0))

def secondNormal : Coordinates := ((0, 1, 0), (1, 1, 0))

lemma firstNormal_ne_zero : firstNormal ≠ 0 := by decide

lemma secondNormal_ne_zero : secondNormal ≠ 0 := by decide

set_option maxRecDepth 8192 in
lemma card_pointKeys : ∀ x : Coordinates, x ≠ 0 → quadratic x = 0 → (pointKeys x).card = 9 := by
  decide +kernel

set_option maxRecDepth 8192 in
lemma card_sectionKeys :
    ∀ w : Coordinates, w ≠ 0 → (sectionKeys w).card = 15 ∨ (sectionKeys w).card = 33 := by
  decide +kernel

set_option maxRecDepth 8192 in
lemma witness_sections :
    (sectionKeys firstNormal).card = 15 ∧ (sectionKeys secondNormal).card = 15 ∧
      ∀ s : PlaneKey, ¬(s.inSection firstNormal ∧ s.inSection secondNormal) := by
  decide +kernel

set_option maxRecDepth 8192 in
lemma exists_pairing_ne_zero : ∀ w : Coordinates, w ≠ 0 → ∃ x, pairing w x ≠ 0 := by
  decide +kernel

lemma linearPairing_injective : Function.Injective linearPairing := by
  rw [← LinearMap.ker_eq_bot]
  apply bot_unique
  intro w hw
  by_contra hn
  have hn0 : w ≠ 0 := by simpa using hn
  obtain ⟨x, hx⟩ := exists_pairing_ne_zero w hn0
  exact hx (DFunLike.congr_fun (LinearMap.mem_ker.mp hw) x)

lemma linearPairing_surjective : Function.Surjective linearPairing :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp : Module.finrank (ZMod 2) Coordinates =
      Module.finrank (ZMod 2) (Module.Dual (ZMod 2) Coordinates))).mp linearPairing_injective

universe u

variable {V : Type u} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
  {Q : QuadraticForm (ZMod 2) V}

open scoped Classical
noncomputable section

def pointFibre (p : LinFlat (ZMod 2) V 1) : Finset (IsotropicSpace Q 2) :=
  Finset.univ.filter (fun S => p.carrier ≤ S.1.carrier)

def hyperplaneSection (H : LinFlat (ZMod 2) V 5) : Finset (IsotropicSpace Q 2) :=
  Finset.univ.filter (fun S => S.1.carrier ≤ H.carrier)

@[simp] lemma mem_pointFibre {p : LinFlat (ZMod 2) V 1} {S : IsotropicSpace Q 2} :
    S ∈ pointFibre p ↔ p.carrier ≤ S.1.carrier := by simp [pointFibre]

@[simp] lemma mem_hyperplaneSection {H : LinFlat (ZMod 2) V 5} {S : IsotropicSpace Q 2} :
    S ∈ hyperplaneSection H ↔ S.1.carrier ≤ H.carrier := by simp [hyperplaneSection]

theorem card_isotropicSpace_two (e : V ≃ₗ[ZMod 2] Coordinates) (he : ∀ x, Q x = quadratic (e x)) :
    Fintype.card (IsotropicSpace Q 2) = 105 :=
  (Fintype.card_congr (planeEquiv e he).symm).trans card_planeKey

omit [Fintype V] in
/-- The hyperplane described by a nonzero coordinate covector. -/
def normalHyperplane (hV : Module.finrank (ZMod 2) V = 6)
    (e : V ≃ₗ[ZMod 2] Coordinates) (w : Coordinates) (hw : w ≠ 0) :
    LinFlat (ZMod 2) V 5 := by
  have : FiniteDimensional (ZMod 2) V := Module.Finite.equiv e.symm
  let L := (linearPairing w).comp e.toLinearMap
  have hn : L ≠ 0 := by
    intro h
    apply hw
    apply linearPairing_injective
    rw [map_zero]
    apply LinearMap.ext
    intro y
    have h0 := DFunLike.congr_fun h (e.symm y)
    simpa [L] using h0
  refine ⟨LinearMap.ker L, ?_⟩
  have hd := Module.Dual.finrank_ker_add_one_of_ne_zero hn
  rw [hV] at hd
  omega

omit [Fintype V] in
lemma planeOfKey_le_normalHyperplane_iff (hV : Module.finrank (ZMod 2) V = 6)
    (e : V ≃ₗ[ZMod 2] Coordinates) (he : ∀ x, Q x = quadratic (e x))
    (w : Coordinates) (hw : w ≠ 0) (s : PlaneKey) :
    (planeOfKey e he s).1.carrier ≤ (normalHyperplane hV e w hw).carrier ↔ s.inSection w := by
  change Submodule.span (ZMod 2) {e.symm s.1.1, e.symm s.1.2} ≤
    LinearMap.ker ((linearPairing w).comp e.toLinearMap) ↔ _
  rw [Submodule.span_le]
  simp [Set.insert_subset_iff, Set.singleton_subset_iff, LinearMap.mem_ker,
    PlaneKey.inSection, linearPairing_apply]

omit [Fintype V] in
lemma exists_normalHyperplane_eq (hV : Module.finrank (ZMod 2) V = 6)
    (e : V ≃ₗ[ZMod 2] Coordinates) (H : LinFlat (ZMod 2) V 5) :
    ∃ (w : Coordinates) (hw : w ≠ 0), normalHyperplane hV e w hw = H := by
  have : FiniteDimensional (ZMod 2) V := Module.Finite.equiv e.symm
  obtain ⟨v, hv⟩ : ∃ v : V, v ∉ H.carrier := by
    by_contra! hn
    have ht : H.carrier = ⊤ := Submodule.eq_top_iff'.mpr hn
    have hd := H.finrank_eq
    rw [ht, finrank_top, hV] at hd
    omega
  obtain ⟨φ, hφ, hH⟩ := Submodule.exists_le_ker_of_notMem hv
  obtain ⟨w, hw⟩ := linearPairing_surjective (φ.comp e.symm.toLinearMap)
  have hcomp : (linearPairing w).comp e.toLinearMap = φ := by
    ext x
    simp [hw]
  have hn : w ≠ 0 := by
    intro hz
    rw [hz, map_zero, LinearMap.zero_comp] at hcomp
    exact hφ ((congrArg (fun f : V →ₗ[ZMod 2] ZMod 2 => f v) hcomp).symm)
  refine ⟨w, hn, (LinFlat.ext (Submodule.eq_of_le_of_finrank_eq ?_ ?_)).symm⟩
  · change H.carrier ≤ LinearMap.ker ((linearPairing w).comp e.toLinearMap)
    rw [hcomp]
    exact hH
  · exact H.finrank_eq.trans (normalHyperplane hV e w hn).finrank_eq.symm

/-- Each singular point lies on nine of the two-spaces. -/
theorem card_pointFibre (e : V ≃ₗ[ZMod 2] Coordinates) (he : ∀ x, Q x = quadratic (e x))
    (p : LinFlat (ZMod 2) V 1) (hp : IsIsotropicSubmodule Q p.carrier) :
    (pointFibre (Q := Q) p).card = 9 := by
  obtain ⟨v, hv, hv0, hspan⟩ := exists_point_generator p
  have hv0' : e v ≠ 0 := fun h => hv0 (e.injective (h.trans e.map_zero.symm))
  have hsing : quadratic (e v) = 0 := (he v).symm.trans (hp v hv)
  have hfilter (s : PlaneKey) : s.contains (e v) ↔ p.carrier ≤ (planeOfKey e he s).1.carrier := by
    rw [← hspan, Submodule.span_singleton_le_iff_mem, mem_planeOfKey, or_iff_right hv0']
  let hequiv : {s : PlaneKey // s.contains (e v)} ≃
      {S : IsotropicSpace Q 2 // p.carrier ≤ S.1.carrier} :=
    (planeEquiv e he).subtypeEquiv hfilter
  have hcard := Fintype.card_congr hequiv
  simpa only [Fintype.card_subtype, pointKeys, pointFibre] using
    hcard.symm.trans (show Fintype.card {s : PlaneKey // s.contains (e v)} = 9 by
      rw [Fintype.card_subtype]
      exact card_pointKeys (e v) hv0' hsing)

lemma card_hyperplaneSection_normal (hV : Module.finrank (ZMod 2) V = 6)
    (e : V ≃ₗ[ZMod 2] Coordinates) (he : ∀ x, Q x = quadratic (e x))
    (w : Coordinates) (hw : w ≠ 0) :
    (hyperplaneSection (Q := Q) (normalHyperplane hV e w hw)).card = (sectionKeys w).card := by
  let hequiv : {s : PlaneKey // s.inSection w} ≃
      {S : IsotropicSpace Q 2 // S.1.carrier ≤ (normalHyperplane hV e w hw).carrier} :=
    (planeEquiv e he).subtypeEquiv
      (fun s => (planeOfKey_le_normalHyperplane_iff hV e he w hw s).symm)
  have hcard := Fintype.card_congr hequiv
  simpa only [Fintype.card_subtype, sectionKeys, hyperplaneSection] using hcard.symm

/-- The two possible hyperplane section sizes. -/
theorem card_hyperplaneSection (hV : Module.finrank (ZMod 2) V = 6)
    (e : V ≃ₗ[ZMod 2] Coordinates) (he : ∀ x, Q x = quadratic (e x))
    (H : LinFlat (ZMod 2) V 5) :
    (hyperplaneSection (Q := Q) H).card = 15 ∨ (hyperplaneSection (Q := Q) H).card = 33 := by
  obtain ⟨w, hw, rfl⟩ := exists_normalHyperplane_eq hV e H
  rw [card_hyperplaneSection_normal hV e he w hw]
  exact card_sectionKeys w hw

end

end Grassmann.DegreeOne.Polar.RankThree
