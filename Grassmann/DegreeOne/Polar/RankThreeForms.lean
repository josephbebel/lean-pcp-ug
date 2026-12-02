import Grassmann.DegreeOne.Polar.RankThreeCounts

/-!
# Disjoint section forms in rank three

The basic sections are point fibres, hyperplane sections, and a
point-perpendicular section with its defining point fibre removed.
Any disjoint union of these sections, or its complement, is Boolean
degree one.
-/

namespace Grassmann.DegreeOne.Polar.RankThree

open Grassmann.Affine
open scoped BigOperators Classical

noncomputable section

universe u

variable {V : Type u} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
  {Q : QuadraticForm (ZMod 2) V}

local notation "PolarDegreeOne" =>
  IsBooleanDegreeOne
    (fun p : LinFlat (ZMod 2) V 1 =>
      GrassmannGraph.pointIndicator (k := 2) p ∘ toLinFlat (Q := Q) (k := 2))

/-- A point fibre, a hyperplane section, or a perpendicular section
with the defining point fibre removed. -/
def IsBasicSection (hV : Module.finrank (ZMod 2) V = 6) (hQ : IsPlusType Q 3)
    (A : Finset (IsotropicSpace Q 2)) : Prop :=
  (∃ p : LinFlat (ZMod 2) V 1, IsIsotropicSubmodule Q p.carrier ∧ A = pointFibre p) ∨
  (∃ H : LinFlat (ZMod 2) V 5, A = hyperplaneSection H) ∨
  (∃ p : LinFlat (ZMod 2) V 1, IsIsotropicSubmodule Q p.carrier ∧
    A = hyperplaneSection (pointPerpendicularFlat hV Q hQ p) \ pointFibre p)

/-- A function represented by a disjoint union of basic sections. -/
def IsDisjointUnionOfSections (hV : Module.finrank (ZMod 2) V = 6) (hQ : IsPlusType Q 3)
    (f : IsotropicSpace Q 2 → ℝ) : Prop :=
  ∃ B : Finset (Finset (IsotropicSpace Q 2)), (∀ A ∈ B, IsBasicSection hV hQ A) ∧
    (B : Set (Finset (IsotropicSpace Q 2))).PairwiseDisjoint id ∧
    ∀ S, f S = if S ∈ B.biUnion id then 1 else 0

lemma isBooleanDegreeOne_hyperplaneIndicator (hV : Module.finrank (ZMod 2) V = 6)
    (H : LinFlat (ZMod 2) V 5) :
    PolarDegreeOne (fun S : IsotropicSpace Q 2 => GrassmannGraph.hyperplaneIndicator H S.1) := by
  refine ⟨fun S => ?_, -(1 : ℝ) / 2, fun p => (if p.carrier ≤ H.carrier then 1 else 0) / 2,
    fun S => ?_⟩
  · change GrassmannGraph.hyperplaneIndicator H S.1 = 0 ∨
      GrassmannGraph.hyperplaneIndicator H S.1 = 1
    unfold GrassmannGraph.hyperplaneIndicator
    split_ifs <;> simp
  · change GrassmannGraph.hyperplaneIndicator H S.1 = _
    rw [GrassmannGraph.hyperplaneIndicator_two_eq_point_sum hV H S.1]
    simp only [ZMod.card, Nat.cast_ofNat, Function.comp_apply, toLinFlat]
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
    ring

/-- Each of the basic sections has a Boolean degree-one indicator. -/
lemma isBooleanDegreeOne_basicSection (hV : Module.finrank (ZMod 2) V = 6)
    (hQ : IsPlusType Q 3) (A : Finset (IsotropicSpace Q 2)) (hA : IsBasicSection hV hQ A) :
    PolarDegreeOne (fun S : IsotropicSpace Q 2 => if S ∈ A then 1 else 0) := by
  rcases hA with ⟨p, _, rfl⟩ | ⟨H, rfl⟩ | ⟨p, _, rfl⟩
  · have h := isBooleanDegreeOne_coordIndicator
      (coord := fun q : LinFlat (ZMod 2) V 1 =>
        GrassmannGraph.pointIndicator (k := 2) q ∘ toLinFlat (Q := Q)) (j := p) (by
          intro S
          change GrassmannGraph.pointIndicator p S.1 = 0 ∨ GrassmannGraph.pointIndicator p S.1 = 1
          unfold GrassmannGraph.pointIndicator
          split_ifs <;> simp)
    convert h using 1
    funext S
    by_cases hp : S ∈ pointFibre (Q := Q) p
    · simp [hp, GrassmannGraph.pointIndicator, toLinFlat, mem_pointFibre.mp hp]
    · simp [hp, GrassmannGraph.pointIndicator, toLinFlat, (not_congr mem_pointFibre).mp hp]
  · have h := isBooleanDegreeOne_hyperplaneIndicator (Q := Q) hV H
    convert h using 1
    funext S
    by_cases hS : S ∈ hyperplaneSection (Q := Q) H
    · simp [hS, GrassmannGraph.hyperplaneIndicator, mem_hyperplaneSection.mp hS]
    · simp [hS, GrassmannGraph.hyperplaneIndicator, (not_congr mem_hyperplaneSection).mp hS]
  · let H := pointPerpendicularFlat hV Q hQ p
    let g (S : IsotropicSpace Q 2) := GrassmannGraph.hyperplaneIndicator H S.1
    have hsub (S : IsotropicSpace Q 2) (hpS : p.carrier ≤ S.1.carrier) : S.1.carrier ≤ H.carrier :=
      (le_pointPerpendicularFlat_iff hV Q hQ p _).mpr (fun x hx y hy =>
        polarBilin_eq_zero_of_isotropic S.2 hx (hpS hy))
    have h := isBooleanDegreeOne_polar_and_point_compl g
      (isBooleanDegreeOne_hyperplaneIndicator hV H) p
      (fun S hpS => by simp [g, GrassmannGraph.hyperplaneIndicator, hsub S hpS])
    convert h using 1
    funext S
    by_cases hpS : p.carrier ≤ S.1.carrier
    · simp [g, H, GrassmannGraph.hyperplaneIndicator, GrassmannGraph.pointIndicator,
        toLinFlat, hpS, hsub S hpS]
    · by_cases hSH : S.1.carrier ≤ H.carrier <;>
        simp [g, H, GrassmannGraph.hyperplaneIndicator, GrassmannGraph.pointIndicator,
          toLinFlat, hpS, hSH]

/-- The section form of the corrected rank-three classification
implies Boolean degree one. -/
theorem isBooleanDegreeOne_of_disjointUnionOfSections (hV : Module.finrank (ZMod 2) V = 6)
    (hQ : IsPlusType Q 3) {f : IsotropicSpace Q 2 → ℝ} (h : IsDisjointUnionOfSections hV hQ f) :
    PolarDegreeOne f := by
  obtain ⟨B, hB, hdisj, hF⟩ := h
  have hsum (S : IsotropicSpace Q 2) : (∑ A : B, if S ∈ A.1 then (1 : ℝ) else 0) = f S := by
    rw [hF S]
    by_cases hS : S ∈ B.biUnion id
    · obtain ⟨A, hAB, hSA⟩ := Finset.mem_biUnion.mp hS
      let a : B := ⟨A, hAB⟩
      rw [ite_eq_left hS, Finset.sum_eq_single a]
      · exact ite_eq_left hSA
      · intro b _ hb
        have hSb : S ∉ b.1 := by
          intro hSb
          exact (Finset.disjoint_left.mp (hdisj b.2 a.2 (fun he => hb (Subtype.ext he)))) hSb hSA
        exact ite_eq_right hSb
      · simp
    · rw [ite_eq_right hS]
      apply Finset.sum_eq_zero
      intro A _
      exact ite_eq_right (fun hSA => hS (Finset.mem_biUnion.mpr ⟨A.1, A.2, hSA⟩))
  choose c w hw using fun A : B => (isBooleanDegreeOne_basicSection hV hQ A.1 (hB A.1 A.2)).2
  refine ⟨fun S => ?_, ∑ A : B, c A, fun p => ∑ A : B, w A p, fun S => ?_⟩
  · rw [hF S]
    split_ifs <;> simp
  · rw [← hsum S]
    simp_rw [hw, Finset.sum_add_distrib, Finset.sum_mul]
    rw [Finset.sum_comm (t := (Finset.univ : Finset (LinFlat (ZMod 2) V 1)))]

/-- The complemented section form is Boolean degree one as well. -/
theorem isBooleanDegreeOne_of_disjointUnionOfSections_or_compl (hV : Module.finrank (ZMod 2) V = 6)
    (hQ : IsPlusType Q 3) {f : IsotropicSpace Q 2 → ℝ}
    (h : IsDisjointUnionOfSections hV hQ f ∨ IsDisjointUnionOfSections hV hQ (fun S => 1 - f S)) :
    PolarDegreeOne f := by
  rcases h with h | h
  · exact isBooleanDegreeOne_of_disjointUnionOfSections hV hQ h
  · simpa only [sub_sub_cancel] using
      isBooleanDegreeOne_compl (isBooleanDegreeOne_of_disjointUnionOfSections hV hQ h)

end

end Grassmann.DegreeOne.Polar.RankThree
