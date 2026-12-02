import Grassmann.DegreeOne.Polar.RankThreeForms

/-!
# Two disjoint hyperplane sections in rank three

The rank-three case of Filmus–Ihringer Theorem 5.2 needs additional forms,
as recorded by Ihringer and Rodgers. Two disjoint hyperplane sections give
a Boolean degree-one function with support size 30. The five original
forms and their complements have support sizes congruent to 0 or 6 modulo 9.
-/

namespace Grassmann.DegreeOne.Polar.RankThree

open Grassmann.Affine
open scoped BigOperators Classical

noncomputable section

universe u

variable {V : Type u} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
  {Q : QuadraticForm (ZMod 2) V}

lemma oneSupport_eq_of_indicator
    (f : IsotropicSpace Q 2 → ℝ) (A : Finset (IsotropicSpace Q 2))
    (h : ∀ S, f S = if S ∈ A then 1 else 0) : polarOneSupport f = A := by
  ext S
  by_cases hm : S ∈ A <;> simp [polarOneSupport, h S, hm]

lemma card_pointFamily (e : V ≃ₗ[ZMod 2] Coordinates) (he : ∀ x, Q x = quadratic (e x))
    (P : Finset (LinFlat (ZMod 2) V 1)) (hP : IsPairwiseNoncollinearPoints Q P) :
    (P.biUnion (pointFibre (Q := Q))).card = 9 * P.card := by
  have hdisj : (P : Set (LinFlat (ZMod 2) V 1)).PairwiseDisjoint (pointFibre (Q := Q)) := by
    intro p hp q hq hpq
    apply Finset.disjoint_left.mpr
    intro S hpS hqS
    exact hP.2 p hp q hq hpq (fun x hx y hy => polarBilin_eq_zero_of_isotropic S.2
      ((mem_pointFibre.mp hpS) hx) ((mem_pointFibre.mp hqS) hy))
  rw [Finset.card_biUnion hdisj]
  calc
    _ = ∑ _p ∈ P, 9 := Finset.sum_congr rfl (fun p hp => card_pointFibre e he p (hP.1 p hp))
    _ = 9 * P.card := by simp [Nat.mul_comm]

attribute [-instance] Fintype.decidableForallFintype in
/-- The five original forms in rank three restrict the support size
modulo nine. -/
theorem support_mod_nine (hV : Module.finrank (ZMod 2) V = 6) (hQ : IsPlusType Q 3)
    (f : IsotropicSpace Q 2 → ℝ) (hf : IsPolarTrivialForm Q 3 2 f) :
    (polarOneSupport f).card % 9 = 0 ∨ (polarOneSupport f).card % 9 = 6 := by
  obtain ⟨e, he⟩ := exists_coordinates hV hQ
  rcases hf with h1 | ⟨H, hF⟩ | ⟨P, hP, hF⟩ | ⟨H, P, hP, hPH, hF⟩ | ⟨q, P, hqP, hP, hF⟩
  · have hs : polarOneSupport f = Finset.univ := by
      ext S
      simp [polarOneSupport, h1 S]
    rw [hs, Finset.card_univ, card_isotropicSpace_two e he]
    decide
  · have hs : polarOneSupport f = hyperplaneSection H := by
      apply oneSupport_eq_of_indicator
      intro S
      by_cases h : S.1.carrier ≤ H.carrier <;>
        simp [hF S, GrassmannGraph.hyperplaneIndicator, toLinFlat, h]
    rw [hs]
    rcases card_hyperplaneSection hV e he H with h | h <;> rw [h] <;> decide
  · have hs : polarOneSupport f = P.biUnion (pointFibre (Q := Q)) := by
      apply oneSupport_eq_of_indicator
      intro S
      simp only [Finset.mem_biUnion, mem_pointFibre]
      exact hF S
    rw [hs, card_pointFamily e he P hP]
    omega
  · let A := hyperplaneSection (Q := Q) H
    let B := P.biUnion (pointFibre (Q := Q))
    have hs : polarOneSupport f = A ∪ B := by
      apply oneSupport_eq_of_indicator
      intro S
      simp only [A, B, Finset.mem_union, mem_hyperplaneSection, Finset.mem_biUnion, mem_pointFibre]
      exact hF S
    have hAB : Disjoint A B := by
      apply Finset.disjoint_left.mpr
      intro S hA hB
      obtain ⟨p, hp, hpS⟩ := Finset.mem_biUnion.mp hB
      exact hPH p hp ((mem_pointFibre.mp hpS).trans (mem_hyperplaneSection.mp hA))
    rw [hs, Finset.card_union_of_disjoint hAB]
    have hB : B.card = 9 * P.card := card_pointFamily e he P hP
    have hA : A.card = 15 ∨ A.card = 33 := card_hyperplaneSection hV e he H
    omega
  · let H := pointPerpendicularFlat hV Q hQ q
    let A := hyperplaneSection (Q := Q) H
    let B := P.biUnion (pointFibre (Q := Q))
    let C := pointFibre (Q := Q) q
    have hs : polarOneSupport f = (A \ C) ∪ B := by
      apply oneSupport_eq_of_indicator
      intro S
      simp only [A, B, C, H, Finset.mem_union, Finset.mem_sdiff, mem_hyperplaneSection,
        mem_pointFibre, Finset.mem_biUnion, le_pointPerpendicularFlat_iff]
      exact hF S
    have hCA : C ⊆ A := by
      intro S hS
      apply mem_hyperplaneSection.mpr
      exact (le_pointPerpendicularFlat_iff hV Q hQ q _).mpr
        (fun x hx y hy => polarBilin_eq_zero_of_isotropic S.2 hx ((mem_pointFibre.mp hS) hy))
    have hAB : Disjoint (A \ C) B := by
      apply Finset.disjoint_left.mpr
      intro S hA hB
      obtain ⟨p, hp, hpS⟩ := Finset.mem_biUnion.mp hB
      have hpH : p.carrier ≤ H.carrier := (mem_pointFibre.mp hpS).trans
        (mem_hyperplaneSection.mp (Finset.mem_sdiff.mp hA).1)
      exact hP.2 p (Finset.mem_insert_of_mem hp) q (Finset.mem_insert_self _ _)
        (fun hz => hqP (hz ▸ hp)) ((le_pointPerpendicularFlat_iff hV Q hQ q _).mp hpH)
    have hB : B.card = 9 * P.card :=
      card_pointFamily e he P ⟨fun p hp => hP.1 p (Finset.mem_insert_of_mem hp),
        fun p hp r hr => hP.2 p (Finset.mem_insert_of_mem hp) r (Finset.mem_insert_of_mem hr)⟩
    have hC : C.card = 9 :=
      card_pointFibre e he q (hP.1 q (Finset.mem_insert_self _ _))
    have hA : A.card = 15 ∨ A.card = 33 := card_hyperplaneSection hV e he H
    rw [hs, Finset.card_union_of_disjoint hAB, Finset.card_sdiff_of_subset hCA]
    omega

/-- In split rank three, the union of the two specified hyperplane
sections is Boolean degree one and has support size 30. Its complement
has size 75. Both sizes exclude all five original forms. -/
theorem exists_rank_three_counterexample (hV : Module.finrank (ZMod 2) V = 6) (hQ : IsPlusType Q 3) :
    ∃ f : IsotropicSpace Q 2 → ℝ,
      IsBooleanDegreeOne
        (fun p : LinFlat (ZMod 2) V 1 =>
          GrassmannGraph.pointIndicator (k := 2) p ∘ toLinFlat (Q := Q) (k := 2)) f ∧
      IsDisjointUnionOfSections hV hQ f ∧
      (polarOneSupport f).card = 30 ∧
      ¬ (IsPolarTrivialForm Q 3 2 f ∨ IsPolarTrivialForm Q 3 2 (fun S => 1 - f S)) := by
  obtain ⟨e, he⟩ := exists_coordinates hV hQ
  let H₁ := normalHyperplane hV e firstNormal firstNormal_ne_zero
  let H₂ := normalHyperplane hV e secondNormal secondNormal_ne_zero
  let A := hyperplaneSection (Q := Q) H₁
  let B := hyperplaneSection (Q := Q) H₂
  have hA : A.card = 15 :=
    (card_hyperplaneSection_normal hV e he firstNormal firstNormal_ne_zero).trans witness_sections.1
  have hB : B.card = 15 :=
    (card_hyperplaneSection_normal hV e he secondNormal secondNormal_ne_zero).trans witness_sections.2.1
  have hAB : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro S h₁ h₂
    obtain ⟨s, rfl⟩ := planeOfKey_surjective e he S
    exact witness_sections.2.2 s
      ⟨(planeOfKey_le_normalHyperplane_iff hV e he firstNormal firstNormal_ne_zero s).mp
        (mem_hyperplaneSection.mp h₁),
       (planeOfKey_le_normalHyperplane_iff hV e he secondNormal secondNormal_ne_zero s).mp
        (mem_hyperplaneSection.mp h₂)⟩
  let f (S : IsotropicSpace Q 2) :=
    GrassmannGraph.hyperplaneIndicator H₁ S.1 + GrassmannGraph.hyperplaneIndicator H₂ S.1
  have hf (S : IsotropicSpace Q 2) : f S = if S ∈ A ∪ B then 1 else 0 := by
    by_cases h₁ : S ∈ A <;> by_cases h₂ : S ∈ B
    · exact (Finset.disjoint_left.mp hAB h₁ h₂).elim
    · have h₁' := mem_hyperplaneSection.mp h₁
      have h₂' := (not_congr mem_hyperplaneSection).mp h₂
      simp [f, GrassmannGraph.hyperplaneIndicator, h₁', h₂', h₁, h₂]
    · have h₁' := (not_congr mem_hyperplaneSection).mp h₁
      have h₂' := mem_hyperplaneSection.mp h₂
      simp [f, GrassmannGraph.hyperplaneIndicator, h₁', h₂', h₁, h₂]
    · have h₁' := (not_congr mem_hyperplaneSection).mp h₁
      have h₂' := (not_congr mem_hyperplaneSection).mp h₂
      simp [f, GrassmannGraph.hyperplaneIndicator, h₁', h₂', h₁, h₂]
  have hs : polarOneSupport f = A ∪ B := oneSupport_eq_of_indicator f _ hf
  have hc : (polarOneSupport f).card = 30 := by
    rw [hs, Finset.card_union_of_disjoint hAB, hA, hB]
  have hf' (S : IsotropicSpace Q 2) :
      1 - f S = if S ∈ (A ∪ B)ᶜ then 1 else 0 := by
    by_cases hm : S ∈ A ∪ B
    · have hn : S ∉ (A ∪ B)ᶜ := fun h => (Finset.mem_compl.mp h) hm
      rw [hf S, ite_eq_left hm, ite_eq_right hn, sub_self]
    · have hn : S ∈ (A ∪ B)ᶜ := Finset.mem_compl.mpr hm
      rw [hf S, ite_eq_right hm, ite_eq_left hn, sub_zero]
  have hs' := oneSupport_eq_of_indicator (fun S => 1 - f S) (A ∪ B)ᶜ hf'
  have hc' : (polarOneSupport (fun S => 1 - f S)).card = 75 := by
    rw [hs', Finset.card_compl, card_isotropicSpace_two e he, ← hs, hc]
  have hform : IsDisjointUnionOfSections hV hQ f := by
    refine ⟨{A, B}, ?_, ?_, ?_⟩
    · intro C hC
      simp only [Finset.mem_insert, Finset.mem_singleton] at hC
      rcases hC with rfl | rfl
      · exact Or.inr (Or.inl ⟨H₁, rfl⟩)
      · exact Or.inr (Or.inl ⟨H₂, rfl⟩)
    · intro C hC D hD hne
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hC hD
      rcases hC with rfl | rfl <;> rcases hD with rfl | rfl
      · exact (hne rfl).elim
      · exact hAB
      · exact hAB.symm
      · exact (hne rfl).elim
    · intro S
      have hb : ({A, B} : Finset (Finset (IsotropicSpace Q 2))).biUnion id = A ∪ B := by
        ext T
        simp
      rw [hb]
      exact hf S
  refine ⟨f, isBooleanDegreeOne_of_disjointUnionOfSections hV hQ hform, hform, hc, ?_⟩
  rintro (h | h)
  · have hm := support_mod_nine hV hQ f h
    omega
  · have hm := support_mod_nine hV hQ (fun S => 1 - f S) h
    omega

end

end Grassmann.DegreeOne.Polar.RankThree
