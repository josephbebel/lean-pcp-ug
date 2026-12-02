import Grassmann.DegreeOne.Polar.ReducedClassification
import Grassmann.DegreeOne.Polar.ReverseReduction

/-!
# Boolean degree-one functions on split binary polar spaces

The two point reductions reach a classified function. The reversal lemmas
recover the five forms in Filmus–Ihringer Theorem 5.2 for the range
`2 ≤ k` and `2 ≤ n - k`.
-/

namespace Grassmann.DegreeOne.Polar

open Grassmann.Affine

universe u

variable {V : Type u} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
  {Q : QuadraticForm (ZMod 2) V} {n k : ℕ}

local notation "PolarDegreeOne" =>
  IsBooleanDegreeOne
    (fun p : LinFlat (ZMod 2) V 1 =>
      GrassmannGraph.pointIndicator (k := k) p ∘ toLinFlat (Q := Q) (k := k))

/-- The first reduction phase preserves Boolean degree one and allows
the classification of the final function to be transported back. -/
theorem positive_reductions_reverse_classification
    (hV : Module.finrank (ZMod 2) V = 2 * n) (hQ : IsPlusType Q n)
    (hk : 2 ≤ k) (hkn : 2 ≤ n - k)
    {f g : IsotropicSpace Q k → ℝ}
    (hsteps : Relation.ReflTransGen (PositiveReduction (n := n)) f g)
    (hf : PolarDegreeOne f) :
    PolarDegreeOne g ∧
      ((IsPolarTrivialForm Q n k g ∨ IsPolarTrivialForm Q n k (fun S => 1 - g S)) →
        IsPolarTrivialForm Q n k f ∨ IsPolarTrivialForm Q n k (fun S => 1 - f S)) := by
  revert hf
  induction hsteps using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun hg => ⟨hg, id⟩
  | @head a b hstep _ ih =>
    intro ha
    obtain ⟨p, A, hA, rfl⟩ := hstep
    have hp := polar_positive_section_implies_global_one (binaryGrassmannClassification_of_two_le hk hkn)
      hV Q hQ p hk hkn A a ha hA
    obtain ⟨hg, hback⟩ := ih (isBooleanDegreeOne_polar_and_point_compl a ha p hp)
    refine ⟨hg, fun hclass => ?_⟩
    have hzero (S : IsotropicSpace Q k) (hpS : p.carrier ≤ S.1.carrier) :
        a S - GrassmannGraph.pointIndicator p S.1 = 0 := by
      simp [hp S hpS, GrassmannGraph.pointIndicator, hpS]
    have h := isPolarTrivialForm_or_compl_add_point hV hQ hk (by omega)
      (fun S => a S - GrassmannGraph.pointIndicator p S.1) p
      (isIsotropicSubmodule_mono A.2.1 A.2.2) hzero (hback hclass)
    simpa only [sub_add_cancel] using h

/-- The second reduction phase preserves Boolean degree one and allows
the classification of the final function to be transported back. -/
theorem negative_reductions_reverse_classification
    (hV : Module.finrank (ZMod 2) V = 2 * n) (hQ : IsPlusType Q n)
    (hk : 2 ≤ k) (hkn : 2 ≤ n - k)
    {f g : IsotropicSpace Q k → ℝ}
    (hsteps : Relation.ReflTransGen (NegativeReduction (n := n)) f g)
    (hf : PolarDegreeOne f) :
    PolarDegreeOne g ∧
      ((IsPolarTrivialForm Q n k g ∨ IsPolarTrivialForm Q n k (fun S => 1 - g S)) →
        IsPolarTrivialForm Q n k f ∨ IsPolarTrivialForm Q n k (fun S => 1 - f S)) := by
  revert hf
  induction hsteps using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun hg => ⟨hg, id⟩
  | @head a b hstep _ ih =>
    intro ha
    obtain ⟨p, A, hA, rfl⟩ := hstep
    have hp := polar_negative_section_implies_global_zero (binaryGrassmannClassification_of_two_le hk hkn)
      hV Q hQ p hk hkn A a ha hA
    obtain ⟨hg, hback⟩ := ih (isBooleanDegreeOne_polar_or_point a ha p hp)
    refine ⟨hg, fun hclass => ?_⟩
    have hone (S : IsotropicSpace Q k) (hpS : p.carrier ≤ S.1.carrier) :
        a S + GrassmannGraph.pointIndicator p S.1 = 1 := by
      simp [hp S hpS, GrassmannGraph.pointIndicator, hpS]
    have h := isPolarTrivialForm_or_compl_remove_point hV hQ hk (by omega)
      (fun S => a S + GrassmannGraph.pointIndicator p S.1) p
      (isIsotropicSubmodule_mono A.2.1 A.2.2) hone (hback hclass)
    simpa only [add_sub_cancel_right] using h

/-- Filmus–Ihringer Theorem 5.2 in the range where both the rank and
codimension of the isotropic flats are at least two. -/
theorem isPolarTrivialForm_or_compl_of_isBooleanDegreeOne
    (hV : Module.finrank (ZMod 2) V = 2 * n) (hk : 2 ≤ k) (hnk : 2 ≤ n - k)
    (Q : QuadraticForm (ZMod 2) V) (hQ : IsPlusType Q n)
    (f : IsotropicSpace Q k → ℝ)
    (hf : IsBooleanDegreeOne
      (fun p : LinFlat (ZMod 2) V 1 =>
        GrassmannGraph.pointIndicator (k := k) p ∘ toLinFlat (Q := Q) (k := k)) f) :
    IsPolarTrivialForm Q n k f ∨ IsPolarTrivialForm Q n k (fun S => 1 - f S) := by
  obtain ⟨a, g, h₁, _, h₂, hg⟩ :=
    exists_polar_reduction_to_constant_or_hyperplane hV hQ hk hnk f hf
  obtain ⟨ha, hback₁⟩ := positive_reductions_reverse_classification hV hQ hk hnk h₁ hf
  obtain ⟨_, hback₂⟩ := negative_reductions_reverse_classification hV hQ hk hnk h₂ ha
  apply hback₁
  apply hback₂
  rcases hg with h | h | ⟨H, h | h⟩
  · exact Or.inl (Or.inl h)
  · exact Or.inr (Or.inl (fun S => by simp [h S]))
  · exact Or.inl (Or.inr (Or.inl ⟨H, h⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨H, fun S => by simp [h S, toLinFlat]⟩))

end Grassmann.DegreeOne.Polar
