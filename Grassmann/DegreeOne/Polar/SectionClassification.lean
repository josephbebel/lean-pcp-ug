import Grassmann.DegreeOne.Polar

/-!
# Grassmann classification of maximal polar sections

The ambient binary Grassmann classification is the input used by
Filmus–Ihringer's maximal-section propagation. Its rank-four instance
follows from the binary plane classification.
-/

namespace Grassmann.DegreeOne.Polar

open Grassmann.Affine

universe u

/-- The ambient classification for Boolean degree-one functions on binary
`k`-flats in dimension `n`. -/
def BinaryGrassmannClassification (n k : ℕ) : Prop :=
  ∀ {W : Type u} [AddCommGroup W] [Module (ZMod 2) W] [Fintype W]
    (hW : Module.finrank (ZMod 2) W = n) (f : LinFlat (ZMod 2) W k → ℝ),
    IsBooleanDegreeOne (GrassmannGraph.pointIndicator (k := k)) f →
      GrassmannGraph.IsTrivial hW f ∨ GrassmannGraph.IsTrivial hW (fun L ↦ 1 - f L)

theorem binaryGrassmannClassification_four_two : BinaryGrassmannClassification.{u} 4 2 := by
  intro W _ _ _ hW f hf
  exact GrassmannGraph.binaryQ2RankFourClassification hW (by norm_num) f hf

noncomputable section

variable {V : Type u} [AddCommGroup V] [Module (ZMod 2) V]

/-- Restriction to any maximal isotropic flat satisfies the ambient classification. -/
theorem maximal_restriction_isTrivial [Fintype V] {n k : ℕ}
    (hClassify : BinaryGrassmannClassification.{u} n k) {Q : QuadraticForm (ZMod 2) V}
    (A : LinFlat (ZMod 2) V n) (hA : IsIsotropicSubmodule Q A.carrier)
    (f : IsotropicSpace Q k → ℝ)
    (hf : IsBooleanDegreeOne
      (fun p : LinFlat (ZMod 2) V 1 =>
        GrassmannGraph.pointIndicator (k := k) p ∘ toLinFlat (Q := Q) (k := k)) f) :
    GrassmannGraph.IsTrivial A.finrank_eq (restrictToMaximal A hA f) ∨
      GrassmannGraph.IsTrivial A.finrank_eq (fun L ↦ 1 - restrictToMaximal A hA f L) :=
  hClassify A.finrank_eq _ (isBooleanDegreeOne_restrictToMaximal A hA f hf)

theorem exists_maximal_restriction_isTrivial [Fintype V] {n k : ℕ}
    (hClassify : BinaryGrassmannClassification.{u} n k) {Q : QuadraticForm (ZMod 2) V}
    (hQ : IsPlusType Q n) (f : IsotropicSpace Q k → ℝ)
    (hf : IsBooleanDegreeOne
      (fun p : LinFlat (ZMod 2) V 1 =>
        GrassmannGraph.pointIndicator (k := k) p ∘ toLinFlat (Q := Q) (k := k)) f) :
    ∃ A : LinFlat (ZMod 2) V n, ∃ hA : IsIsotropicSubmodule Q A.carrier,
      GrassmannGraph.IsTrivial A.finrank_eq (restrictToMaximal A hA f) ∨
        GrassmannGraph.IsTrivial A.finrank_eq (fun L ↦ 1 - restrictToMaximal A hA f L) := by
  obtain ⟨A, hA⟩ := hQ.2
  exact ⟨A, hA, maximal_restriction_isTrivial hClassify A hA f hf⟩

end

end Grassmann.DegreeOne.Polar
