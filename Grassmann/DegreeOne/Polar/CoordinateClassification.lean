import Grassmann.DegreeOne.BinaryClassification
import Grassmann.DegreeOne.Polar.SectionClassification
import Grassmann.DegreeOne.SemilinearTransport
import Mathlib.Algebra.Module.ULift
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Coordinate form of the ambient binary Grassmann classification

For the maximal-flat restriction step in the polar-space argument, it is
enough to classify the functions on the single coordinate space `𝔽₂^n`.
The same coordinate theorem also applies over any field of order two.
-/

namespace Grassmann.DegreeOne.Polar

open Grassmann.Affine GrassmannGraph

universe u

/-- The input to the maximal-flat restriction theorem is equivalent to
classification on the standard coordinate space. -/
theorem binaryGrassmannClassification_iff_coordinates (n k : ℕ) :
    BinaryGrassmannClassification.{u} n k ↔
      ∀ f : LinFlat (ZMod 2) (Fin n → ZMod 2) k → ℝ,
        IsBooleanDegreeOne pointIndicator f →
          IsTrivial (show Module.finrank (ZMod 2) (Fin n → ZMod 2) = n by simp) f := by
  let hcoords : Module.finrank (ZMod 2) (Fin n → ZMod 2) = n := by simp
  constructor
  · intro h
    let V := ULift.{u} (Fin n → ZMod 2)
    let e : V ≃ₗ[ZMod 2] (Fin n → ZMod 2) := ULift.moduleEquiv
    have hV : Module.finrank (ZMod 2) V = n := e.finrank_eq.trans hcoords
    apply (forall_isTrivial_of_isBooleanDegreeOne_semilinearEquiv_iff
      (RingEquiv.refl (ZMod 2)) e hV hcoords).1
    intro f hf
    rcases h hV f hf with ht | ht
    · exact ht
    · simpa only [sub_sub_cancel] using isTrivial_complement hV ht
  · intro h V _ _ _ hV f hf
    let σ := RingEquiv.refl (ZMod 2)
    let e := LinearEquiv.ofFinrankEqSemilinear σ hV
    exact Or.inl ((forall_isTrivial_of_isBooleanDegreeOne_semilinearEquiv_iff
      σ e hV hcoords).2 h f hf)

/-- A binary Grassmann classification theorem on coordinates transfers to
any `n`-dimensional space over any two-element field. -/
theorem isTrivial_of_binary_coordinate_classification
    {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V] [Fintype V]
    {n k : ℕ} (hK : Fintype.card K = 2) (hV : Module.finrank K V = n)
    (hcoords : ∀ f : LinFlat (ZMod 2) (Fin n → ZMod 2) k → ℝ,
      IsBooleanDegreeOne pointIndicator f →
        IsTrivial (show Module.finrank (ZMod 2) (Fin n → ZMod 2) = n by simp) f)
    (f : LinFlat K V k → ℝ) (hf : IsBooleanDegreeOne pointIndicator f) :
    IsTrivial hV f := by
  let σ : K ≃+* ZMod 2 := FiniteField.ringEquivOfCardEq (hK.trans (ZMod.card 2).symm)
  let e := LinearEquiv.ofFinrankEqSemilinear σ hV
  have hn : Module.finrank (ZMod 2) (Fin n → ZMod 2) = n := by simp
  exact (forall_isTrivial_of_isBooleanDegreeOne_semilinearEquiv_iff σ e hV hn).2 hcoords f hf

/-- Maximal polar sections have the required ambient classification
throughout the nondegenerate range. -/
theorem binaryGrassmannClassification_of_two_le {n k : ℕ}
    (hk : 2 ≤ k) (hnk : 2 ≤ n - k) : BinaryGrassmannClassification.{u} n k :=
  (binaryGrassmannClassification_iff_coordinates n k).mpr
    (coordinateGrassmannClassification_zmod_two hk hnk)

end Grassmann.DegreeOne.Polar
