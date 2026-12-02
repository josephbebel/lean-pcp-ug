import Grassmann.HGraph.TupleAction
import Grassmann.Pseudorandom.ThreeRow.CanonicalBasis

/-!
# Uniform variables for the three-row normal form

Lemma 4.6 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006), ends by replacing the row variables by a corrected family of rows,
which is linearly independent. This file turns that linear independence into the
change-of-variables identity for uniform averages used in the three-wise correlation proof.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Module Boolean

universe u v

/-- The index type of the corrected `w, y, z` variables of Lemma 4.6: the shared `A ⊓ B` block,
then the mixed and pure-left blocks (`y`), then the mixed and pure-right blocks (`z`). -/
abbrev ThreeRowNormalForm.CorrectedVariableIndex {ι : Type u}
    (A B C : Submodule F2 (ι → F2)) : Type _ :=
  Basis.ofVectorSpaceIndex F2 ↥(A ⊓ B) ⊕
    ((Basis.ofVectorSpaceIndex F2 (productFstRange (ThreeRowNormalForm.mixedComplement A B C)) ⊕
        Basis.ofVectorSpaceIndex F2
          (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C))) ⊕
      (Basis.ofVectorSpaceIndex F2 (productFstRange (ThreeRowNormalForm.mixedComplement A B C)) ⊕
        Basis.ofVectorSpaceIndex F2
          (productPureRightCoord (quotientByInfThirdPairCoordinates A B C))))

/--
The corrected variables of Lemma 4.6 are independent and uniform: averaging any function `F` of
the linear forms `⟨row, x⟩`, for the corrected row family, over the ambient tuple `x` equals the
uniform average of `F`.

This is the formal version of the paper's change of variables `g', w', y', z' = ⟨row, x⟩`.
-/
theorem ThreeRowNormalForm.correctedVariableFamily_avg_linearForms
    {ι : Type u} [Fintype ι] [DecidableEq ι] [FiniteDimensional F2 (ι → F2)]
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {A B C : Submodule F2 (ι → F2)}
    [Fintype (ThreeRowNormalForm.CorrectedVariableIndex A B C)]
    [DecidableEq (ThreeRowNormalForm.CorrectedVariableIndex A B C)]
    (hA : A ≤ B ⊔ C) (hB : B ≤ A ⊔ C)
    (hC : C ≤ A ⊔ B) (hABC : A ⊓ B ⊓ C = ⊥)
    (F : HVertex (ThreeRowNormalForm.CorrectedVariableIndex A B C) V → ℝ) :
    Probability.avg (fun x : HVertex ι V =>
        F (fun s =>
          frequencyCombination x
            (ThreeRowNormalForm.correctedVariableFamily (A := A) (B := B) (C := C)
              hA hB hC hABC s))) =
      Probability.avg F := by
  classical
  exact FullRowRankMap.avg_linearIndependent_linearForms
    (T := ThreeRowNormalForm.correctedVariableFamily (A := A) (B := B) (C := C)
      hA hB hC hABC)
    (hT := ThreeRowNormalForm.correctedVariableFamily_linearIndependent
      (A := A) (B := B) (C := C) hA hB hC hABC)
    F

end Grassmann.Pseudorandom
