import Grassmann.Pseudorandom.NormalForm.FourthRow.PQPresentation
import Grassmann.Pseudorandom.NormalForm.SecondCoordinate.ThreeWiseRemovedBasis

/-!
# Complete three-wise reduction in generated coordinates

This file applies the abstract iterative reduction to the actual rowspaces obtained after
removing the common four-wise intersection from four full-row-rank matrices.
-/

namespace Grassmann.Pseudorandom.NormalForm.Generated

open Boolean

/-- The generated coordinate ambient after removing the common four-wise intersection. -/
abbrev FourwiseQuotientAmbient {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :=
  (Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
    Assembly.generatedFactorFourwiseIntersection A

/-- The four generated rowspaces after removing their common four-wise intersection. -/
noncomputable def fourwiseQuotientRows {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    Fin 4 → Submodule F2 (FourwiseQuotientAmbient A) :=
  Assembly.generatedFactorFourwiseQuotientRowSpace A

/-- The generated fourwise-quotient rowspaces have zero common intersection. -/
theorem commonIntersection_fourwiseQuotientRows_eq_bot {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    commonIntersection (fourwiseQuotientRows A) = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [commonIntersection, Submodule.mem_iInf] at hx
  have hfour : x ∈
      (((fourwiseQuotientRows A 0 ⊓ fourwiseQuotientRows A 1) ⊓
        fourwiseQuotientRows A 2) ⊓ fourwiseQuotientRows A 3) :=
    ⟨⟨⟨hx 0, hx 1⟩, hx 2⟩, hx 3⟩
  rw [show (((fourwiseQuotientRows A 0 ⊓ fourwiseQuotientRows A 1) ⊓
      fourwiseQuotientRows A 2) ⊓ fourwiseQuotientRows A 3) = ⊥ by
        simpa [fourwiseQuotientRows] using
          Assembly.generatedFactor_fourwiseQuotient_fourfold_eq_bot A,
    Submodule.mem_bot] at hfour
  exact hfour

/--
TR18-006 Section 5.1 in the generated-coordinate ambient.

There are four independent semantic blocks of rows present in exactly three matrices.  After
quotienting by their total span, every three-wise intersection vanishes.  For each matrix row,
the removed kernel dimension is exactly the sum of the three blocks present in that row.
-/
theorem exists_completeThreeWiseReduction {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    ∃ removedBlock : Fin 4 → Submodule F2 (FourwiseQuotientAmbient A),
      (∀ missing, Disjoint (removedBlock missing) (fourwiseQuotientRows A missing)) ∧
        (∀ missing present, missing ≠ present →
          removedBlock missing ≤ fourwiseQuotientRows A present) ∧
        (let removedSpace := threeWiseRemovedSpace removedBlock
          ∀ missing,
            complementaryIntersection
              (fun present ↦ (fourwiseQuotientRows A present).map removedSpace.mkQ)
              missing = ⊥) ∧
        ∀ present,
          Module.finrank F2 (threeWiseRemovedSpaceInRow removedBlock present) =
            ∑ missing : { missing : Fin 4 // missing ≠ present },
              threeWiseRemovedCount removedBlock missing := by
  obtain ⟨removedBlock, homitted, hpresent, htriple⟩ :=
    exists_iteratedThreeWiseRemoval (fourwiseQuotientRows A)
      (commonIntersection_fourwiseQuotientRows_eq_bot A)
  refine ⟨removedBlock, homitted, hpresent, htriple, ?_⟩
  intro present
  exact finrank_threeWiseRemovedSpaceInRow (fourwiseQuotientRows A) removedBlock
    hpresent homitted present

end Grassmann.Pseudorandom.NormalForm.Generated
