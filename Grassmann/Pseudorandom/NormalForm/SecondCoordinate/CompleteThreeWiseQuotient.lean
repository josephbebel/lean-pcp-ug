import Grassmann.Pseudorandom.NormalForm.SecondCoordinate.GeneratedThreeWiseReduction

/-!
# The quotient after complete three-wise removal

This file records the two invariants needed to run the form-(18) construction after the
paper's complete Section 5.1 reduction: explicit first-three trivial intersection and exact
row-rank bookkeeping.
-/

namespace Grassmann.Pseudorandom.NormalForm.Generated

open Boolean

/-- The generated ambient after removing both the common four-wise rows and the complete H3 span. -/
abbrev CompleteThreeWiseQuotientAmbient {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (removedBlock : Fin 4 → Submodule F2 (FourwiseQuotientAmbient A)) :=
  FourwiseQuotientAmbient A ⧸ threeWiseRemovedSpace removedBlock

/-- The four generated rowspaces after the complete H3 quotient. -/
noncomputable def completeThreeWiseQuotientRows {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (removedBlock : Fin 4 → Submodule F2 (FourwiseQuotientAmbient A)) :
    Fin 4 → Submodule F2 (CompleteThreeWiseQuotientAmbient A removedBlock) :=
  fun present ↦ (fourwiseQuotientRows A present).map
    (threeWiseRemovedSpace removedBlock).mkQ

/-- The first three final quotient rowspaces have trivial intersection. -/
theorem firstThree_completeThreeWiseQuotient_eq_bot {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (removedBlock : Fin 4 → Submodule F2 (FourwiseQuotientAmbient A))
    (htriple : ∀ missing,
      complementaryIntersection (completeThreeWiseQuotientRows A removedBlock) missing = ⊥) :
    (completeThreeWiseQuotientRows A removedBlock 0 ⊓
        completeThreeWiseQuotientRows A removedBlock 1) ⊓
      completeThreeWiseQuotientRows A removedBlock 2 = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  have hxComplement : x ∈
      complementaryIntersection (completeThreeWiseQuotientRows A removedBlock) 3 := by
    rw [complementaryIntersection, Submodule.mem_iInf]
    intro present
    rw [Submodule.mem_iInf]
    intro hne
    fin_cases present
    · exact hx.1.1
    · exact hx.1.2
    · exact hx.2
    · exact (hne rfl).elim
  rw [htriple 3, Submodule.mem_bot] at hxComplement
  exact hxComplement

/--
In the positive-normal branch, the first three rows still span the whole ambient after the
complete H3 quotient.
-/
theorem completeThreeWiseQuotient_firstThree_sup_eq_top {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (removedBlock : Fin 4 → Submodule F2 (FourwiseQuotientAmbient A)) :
    (completeThreeWiseQuotientRows A removedBlock 0 ⊔
        completeThreeWiseQuotientRows A removedBlock 1) ⊔
      completeThreeWiseQuotientRows A removedBlock 2 = ⊤ := by
  have hspan :=
    (Assembly.generatedFactor_fourwiseQuotient_otherThree_sup_eq_top A hnormal).2.2.2
  let removedSpace := threeWiseRemovedSpace removedBlock
  change
    ((fourwiseQuotientRows A 0).map removedSpace.mkQ ⊔
        (fourwiseQuotientRows A 1).map removedSpace.mkQ) ⊔
      (fourwiseQuotientRows A 2).map removedSpace.mkQ = ⊤
  calc
    ((fourwiseQuotientRows A 0).map removedSpace.mkQ ⊔
          (fourwiseQuotientRows A 1).map removedSpace.mkQ) ⊔
        (fourwiseQuotientRows A 2).map removedSpace.mkQ =
        ((fourwiseQuotientRows A 0 ⊔ fourwiseQuotientRows A 1) ⊔
          fourwiseQuotientRows A 2).map removedSpace.mkQ := by
      rw [Submodule.map_sup, Submodule.map_sup]
    _ = ⊤ := by
      rw [show (fourwiseQuotientRows A 0 ⊔ fourwiseQuotientRows A 1) ⊔
          fourwiseQuotientRows A 2 = ⊤ by
        simpa [fourwiseQuotientRows] using hspan,
        Submodule.map_top, removedSpace.range_mkQ]

/--
The no-fresh-row normalization is preserved by the complete H3 quotient.

These four inclusions are the row-space geometry used in Section 5.3: after
the complete three-wise removal, each row remains contained in the span of the
other three.  In particular, the first three inclusions supply the `y`, `z`,
and `a` projection-surjectivity arguments for the fourth-row A.2 reduction.
-/
theorem completeThreeWiseQuotient_noFresh {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (removedBlock : Fin 4 → Submodule F2 (FourwiseQuotientAmbient A)) :
    completeThreeWiseQuotientRows A removedBlock 0 ≤
        completeThreeWiseQuotientRows A removedBlock 1 ⊔
          completeThreeWiseQuotientRows A removedBlock 2 ⊔
            completeThreeWiseQuotientRows A removedBlock 3 ∧
      completeThreeWiseQuotientRows A removedBlock 1 ≤
        completeThreeWiseQuotientRows A removedBlock 0 ⊔
          completeThreeWiseQuotientRows A removedBlock 2 ⊔
            completeThreeWiseQuotientRows A removedBlock 3 ∧
      completeThreeWiseQuotientRows A removedBlock 2 ≤
        completeThreeWiseQuotientRows A removedBlock 0 ⊔
          completeThreeWiseQuotientRows A removedBlock 1 ⊔
            completeThreeWiseQuotientRows A removedBlock 3 ∧
      completeThreeWiseQuotientRows A removedBlock 3 ≤
        completeThreeWiseQuotientRows A removedBlock 0 ⊔
          completeThreeWiseQuotientRows A removedBlock 1 ⊔
            completeThreeWiseQuotientRows A removedBlock 2 := by
  let removedSpace := threeWiseRemovedSpace removedBlock
  have hnormalFourwise :=
    Assembly.generatedFactor_fourwiseQuotient_normalization A hnormal
  have mapInclusion {M N : Submodule F2 (FourwiseQuotientAmbient A)}
      (hMN : M ≤ N) : M.map removedSpace.mkQ ≤ N.map removedSpace.mkQ :=
    Submodule.map_mono hMN
  change
    (fourwiseQuotientRows A 0).map removedSpace.mkQ ≤
        (fourwiseQuotientRows A 1).map removedSpace.mkQ ⊔
          (fourwiseQuotientRows A 2).map removedSpace.mkQ ⊔
            (fourwiseQuotientRows A 3).map removedSpace.mkQ ∧
      (fourwiseQuotientRows A 1).map removedSpace.mkQ ≤
        (fourwiseQuotientRows A 0).map removedSpace.mkQ ⊔
          (fourwiseQuotientRows A 2).map removedSpace.mkQ ⊔
            (fourwiseQuotientRows A 3).map removedSpace.mkQ ∧
      (fourwiseQuotientRows A 2).map removedSpace.mkQ ≤
        (fourwiseQuotientRows A 0).map removedSpace.mkQ ⊔
          (fourwiseQuotientRows A 1).map removedSpace.mkQ ⊔
            (fourwiseQuotientRows A 3).map removedSpace.mkQ ∧
      (fourwiseQuotientRows A 3).map removedSpace.mkQ ≤
        (fourwiseQuotientRows A 0).map removedSpace.mkQ ⊔
          (fourwiseQuotientRows A 1).map removedSpace.mkQ ⊔
            (fourwiseQuotientRows A 2).map removedSpace.mkQ
  constructor
  · simpa only [fourwiseQuotientRows, Submodule.map_sup] using
      mapInclusion hnormalFourwise.2.1
  constructor
  · simpa only [fourwiseQuotientRows, Submodule.map_sup] using
      mapInclusion hnormalFourwise.2.2.1
  constructor
  · simpa only [fourwiseQuotientRows, Submodule.map_sup] using
      mapInclusion hnormalFourwise.2.2.2.1
  · simpa only [fourwiseQuotientRows, Submodule.map_sup] using
      mapInclusion hnormalFourwise.2.2.2.2

/--
For every row, its dimension after the complete H3 quotient plus the dimensions of the three
removed blocks present in that row equals its dimension before the H3 quotient.
-/
theorem completeThreeWiseQuotientRow_finrank_add_removedCounts {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (removedBlock : Fin 4 → Submodule F2 (FourwiseQuotientAmbient A))
    (hpresent : ∀ missing present, missing ≠ present →
      removedBlock missing ≤ fourwiseQuotientRows A present)
    (homitted : ∀ missing,
      Disjoint (removedBlock missing) (fourwiseQuotientRows A missing))
    (present : Fin 4) :
    Module.finrank F2 (completeThreeWiseQuotientRows A removedBlock present) +
        (∑ missing : { missing : Fin 4 // missing ≠ present },
          threeWiseRemovedCount removedBlock missing) =
      Module.finrank F2 (fourwiseQuotientRows A present) := by
  let removedSpace := threeWiseRemovedSpace removedBlock
  have hquot := NormalForm.PullbackBasis.finrank_quotientImage_add_kernelPart_eq
    (W := fourwiseQuotientRows A present) (N := removedSpace)
  have hinf := threeWiseRemovedSpace_inf_rowSpace
    (fourwiseQuotientRows A) removedBlock hpresent homitted present
  have hkernel :
      Module.finrank F2
          (removedSpace.comap (fourwiseQuotientRows A present).subtype) =
        ∑ missing : { missing : Fin 4 // missing ≠ present },
          threeWiseRemovedCount removedBlock missing := by
    calc
      Module.finrank F2
          (removedSpace.comap (fourwiseQuotientRows A present).subtype) =
          Module.finrank F2 ↥(removedSpace ⊓ fourwiseQuotientRows A present) :=
        finrank_comap_subtype_eq_inf removedSpace (fourwiseQuotientRows A present)
      _ = Module.finrank F2 (threeWiseRemovedSpaceInRow removedBlock present) := by
        rw [hinf]
      _ = ∑ missing : { missing : Fin 4 // missing ≠ present },
          threeWiseRemovedCount removedBlock missing :=
        finrank_threeWiseRemovedSpaceInRow (fourwiseQuotientRows A) removedBlock
          hpresent homitted present
  rw [hkernel] at hquot
  change Module.finrank F2
        ((fourwiseQuotientRows A present).map
          (threeWiseRemovedSpace removedBlock).mkQ) +
      (∑ missing : { missing : Fin 4 // missing ≠ present },
        threeWiseRemovedCount removedBlock missing) =
    Module.finrank F2 (fourwiseQuotientRows A present)
  exact hquot

end Grassmann.Pseudorandom.NormalForm.Generated
