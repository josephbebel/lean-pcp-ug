import Grassmann.Pseudorandom.NormalForm.FourthCoordinate.FourthRowA2

/-!
# Fourth-row A.2 projection after complete H3 removal

This file applies the generic Section 5.3 coefficient geometry to the complete three-wise
quotient and its form-(18) complement.
-/

namespace Grassmann.Pseudorandom.NormalForm.Generated

open Boolean

/-- The `y`-tail index of the complete form-(18) coordinates. -/
abbrev CompleteForm18YIndex {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (removedBlock : Fin 4 → Submodule F2 (FourwiseQuotientAmbient A)) :=
  FirstThree.FirstTailIndex
    (completeThreeWiseQuotientRows A removedBlock 0)
    (completeThreeWiseQuotientRows A removedBlock 1)
    (completeForm18Core A removedBlock)

/-- The `z`-tail index of the complete form-(18) coordinates. -/
abbrev CompleteForm18ZIndex {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (removedBlock : Fin 4 → Submodule F2 (FourwiseQuotientAmbient A)) :=
  FirstThree.SecondTailIndex
    (completeThreeWiseQuotientRows A removedBlock 0)
    (completeThreeWiseQuotientRows A removedBlock 1)
    (completeForm18Core A removedBlock)

/-- The fourth quotient row expressed in the complete form-(18) coordinates. -/
noncomputable def completeForm18Coefficients {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (removedBlock : Fin 4 → Submodule F2 (FourwiseQuotientAmbient A))
    (htriple : ∀ missing,
      complementaryIntersection (completeThreeWiseQuotientRows A removedBlock) missing = ⊥)
    (complement : Submodule F2 (CompleteThreeWiseQuotientAmbient A removedBlock))
    (hdisjoint : Disjoint
      (completeThreeWiseQuotientRows A removedBlock 0 ⊔
        completeThreeWiseQuotientRows A removedBlock 1)
      complement) :
    Submodule F2 (CompleteForm18Index A removedBlock complement →₀ F2) :=
  FirstThree.rowCoefficients
    (FirstThree.thirdRowInPairSpan_le_pairSpan
      (completeThreeWiseQuotientRows A removedBlock 0)
      (completeThreeWiseQuotientRows A removedBlock 1)
      (completeThreeWiseQuotientRows A removedBlock 2))
    (FirstThree.pair_thirdRowInPairSpan_inf_eq_bot
      (firstThree_completeThreeWiseQuotient_eq_bot A removedBlock htriple))
    hdisjoint (Module.Basis.ofVectorSpace F2 complement)
    (completeThreeWiseQuotientRows A removedBlock 3)

/--
After complete H3 removal, every form-(18) `a`-coordinate pattern is attained by the fourth
row.  This is the complete-reduction form of the Section 5.3 inclusion
`A ⊆ Y ⊕ Z ⊕ W`.
-/
theorem completeForm18_aBlock_surjective {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (removedBlock : Fin 4 → Submodule F2 (FourwiseQuotientAmbient A))
    (htriple : ∀ missing,
      complementaryIntersection (completeThreeWiseQuotientRows A removedBlock) missing = ⊥)
    (complement : Submodule F2 (CompleteThreeWiseQuotientAmbient A removedBlock))
    (hdisjoint : Disjoint
      (completeThreeWiseQuotientRows A removedBlock 0 ⊔
        completeThreeWiseQuotientRows A removedBlock 1)
      complement)
    (hsup : completeForm18Core A removedBlock ⊔ complement =
      completeThreeWiseQuotientRows A removedBlock 2)
    (x : Module.Basis.ofVectorSpaceIndex F2 complement →₀ F2) :
    ∃ c ∈ completeForm18Coefficients A removedBlock htriple complement hdisjoint,
      ∀ index, c (Sum.inl index) = x index := by
  let row0 := completeThreeWiseQuotientRows A removedBlock 0
  let row1 := completeThreeWiseQuotientRows A removedBlock 1
  let row2 := completeThreeWiseQuotientRows A removedBlock 2
  let row3 := completeThreeWiseQuotientRows A removedBlock 3
  have hfirstThree := firstThree_completeThreeWiseQuotient_eq_bot A removedBlock htriple
  have hcomplementRow : complement ≤ row2 := by
    change complement ≤ completeThreeWiseQuotientRows A removedBlock 2
    rw [← hsup]
    exact le_sup_right
  have hrow2 : row2 ≤ (row0 ⊔ row1) ⊔ row3 :=
    (completeThreeWiseQuotient_noFresh A hnormal removedBlock).2.2.1
  have hgeom : complement ≤ (row0 ⊔ row1) ⊔ row3 :=
    le_trans hcomplementRow hrow2
  exact FirstThree.aBlock_surjective
    (FirstThree.thirdRowInPairSpan_le_pairSpan row0 row1 row2)
    (FirstThree.pair_thirdRowInPairSpan_inf_eq_bot hfirstThree)
    hdisjoint (Module.Basis.ofVectorSpace F2 complement) hgeom x

/--
After complete H3 removal, every form-(18) `y`-tail coordinate pattern is attained by the
fourth row.  This is the complete-reduction form of `Y ⊆ A ⊕ Z ⊕ W`.
-/
theorem completeForm18_yBlock_surjective {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (removedBlock : Fin 4 → Submodule F2 (FourwiseQuotientAmbient A))
    (htriple : ∀ missing,
      complementaryIntersection (completeThreeWiseQuotientRows A removedBlock) missing = ⊥)
    (complement : Submodule F2 (CompleteThreeWiseQuotientAmbient A removedBlock))
    (hdisjoint : Disjoint
      (completeThreeWiseQuotientRows A removedBlock 0 ⊔
        completeThreeWiseQuotientRows A removedBlock 1)
      complement)
    (hsup : completeForm18Core A removedBlock ⊔ complement =
      completeThreeWiseQuotientRows A removedBlock 2)
    (x : CompleteForm18YIndex A removedBlock →₀ F2) :
    ∃ c ∈ completeForm18Coefficients A removedBlock htriple complement hdisjoint,
      ∀ index, c (Sum.inr (Sum.inr (Sum.inl index))) = x index := by
  let row0 := completeThreeWiseQuotientRows A removedBlock 0
  let row1 := completeThreeWiseQuotientRows A removedBlock 1
  let row2 := completeThreeWiseQuotientRows A removedBlock 2
  let row3 := completeThreeWiseQuotientRows A removedBlock 3
  have hfirstThree := firstThree_completeThreeWiseQuotient_eq_bot A removedBlock htriple
  have hgeom : row0 ≤ (row1 ⊔ row2) ⊔ row3 :=
    (completeThreeWiseQuotient_noFresh A hnormal removedBlock).1
  exact FirstThree.yBlock_surjective
    (FirstThree.thirdRowInPairSpan_le_pairSpan row0 row1 row2)
    (FirstThree.pair_thirdRowInPairSpan_inf_eq_bot hfirstThree)
    hdisjoint hsup (Module.Basis.ofVectorSpace F2 complement) hgeom x

/--
After complete H3 removal, every form-(18) `z`-tail coordinate pattern is attained by the
fourth row.  This is the complete-reduction form of `Z ⊆ A ⊕ Y ⊕ W`.
-/
theorem completeForm18_zBlock_surjective {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (removedBlock : Fin 4 → Submodule F2 (FourwiseQuotientAmbient A))
    (htriple : ∀ missing,
      complementaryIntersection (completeThreeWiseQuotientRows A removedBlock) missing = ⊥)
    (complement : Submodule F2 (CompleteThreeWiseQuotientAmbient A removedBlock))
    (hdisjoint : Disjoint
      (completeThreeWiseQuotientRows A removedBlock 0 ⊔
        completeThreeWiseQuotientRows A removedBlock 1)
      complement)
    (hsup : completeForm18Core A removedBlock ⊔ complement =
      completeThreeWiseQuotientRows A removedBlock 2)
    (x : CompleteForm18ZIndex A removedBlock →₀ F2) :
    ∃ c ∈ completeForm18Coefficients A removedBlock htriple complement hdisjoint,
      ∀ index, c (Sum.inr (Sum.inr (Sum.inr index))) = x index := by
  let row0 := completeThreeWiseQuotientRows A removedBlock 0
  let row1 := completeThreeWiseQuotientRows A removedBlock 1
  let row2 := completeThreeWiseQuotientRows A removedBlock 2
  let row3 := completeThreeWiseQuotientRows A removedBlock 3
  have hfirstThree := firstThree_completeThreeWiseQuotient_eq_bot A removedBlock htriple
  have hgeom : row1 ≤ (row0 ⊔ row2) ⊔ row3 :=
    (completeThreeWiseQuotient_noFresh A hnormal removedBlock).2.1
  exact FirstThree.zBlock_surjective
    (FirstThree.thirdRowInPairSpan_le_pairSpan row0 row1 row2)
    (FirstThree.pair_thirdRowInPairSpan_inf_eq_bot hfirstThree)
    hdisjoint hsup (Module.Basis.ofVectorSpace F2 complement) hgeom x

end Grassmann.Pseudorandom.NormalForm.Generated
