import Grassmann.Pseudorandom.NormalForm.FourthCoordinate.CompleteA11Basis

/-!
# The triangular A11/A12 clearing shear

The normalized A11 rows differ from their cleared forms by linear combinations
of the retained A12 rows.  This file records those combinations in the exact
rest coordinates of the combined A7/A11 basis and applies the resulting
invertible triangular shear.  It then performs the paper's final regrouping:
the residual-image family enlarges A12, while only the residual kernel remains
in A11.
-/

noncomputable section

namespace Grassmann.Pseudorandom.NormalForm.Generated

open Boolean

section

variable {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
variable {removedBlock : Fin 4 → Submodule F2 (FourwiseQuotientAmbient A)}
variable {htriple : ∀ missing,
  complementaryIntersection (completeThreeWiseQuotientRows A removedBlock) missing = ⊥}
variable {complement : Submodule F2 (CompleteThreeWiseQuotientAmbient A removedBlock)}
variable {hdisjoint : Disjoint
  (completeThreeWiseQuotientRows A removedBlock 0 ⊔
    completeThreeWiseQuotientRows A removedBlock 1)
  complement}
variable (fourth : CompleteFourthNormalForm
  A removedBlock htriple complement hdisjoint)

/-- The A12 rest coordinates needed to clear a normalized A11 coordinate
vector. -/
noncomputable def CompleteFourthNormalForm.a11CorrectionCoordinates :
    (fourth.A11NormalizedIndex →₀ F2) →ₗ[F2] (fourth.A11RestIndex →₀ F2) :=
  (Finsupp.lmapDomain F2 F2 fourth.a12AsA11RestIndex).comp
    ((completeVUWRangeBasis A removedBlock htriple complement hdisjoint).repr.toLinearMap.comp
        (fourth.a11A12Component.comp
          fourth.a11NormalizedBasis.repr.symm.toLinearMap))

/-- On a normalized A11 unit coordinate, the correction coordinates are
exactly the A12 coordinates of its attained component. -/
theorem CompleteFourthNormalForm.a11CorrectionCoordinates_single
    (index : fourth.A11NormalizedIndex) :
    fourth.a11CorrectionCoordinates (Finsupp.single index 1) =
      Finsupp.mapDomain fourth.a12AsA11RestIndex
        ((completeVUWRangeBasis A removedBlock htriple complement hdisjoint).repr
            (fourth.a11A12Component (fourth.a11NormalizedBasis index))) := by
  change Finsupp.mapDomain fourth.a12AsA11RestIndex
      ((completeVUWRangeBasis A removedBlock htriple complement hdisjoint).repr
          (fourth.a11A12Component
            (fourth.a11NormalizedBasis.repr.symm (Finsupp.single index 1)))) = _
  exact congrArg
    (fun x : fourth.a11Span =>
      Finsupp.mapDomain fourth.a12AsA11RestIndex
        ((completeVUWRangeBasis A removedBlock htriple complement hdisjoint).repr
            (fourth.a11A12Component x)))
    (fourth.a11NormalizedBasis.repr_symm_single_one index)

/-- In the combined normalized basis, an A12 lift has only the corresponding
A12 rest coordinates. -/
theorem CompleteFourthNormalForm.a7A11NormalizedRepr_a12Lift
    (x : completeA12USpace (A := A) (removedBlock := removedBlock)
      (htriple := htriple) (complement := complement) (hdisjoint := hdisjoint)) :
    fourth.a7A11NormalizedRepr (fourth.a12Lift x) =
      Finsupp.mapDomain
        (fun index => Sum.inl (fourth.a12AsA11RestIndex index))
        ((completeVUWRangeBasis A removedBlock htriple complement hdisjoint).repr x) := by
  let rangeBasis := completeVUWRangeBasis A removedBlock htriple complement hdisjoint
  let left : completeA12USpace (A := A) (removedBlock := removedBlock)
        (htriple := htriple) (complement := complement) (hdisjoint := hdisjoint) →ₗ[F2]
      (fourth.A7A11NormalizedIndex →₀ F2) :=
    fourth.a7A11NormalizedRepr.toLinearMap.comp fourth.a12Lift
  let right : completeA12USpace (A := A) (removedBlock := removedBlock)
        (htriple := htriple) (complement := complement) (hdisjoint := hdisjoint) →ₗ[F2]
      (fourth.A7A11NormalizedIndex →₀ F2) :=
    (Finsupp.lmapDomain F2 F2
      (fun index => Sum.inl (fourth.a12AsA11RestIndex index))).comp
        rangeBasis.repr.toLinearMap
  change left x = right x
  apply LinearMap.congr_fun (rangeBasis.ext ?_) x
  intro index
  have hlift : fourth.a12Lift (rangeBasis index) = fourth.a12Coefficient index :=
    rangeBasis.constr_basis F2 fourth.a12Coefficient index
  have hbasis : fourth.a7A11NormalizedBasis
      (Sum.inl (fourth.a12AsA11RestIndex index)) = fourth.a12Coefficient index := by
    rw [fourth.a7A11NormalizedBasis_rest]
    exact fourth.a11RestVector_a12 index
  dsimp only [left, right, LinearMap.comp_apply]
  rw [hlift, ← hbasis]
  change fourth.a7A11NormalizedBasis.repr
      (fourth.a7A11NormalizedBasis
        (Sum.inl (fourth.a12AsA11RestIndex index))) = _
  rw [fourth.a7A11NormalizedBasis.repr_self]
  calc
    Finsupp.single (Sum.inl (fourth.a12AsA11RestIndex index)) 1 =
        (Finsupp.lmapDomain F2 F2
          (fun index => Sum.inl (fourth.a12AsA11RestIndex index)))
          (Finsupp.single index 1) := by
      rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    _ = _ := congrArg
      (Finsupp.lmapDomain F2 F2
        (fun index => Sum.inl (fourth.a12AsA11RestIndex index)))
      (rangeBasis.repr_self index).symm

/-- The A12 correction of a normalized A11 basis row occupies exactly its
named rest coordinates. -/
theorem CompleteFourthNormalForm.a7A11NormalizedRepr_a11Correction
    (index : fourth.A11NormalizedIndex) :
    fourth.a7A11NormalizedRepr
        (fourth.a12Lift
          (fourth.a11A12Component (fourth.a11NormalizedBasis index))) =
      Finsupp.mapDomain Sum.inl
        (fourth.a11CorrectionCoordinates (Finsupp.single index 1)) := by
  let rangeBasis := completeVUWRangeBasis A removedBlock htriple complement hdisjoint
  calc
    fourth.a7A11NormalizedRepr
          (fourth.a12Lift
            (fourth.a11A12Component (fourth.a11NormalizedBasis index))) =
        Finsupp.mapDomain
          (fun a12 => Sum.inl (fourth.a12AsA11RestIndex a12))
          (rangeBasis.repr
            (fourth.a11A12Component (fourth.a11NormalizedBasis index))) :=
      fourth.a7A11NormalizedRepr_a12Lift _
    _ = Finsupp.mapDomain Sum.inl
        (Finsupp.mapDomain fourth.a12AsA11RestIndex
          (rangeBasis.repr
            (fourth.a11A12Component (fourth.a11NormalizedBasis index)))) := by
      rw [← Finsupp.mapDomain_comp]
      rfl
    _ = _ := congrArg (Finsupp.mapDomain Sum.inl)
      (fourth.a11CorrectionCoordinates_single index).symm

/-- The invertible product shear adding the A12 correction of the A11
coordinate to the rest coordinate. -/
noncomputable def CompleteFourthNormalForm.a11ClearingProductShear :
    ((fourth.A11RestIndex →₀ F2) × (fourth.A11NormalizedIndex →₀ F2)) ≃ₗ[F2]
      ((fourth.A11RestIndex →₀ F2) × (fourth.A11NormalizedIndex →₀ F2)) where
  toFun pair := (pair.1 + fourth.a11CorrectionCoordinates pair.2, pair.2)
  invFun pair := (pair.1 - fourth.a11CorrectionCoordinates pair.2, pair.2)
  left_inv pair := by
    ext <;> simp
  right_inv pair := by
    ext <;> simp
  map_add' left right := by
    apply Prod.ext
    · change left.1 + right.1 + fourth.a11CorrectionCoordinates (left.2 + right.2) =
        left.1 + fourth.a11CorrectionCoordinates left.2 +
          (right.1 + fourth.a11CorrectionCoordinates right.2)
      rw [map_add]
      abel
    · rfl
  map_smul' scalar pair := by
    apply Prod.ext
    · change scalar • pair.1 + fourth.a11CorrectionCoordinates (scalar • pair.2) =
        scalar • (pair.1 + fourth.a11CorrectionCoordinates pair.2)
      rw [map_smul, smul_add]
    · rfl

/-- The clearing shear transported back to sum-Finsupp coordinates. -/
noncomputable def CompleteFourthNormalForm.a11ClearingCoordinates :
    (fourth.A7A11NormalizedIndex →₀ F2) ≃ₗ[F2]
      (fourth.A7A11NormalizedIndex →₀ F2) :=
  (Finsupp.sumFinsuppLEquivProdFinsupp F2).trans
    (fourth.a11ClearingProductShear.trans
      (Finsupp.sumFinsuppLEquivProdFinsupp F2).symm)

/-- The clearing shear fixes every non-A11 unit coordinate. -/
theorem CompleteFourthNormalForm.a11ClearingCoordinates_single_rest
    (index : fourth.A11RestIndex) :
    fourth.a11ClearingCoordinates (Finsupp.single (Sum.inl index) 1) =
      Finsupp.single (Sum.inl index) 1 := by
  ext target
  rcases target with rest | a11
  · simp [CompleteFourthNormalForm.a11ClearingCoordinates,
      CompleteFourthNormalForm.a11ClearingProductShear]
  · simp [CompleteFourthNormalForm.a11ClearingCoordinates,
      CompleteFourthNormalForm.a11ClearingProductShear]

/-- The shear sends a cleared A11 coordinate vector to its unit A11
coordinate. -/
theorem CompleteFourthNormalForm.a11ClearingCoordinates_cleared_unit
    (index : fourth.A11NormalizedIndex) :
    fourth.a11ClearingCoordinates
        (Finsupp.single (Sum.inr index) 1 -
          Finsupp.mapDomain Sum.inl
            (fourth.a11CorrectionCoordinates (Finsupp.single index 1))) =
      Finsupp.single (Sum.inr index) 1 := by
  classical
  let split : (fourth.A7A11NormalizedIndex →₀ F2) ≃ₗ[F2]
      ((fourth.A11RestIndex →₀ F2) × (fourth.A11NormalizedIndex →₀ F2)) :=
    Finsupp.sumFinsuppLEquivProdFinsupp F2
  let correction : fourth.A11RestIndex →₀ F2 :=
    fourth.a11CorrectionCoordinates (Finsupp.single index 1)
  have hsplit : split
      (Finsupp.single (Sum.inr index) 1 - Finsupp.mapDomain Sum.inl correction) =
      (-correction, Finsupp.single index 1) := by
    apply Prod.ext
    · ext rest
      simp [split]
      rw [Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
    · ext a11
      simp [split]
      rw [Finsupp.mapDomain_of_notMem_range _ _ (by simp)]
      rw [Finsupp.single_apply, Finsupp.single_apply]
      simp
  apply split.injective
  simp only [CompleteFourthNormalForm.a11ClearingCoordinates,
    LinearEquiv.trans_apply]
  rw [hsplit]
  apply Prod.ext
  · simp [CompleteFourthNormalForm.a11ClearingProductShear, correction]
  · simp [CompleteFourthNormalForm.a11ClearingProductShear, split]

/-- Indices of the former A11 rows whose residual coordinate is nonzero.  In
Step 3 of Section 5.5 these rows are moved into the enlarged A12 block. -/
abbrev CompleteFourthNormalForm.A12ExtensionIndex :=
  Fin (Module.finrank F2 (LinearMap.range fourth.a11GraphMap))

/-- Indices of the zero-residual rows retained as the final A11 block. -/
abbrev CompleteFourthNormalForm.FinalA11Index :=
  Fin (Module.finrank F2 (LinearMap.ker fourth.a11GraphMap))

/-- The enlarged A12 side consists of all previous non-A11 indices together
with the residual-image rows moved out of A11. -/
abbrev CompleteFourthNormalForm.ExtendedA12Index :=
  fourth.A11RestIndex ⊕ fourth.A12ExtensionIndex

/-- The paper-faithful final Section 5.5 grouping: enlarged A12 on the left and
the zero-residual A11 kernel on the right. -/
abbrev CompleteFourthNormalForm.FinalSection5Index :=
  fourth.ExtendedA12Index ⊕ fourth.FinalA11Index

/-- Reassociate the normalized coordinates according to the final A12/A11
grouping from Step 3. -/
def CompleteFourthNormalForm.finalSection5IndexEquiv :
    fourth.A7A11NormalizedIndex ≃ fourth.FinalSection5Index where
  toFun
    | Sum.inl rest => Sum.inl (Sum.inl rest)
    | Sum.inr (Sum.inl image) => Sum.inl (Sum.inr image)
    | Sum.inr (Sum.inr kernel) => Sum.inr kernel
  invFun
    | Sum.inl (Sum.inl rest) => Sum.inl rest
    | Sum.inl (Sum.inr image) => Sum.inr (Sum.inl image)
    | Sum.inr kernel => Sum.inr (Sum.inr kernel)
  left_inv index := by
    rcases index with (rest | image | kernel) <;> rfl
  right_inv index := by
    rcases index with ((rest | image) | kernel) <;> rfl

/-- The coordinate reindexing that moves the residual-image family into the
enlarged A12 block. -/
noncomputable def CompleteFourthNormalForm.finalSection5ReindexCoordinates :
    (fourth.A7A11NormalizedIndex →₀ F2) ≃ₗ[F2]
      (fourth.FinalSection5Index →₀ F2) :=
  Finsupp.domLCongr fourth.finalSection5IndexEquiv

/-- The final complete coefficient representation after both paper basis
changes, A12 clearing, and the final A12/A11 regrouping. -/
noncomputable def CompleteFourthNormalForm.finalSection5Repr :
    completeForm18Coefficients A removedBlock htriple complement hdisjoint ≃ₗ[F2]
      (fourth.FinalSection5Index →₀ F2) :=
  fourth.a7A11NormalizedRepr.trans
    (fourth.a11ClearingCoordinates.trans fourth.finalSection5ReindexCoordinates)

/-- The complete Section 5.5 coefficient basis after the A7 and A11 changes,
with the residual-image family incorporated into A12. -/
noncomputable def CompleteFourthNormalForm.finalSection5Basis :
    Module.Basis fourth.FinalSection5Index F2
      (completeForm18Coefficients A removedBlock htriple complement hdisjoint) :=
  Module.Basis.ofRepr fourth.finalSection5Repr

/-- Every rest vector is unchanged in the final Section 5.5 basis. -/
theorem CompleteFourthNormalForm.finalSection5Basis_rest
    (index : fourth.A11RestIndex) :
    fourth.finalSection5Basis (Sum.inl (Sum.inl index)) =
      fourth.a11RestVector index := by
  apply fourth.finalSection5Repr.injective
  change fourth.finalSection5Basis.repr
      (fourth.finalSection5Basis (Sum.inl (Sum.inl index))) = _
  rw [fourth.finalSection5Basis.repr_self]
  rw [← fourth.a7A11NormalizedBasis_rest]
  change Finsupp.single (Sum.inl (Sum.inl index)) 1 =
    fourth.finalSection5ReindexCoordinates
      (fourth.a11ClearingCoordinates
        (fourth.a7A11NormalizedBasis.repr
          (fourth.a7A11NormalizedBasis (Sum.inl index))))
  rw [fourth.a7A11NormalizedBasis.repr_self]
  rw [fourth.a11ClearingCoordinates_single_rest]
  simp [CompleteFourthNormalForm.finalSection5ReindexCoordinates,
    CompleteFourthNormalForm.finalSection5IndexEquiv]

/-- A residual-image row becomes a basis vector of the enlarged A12 block. -/
theorem CompleteFourthNormalForm.finalSection5Basis_a12Extension
    (index : fourth.A12ExtensionIndex) :
    fourth.finalSection5Basis (Sum.inl (Sum.inr index)) =
      fourth.a11ClearedCoefficient (Sum.inl index) := by
  apply fourth.finalSection5Repr.injective
  change fourth.finalSection5Basis.repr
      (fourth.finalSection5Basis (Sum.inl (Sum.inr index))) = _
  rw [fourth.finalSection5Basis.repr_self]
  rw [CompleteFourthNormalForm.a11ClearedCoefficient]
  let normalized : completeForm18Coefficients A removedBlock htriple complement hdisjoint :=
    fourth.a11NormalizedBasis (Sum.inl index)
  let correction : completeForm18Coefficients A removedBlock htriple complement hdisjoint :=
    fourth.a12Lift (fourth.a11A12Component (fourth.a11NormalizedBasis (Sum.inl index)))
  change Finsupp.single (Sum.inl (Sum.inr index)) 1 =
    fourth.finalSection5ReindexCoordinates
      (fourth.a11ClearingCoordinates
        (fourth.a7A11NormalizedRepr (normalized - correction)))
  have hrepr : fourth.a7A11NormalizedRepr (normalized - correction) =
      fourth.a7A11NormalizedRepr normalized -
        fourth.a7A11NormalizedRepr correction :=
    fourth.a7A11NormalizedRepr.map_sub normalized correction
  rw [hrepr]
  dsimp only [normalized, correction]
  rw [← fourth.a7A11NormalizedBasis_a11]
  rw [show fourth.a7A11NormalizedRepr
      (fourth.a7A11NormalizedBasis (Sum.inr (Sum.inl index))) =
        Finsupp.single (Sum.inr (Sum.inl index)) 1 by
    change fourth.a7A11NormalizedBasis.repr
      (fourth.a7A11NormalizedBasis (Sum.inr (Sum.inl index))) = _
    exact fourth.a7A11NormalizedBasis.repr_self (Sum.inr (Sum.inl index))]
  rw [fourth.a7A11NormalizedRepr_a11Correction]
  rw [fourth.a11ClearingCoordinates_cleared_unit]
  simp [CompleteFourthNormalForm.finalSection5ReindexCoordinates,
    CompleteFourthNormalForm.finalSection5IndexEquiv]

/-- The final A11 block consists exactly of the A12-cleared zero-residual
kernel family. -/
theorem CompleteFourthNormalForm.finalSection5Basis_a11
    (index : fourth.FinalA11Index) :
    fourth.finalSection5Basis (Sum.inr index) =
      fourth.a11ClearedCoefficient (Sum.inr index) := by
  apply fourth.finalSection5Repr.injective
  change fourth.finalSection5Basis.repr
      (fourth.finalSection5Basis (Sum.inr index)) = _
  rw [fourth.finalSection5Basis.repr_self]
  rw [CompleteFourthNormalForm.a11ClearedCoefficient]
  let normalized : completeForm18Coefficients A removedBlock htriple complement hdisjoint :=
    fourth.a11NormalizedBasis (Sum.inr index)
  let correction : completeForm18Coefficients A removedBlock htriple complement hdisjoint :=
    fourth.a12Lift (fourth.a11A12Component (fourth.a11NormalizedBasis (Sum.inr index)))
  change Finsupp.single (Sum.inr index) 1 =
    fourth.finalSection5ReindexCoordinates
      (fourth.a11ClearingCoordinates
        (fourth.a7A11NormalizedRepr (normalized - correction)))
  have hrepr : fourth.a7A11NormalizedRepr (normalized - correction) =
      fourth.a7A11NormalizedRepr normalized -
        fourth.a7A11NormalizedRepr correction :=
    fourth.a7A11NormalizedRepr.map_sub normalized correction
  rw [hrepr]
  dsimp only [normalized, correction]
  rw [← fourth.a7A11NormalizedBasis_a11]
  rw [show fourth.a7A11NormalizedRepr
      (fourth.a7A11NormalizedBasis (Sum.inr (Sum.inr index))) =
        Finsupp.single (Sum.inr (Sum.inr index)) 1 by
    change fourth.a7A11NormalizedBasis.repr
      (fourth.a7A11NormalizedBasis (Sum.inr (Sum.inr index))) = _
    exact fourth.a7A11NormalizedBasis.repr_self (Sum.inr (Sum.inr index))]
  rw [fourth.a7A11NormalizedRepr_a11Correction]
  refine Eq.trans ?_ (congrArg fourth.finalSection5ReindexCoordinates
    (fourth.a11ClearingCoordinates_cleared_unit (Sum.inr index))).symm
  simp [CompleteFourthNormalForm.finalSection5ReindexCoordinates,
    CompleteFourthNormalForm.finalSection5IndexEquiv]

end

end Grassmann.Pseudorandom.NormalForm.Generated
