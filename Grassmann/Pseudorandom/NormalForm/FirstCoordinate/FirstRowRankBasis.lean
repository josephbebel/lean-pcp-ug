import Grassmann.Pseudorandom.NormalForm.FirstCoordinate.FirstRowCoefficientBasis
import Grassmann.Pseudorandom.NormalForm.FirstCoordinate.CompleteFirstPhysicalBasis

/-!
# The physical first-row rank basis

The retained form-(18) family and the H3 block present in M1 but absent from
M3 are embedded in the genuine physical first row.  Their union is independent
and is extended once; the extension is the translated prefix in Lemma 7.2.
-/

noncomputable section

namespace Grassmann.Pseudorandom.NormalForm.Generated

open Boolean

section

variable {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
variable (construction : CompleteBasis26 A)

/-- Raw `v,p,u,y` coefficient coordinates before the Section 5.5 basis changes. -/
abbrev CompleteBasis26.FirstRawForm18Index :=
  construction.FirstVIndex ⊕
    (CompleteForm18PQIndex A construction.removedBlock ⊕
      (CompleteForm18UIndex A construction.removedBlock ⊕
        CompleteForm18YIndex A construction.removedBlock))

/-- The raw M1 interactive-core coordinates `v,p,u`. -/
abbrev CompleteBasis26.FirstRawCoreIndex :=
  construction.FirstVIndex ⊕
    (CompleteForm18PQIndex A construction.removedBlock ⊕
      CompleteForm18UIndex A construction.removedBlock)

/-- The H3 block carried by M1 and omitted by M3, namely the paper's `r13`. -/
abbrev CompleteBasis26.FirstRemovedTailIndex :=
  Fin (threeWiseRemovedCount construction.removedBlock 2)

/-- Coefficients of the complete adapted M1 rank family before prefix extension. -/
abbrev CompleteBasis26.FirstRankCoefficients :=
  (construction.FirstRemovedTailIndex →₀ F2) × construction.FirstForm18Coefficients

/-- Raw H3-plus-form-(18) coordinates before the Section 5.5 basis changes. -/
abbrev CompleteBasis26.FirstRawRankIndex :=
  construction.FirstRemovedTailIndex ⊕ construction.FirstRawForm18Index

/-- Index of the complete adapted M1 rank family before prefix extension. -/
abbrev CompleteBasis26.FirstRankIndex :=
  construction.FirstRemovedTailIndex ⊕ construction.FirstForm18Index

/-- Convert the nested `v,p,u,y` product to its single raw sum-index coordinate space. -/
noncomputable def CompleteBasis26.firstForm18RawEquiv :
    construction.FirstForm18Coefficients ≃ₗ[F2]
      (construction.FirstRawForm18Index →₀ F2) :=
  let uY := (Finsupp.sumFinsuppLEquivProdFinsupp F2).symm
  let pUY := ((LinearEquiv.refl F2 _).prodCongr uY).trans
    (Finsupp.sumFinsuppLEquivProdFinsupp F2).symm
  ((LinearEquiv.refl F2 _).prodCongr pUY).trans
    (Finsupp.sumFinsuppLEquivProdFinsupp F2).symm

/-- Convert the H3/form-(18) product to one finitely supported rank coordinate. -/
noncomputable def CompleteBasis26.firstRankRawEquiv :
    construction.FirstRankCoefficients ≃ₗ[F2]
      (construction.FirstRawRankIndex →₀ F2) :=
  ((LinearEquiv.refl F2 _).prodCongr construction.firstForm18RawEquiv).trans
    (Finsupp.sumFinsuppLEquivProdFinsupp F2).symm

/-- Reassociate `v,p,u,y` so the three interactive-core blocks precede `y`. -/
def CompleteBasis26.firstRawForm18Reassoc :
    construction.FirstRawForm18Index ≃
      construction.FirstRawCoreIndex ⊕
        CompleteForm18YIndex A construction.removedBlock where
  toFun
    | Sum.inl v => Sum.inl (Sum.inl v)
    | Sum.inr (Sum.inl p) => Sum.inl (Sum.inr (Sum.inl p))
    | Sum.inr (Sum.inr (Sum.inl u)) => Sum.inl (Sum.inr (Sum.inr u))
    | Sum.inr (Sum.inr (Sum.inr y)) => Sum.inr y
  invFun
    | Sum.inl (Sum.inl v) => Sum.inl v
    | Sum.inl (Sum.inr (Sum.inl p)) => Sum.inr (Sum.inl p)
    | Sum.inl (Sum.inr (Sum.inr u)) => Sum.inr (Sum.inr (Sum.inl u))
    | Sum.inr y => Sum.inr (Sum.inr (Sum.inr y))
  left_inv index := by rcases index with v | p | u | y <;> rfl
  right_inv index := by rcases index with (v | p | u) | y <;> rfl

/-- Embed `v,p,u` into the first half of the complete interactive core. -/
def CompleteBasis26.firstRawCoreToFull :
    construction.FirstRawCoreIndex →
      FirstThree.CoreVariableIndex
        (completeThreeWiseQuotientRows A construction.removedBlock 0)
        (completeThreeWiseQuotientRows A construction.removedBlock 1)
        (completeForm18Core A construction.removedBlock) :=
  Sum.map id Sum.inl

/-- The raw M1 interactive-core embedding is injective. -/
theorem CompleteBasis26.firstRawCoreToFull_injective :
    Function.Injective construction.firstRawCoreToFull :=
  Function.Injective.sumMap Function.injective_id Sum.inl_injective

/-- Place a raw M1 `v,p,u,y` coordinate in the complete form-(18) index. -/
def CompleteBasis26.firstRawForm18ToFull :
    construction.FirstRawForm18Index →
      CompleteForm18Index A construction.removedBlock construction.complement :=
  Sum.inr ∘
    Sum.map construction.firstRawCoreToFull Sum.inl ∘
      construction.firstRawForm18Reassoc

/-- The four raw M1 form-(18) branches occupy distinct complete coordinates. -/
theorem CompleteBasis26.firstRawForm18ToFull_injective :
    Function.Injective construction.firstRawForm18ToFull := by
  change Function.Injective
    (Sum.inr ∘ Sum.map construction.firstRawCoreToFull Sum.inl ∘
      construction.firstRawForm18Reassoc)
  exact Sum.inr_injective.comp
    ((Function.Injective.sumMap construction.firstRawCoreToFull_injective
      Sum.inl_injective).comp construction.firstRawForm18Reassoc.injective)

/-- Every embedded raw `v,p,u,y` coordinate is carried by M1. -/
theorem CompleteBasis26.firstRawForm18ToFull_isFirstRow
    (index : construction.FirstRawForm18Index) :
    FirstThree.coreTailFullVariableIsFirstRow
      (construction.firstRawForm18ToFull index) := by
  rcases index with v | p | u | y <;>
    simp [CompleteBasis26.firstRawForm18ToFull,
      CompleteBasis26.firstRawForm18Reassoc,
      CompleteBasis26.firstRawCoreToFull,
      FirstThree.coreTailFullVariableIsFirstRow]

/-- Locate every complete adapted rank coordinate in the physical M1 basis. -/
def CompleteBasis26.firstRankToPhysicalIndex :
    construction.FirstRawRankIndex → construction.FirstIndex
  | Sum.inl index =>
      ⟨Sum.inl (Sum.inr ⟨2, index⟩), by
        change (0 : Fin 4) ≠ 2
        decide⟩
  | Sum.inr index =>
      ⟨Sum.inl (Sum.inl (construction.firstRawForm18ToFull index)), by
        exact construction.firstRawForm18ToFull_isFirstRow index⟩

/-- Distinct H3 and raw form-(18) coordinates occupy distinct M1 basis positions. -/
theorem CompleteBasis26.firstRankToPhysicalIndex_injective :
    Function.Injective construction.firstRankToPhysicalIndex := by
  intro left right h
  apply Subtype.ext_iff.mp at h
  rcases left with h3 | form <;> rcases right with h3' | form'
  · simpa [CompleteBasis26.firstRankToPhysicalIndex] using h
  · simp [CompleteBasis26.firstRankToPhysicalIndex] at h
  · simp [CompleteBasis26.firstRankToPhysicalIndex] at h
  · have hform : construction.firstRawForm18ToFull form =
        construction.firstRawForm18ToFull form' := by
      simpa [CompleteBasis26.firstRankToPhysicalIndex] using h
    exact congrArg Sum.inr (construction.firstRawForm18ToFull_injective hform)

/-- Embed complete adapted rank coefficients in the coordinate space of the physical M1 basis. -/
noncomputable def CompleteBasis26.firstRankCoordinateMap :
    construction.FirstRankCoefficients →ₗ[F2]
      (construction.FirstIndex →₀ F2) :=
  (Finsupp.lmapDomain F2 F2 construction.firstRankToPhysicalIndex).comp
    construction.firstRankRawEquiv.toLinearMap

/-- The physical rank-coordinate embedding loses no coefficient information. -/
theorem CompleteBasis26.firstRankCoordinateMap_injective :
    Function.Injective construction.firstRankCoordinateMap := by
  intro left right h
  change Finsupp.mapDomain construction.firstRankToPhysicalIndex
      (construction.firstRankRawEquiv left) =
    Finsupp.mapDomain construction.firstRankToPhysicalIndex
      (construction.firstRankRawEquiv right) at h
  exact construction.firstRankRawEquiv.injective
    (Finsupp.mapDomain_injective construction.firstRankToPhysicalIndex_injective h)

/-- The complete H3-plus-form-(18) adapted basis of the M1 rank coefficients. -/
noncomputable def CompleteBasis26.firstRankBasis
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing) :
    Module.Basis construction.FirstRankIndex F2 construction.FirstRankCoefficients :=
  (Finsupp.basisSingleOne (R := F2) (ι := construction.FirstRemovedTailIndex)).prod
    (construction.firstForm18Basis hnormal)

/-- The complete adapted rank family, realized in the genuine physical M1 rowspace. -/
noncomputable def CompleteBasis26.firstRankVector
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing) :
    construction.FirstRankIndex → Assembly.generatedFactorRowSpace A 0 :=
  fun index => construction.physicalFirstBasis.repr.symm
    (construction.firstRankCoordinateMap (construction.firstRankBasis hnormal index))

/-- The complete adapted physical M1 rank family is linearly independent. -/
theorem CompleteBasis26.firstRankVector_linearIndependent
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing) :
    LinearIndependent F2 (construction.firstRankVector hnormal) := by
  let lift : construction.FirstRankCoefficients →ₗ[F2]
      Assembly.generatedFactorRowSpace A 0 :=
    construction.physicalFirstBasis.repr.symm.toLinearMap.comp
      construction.firstRankCoordinateMap
  have hlift : Function.Injective lift :=
    construction.physicalFirstBasis.repr.symm.injective.comp
      construction.firstRankCoordinateMap_injective
  exact (construction.firstRankBasis hnormal).linearIndependent.map' lift
    (LinearMap.ker_eq_bot.mpr hlift)

/-- The physical active index in the paper order `tail + (shared + private)`. -/
abbrev CompleteBasis26.FirstActiveRankIndex :=
  (construction.FirstRemovedTailIndex ⊕ construction.FirstTailForm18Index) ⊕
    (construction.FirstSharedIndex ⊕ construction.FirstPrivateIndex)

/-- Locate the paper-ordered active rows in the complete adapted rank family. -/
def CompleteBasis26.firstActiveRankToFull :
    construction.FirstActiveRankIndex → construction.FirstRankIndex :=
  (Sum.map id construction.firstActiveToFull) ∘
    (Equiv.sumAssoc construction.FirstRemovedTailIndex
      construction.FirstTailForm18Index
      (construction.FirstSharedIndex ⊕ construction.FirstPrivateIndex))

/-- The paper-ordered active rank location is injective. -/
theorem CompleteBasis26.firstActiveRankToFull_injective :
    Function.Injective construction.firstActiveRankToFull :=
  (Function.Injective.sumMap Function.injective_id
    construction.firstActiveToFull_injective).comp
      (Equiv.sumAssoc construction.FirstRemovedTailIndex
        construction.FirstTailForm18Index
        (construction.FirstSharedIndex ⊕ construction.FirstPrivateIndex)).injective

/-- The retained Lemma 7.2 M1 family in the physical first rowspace. -/
noncomputable def CompleteBasis26.firstActiveRankVector
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing) :
    construction.FirstActiveRankIndex → Assembly.generatedFactorRowSpace A 0 :=
  construction.firstRankVector hnormal ∘ construction.firstActiveRankToFull

/-- The retained physical Lemma 7.2 M1 family is linearly independent. -/
theorem CompleteBasis26.firstActiveRankVector_linearIndependent
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing) :
    LinearIndependent F2 (construction.firstActiveRankVector hnormal) :=
  (construction.firstRankVector_linearIndependent hnormal).comp
    construction.firstActiveRankToFull
    construction.firstActiveRankToFull_injective

/-- The translated-prefix index complementing all retained Lemma 7.2 rows. -/
noncomputable abbrev CompleteBasis26.FirstPrefixIndex
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing) : Type :=
  Module.Basis.sumExtendIndex
    (construction.firstActiveRankVector_linearIndependent hnormal)

/-- The physical M1 basis in exact Lemma 3.20 source order. -/
noncomputable def CompleteBasis26.firstLemma320Basis
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing) :
    Module.Basis
      (construction.FirstPrefixIndex hnormal ⊕ construction.FirstActiveRankIndex)
      F2 (Assembly.generatedFactorRowSpace A 0) :=
  (Module.Basis.sumExtend
    (construction.firstActiveRankVector_linearIndependent hnormal)).reindex
      (Equiv.sumComm construction.FirstActiveRankIndex
        (construction.FirstPrefixIndex hnormal))

/-- Every non-prefix row of the completed basis is the corresponding semantic active row. -/
theorem CompleteBasis26.firstLemma320Basis_active
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (index : construction.FirstActiveRankIndex) :
    construction.firstLemma320Basis hnormal
        (Sum.inr (α := construction.FirstPrefixIndex hnormal) index) =
      construction.firstActiveRankVector hnormal index := by
  unfold CompleteBasis26.firstLemma320Basis
  rw [Module.Basis.reindex_apply]
  exact FinePartition.sumExtend_inl_eq
    (construction.firstActiveRankVector_linearIndependent hnormal) index

end

end Grassmann.Pseudorandom.NormalForm.Generated
