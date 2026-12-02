import Probability.Average.Basic
import Grassmann.Pseudorandom.Eq30.Reindex.FrequencyDisintegration
import Grassmann.Pseudorandom.Eq30.Diagonal.PaperRowSource

/-!
# Complete equation-(30) outer/live split

The H3 and H4 coordinates removed before the Section 5 normal form are fixed
outside the Fourier expansion.  Only the genuine form-(18) coordinates remain
live, matching the order of operations in TR18-006 Section 7.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean
open NormalForm.Generated
open scoped BigOperators

universe v

section

variable {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}

/-- The outer coordinates fixed before the Section 7 Fourier expansion:
the three-wise-removed blocks followed by the common four-wise block. -/
abbrev NormalForm.Generated.CompleteBasis26.OuterIndex
    (construction : CompleteBasis26 A) :=
  ThreeWiseRemovedBasisIndex construction.removedBlock ⊕
    Fin (Module.finrank F2 (Assembly.generatedFactorFourwiseIntersection A))

/-- The finite enumeration of the live form-(18) carrier supplied by its
constructed basis. -/
@[reducible]
noncomputable def NormalForm.Generated.CompleteBasis26.form18Fintype
    (construction : CompleteBasis26 A) :
    Fintype
      (CompleteForm18Index A construction.removedBlock construction.complement) :=
  FiniteDimensional.fintypeBasisIndex
    (completeForm18SpanBasis
      (A := A) (removedBlock := construction.removedBlock)
      (htriple := construction.tripleIntersectionVanishes)
      (complement := construction.complement)
      (hdisjoint := construction.complement_disjoint))

/-- Basis (26) is exactly the outer H3/H4 coordinates plus the live
form-(18) coordinates, in the order used by the Section 7 analysis. -/
def NormalForm.Generated.CompleteBasis26.outerLiveEquiv
    (construction : CompleteBasis26 A) :
    construction.AmbientIndex ≃
      construction.OuterIndex ⊕
        CompleteForm18Index A construction.removedBlock construction.complement where
  toFun
    | Sum.inl (Sum.inl live) => Sum.inr live
    | Sum.inl (Sum.inr removed) => Sum.inl (Sum.inl removed)
    | Sum.inr common => Sum.inl (Sum.inr common)
  invFun
    | Sum.inl (Sum.inl removed) => Sum.inl (Sum.inr removed)
    | Sum.inl (Sum.inr common) => Sum.inr common
    | Sum.inr live => Sum.inl (Sum.inl live)
  left_inv index := by
    rcases index with (live | removed) | common <;> rfl
  right_inv index := by
    rcases index with (removed | common) | live <;> rfl

end

section

variable {l : ℕ} {idx : Fin (l + 1)}
variable {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}

/-- A completed physical row factor with the H3/H4 assignment fixed and the
form-(18) assignment left live. -/
noncomputable def MainTheorem.Eq30.completeOuterRowFactor
    {V : Type v} [Fintype V] [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (F : HVertex (Fin l) V → ℝ) (row : Fin 4)
    (outer : HVertex construction.OuterIndex V)
    (live : HVertex
      (CompleteForm18Index A construction.removedBlock construction.complement) V) : ℝ :=
  CommonAmbient.Factor.commonAmbientFactor F idx
    (construction.physicalEquation26Rows hnormal) row
    (fun coordinate => Sum.elim outer live
      (construction.outerLiveEquiv
        (construction.ambientIndexEquiv.symm coordinate)))

/-- The live Fourier coefficient of one completed physical row at a fixed
outer assignment. -/
noncomputable def MainTheorem.Eq30.completeOuterRowFourierCoeff
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) (row : Fin 4)
    (outer : HVertex construction.OuterIndex V)
    (liveFrequency :
      CompleteForm18Index A construction.removedBlock construction.complement → V) : ℝ := by
  classical
  letI := construction.form18Fintype
  exact fourierCoeff B
    (MainTheorem.Eq30.completeOuterRowFactor construction hnormal F row outer)
    liveFrequency

/-- The inner form-(18) correlation at a fixed outer H3/H4 assignment. -/
noncomputable def MainTheorem.Eq30.completeFixedOuterCorrelation
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (F : HVertex (Fin l) V → ℝ)
    (outer : HVertex construction.OuterIndex V) : ℝ := by
  classical
  letI := construction.form18Fintype
  exact Probability.avg (fun live =>
    ∏ row : Fin 4,
      MainTheorem.Eq30.completeOuterRowFactor construction hnormal F row outer live)

/-- The paper's outer-static, inner-form-(18) presentation of the complete
equation-(30) correlation. -/
noncomputable def MainTheorem.Eq30.completeOuterLiveCorrelation
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (F : HVertex (Fin l) V → ℝ) : ℝ :=
  Probability.avg (fun outer : HVertex construction.OuterIndex V =>
    MainTheorem.Eq30.completeFixedOuterCorrelation construction hnormal F outer)

/-- The complete equation-(30) correlation is the outer H3/H4 average of the
inner live form-(18) correlation.  This is the paper-faithful starting point
for Lemmas 7.2 and 7.3. -/
theorem MainTheorem.Eq30.completeCorrelation_eq_outerLiveAverage
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (F : HVertex (Fin l) V → ℝ) (hBasis : BasisInvariant F) :
    MainTheorem.Eq30.completeCorrelation construction F =
      MainTheorem.Eq30.completeOuterLiveCorrelation construction hnormal F := by
  classical
  letI := construction.form18Fintype
  rw [MainTheorem.Eq30.completeCorrelation_eq_physicalRows
    construction hnormal F hBasis]
  unfold MainTheorem.Eq30.completeOuterLiveCorrelation
    MainTheorem.Eq30.completeFixedOuterCorrelation
    MainTheorem.Eq30.completeOuterRowFactor
  exact MainTheorem.Eq30.commonAmbientCorrelation_eq_avg_split
    F (construction.physicalEquation26Rows hnormal)
      (construction.ambientIndexEquiv.symm.trans construction.outerLiveEquiv)

/-- The exact four-frequency diagonal of one fixed-outer form-(18) slice. -/
noncomputable def MainTheorem.Eq30.completeFixedOuterFourierDiagonal
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (outer : HVertex construction.OuterIndex V) : ℝ := by
  classical
  letI := construction.form18Fintype
  exact ∑ fourth, ∑ third, ∑ second, ∑ first,
    MainTheorem.Eq30.completeOuterRowFourierCoeff
          construction hnormal B F 0 outer first *
      MainTheorem.Eq30.completeOuterRowFourierCoeff
          construction hnormal B F 1 outer second *
      MainTheorem.Eq30.completeOuterRowFourierCoeff
          construction hnormal B F 2 outer third *
      MainTheorem.Eq30.completeOuterRowFourierCoeff
          construction hnormal B F 3 outer fourth *
      (if ∀ live, first live + second live + third live + fourth live = 0
        then 1 else 0)

/-- Character orthogonality expands a fixed outer slice into its exact
four-frequency diagonal on the live form-(18) carrier. -/
theorem MainTheorem.Eq30.completeFixedOuterCorrelation_eq_fourierDiagonal
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (outer : HVertex construction.OuterIndex V) :
    MainTheorem.Eq30.completeFixedOuterCorrelation construction hnormal F outer =
      MainTheorem.Eq30.completeFixedOuterFourierDiagonal
        construction hnormal B F outer := by
  classical
  letI := construction.form18Fintype
  unfold MainTheorem.Eq30.completeFixedOuterCorrelation
    MainTheorem.Eq30.completeFixedOuterFourierDiagonal
    MainTheorem.Eq30.completeOuterRowFourierCoeff
  rw [show (fun live => ∏ row : Fin 4,
      MainTheorem.Eq30.completeOuterRowFactor construction hnormal F row outer live) =
      fun live =>
        MainTheorem.Eq30.completeOuterRowFactor construction hnormal F 0 outer live *
          MainTheorem.Eq30.completeOuterRowFactor construction hnormal F 1 outer live *
        MainTheorem.Eq30.completeOuterRowFactor construction hnormal F 2 outer live *
          MainTheorem.Eq30.completeOuterRowFactor construction hnormal F 3 outer live by
    funext live
    rw [Fin.prod_univ_four]]
  rw [avg_fourierExpansion_product_four B hB]
  apply Finset.sum_congr rfl
  intro fourth _
  apply Finset.sum_congr rfl
  intro third _
  apply Finset.sum_congr rfl
  intro second _
  apply Finset.sum_congr rfl
  intro first _
  rw [avg_hCharacter_eq_if_forall_eq_zero B hB]

/-- The live form-(18) frequency induced by one original source frequency
through a completed physical row. -/
noncomputable def MainTheorem.Eq30.completeRowLiveFrequency
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (row : Fin 4) (frequency : Fin idx.1 → V) :
    CompleteForm18Index A construction.removedBlock construction.complement → V :=
  fun live =>
    dualFrequencyAction
      (MainTheorem.Boundary.commonAmbientCoeffMap
        (construction.physicalEquation26Rows hnormal) row)
      frequency
      ((construction.ambientIndexEquiv.symm.trans construction.outerLiveEquiv).symm
        (Sum.inr live))

/-- The signed original-source fiber of a fixed-outer completed row
coefficient.  The outer character is retained, as required for the paper's
partial Fourier coefficient. -/
noncomputable def MainTheorem.Eq30.completeRowSourceFiber
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) (row : Fin 4)
    (outer : HVertex construction.OuterIndex V)
    (liveFrequency :
      CompleteForm18Index A construction.removedBlock construction.complement → V) : ℝ := by
  classical
  letI := construction.form18Fintype
  let split := construction.ambientIndexEquiv.symm.trans construction.outerLiveEquiv
  exact deltaFiberValue
    (fun frequency : Fin idx.1 → V =>
      fourierCoeff B (theorem213ZoomLevelTable F idx) frequency *
        hCharacter B
          (fun outerCoordinate =>
            dualFrequencyAction
              (MainTheorem.Boundary.commonAmbientCoeffMap
                (construction.physicalEquation26Rows hnormal) row)
              frequency (split.symm (Sum.inl outerCoordinate))) outer)
    (MainTheorem.Eq30.completeRowLiveFrequency construction hnormal row)
    liveFrequency

/-- A fixed-outer live Fourier coefficient is exactly its signed fiber of
original zoom coefficients. -/
theorem MainTheorem.Eq30.completeOuterRowFactor_fourierCoeff_eq_sourceFiber
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) (row : Fin 4)
    (outer : HVertex construction.OuterIndex V)
    (liveFrequency :
      CompleteForm18Index A construction.removedBlock construction.complement → V) :
    MainTheorem.Eq30.completeOuterRowFourierCoeff
        construction hnormal B F row outer liveFrequency =
      MainTheorem.Eq30.completeRowSourceFiber
        construction hnormal B F row outer liveFrequency := by
  classical
  letI := construction.form18Fintype
  unfold MainTheorem.Eq30.completeOuterRowFourierCoeff
    MainTheorem.Eq30.completeOuterRowFactor
    MainTheorem.Eq30.completeRowSourceFiber
    MainTheorem.Eq30.completeRowLiveFrequency
  exact MainTheorem.Eq30.fixedStaticFourierCoeff_eq_sourceFiber
    B hB F (construction.physicalEquation26Rows hnormal) row
      (construction.ambientIndexEquiv.symm.trans construction.outerLiveEquiv)
      outer liveFrequency

/-- On the completed physical M4 row, the live transport is exactly the
final Section 5 frequency of the restricted physical source. -/
theorem MainTheorem.Eq30.completeFourthLiveFrequency_eq_finalSection5
    {V : Type v} [Fintype V] [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (frequency : Fin idx.1 → V) :
    MainTheorem.Eq30.completeRowLiveFrequency construction hnormal 3 frequency =
      construction.finalSection5Frequency
        (construction.finalFourthSource hnormal frequency) := by
  funext coordinate
  unfold MainTheorem.Eq30.completeRowLiveFrequency
    CompleteBasis26.finalSection5Frequency CompleteBasis26.finalFourthSource
  change dualFrequencyAction
      (MainTheorem.Boundary.commonAmbientCoeffMap
        (construction.physicalEquation26Rows hnormal) 3)
      frequency
      (construction.ambientIndexEquiv (Sum.inl (Sum.inl coordinate))) = _
  exact construction.equation26Fourth_frequency_form18 hnormal frequency coordinate

end

end Grassmann.Pseudorandom
