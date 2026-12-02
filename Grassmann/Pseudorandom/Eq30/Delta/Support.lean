import Grassmann.Pseudorandom.Basis26.FirstRowSupport.DeltaSupport
import Grassmann.Pseudorandom.Basis26.SecondRowSupport.DeltaSupport
import Grassmann.Pseudorandom.Eq30.StaticBatch.QDelta
import Grassmann.Pseudorandom.Eq30.StaticBatch.Character
import Grassmann.Pseudorandom.Eq30.Psi.BatchSum

/-!
# Support of the `M₁` and `M₂` frequencies on the `Δ_{[2:m]}` blocks

Part of the derivation of equation (30) in Section 7 of Khot–Minzer–Safra (KMS), "Pseudorandom
sets in Grassmann graph have near-perfect expansion" (ECCC TR18-006). In basis (26) the static
`Δ_{[2:m]}` coordinates come in two blocks, `p_{Δ[2:m]}` and `q_{Δ[2:m]}`. Every vector of the
`M₁` row vanishes on the `q` block and every vector of the `M₂` row on the `p` block. Hence the
`M₁` factors do not depend on the `q_{Δ[2:m]}` values and the `M₂` factors do not depend on the
`p_{Δ[2:m]}` values, which is the independence the `Δ_{[2:m]}` Cauchy–Schwarz step needs.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v w

/-- For rows with the rowspaces of `paperRows`, the `M₁` fiber value `deltaFiberValue` does not
change when the `q_{Δ[2:m]}` batch `deltaQ` is replaced by `deltaQ'`. -/
theorem MainTheorem.Eq30.firstRowFiber_qDelta_independent
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {Target : Type w} [DecidableEq Target]
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (hrows : ∀ s : Fin 4,
      (data.paperRows hnormal s).rowSpace = (rows s).rowSpace)
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V)
    (psiValues : MainTheorem.Eq30.StaticPsi data V)
    (deltaP deltaQ deltaQ' : MainTheorem.Eq30.StaticDelta data V)
    (sourceFrequency : (Fin idx.1 → V) → Target) (target : Target) :
    deltaFiberValue
        (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 0
          (MainTheorem.Eq30.staticAssignmentOfBatches data V outer gammaBarValues
            psiValues deltaP deltaQ)) sourceFrequency target =
      deltaFiberValue
        (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 0
          (MainTheorem.Eq30.staticAssignmentOfBatches data V outer gammaBarValues
            psiValues deltaP deltaQ')) sourceFrequency target := by
  classical
  have hqFrequency (frequency : Fin idx.1 → V)
      (delta : Fin data.source.deltaTailCount) :
      MainTheorem.Eq30.paperRowSourceStaticFrequency data rows 0 frequency
          (data.source.qDeltaStaticIndex A delta) = 0 := by
    unfold MainTheorem.Eq30.paperRowSourceStaticFrequency dualFrequencyAction
    apply Finset.sum_eq_zero
    intro k _
    rw [MainTheorem.Boundary.commonAmbientCoeffMap]
    have hx :
        ((rows 0 : (Fin idx.1 → F2) →ₗ[F2]
          (Fin data.paperDimension → F2)) (Pi.single k 1)) ∈
            (data.paperRows hnormal 0).rowSpace := by
      rw [hrows 0]
      exact LinearMap.mem_range_self
        (rows 0 : (Fin idx.1 → F2) →ₗ[F2]
          (Fin data.paperDimension → F2)) (Pi.single k 1)
    change ((rows 0 : (Fin idx.1 → F2) →ₗ[F2]
        (Fin data.paperDimension → F2)) (Pi.single k 1)) ∈
      (data.paperRow hnormal (data.HN.normalForm.C 0)).rowSpace at hx
    rw [data.paperRow_rowSpace] at hx
    rcases hx with ⟨z, hz, hzx⟩
    rw [← hzx]
    have hcoordinate :
        data.paperCoordinateEquiv hnormal z
            (data.paperSplit.symm
              (Sum.inl (data.source.qDeltaStaticIndex A delta))) = 0 :=
      (data.paperCoordinateEquiv_apply_static hnormal z
        (data.source.qDeltaStaticIndex A delta)).trans
        (data.source.firstRow_qDelta_eq_zero A hnormal data.hUsup
          ⟨z, data.HN.normalForm.rowSpace_eq 0 ▸ hz⟩ delta)
    change data.paperCoordinateEquiv hnormal z
        (data.paperSplit.symm
          (Sum.inl (data.source.qDeltaStaticIndex A delta))) • frequency k = 0
    rw [hcoordinate]
    simp
  unfold deltaFiberValue
  apply Finset.sum_congr rfl
  intro frequency _
  by_cases hsource : sourceFrequency frequency = target
  · simp only [hsource, ite_true]
    unfold MainTheorem.Eq30.paperRowSourceAmplitude
    apply congrArg (fun character =>
      fourierCoeff B (theorem213ZoomLevelTable F idx) frequency * character)
    unfold hCharacter
    apply Finset.prod_congr rfl
    intro static _
    by_cases hdelta : ∃ delta, static = data.source.qDeltaStaticIndex A delta
    · obtain ⟨delta, rfl⟩ := hdelta
      rw [hqFrequency frequency delta]
      simp [walsh]
    · have hstatic : ∀ delta,
          static ≠ data.source.qDeltaStaticIndex A delta := by
        intro delta h
        exact hdelta ⟨delta, h⟩
      congr 1
      exact cleanKStaticBatchAssignmentEquiv_symm_nonQDelta
        (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
        (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
        (NormalForm.BlockCounts.coreIntersectionCount A)
        data.source.deltaTailCount data.source.omega1Count data.source.omega2Count
        (FinePartition.FourthRowRank.fourthGamma A data.hPairDis)
        (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis)
        (NormalForm.BlockCounts.pureRightCount A) data.source.a7KernelCount V
        outer gammaBarValues psiValues deltaP deltaQ deltaQ' static hstatic
  · simp only [hsource, ite_false]

/-- The static part of the `M₁` frequency vanishes on every `q_{Δ[2:m]}` coordinate. This is the
character-level form of `firstRowFiber_qDelta_independent`. -/
theorem MainTheorem.Eq30.firstRowSourceStaticFrequency_qDelta_eq_zero
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommMonoid V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (hrows : ∀ s : Fin 4,
      (data.paperRows hnormal s).rowSpace = (rows s).rowSpace)
    (frequency : Fin idx.1 → V) (delta : Fin data.source.deltaTailCount) :
    MainTheorem.Eq30.paperRowSourceStaticFrequency data rows 0 frequency
        (data.source.qDeltaStaticIndex A delta) = 0 := by
  classical
  unfold MainTheorem.Eq30.paperRowSourceStaticFrequency dualFrequencyAction
  apply Finset.sum_eq_zero
  intro k _
  rw [MainTheorem.Boundary.commonAmbientCoeffMap]
  have hx :
      ((rows 0 : (Fin idx.1 → F2) →ₗ[F2]
        (Fin data.paperDimension → F2)) (Pi.single k 1)) ∈
        (data.paperRows hnormal 0).rowSpace := by
    rw [hrows 0]
    exact LinearMap.mem_range_self
      (rows 0 : (Fin idx.1 → F2) →ₗ[F2]
        (Fin data.paperDimension → F2)) (Pi.single k 1)
  change ((rows 0 : (Fin idx.1 → F2) →ₗ[F2]
      (Fin data.paperDimension → F2)) (Pi.single k 1)) ∈
    (data.paperRow hnormal (data.HN.normalForm.C 0)).rowSpace at hx
  rw [data.paperRow_rowSpace] at hx
  rcases hx with ⟨z, hz, hzx⟩
  rw [← hzx]
  have hcoordinate :
      data.paperCoordinateEquiv hnormal z
          (data.paperSplit.symm
            (Sum.inl (data.source.qDeltaStaticIndex A delta))) = 0 :=
    (data.paperCoordinateEquiv_apply_static hnormal z
      (data.source.qDeltaStaticIndex A delta)).trans
      (data.source.firstRow_qDelta_eq_zero A hnormal data.hUsup
        ⟨z, data.HN.normalForm.rowSpace_eq 0 ▸ hz⟩ delta)
  change data.paperCoordinateEquiv hnormal z
      (data.paperSplit.symm
        (Sum.inl (data.source.qDeltaStaticIndex A delta))) • frequency k = 0
  rw [hcoordinate]
  simp

/-- With the other static batches fixed, the `M₁` amplitude `paperRowSourceAmplitude` does not
change when the `q_{Δ[2:m]}` batch `deltaQ` is replaced by `deltaQ'`. -/
theorem MainTheorem.Eq30.firstRowAmplitude_qDelta_independent
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (hrows : ∀ s : Fin 4,
      (data.paperRows hnormal s).rowSpace = (rows s).rowSpace)
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V)
    (psiValues : MainTheorem.Eq30.StaticPsi data V)
    (deltaP : MainTheorem.Eq30.StaticDelta data V)
    (deltaQ deltaQ' : MainTheorem.Eq30.StaticDelta data V)
    (frequency : Fin idx.1 → V) :
    MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 0
        (MainTheorem.Eq30.staticAssignmentOfBatches data V outer gammaBarValues
          psiValues deltaP deltaQ) frequency =
      MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 0
        (MainTheorem.Eq30.staticAssignmentOfBatches data V outer gammaBarValues
          psiValues deltaP deltaQ') frequency := by
  classical
  unfold MainTheorem.Eq30.paperRowSourceAmplitude
  apply congrArg (fun character =>
    fourierCoeff B (theorem213ZoomLevelTable F idx) frequency * character)
  unfold hCharacter
  apply Finset.prod_congr rfl
  intro static _
  by_cases hdelta : ∃ delta, static = data.source.qDeltaStaticIndex A delta
  · obtain ⟨delta, rfl⟩ := hdelta
    rw [MainTheorem.Eq30.firstRowSourceStaticFrequency_qDelta_eq_zero
      data hnormal rows hrows frequency delta]
    simp [walsh]
  · have hstatic : ∀ delta,
        static ≠ data.source.qDeltaStaticIndex A delta := by
      intro delta h
      exact hdelta ⟨delta, h⟩
    congr 1
    exact cleanKStaticBatchAssignmentEquiv_symm_nonQDelta
      (Module.finrank F2
        (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
      (Module.finrank F2
        (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
      (NormalForm.BlockCounts.coreIntersectionCount A)
      data.source.deltaTailCount data.source.omega1Count data.source.omega2Count
      (FinePartition.FourthRowRank.fourthGamma A data.hPairDis)
      (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis)
      (NormalForm.BlockCounts.pureRightCount A) data.source.a7KernelCount V
      outer gammaBarValues psiValues deltaP deltaQ deltaQ' static hstatic

/-- The `M₁` amplitude along `paperRows` factors as the character of the `p_{Δ[2:m]}` batch at
the static part of the frequency times the amplitude with that batch set to zero. The
corresponding factorization for `M₄` is used in the `Δ_{[2:m]}` step for the fourth row. -/
theorem MainTheorem.Eq30.firstSourceAmplitude_privatePDelta_factor
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V)
    (deltaP deltaQ : MainTheorem.Eq30.StaticDelta data V)
    (frequency : Fin idx.1 → V) :
    MainTheorem.Eq30.paperRowSourceAmplitude data B F
        (data.paperRows hnormal) 0
        (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
          gammaBarValues 0 deltaP deltaQ) frequency =
      MainTheorem.Eq30.staticBatchCharacter data B
          (MainTheorem.Eq30.paperRowSourceStaticFrequency data
            (data.paperRows hnormal) 0 frequency)
          (((((0, 0), 0), deltaP), 0)) *
        MainTheorem.Eq30.paperRowSourceAmplitude data B F
          (data.paperRows hnormal) 0
          (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
            gammaBarValues 0 0 deltaQ) frequency := by
  unfold MainTheorem.Eq30.paperRowSourceAmplitude
  rw [MainTheorem.Eq30.hCharacter_staticAssignmentOfBatches]
  rw [MainTheorem.Eq30.hCharacter_staticAssignmentOfBatches]
  have hzero :
      (((((0, 0), (0 : MainTheorem.Eq30.StaticPsi data V)), 0), 0) :
        CleanKStaticBatchAssignment V
          (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
          (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
          (NormalForm.BlockCounts.coreIntersectionCount A)
          data.source.deltaTailCount data.source.omega1Count
          data.source.omega2Count
          (FinePartition.FourthRowRank.fourthGamma A data.hPairDis)
          (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis)
          (NormalForm.BlockCounts.pureRightCount A)
          data.source.a7KernelCount) = 0 := rfl
  rw [hzero, MainTheorem.Eq30.staticBatchCharacter_zero]
  ring

/-- Every vector of a row `C` with the rowspace of `paperRows hnormal 1` (the row `M₂`) vanishes
on the static `p_{Δ[2:m]}` coordinates. -/
theorem MainTheorem.Eq30.secondRow_pDelta_coordinate_eq_zero
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (C : FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (hC : (data.paperRows hnormal 1).rowSpace = C.rowSpace)
    (x : Fin idx.1 → F2) (delta : Fin data.source.deltaTailCount) :
    ((C : (Fin idx.1 → F2) →ₗ[F2]
        (Fin data.paperDimension → F2)) x)
        (data.paperSplit.symm
          (Sum.inl (data.source.pDeltaStaticIndex A delta))) = 0 := by
  have hx :
      ((C : (Fin idx.1 → F2) →ₗ[F2]
        (Fin data.paperDimension → F2)) x) ∈
        (data.paperRows hnormal 1).rowSpace := by
    rw [hC]
    exact LinearMap.mem_range_self
      (C : (Fin idx.1 → F2) →ₗ[F2]
        (Fin data.paperDimension → F2)) x
  change ((C : (Fin idx.1 → F2) →ₗ[F2]
      (Fin data.paperDimension → F2)) x) ∈
    (data.paperRow hnormal (data.HN.normalForm.C 1)).rowSpace at hx
  rw [data.paperRow_rowSpace] at hx
  rcases hx with ⟨z, hz, hzx⟩
  rw [← hzx]
  exact
    (data.paperCoordinateEquiv_apply_static hnormal z
      (data.source.pDeltaStaticIndex A delta)).trans
      (data.source.secondRow_pDelta_eq_zero A hnormal data.hUsup
        ⟨z, data.HN.normalForm.rowSpace_eq 1 ▸ hz⟩ delta)

/-- The dual `M₂` frequency vanishes on every static `p_{Δ[2:m]}` coordinate. -/
theorem MainTheorem.Eq30.secondRowSourceFrequency_pDelta_eq_zero
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommMonoid V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (hrows : ∀ s : Fin 4,
      (data.paperRows hnormal s).rowSpace = (rows s).rowSpace)
    (frequency : Fin idx.1 → V) (delta : Fin data.source.deltaTailCount) :
    MainTheorem.Eq30.paperRowSourceStaticFrequency data rows 1 frequency
        (data.source.pDeltaStaticIndex A delta) = 0 := by
  classical
  unfold MainTheorem.Eq30.paperRowSourceStaticFrequency dualFrequencyAction
  apply Finset.sum_eq_zero
  intro k _
  rw [MainTheorem.Boundary.commonAmbientCoeffMap]
  rw [MainTheorem.Eq30.secondRow_pDelta_coordinate_eq_zero
    data hnormal (rows 1) (hrows 1) (Pi.single k 1) delta]
  simp

/-- With the other static batches fixed, the `M₂` amplitude does not change when the
`p_{Δ[2:m]}` batch is replaced. -/
theorem MainTheorem.Eq30.secondRowAmplitude_pDelta_independent
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (hrows : ∀ s : Fin 4,
      (data.paperRows hnormal s).rowSpace = (rows s).rowSpace)
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V)
    (psiValues : MainTheorem.Eq30.StaticPsi data V)
    (deltaP deltaP' deltaQ : MainTheorem.Eq30.StaticDelta data V)
    (frequency : Fin idx.1 → V) :
    MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 1
        (MainTheorem.Eq30.staticAssignmentOfBatches data V outer gammaBarValues
          psiValues deltaP deltaQ) frequency =
      MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 1
        (MainTheorem.Eq30.staticAssignmentOfBatches data V outer gammaBarValues
          psiValues deltaP' deltaQ) frequency := by
  classical
  unfold MainTheorem.Eq30.paperRowSourceAmplitude
  apply congrArg (fun character =>
    fourierCoeff B (theorem213ZoomLevelTable F idx) frequency * character)
  unfold hCharacter
  apply Finset.prod_congr rfl
  intro static _
  by_cases hdelta : ∃ delta, static = data.source.pDeltaStaticIndex A delta
  · obtain ⟨delta, rfl⟩ := hdelta
    rw [MainTheorem.Eq30.secondRowSourceFrequency_pDelta_eq_zero
      data hnormal rows hrows frequency delta]
    simp [walsh]
  · have hstatic : ∀ delta,
        static ≠ data.source.pDeltaStaticIndex A delta := by
      intro delta h
      exact hdelta ⟨delta, h⟩
    congr 1
    exact cleanKStaticBatchAssignmentEquiv_symm_nonPDelta
      (Module.finrank F2
        (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
      (Module.finrank F2
        (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
      (NormalForm.BlockCounts.coreIntersectionCount A)
      data.source.deltaTailCount data.source.omega1Count data.source.omega2Count
      (FinePartition.FourthRowRank.fourthGamma A data.hPairDis)
      (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis)
      (NormalForm.BlockCounts.pureRightCount A) data.source.a7KernelCount V
      outer gammaBarValues psiValues deltaP deltaP' deltaQ static hstatic

/-- The `M₂` fiber value `deltaFiberValue` does not change when the `p_{Δ[2:m]}` batch is
replaced. -/
theorem MainTheorem.Eq30.secondRowFiber_pDelta_independent
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {Target : Type w} [DecidableEq Target]
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (hrows : ∀ s : Fin 4,
      (data.paperRows hnormal s).rowSpace = (rows s).rowSpace)
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V)
    (psiValues : MainTheorem.Eq30.StaticPsi data V)
    (deltaP deltaP' deltaQ : MainTheorem.Eq30.StaticDelta data V)
    (sourceFrequency : (Fin idx.1 → V) → Target) (target : Target) :
    deltaFiberValue
        (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 1
          (MainTheorem.Eq30.staticAssignmentOfBatches data V outer gammaBarValues
            psiValues deltaP deltaQ)) sourceFrequency target =
      deltaFiberValue
        (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 1
          (MainTheorem.Eq30.staticAssignmentOfBatches data V outer gammaBarValues
            psiValues deltaP' deltaQ)) sourceFrequency target := by
  classical
  unfold deltaFiberValue
  apply Finset.sum_congr rfl
  intro frequency _
  rw [MainTheorem.Eq30.secondRowAmplitude_pDelta_independent
    data hnormal B F rows hrows outer gammaBarValues psiValues]

/-- The `Ψ_{7b}`-averaged square `secondPsiSquare` of the `M₂` factor, as formed in equation (30),
does not change when the `p_{Δ[2:m]}` batch `deltaP` is replaced by `deltaP'`. -/
theorem MainTheorem.Eq30.secondPsiSquare_pDelta_independent
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (hrows : ∀ s : Fin 4,
      (data.paperRows hnormal s).rowSpace = (rows s).rowSpace)
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V)
    (deltaP deltaP' deltaQ : MainTheorem.Eq30.StaticDelta data V)
    (source : MainTheorem.Eq30.SourceTuple data V) :
    MainTheorem.Eq30.secondPsiSquare data hnormal B F rows outer
        gammaBarValues deltaP deltaQ source =
      MainTheorem.Eq30.secondPsiSquare data hnormal B F rows outer
        gammaBarValues deltaP' deltaQ source := by
  unfold MainTheorem.Eq30.secondPsiSquare
  apply congrArg Probability.avg
  funext psiValues
  rw [MainTheorem.Eq30.secondRowFiber_pDelta_independent
    data hnormal B F rows hrows outer gammaBarValues psiValues]

end Grassmann.Pseudorandom
