import Grassmann.Pseudorandom.Eq30.FirstRow
import Grassmann.Pseudorandom.Eq30.Psi.CoefficientCauchy
import Grassmann.Pseudorandom.Eq30.RowBasisTransport
import Grassmann.Pseudorandom.Eq30.SecondRow
import Grassmann.Pseudorandom.Eq30.ThirdRow
import Grassmann.Pseudorandom.RowSpace.Pairwise

/-!
# Frequency support of the row coefficients in equation (30)

Part of the proof of equation (30) (§7) of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann
graph have near-perfect expansion* (ECCC TR18-006). The rows `data.paperRows hnormal` need not be
the normalized equation-(29) representatives, but a change of basis preserving the row space
preserves the range of the dual live-frequency action (on the live index, the `K` variables of
§7). Hence the Fourier coefficients of the first three rows are supported on the ranges of the
clean maps `k1Map`, `k2Map`, `k3Map` (the `K₁`, `K₂`, `K₃` parts of the first three rows of (26),
with the `σ(·)` terms removed), and every fixed-static coefficient vanishes off the
live-frequency range of its row.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe u v

/-- If a row `normalizedRow` with the same row space as `rows s` has live map
`liveMap ∘ sourceMap`, then every live frequency of `rows s` is the dual image under `liveMap` of
some frequency on `K`. -/
theorem MainTheorem.Eq30.paperLiveFrequency_mem_normalizedRange
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    {K : Type u} [Fintype K] [DecidableEq K]
    (data : Basis26.NormalForm A)
    (rows : Fin 4 →
      FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (s : Fin 4)
    (normalizedRow :
      FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (hrow : normalizedRow.rowSpace = (rows s).rowSpace)
    (sourceMap : (Fin idx.1 → F2) →ₗ[F2] (K → F2))
    (liveMap :
      (K → F2) →ₗ[F2] (data.source.simultaneousLiveIndex → F2))
    (hlive : data.paperLiveMap normalizedRow = liveMap.comp sourceMap)
    (frequency : Fin idx.1 → V) :
    ∃ normalizedFrequency : K → V,
      dualFrequencyAction liveMap normalizedFrequency =
        MainTheorem.Eq30.paperRowSourceLiveFrequency
          data rows s frequency := by
  let Q := FullRowRankMap.rowSpaceChangeFullRowRankMap
    (rows s) normalizedRow hrow.symm
  have hcomp : (rows s).comp Q = normalizedRow := by
    exact FullRowRankMap.comp_rowSpaceChangeFullRowRankMap
      (rows s) normalizedRow hrow.symm
  refine ⟨dualFrequencyAction sourceMap
    ((Q.dualFrequencyEquiv V).symm frequency), ?_⟩
  rw [dualFrequencyAction_comp]
  rw [← hlive]
  unfold MainTheorem.Eq30.paperRowSourceLiveFrequency
  rw [← hcomp, data.paperLiveMap_comp, ← dualFrequencyAction_comp]
  have hinverse :
      dualFrequencyAction
          (Q : (Fin idx.1 → F2) →ₗ[F2] (Fin idx.1 → F2))
          ((Q.dualFrequencyEquiv V).symm frequency) = frequency := by
    exact (Q.dualFrequencyEquiv V).apply_symm_apply frequency
  exact congrArg (dualFrequencyAction (data.paperLiveMap (rows s))) hinverse

/-- Every live frequency of the first row is the dual image under `k1Map` of a `K1` frequency. -/
theorem MainTheorem.Eq30.firstPaperLiveFrequency_mem_k1Range
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤
        FullRowRankMap.otherThreeRowSpaceSpan A s)
    (frequency : Fin idx.1 → V) :
    ∃ first,
      dualFrequencyAction (Basis26.FirstRow.k1Map data) first =
        MainTheorem.Eq30.paperRowSourceLiveFrequency
          data (data.paperRows hnormal) 0 frequency := by
  obtain ⟨row, hrow, hlive⟩ :=
    MainTheorem.Eq30.exists_firstRowRepresentative data hnormal
  exact MainTheorem.Eq30.paperLiveFrequency_mem_normalizedRange
    data (data.paperRows hnormal) 0 row hrow
      (Basis26.FirstRow.sourceMap data)
      (Basis26.FirstRow.k1Map data) hlive frequency

/-- Every live frequency of the second row is the dual image under `k2Map` of a `K2` frequency. -/
theorem MainTheorem.Eq30.secondPaperLiveFrequency_mem_k2Range
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤
        FullRowRankMap.otherThreeRowSpaceSpan A s)
    (frequency : Fin idx.1 → V) :
    ∃ second,
      dualFrequencyAction (Basis26.SecondRow.k2Map data) second =
        MainTheorem.Eq30.paperRowSourceLiveFrequency
          data (data.paperRows hnormal) 1 frequency := by
  obtain ⟨row, hrow, hlive⟩ :=
    MainTheorem.Eq30.exists_secondRowRepresentative data hnormal
  exact MainTheorem.Eq30.paperLiveFrequency_mem_normalizedRange
    data (data.paperRows hnormal) 1 row hrow
      (Basis26.SecondRow.sourceMap data hnormal)
      (Basis26.SecondRow.k2Map data) hlive frequency

/-- Every live frequency of the third row is the dual image under `k3Map` of a `K3` frequency. -/
theorem MainTheorem.Eq30.thirdPaperLiveFrequency_mem_k3Range
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤
        FullRowRankMap.otherThreeRowSpaceSpan A s)
    (frequency : Fin idx.1 → V) :
    ∃ third,
      dualFrequencyAction (Basis26.ThirdRow.k3Map data) third =
        MainTheorem.Eq30.paperRowSourceLiveFrequency
          data (data.paperRows hnormal) 2 frequency := by
  obtain ⟨row, hrow, hlive⟩ :=
    MainTheorem.Eq30.exists_thirdRowRepresentative data hnormal
  exact MainTheorem.Eq30.paperLiveFrequency_mem_normalizedRange
    data (data.paperRows hnormal) 2 row hrow
      (Basis26.ThirdRow.sourceMap data hnormal)
      (Basis26.ThirdRow.k3Map data) hlive frequency

/-- The fixed-static coefficient `paperBatchFourierCoeff` of a row vanishes at a live frequency
that is not a live frequency `paperRowSourceLiveFrequency` of that row. -/
theorem MainTheorem.Eq30.paperBatchFourierCoeff_eq_zero_of_not_mem_liveRange
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 →
      FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V)
    (deltaP deltaQ : MainTheorem.Eq30.StaticDelta data V)
    (row : Fin 4)
    (target : data.source.simultaneousLiveIndex → V)
    (psiValues : MainTheorem.Eq30.StaticPsi data V)
    (hoffRange : ¬ ∃ source,
      MainTheorem.Eq30.paperRowSourceLiveFrequency
        data rows row source = target) :
    MainTheorem.Eq30.paperBatchFourierCoeff data B F rows outer
        gammaBarValues deltaP deltaQ row target psiValues = 0 := by
  classical
  unfold MainTheorem.Eq30.paperBatchFourierCoeff
  change MainTheorem.Eq30.paperSplitRowFourierCoeff data B F rows row
      (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
        gammaBarValues psiValues deltaP deltaQ)
      target = 0
  rw [MainTheorem.Eq30.paperSplitRowFactor_fourierCoeff_eq_deltaFiber
    data B hB F rows row
      (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
        gammaBarValues psiValues deltaP deltaQ)
      target]
  unfold MainTheorem.Eq30.paperRowSourceFiber deltaFiberValue
  apply Finset.sum_eq_zero
  intro source _
  have hne :
      MainTheorem.Eq30.paperRowSourceLiveFrequency
          data rows row source ≠ target :=
    fun heq => hoffRange ⟨source, heq⟩
  simp [hne]

end Grassmann.Pseudorandom
