import Grassmann.Pseudorandom.Basis26.SecondRowSupport.GammaBarSupport
import Grassmann.Pseudorandom.Eq30.Delta.BatchSum

/-!
# The second-row square does not depend on `GammaBar`

In equation (30) of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006), the second normal-form row M2 has zero coefficient on every
`GammaBar` static coordinate (`Basis26.Source.secondRow_gammaBar_eq_zero`). Hence the
M2 source-fiber values, and the M2 square formed after the Cauchy–Schwarz step over `Psi7b`,
do not depend on the `GammaBar` values of the static assignment.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v

/-- The M2 source-fiber value `deltaFiberValue` of the static assignment built from
`outer`, `gammaBarValues`, `psiValues`, `deltaP`, `deltaQ` is unchanged when `gammaBarValues`
is replaced by `gammaBarValues'`. This holds for an arbitrary source-frequency map and target,
not only for the canonical equation-(29) source. -/
theorem MainTheorem.Eq30.secondRowFiber_gammaBar_independent
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {Target : Type*} [DecidableEq Target]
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
    (gammaBarValues gammaBarValues' : MainTheorem.Eq30.StaticGammaBar data V)
    (psiValues : MainTheorem.Eq30.StaticPsi data V)
    (deltaP deltaQ : MainTheorem.Eq30.StaticDelta data V)
    (sourceFrequency : (Fin idx.1 → V) → Target) (target : Target) :
    deltaFiberValue
        (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 1
          (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
            gammaBarValues psiValues deltaP deltaQ))
        sourceFrequency target =
      deltaFiberValue
        (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 1
          (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
            gammaBarValues' psiValues deltaP deltaQ))
        sourceFrequency target := by
  classical
  have hgammaFrequency (frequency : Fin idx.1 → V)
      (gammaBar :
        Fin (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis)) :
      MainTheorem.Eq30.paperRowSourceStaticFrequency data rows 1 frequency
          (data.source.gammaBarStaticIndex A gammaBar) = 0 := by
    unfold MainTheorem.Eq30.paperRowSourceStaticFrequency dualFrequencyAction
    apply Finset.sum_eq_zero
    intro k _
    rw [MainTheorem.Boundary.commonAmbientCoeffMap]
    have hx :
        ((rows 1 : (Fin idx.1 → F2) →ₗ[F2]
          (Fin data.paperDimension → F2)) (Pi.single k 1)) ∈
            (data.paperRows hnormal 1).rowSpace := by
      rw [hrows 1]
      exact LinearMap.mem_range_self
        (rows 1 : (Fin idx.1 → F2) →ₗ[F2]
          (Fin data.paperDimension → F2)) (Pi.single k 1)
    change ((rows 1 : (Fin idx.1 → F2) →ₗ[F2]
        (Fin data.paperDimension → F2)) (Pi.single k 1)) ∈
      (data.paperRow hnormal (data.HN.normalForm.C 1)).rowSpace at hx
    rw [data.paperRow_rowSpace] at hx
    rcases hx with ⟨z, hz, hzx⟩
    rw [← hzx]
    have hcoordinate :
        data.paperCoordinateEquiv hnormal z
            (data.paperSplit.symm
              (Sum.inl (data.source.gammaBarStaticIndex A gammaBar))) = 0 :=
      (data.paperCoordinateEquiv_apply_static hnormal z
        (data.source.gammaBarStaticIndex A gammaBar)).trans
        (data.source.secondRow_gammaBar_eq_zero A hnormal data.hUsup
          ⟨z, data.HN.normalForm.rowSpace_eq 1 ▸ hz⟩ gammaBar)
    change data.paperCoordinateEquiv hnormal z
        (data.paperSplit.symm
          (Sum.inl (data.source.gammaBarStaticIndex A gammaBar))) • frequency k = 0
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
    by_cases hgamma :
        ∃ gammaBar, static = data.source.gammaBarStaticIndex A gammaBar
    · obtain ⟨gammaBar, rfl⟩ := hgamma
      rw [hgammaFrequency frequency gammaBar]
      simp [walsh]
    · have hstatic : ∀ gammaBar,
          static ≠ data.source.gammaBarStaticIndex A gammaBar := by
        intro gammaBar h
        exact hgamma ⟨gammaBar, h⟩
      congr 1
      exact cleanKStaticBatchAssignmentEquiv_symm_nonGammaBar
        (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
        (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
        (NormalForm.BlockCounts.coreIntersectionCount A)
        data.source.deltaTailCount data.source.omega1Count data.source.omega2Count
        (FinePartition.FourthRowRank.fourthGamma A data.hPairDis)
        (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis)
        (NormalForm.BlockCounts.pureRightCount A) data.source.a7KernelCount V
        outer gammaBarValues gammaBarValues' psiValues deltaP deltaQ
        static hstatic
  · simp only [hsource, ite_false]

/-- The M2 `Psi7b` square `secondPsiSquare` in equation (30) takes the same value for any two
`GammaBar` assignments. -/
theorem MainTheorem.Eq30.secondPsiSquare_gammaBar_independent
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
    (gammaBarValues gammaBarValues' : MainTheorem.Eq30.StaticGammaBar data V)
    (deltaP deltaQ : MainTheorem.Eq30.StaticDelta data V)
    (source : MainTheorem.Eq30.SourceTuple data V) :
    MainTheorem.Eq30.secondPsiSquare data hnormal B F rows outer
        gammaBarValues deltaP deltaQ source =
      MainTheorem.Eq30.secondPsiSquare data hnormal B F rows outer
        gammaBarValues' deltaP deltaQ source := by
  unfold MainTheorem.Eq30.secondPsiSquare
  apply congrArg Probability.avg
  funext psiValues
  rw [MainTheorem.Eq30.secondRowFiber_gammaBar_independent
    data hnormal B F rows hrows outer gammaBarValues gammaBarValues'
    psiValues deltaP deltaQ
    (MainTheorem.Eq30.Canonical.secondSource data hnormal) source.1.2.1]

end Grassmann.Pseudorandom
