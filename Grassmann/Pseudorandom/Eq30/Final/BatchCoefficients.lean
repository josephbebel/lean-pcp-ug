import Grassmann.Pseudorandom.Eq30.SignedBatchBound.Equation29AffineReindex

/-!
# Batch Fourier coefficients in the final Step-3 coordinates

Part of the proof of equation (30) in Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph
have near-perfect expansion* (ECCC TR18-006). This file defines the batch Fourier coefficients
`finalPaperBatchFourierCoeff` (rows M1–M3) and `finalPaperFourthBatchFourierCoeff` (the `K4` part
of row M4) with the static assignment written in the coordinates after the Step-3 basis change;
they are the analogues of `MainTheorem.Eq30.paperBatchFourierCoeff` and
`MainTheorem.Eq30.paperFourthBatchFourierCoeff`. It also proves that a batch coefficient depends
only on its own row, and that the Step-3 basis change affects only the pair of the outer static
variables and the `GammaBar` batch
(`semanticStaticOfFinalBatches_eq_staticAssignmentOfBatches`). The definitions are kept separate
from `Grassmann.Pseudorandom.Eq30.Final.GammaCauchy` so that the `GammaBar` support lemmas of
`Grassmann.Pseudorandom.Eq30.Second.FinalGammaBarSquare` can use them.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe v

/-- The M1/M2/M3 batch Fourier coefficient in the final Step-3 static coordinates: the Fourier
coefficient at `frequency` of the row factor `paperSplitRowFactor data F rows row` at the static
assignment `semanticStaticOfFinalBatches` assembled from the five batches. It differs from
`MainTheorem.Eq30.paperBatchFourierCoeff` only in that the static assignment is assembled after
the joint `Gamma`/`GammaBar` basis change. -/
noncomputable def MainTheorem.Eq30.finalPaperBatchFourierCoeff
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (outer : MainTheorem.Eq30.FinalStaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.FinalStaticGammaBar data V)
    (deltaP deltaQ : MainTheorem.Eq30.FinalStaticDelta data V)
    (row : Fin 4) (frequency : data.source.simultaneousLiveIndex → V)
    (psiValues : MainTheorem.Eq30.FinalStaticPsi data V) : ℝ :=
  fourierCoeff B
    (MainTheorem.Eq30.paperSplitRowFactor data F rows row
      (MainTheorem.Eq30.semanticStaticOfFinalBatches data V outer
        gammaBarValues psiValues deltaP deltaQ)) frequency

/-- The Fourier coefficient at a `K4` frequency of the fourth row factor restricted by
`fourthK4SourceMap`, with the static assignment assembled in the final Step-3 coordinates. -/
noncomputable def MainTheorem.Eq30.finalPaperFourthBatchFourierCoeff
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (outer : MainTheorem.Eq30.FinalStaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.FinalStaticGammaBar data V)
    (psiValues : MainTheorem.Eq30.FinalStaticPsi data V)
    (deltaP deltaQ : MainTheorem.Eq30.FinalStaticDelta data V)
    (frequency : Basis26.FourthRow.K4Index
      data.source.sharedA2 data.source.finePartition → V) : ℝ :=
  fourierCoeff B
    (MainTheorem.Eq30.restrictedPaperRowFactor data F
      (data.paperRows hnormal 3) (data.fourthK4SourceMap hnormal)
      (MainTheorem.Eq30.semanticStaticOfFinalBatches data V outer
        gammaBarValues psiValues deltaP deltaQ))
    frequency

/-- The final batch coefficient of row `s` depends only on `rows s`. -/
theorem MainTheorem.Eq30.finalPaperBatchFourierCoeff_eq_of_row_eq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (rows rows' :
      Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (s : Fin 4) (hrow : rows s = rows' s)
    (outer : MainTheorem.Eq30.FinalStaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.FinalStaticGammaBar data V)
    (deltaP deltaQ : MainTheorem.Eq30.FinalStaticDelta data V)
    (liveFrequency : data.source.simultaneousLiveIndex → V)
    (psiValues : MainTheorem.Eq30.FinalStaticPsi data V) :
    MainTheorem.Eq30.finalPaperBatchFourierCoeff data B F rows outer
        gammaBarValues deltaP deltaQ s liveFrequency psiValues =
      MainTheorem.Eq30.finalPaperBatchFourierCoeff data B F rows' outer
        gammaBarValues deltaP deltaQ s liveFrequency psiValues := by
  unfold MainTheorem.Eq30.finalPaperBatchFourierCoeff
    MainTheorem.Eq30.paperSplitRowFactor
    CommonAmbient.Factor.commonAmbientFactor
  rw [hrow]

/-- The Step-3 basis change acts only on the pair (outer static variables, `GammaBar` batch).
The static assignment assembled from final batches equals the one assembled from pre-Step-3
batches at the pair transported by `(data.semanticOuterGammaBarEquivFinal V).symm`, with the
`Psi7b` batch and both private `Delta` batches unchanged. This is the pointwise form of the block
structure of `Basis26.NormalForm.semanticStaticBatchEquivFinal`. -/
theorem MainTheorem.Eq30.semanticStaticOfFinalBatches_eq_staticAssignmentOfBatches
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v)
    [AddCommMonoid V] [Module F2 V]
    (outer : MainTheorem.Eq30.FinalStaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.FinalStaticGammaBar data V)
    (psiValues : MainTheorem.Eq30.FinalStaticPsi data V)
    (deltaP deltaQ : MainTheorem.Eq30.FinalStaticDelta data V) :
    MainTheorem.Eq30.semanticStaticOfFinalBatches data V outer
        gammaBarValues psiValues deltaP deltaQ =
      MainTheorem.Eq30.staticAssignmentOfBatches data V
        ((data.semanticOuterGammaBarEquivFinal V).symm
          (outer, gammaBarValues)).1
        ((data.semanticOuterGammaBarEquivFinal V).symm
          (outer, gammaBarValues)).2
        psiValues deltaP deltaQ := by
  unfold MainTheorem.Eq30.semanticStaticOfFinalBatches
    MainTheorem.Eq30.finalStaticAssignmentOfBatches
    MainTheorem.Eq30.staticAssignmentOfBatches
    Basis26.NormalForm.semanticStaticAssignmentEquivFinal
    Basis26.NormalForm.semanticStaticBatchEquivFinal
  simp

end Grassmann.Pseudorandom
