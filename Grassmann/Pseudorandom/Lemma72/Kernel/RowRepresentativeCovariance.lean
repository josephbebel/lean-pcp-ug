import Grassmann.Pseudorandom.Eq30.FirstRow
import Grassmann.Pseudorandom.Eq30.ThirdRow
import Grassmann.Pseudorandom.Eq30.Psi.CoefficientCauchy
import Grassmann.Pseudorandom.Eq30.Psi.StaticAverageCauchy
import Grassmann.Pseudorandom.Eq30.Diagonal.PartialFourierTransport

/-!
# Changing row representatives in Lemma 7.2

The proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), clears the shears in the first and third displayed
frequencies by changing row representatives. This file shows that the fixed-static Fourier
coefficients, and the diagonal mass after the `Psi7b` step (the average over the batch
`z_{Ψ₇b}` of the `A₇b` pivots in equation (30)), depend only on the row spaces, so the
representatives may be changed freely.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

universe v

/-- A fixed-static paper-row Fourier coefficient is unchanged when that row
is replaced by a representative with the same row space. -/
theorem MainTheorem.Eq30.paperSplitRowFourierCoeff_eq_of_rowSpace_eq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (hF : BasisInvariant F)
    (rows rows' :
      Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (s : Fin 4) (hrow : (rows s).rowSpace = (rows' s).rowSpace)
    (static : HVertex (data.source.simultaneousStaticIndex A) V)
    (liveFrequency : data.source.simultaneousLiveIndex → V) :
    MainTheorem.Eq30.paperSplitRowFourierCoeff
        data B F rows s static liveFrequency =
      MainTheorem.Eq30.paperSplitRowFourierCoeff
        data B F rows' s static liveFrequency := by
  unfold MainTheorem.Eq30.paperSplitRowFourierCoeff fourierCoeff
  apply congrArg Probability.avg
  funext live
  apply congrArg (fun value : ℝ =>
    value * hCharacter B liveFrequency live)
  unfold MainTheorem.Eq30.paperSplitRowFactor
  exact MainTheorem.Boundary.commonAmbientFactor_eq_of_rowSpace_eq
    hF idx rows rows' s hrow
      (fun coordinate => Sum.elim static live (data.paperSplit coordinate))

/-- A coefficient with the equation-(30) batches fixed is unchanged
when its row is replaced by a representative of the same row space. -/
theorem MainTheorem.Eq30.paperBatchFourierCoeff_eq_of_rowSpace_eq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (hF : BasisInvariant F)
    (rows rows' :
      Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (s : Fin 4) (hrow : (rows s).rowSpace = (rows' s).rowSpace)
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V)
    (deltaP deltaQ : MainTheorem.Eq30.StaticDelta data V)
    (liveFrequency : data.source.simultaneousLiveIndex → V)
    (psiValues : MainTheorem.Eq30.StaticPsi data V) :
    MainTheorem.Eq30.paperBatchFourierCoeff data B F rows outer
        gammaBarValues deltaP deltaQ s liveFrequency psiValues =
      MainTheorem.Eq30.paperBatchFourierCoeff data B F rows' outer
        gammaBarValues deltaP deltaQ s liveFrequency psiValues := by
  unfold MainTheorem.Eq30.paperBatchFourierCoeff
  exact MainTheorem.Eq30.paperSplitRowFourierCoeff_eq_of_rowSpace_eq
    data B F hF rows rows' s hrow
      (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
        gammaBarValues psiValues deltaP deltaQ)
      liveFrequency

/-- The complete post-`Psi7b` diagonal mass depends only on the four row
spaces, so the paper representatives may be replaced before the private-`Δ₂ ∪ … ∪ Δ_m`
step. -/
theorem MainTheorem.Eq30.postPsiDiagonalMass_eq_of_rowSpace_eq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (hF : BasisInvariant F)
    (rows rows' :
      Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (hrows : ∀ s, (rows s).rowSpace = (rows' s).rowSpace) :
    MainTheorem.Eq30.postPsiDiagonalMass data B F rows =
      MainTheorem.Eq30.postPsiDiagonalMass data B F rows' := by
  classical
  unfold MainTheorem.Eq30.postPsiDiagonalMass
    MainTheorem.Eq30.psiCauchyDiagonalTerm
  simp_rw [MainTheorem.Eq30.paperBatchFourierCoeff_eq_of_rowSpace_eq
    data B F hF rows rows' 0 (hrows 0)]
  simp_rw [MainTheorem.Eq30.paperBatchFourierCoeff_eq_of_rowSpace_eq
    data B F hF rows rows' 1 (hrows 1)]
  simp_rw [MainTheorem.Eq30.paperBatchFourierCoeff_eq_of_rowSpace_eq
    data B F hF rows rows' 2 (hrows 2)]
  simp_rw [MainTheorem.Eq30.paperBatchFourierCoeff_eq_of_rowSpace_eq
    data B F hF rows rows' 3 (hrows 3)]

end Grassmann.Pseudorandom
