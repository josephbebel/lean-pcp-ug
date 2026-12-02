import Grassmann.Pseudorandom.Eq30.StaticBatch.Basic
import Grassmann.Pseudorandom.Average.Bookkeeping

/-!
# Cauchy–Schwarz over `Psi7b` for the row Fourier coefficients

Part of the proof of equation (30) (§7) of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann
graph have near-perfect expansion* (ECCC TR18-006). This file defines the fixed-static Fourier
coefficients `MainTheorem.Eq30.paperBatchFourierCoeff` of the four rows, shows that the `M₁` and
`M₃` coefficients do not depend on the `Psi7b` values (the coordinates `z_{Ψ₇b}` of `A₇b`), and
applies Cauchy–Schwarz over `Psi7b` to the product of the four coefficients
(`paperFourierCoefficients_psi_cauchySchwarz`). The static coordinates are assembled from the
batches of (30): `GammaBar` (`u_{Γ̄}`), `Psi7b`, the two private-`Δ` batches `p_{Δ_{[2:m]}}`,
`q_{Δ_{[2:m]}}`, and the remaining `outer` coordinates.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v

/-- The Fourier coefficient of row `row` at a live frequency, with the static coordinates set from
the outer, `GammaBar`, `Psi7b` and private-`Δ` batches used in equation (30). -/
noncomputable def MainTheorem.Eq30.paperBatchFourierCoeff
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V)
    (deltaP deltaQ : MainTheorem.Eq30.StaticDelta data V)
    (row : Fin 4) (frequency : data.source.simultaneousLiveIndex → V)
    (psiValues : MainTheorem.Eq30.StaticPsi data V) : ℝ :=
  fourierCoeff B
    (MainTheorem.Eq30.paperSplitRowFactor data F rows row
      (MainTheorem.Eq30.staticAssignmentOfBatches data V outer gammaBarValues
        psiValues deltaP deltaQ)) frequency

/-- For `s = 0` or `s = 2` (`M₁` or `M₃`), the coefficient `paperBatchFourierCoeff` does not depend
on the `Psi7b` values. -/
theorem MainTheorem.Eq30.paperSplitRowFourierCoeff_psi_independent
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (hrows : ∀ s : Fin 4,
      (data.paperRows hnormal s).rowSpace = (rows s).rowSpace)
    (s : Fin 4) (hs : s = 0 ∨ s = 2)
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V)
    (psiValues psiValues' : MainTheorem.Eq30.StaticPsi data V)
    (deltaP deltaQ : MainTheorem.Eq30.StaticDelta data V)
    (liveFrequency : data.source.simultaneousLiveIndex → V) :
    MainTheorem.Eq30.paperBatchFourierCoeff data B F rows outer gammaBarValues
        deltaP deltaQ s liveFrequency psiValues =
      MainTheorem.Eq30.paperBatchFourierCoeff data B F rows outer gammaBarValues
        deltaP deltaQ s liveFrequency psiValues' := by
  unfold MainTheorem.Eq30.paperBatchFourierCoeff
  let static := MainTheorem.Eq30.staticAssignmentOfBatches data V outer
    gammaBarValues psiValues deltaP deltaQ
  let static' := MainTheorem.Eq30.staticAssignmentOfBatches data V outer
    gammaBarValues psiValues' deltaP deltaQ
  calc
    _ = MainTheorem.Eq30.paperRowSourceFiber data B F rows s static
          liveFrequency :=
      MainTheorem.Eq30.paperSplitRowFactor_fourierCoeff_eq_deltaFiber
        data B hB F rows s static liveFrequency
    _ = MainTheorem.Eq30.paperRowSourceFiber data B F rows s static'
          liveFrequency := by
      exact MainTheorem.Eq30.paperRowDeltaFiber_staticBatches_psi_independent
        data hnormal B F rows hrows s hs outer gammaBarValues psiValues psiValues'
        deltaP deltaQ (MainTheorem.Eq30.paperRowSourceLiveFrequency data rows s)
        liveFrequency
    _ = _ :=
      (MainTheorem.Eq30.paperSplitRowFactor_fourierCoeff_eq_deltaFiber
        data B hB F rows s static' liveFrequency).symm

/-- Cauchy–Schwarz over `Psi7b` for four row coefficients at fixed live frequencies: the `Psi7b`
average of the absolute value of their product is at most the absolute values of the `M₁` and
`M₃` coefficients at `Psi7b = 0` times the square roots of the `Psi7b`-averaged squares of the
`M₂` and `M₄` coefficients. -/
theorem MainTheorem.Eq30.paperFourierCoefficients_psi_cauchySchwarz
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (hrows : ∀ s : Fin 4,
      (data.paperRows hnormal s).rowSpace = (rows s).rowSpace)
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V)
    (deltaP deltaQ : MainTheorem.Eq30.StaticDelta data V)
    (firstFrequency secondFrequency thirdFrequency fourthFrequency :
      data.source.simultaneousLiveIndex → V) :
    Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
        |MainTheorem.Eq30.paperBatchFourierCoeff data B F rows outer
              gammaBarValues deltaP deltaQ 0 firstFrequency psiValues *
          MainTheorem.Eq30.paperBatchFourierCoeff data B F rows outer
              gammaBarValues deltaP deltaQ 1 secondFrequency psiValues *
          MainTheorem.Eq30.paperBatchFourierCoeff data B F rows outer
              gammaBarValues deltaP deltaQ 2 thirdFrequency psiValues *
          MainTheorem.Eq30.paperBatchFourierCoeff data B F rows outer
              gammaBarValues deltaP deltaQ 3 fourthFrequency psiValues|) ≤
      |MainTheorem.Eq30.paperBatchFourierCoeff data B F rows outer
          gammaBarValues deltaP deltaQ 0 firstFrequency 0| *
          Real.sqrt (Probability.avg (fun psiValues =>
            MainTheorem.Eq30.paperBatchFourierCoeff data B F rows outer
              gammaBarValues deltaP deltaQ 1 secondFrequency psiValues ^ 2)) *
        |MainTheorem.Eq30.paperBatchFourierCoeff data B F rows outer
          gammaBarValues deltaP deltaQ 2 thirdFrequency 0| *
          Real.sqrt (Probability.avg (fun psiValues =>
            MainTheorem.Eq30.paperBatchFourierCoeff data B F rows outer
              gammaBarValues deltaP deltaQ 3 fourthFrequency psiValues ^ 2)) := by
  have hfirst (psiValues : MainTheorem.Eq30.StaticPsi data V) :
      MainTheorem.Eq30.paperBatchFourierCoeff data B F rows outer
          gammaBarValues deltaP deltaQ 0 firstFrequency psiValues =
        MainTheorem.Eq30.paperBatchFourierCoeff data B F rows outer
          gammaBarValues deltaP deltaQ 0 firstFrequency 0 := by
    exact MainTheorem.Eq30.paperSplitRowFourierCoeff_psi_independent
      data hnormal B hB F rows hrows 0 (Or.inl rfl) outer gammaBarValues
      psiValues 0 deltaP deltaQ firstFrequency
  have hthird (psiValues : MainTheorem.Eq30.StaticPsi data V) :
      MainTheorem.Eq30.paperBatchFourierCoeff data B F rows outer
          gammaBarValues deltaP deltaQ 2 thirdFrequency psiValues =
        MainTheorem.Eq30.paperBatchFourierCoeff data B F rows outer
          gammaBarValues deltaP deltaQ 2 thirdFrequency 0 := by
    exact MainTheorem.Eq30.paperSplitRowFourierCoeff_psi_independent
      data hnormal B hB F rows hrows 2 (Or.inr rfl) outer gammaBarValues
      psiValues 0 deltaP deltaQ thirdFrequency
  rw [show (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
      |MainTheorem.Eq30.paperBatchFourierCoeff data B F rows outer
            gammaBarValues deltaP deltaQ 0 firstFrequency psiValues *
          MainTheorem.Eq30.paperBatchFourierCoeff data B F rows outer
            gammaBarValues deltaP deltaQ 1 secondFrequency psiValues *
          MainTheorem.Eq30.paperBatchFourierCoeff data B F rows outer
            gammaBarValues deltaP deltaQ 2 thirdFrequency psiValues *
          MainTheorem.Eq30.paperBatchFourierCoeff data B F rows outer
            gammaBarValues deltaP deltaQ 3 fourthFrequency psiValues|) =
      fun psiValues =>
        |MainTheorem.Eq30.paperBatchFourierCoeff data B F rows outer
          gammaBarValues deltaP deltaQ 0 firstFrequency 0| *
        |MainTheorem.Eq30.paperBatchFourierCoeff data B F rows outer
          gammaBarValues deltaP deltaQ 1 secondFrequency psiValues| *
        |MainTheorem.Eq30.paperBatchFourierCoeff data B F rows outer
          gammaBarValues deltaP deltaQ 2 thirdFrequency 0| *
        |MainTheorem.Eq30.paperBatchFourierCoeff data B F rows outer
          gammaBarValues deltaP deltaQ 3 fourthFrequency psiValues| by
    funext psiValues
    rw [hfirst psiValues, hthird psiValues]
    simp only [abs_mul]]
  exact avg_const_abs_mul_abs_mul_le_const_mul_sqrt_avg_sq_mul _ _ _ _

end Grassmann.Pseudorandom
