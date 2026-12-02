import Grassmann.Pseudorandom.Eq30.Psi.CoefficientCauchy
import Grassmann.Pseudorandom.Eq30.Physical.FrequencyDiagonal

/-!
# Cauchy–Schwarz over `Psi7b` in equation (30)

Part of the proof of equation (30) (§7) of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann
graph have near-perfect expansion* (ECCC TR18-006). After the fourth live frequency has been
eliminated (it is the sum of the other three), Cauchy–Schwarz over the `Psi7b` values (the
variables `z_{Ψ₇b}` of the family `A₇b`), which only `M₂` and `M₄` read, bounds the four-row
correlation by the mass `MainTheorem.Eq30.postPsiThreeFrequencyMass`
(`paperStaticLiveCorrelation_abs_le_postPsiThreeFrequencyMass`). That mass still averages over
the remaining static batches: `GammaBar` (`u_{Γ̄}`), the private-`Δ` batches `p_{Δ_{[2:m]}}`,
`q_{Δ_{[2:m]}}`, and the `outer` coordinates.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe v

/-- The summand for three live frequencies after Cauchy–Schwarz over `Psi7b`: the absolute values
of the `M₁` and `M₃` coefficients at `Psi7b = 0`, times the square roots of the `Psi7b`-averaged
squares of the `M₂` coefficient and of the `M₄` coefficient at the sum of the three
frequencies. -/
noncomputable def MainTheorem.Eq30.postPsiThreeFrequencyTerm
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
    (frequency1 frequency2 frequency3 :
      data.source.simultaneousLiveIndex → V) : ℝ :=
  let frequency4 := frequency1 + frequency2 + frequency3
  |MainTheorem.Eq30.paperBatchFourierCoeff data B F rows outer gammaBarValues
      deltaP deltaQ 0 frequency1 0| *
      Real.sqrt (Probability.avg (fun psiValues =>
        MainTheorem.Eq30.paperBatchFourierCoeff data B F rows outer
          gammaBarValues deltaP deltaQ 1 frequency2 psiValues ^ 2)) *
    |MainTheorem.Eq30.paperBatchFourierCoeff data B F rows outer gammaBarValues
      deltaP deltaQ 2 frequency3 0| *
      Real.sqrt (Probability.avg (fun psiValues =>
        MainTheorem.Eq30.paperBatchFourierCoeff data B F rows outer
          gammaBarValues deltaP deltaQ 3 frequency4 psiValues ^ 2))

/-- The `Psi7b` average of the absolute value of the three-frequency diagonal sum is at most the sum
over the three live frequencies of `postPsiThreeFrequencyTerm`. -/
theorem MainTheorem.Eq30.avg_abs_threeFrequencyDiagonal_le_postPsi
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
    (deltaP deltaQ : MainTheorem.Eq30.StaticDelta data V) :
    Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
        |∑ frequency3 : data.source.simultaneousLiveIndex → V,
          ∑ frequency2 : data.source.simultaneousLiveIndex → V,
            ∑ frequency1 : data.source.simultaneousLiveIndex → V,
              MainTheorem.Eq30.paperBatchFourierCoeff data B F rows outer
                    gammaBarValues deltaP deltaQ 0 frequency1 psiValues *
                  MainTheorem.Eq30.paperBatchFourierCoeff data B F rows outer
                    gammaBarValues deltaP deltaQ 1 frequency2 psiValues *
                MainTheorem.Eq30.paperBatchFourierCoeff data B F rows outer
                    gammaBarValues deltaP deltaQ 2 frequency3 psiValues *
                  MainTheorem.Eq30.paperBatchFourierCoeff data B F rows outer
                    gammaBarValues deltaP deltaQ 3
                    (frequency1 + frequency2 + frequency3) psiValues|) ≤
      ∑ frequency3 : data.source.simultaneousLiveIndex → V,
        ∑ frequency2 : data.source.simultaneousLiveIndex → V,
          ∑ frequency1 : data.source.simultaneousLiveIndex → V,
            MainTheorem.Eq30.postPsiThreeFrequencyTerm data B F rows outer
              gammaBarValues deltaP deltaQ frequency1 frequency2 frequency3 := by
  classical
  let summand := fun
      (psiValues : MainTheorem.Eq30.StaticPsi data V)
      (frequency3 frequency2 frequency1 :
        data.source.simultaneousLiveIndex → V) =>
    MainTheorem.Eq30.paperBatchFourierCoeff data B F rows outer
          gammaBarValues deltaP deltaQ 0 frequency1 psiValues *
        MainTheorem.Eq30.paperBatchFourierCoeff data B F rows outer
          gammaBarValues deltaP deltaQ 1 frequency2 psiValues *
      MainTheorem.Eq30.paperBatchFourierCoeff data B F rows outer
          gammaBarValues deltaP deltaQ 2 frequency3 psiValues *
        MainTheorem.Eq30.paperBatchFourierCoeff data B F rows outer
          gammaBarValues deltaP deltaQ 3
          (frequency1 + frequency2 + frequency3) psiValues
  calc
    Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
        |∑ frequency3, ∑ frequency2, ∑ frequency1,
          summand psiValues frequency3 frequency2 frequency1|) ≤
        Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
          ∑ frequency3, ∑ frequency2, ∑ frequency1,
            |summand psiValues frequency3 frequency2 frequency1|) := by
      apply Probability.avg_le_avg
      intro psiValues
      exact abs_sum_triple_le_sum_abs (summand psiValues)
    _ = ∑ frequency3, ∑ frequency2, ∑ frequency1,
        Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
          |summand psiValues frequency3 frequency2 frequency1|) := by
      rw [Probability.avg_sum_comm]
      apply Finset.sum_congr rfl
      intro frequency3 _
      rw [Probability.avg_sum_comm]
      apply Finset.sum_congr rfl
      intro frequency2 _
      rw [Probability.avg_sum_comm]
    _ ≤ ∑ frequency3, ∑ frequency2, ∑ frequency1,
        MainTheorem.Eq30.postPsiThreeFrequencyTerm data B F rows outer
          gammaBarValues deltaP deltaQ frequency1 frequency2 frequency3 := by
      apply Finset.sum_le_sum
      intro frequency3 _
      apply Finset.sum_le_sum
      intro frequency2 _
      apply Finset.sum_le_sum
      intro frequency1 _
      exact MainTheorem.Eq30.paperFourierCoefficients_psi_cauchySchwarz
        data hnormal B hB F rows hrows outer gammaBarValues deltaP deltaQ
        frequency1 frequency2 frequency3
        (frequency1 + frequency2 + frequency3)

/-- The mass after the `Psi7b` Cauchy–Schwarz step: the average over the outer, `GammaBar` and
private-`Δ` values of the sum of `postPsiThreeFrequencyTerm` over three live frequencies. -/
noncomputable def MainTheorem.Eq30.postPsiThreeFrequencyMass
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension)) : ℝ :=
  Probability.avg (fun outer : MainTheorem.Eq30.StaticOuter data V =>
    Probability.avg (fun gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V =>
      Probability.avg (fun deltaP : MainTheorem.Eq30.StaticDelta data V =>
        Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
          ∑ frequency3 : data.source.simultaneousLiveIndex → V,
            ∑ frequency2 : data.source.simultaneousLiveIndex → V,
              ∑ frequency1 : data.source.simultaneousLiveIndex → V,
                MainTheorem.Eq30.postPsiThreeFrequencyTerm data B F rows outer
                  gammaBarValues deltaP deltaQ frequency1 frequency2
                  frequency3))))

/-- The absolute value of the four-row correlation `paperStaticLiveCorrelation` is at most
`postPsiThreeFrequencyMass`, for rows with the same row spaces as `data.paperRows hnormal`. -/
theorem MainTheorem.Eq30.paperStaticLiveCorrelation_abs_le_postPsiThreeFrequencyMass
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
      (data.paperRows hnormal s).rowSpace = (rows s).rowSpace) :
    |MainTheorem.Eq30.paperStaticLiveCorrelation data F rows| ≤
      MainTheorem.Eq30.postPsiThreeFrequencyMass data B F rows := by
  classical
  let diagonal := fun
      (outer : MainTheorem.Eq30.StaticOuter data V)
      (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V)
      (psiValues : MainTheorem.Eq30.StaticPsi data V)
      (deltaP deltaQ : MainTheorem.Eq30.StaticDelta data V) =>
    ∑ frequency3 : data.source.simultaneousLiveIndex → V,
      ∑ frequency2 : data.source.simultaneousLiveIndex → V,
        ∑ frequency1 : data.source.simultaneousLiveIndex → V,
          MainTheorem.Eq30.paperBatchFourierCoeff data B F rows outer
                gammaBarValues deltaP deltaQ 0 frequency1 psiValues *
              MainTheorem.Eq30.paperBatchFourierCoeff data B F rows outer
                gammaBarValues deltaP deltaQ 1 frequency2 psiValues *
            MainTheorem.Eq30.paperBatchFourierCoeff data B F rows outer
                gammaBarValues deltaP deltaQ 2 frequency3 psiValues *
              MainTheorem.Eq30.paperBatchFourierCoeff data B F rows outer
                gammaBarValues deltaP deltaQ 3
                (frequency1 + frequency2 + frequency3) psiValues
  unfold MainTheorem.Eq30.paperStaticLiveCorrelation
  simp_rw [MainTheorem.Eq30.fixedStaticLiveAvg_eq_threeFrequencyDiagonal
    data B hB F rows]
  apply le_trans (abs_avg_le_avg_abs _)
  rw [avg_cleanKStatic_eq_batch_averages
    (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
    (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
    (NormalForm.BlockCounts.coreIntersectionCount A)
    data.source.deltaTailCount data.source.omega1Count data.source.omega2Count
    (FinePartition.FourthRowRank.fourthGamma A data.hPairDis)
    (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis)
    (NormalForm.BlockCounts.pureRightCount A) data.source.a7KernelCount]
  change Probability.avg (fun outer =>
    Probability.avg (fun gammaBarValues =>
      Probability.avg (fun psiValues =>
        Probability.avg (fun deltaP =>
          Probability.avg (fun deltaQ =>
            |diagonal outer gammaBarValues psiValues deltaP deltaQ|))))) ≤ _
  calc
    _ = Probability.avg (fun outer =>
        Probability.avg (fun gammaBarValues =>
          Probability.avg (fun deltaP =>
            Probability.avg (fun deltaQ =>
              Probability.avg (fun psiValues =>
                |diagonal outer gammaBarValues psiValues deltaP deltaQ|))))) := by
      apply congrArg Probability.avg
      funext outer
      apply congrArg Probability.avg
      funext gammaBarValues
      calc
        Probability.avg (fun psiValues =>
            Probability.avg (fun deltaP =>
              Probability.avg (fun deltaQ =>
                |diagonal outer gammaBarValues psiValues deltaP deltaQ|))) =
            Probability.avg (fun deltaP =>
              Probability.avg (fun psiValues =>
                Probability.avg (fun deltaQ =>
                  |diagonal outer gammaBarValues psiValues deltaP deltaQ|))) :=
          Probability.avg_avg_comm _
        _ = Probability.avg (fun deltaP =>
            Probability.avg (fun deltaQ =>
              Probability.avg (fun psiValues =>
                |diagonal outer gammaBarValues psiValues deltaP deltaQ|))) := by
          apply congrArg Probability.avg
          funext deltaP
          exact Probability.avg_avg_comm _
    _ ≤ MainTheorem.Eq30.postPsiThreeFrequencyMass data B F rows := by
      unfold MainTheorem.Eq30.postPsiThreeFrequencyMass
      apply Probability.avg_le_avg
      intro outer
      apply Probability.avg_le_avg
      intro gammaBarValues
      apply Probability.avg_le_avg
      intro deltaP
      apply Probability.avg_le_avg
      intro deltaQ
      exact MainTheorem.Eq30.avg_abs_threeFrequencyDiagonal_le_postPsi
        data hnormal B hB F rows hrows outer gammaBarValues deltaP deltaQ

end Grassmann.Pseudorandom
