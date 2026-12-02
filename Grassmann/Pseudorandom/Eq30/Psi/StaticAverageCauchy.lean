import Grassmann.Pseudorandom.Eq30.Psi.DiagonalCauchy

/-!
# Cauchy–Schwarz over `Psi7b` in the full static/live correlation

Part of the proof of equation (30) (§7) of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann
graph have near-perfect expansion* (ECCC TR18-006). Here `Psi7b` is the static batch `z_{Ψ₇b}`
(the coordinates of the family `A₇b` of Step 2 of §5.5), and the *live* coordinates are the
variables of `K₁, …, K₄` of §7. The diagonal bound
`MainTheorem.Eq30.psiBatch_fourierDiagonal_abs_le` is averaged over the remaining static batches in
the order of the paper: the four-row correlation `paperStaticLiveCorrelation` is bounded by the
diagonal mass `MainTheorem.Eq30.postPsiDiagonalMass`, stated with the row Fourier coefficients.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe v

/-- The diagonal mass after Cauchy–Schwarz over `Psi7b`: the average over the outer, `GammaBar`
(`u_{Γ̄}`) and the two private `Δ_{[2:m]}` batches (`deltaP`, `deltaQ`) of the sum of
`psiCauchyDiagonalTerm` over four live frequencies. -/
noncomputable def MainTheorem.Eq30.postPsiDiagonalMass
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
          ∑ fourthFrequency : data.source.simultaneousLiveIndex → V,
            ∑ thirdFrequency : data.source.simultaneousLiveIndex → V,
              ∑ secondFrequency : data.source.simultaneousLiveIndex → V,
                ∑ firstFrequency : data.source.simultaneousLiveIndex → V,
                  MainTheorem.Eq30.psiCauchyDiagonalTerm data B F rows outer
                    gammaBarValues deltaP deltaQ firstFrequency secondFrequency
                    thirdFrequency fourthFrequency))))

/-- The absolute value of the four-row correlation `paperStaticLiveCorrelation` is at most
`postPsiDiagonalMass`, for rows with the same row spaces as `data.paperRows hnormal`. -/
theorem MainTheorem.Eq30.paperStaticLiveCorrelation_abs_le_postPsi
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
      MainTheorem.Eq30.postPsiDiagonalMass data B F rows := by
  classical
  let fixedLive := fun static : HVertex
      (data.source.simultaneousStaticIndex A) V =>
    Probability.avg (fun live : HVertex data.source.simultaneousLiveIndex V =>
      ∏ s : Fin 4,
        MainTheorem.Eq30.paperSplitRowFactor data F rows s static live)
  let batched := fun
      (outer : MainTheorem.Eq30.StaticOuter data V)
      (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V)
      (psiValues : MainTheorem.Eq30.StaticPsi data V)
      (deltaP deltaQ : MainTheorem.Eq30.StaticDelta data V) =>
    fixedLive (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
      gammaBarValues psiValues deltaP deltaQ)
  have hbatch :
      Probability.avg fixedLive =
        Probability.avg (fun outer : MainTheorem.Eq30.StaticOuter data V =>
          Probability.avg (fun gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V =>
            Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
              Probability.avg (fun deltaP : MainTheorem.Eq30.StaticDelta data V =>
                Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
                  batched outer gammaBarValues psiValues deltaP deltaQ))))) := by
    exact avg_cleanKStatic_eq_batch_averages
      (Module.finrank F2
        (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
      (Module.finrank F2
        (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
      (NormalForm.BlockCounts.coreIntersectionCount A)
      data.source.deltaTailCount data.source.omega1Count data.source.omega2Count
      (FinePartition.FourthRowRank.fourthGamma A data.hPairDis)
      (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis)
      (NormalForm.BlockCounts.pureRightCount A) data.source.a7KernelCount
      fixedLive
  have hreorder :
      Probability.avg fixedLive =
        Probability.avg (fun outer : MainTheorem.Eq30.StaticOuter data V =>
          Probability.avg (fun gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V =>
            Probability.avg (fun deltaP : MainTheorem.Eq30.StaticDelta data V =>
              Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
                Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
                  batched outer gammaBarValues psiValues deltaP deltaQ))))) := by
    rw [hbatch]
    apply congrArg Probability.avg
    funext outer
    apply congrArg Probability.avg
    funext gammaBarValues
    calc
      Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
          Probability.avg (fun deltaP : MainTheorem.Eq30.StaticDelta data V =>
            Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
              batched outer gammaBarValues psiValues deltaP deltaQ))) =
        Probability.avg (fun deltaP : MainTheorem.Eq30.StaticDelta data V =>
          Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
            Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
              batched outer gammaBarValues psiValues deltaP deltaQ))) := by
        exact Probability.avg_avg_comm _
      _ = Probability.avg (fun deltaP : MainTheorem.Eq30.StaticDelta data V =>
          Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
            Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
              batched outer gammaBarValues psiValues deltaP deltaQ))) := by
        apply congrArg Probability.avg
        funext deltaP
        exact Probability.avg_avg_comm _
  unfold MainTheorem.Eq30.paperStaticLiveCorrelation
  change |Probability.avg fixedLive| ≤ _
  rw [hreorder]
  calc
    |Probability.avg (fun outer : MainTheorem.Eq30.StaticOuter data V =>
        Probability.avg (fun gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V =>
          Probability.avg (fun deltaP : MainTheorem.Eq30.StaticDelta data V =>
            Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
              Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
                batched outer gammaBarValues psiValues deltaP deltaQ)))))| ≤
      Probability.avg (fun outer : MainTheorem.Eq30.StaticOuter data V =>
        |Probability.avg (fun gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V =>
          Probability.avg (fun deltaP : MainTheorem.Eq30.StaticDelta data V =>
            Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
              Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
                batched outer gammaBarValues psiValues deltaP deltaQ))))|) := by
      exact abs_avg_le_avg_abs _
    _ ≤ Probability.avg (fun outer : MainTheorem.Eq30.StaticOuter data V =>
        Probability.avg (fun gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V =>
          |Probability.avg (fun deltaP : MainTheorem.Eq30.StaticDelta data V =>
            Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
              Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
                batched outer gammaBarValues psiValues deltaP deltaQ)))|)) := by
      apply Probability.avg_le_avg
      intro outer
      exact abs_avg_le_avg_abs _
    _ ≤ Probability.avg (fun outer : MainTheorem.Eq30.StaticOuter data V =>
        Probability.avg (fun gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V =>
          Probability.avg (fun deltaP : MainTheorem.Eq30.StaticDelta data V =>
            |Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
              Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
                batched outer gammaBarValues psiValues deltaP deltaQ))|))) := by
      apply Probability.avg_le_avg
      intro outer
      apply Probability.avg_le_avg
      intro gammaBarValues
      exact abs_avg_le_avg_abs _
    _ ≤ Probability.avg (fun outer : MainTheorem.Eq30.StaticOuter data V =>
        Probability.avg (fun gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V =>
          Probability.avg (fun deltaP : MainTheorem.Eq30.StaticDelta data V =>
            Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
              |Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
                batched outer gammaBarValues psiValues deltaP deltaQ)|)))) := by
      apply Probability.avg_le_avg
      intro outer
      apply Probability.avg_le_avg
      intro gammaBarValues
      apply Probability.avg_le_avg
      intro deltaP
      exact abs_avg_le_avg_abs _
    _ ≤ MainTheorem.Eq30.postPsiDiagonalMass data B F rows := by
      unfold MainTheorem.Eq30.postPsiDiagonalMass
      apply Probability.avg_le_avg
      intro outer
      apply Probability.avg_le_avg
      intro gammaBarValues
      apply Probability.avg_le_avg
      intro deltaP
      apply Probability.avg_le_avg
      intro deltaQ
      exact MainTheorem.Eq30.psiBatch_fourierDiagonal_abs_le
        data hnormal B hB F rows hrows outer gammaBarValues deltaP deltaQ

end Grassmann.Pseudorandom

