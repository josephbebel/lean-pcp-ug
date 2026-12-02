import Grassmann.Pseudorandom.Eq30.Psi.BatchSum

/-!
# Cauchy–Schwarz over `Psi7b` in the full static average

Part of the proof of equation (30) (§7) of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann
graph have near-perfect expansion* (ECCC TR18-006). The average over all static coordinates is
split into the batch averages in the order of equation (30) (outer, `GammaBar`, `Psi7b`,
private `P`, private `Q`), and the `Psi7b` Cauchy–Schwarz bound
`MainTheorem.Eq30.paperSourceSum_psiCauchy` is applied inside. The private-`Δ` averages stay
outside the resulting square roots.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v

/-- The absolute value of the static average of the reindexed equation-(29) sum is at most the
average over outer, `GammaBar`, private-`P` and private-`Q` values of `psiCauchySum`. -/
theorem MainTheorem.Eq30.paperStaticAverage_psiCauchy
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
      (data.paperRows hnormal s).rowSpace = (rows s).rowSpace) :
    |Probability.avg (fun static : HVertex (data.source.simultaneousStaticIndex A) V =>
      data.source.paperReindexedConstraintSum A hnormal data.hUsup
        (MainTheorem.Eq30.physicalSourceWeight data hnormal B F rows static))| ≤
      Probability.avg (fun outer : MainTheorem.Eq30.StaticOuter data V =>
        Probability.avg (fun gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V =>
          Probability.avg (fun deltaP : MainTheorem.Eq30.StaticDelta data V =>
            Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
              MainTheorem.Eq30.psiCauchySum data hnormal B F rows outer
                gammaBarValues deltaP deltaQ)))) := by
  classical
  let sourceSum := fun static : HVertex (data.source.simultaneousStaticIndex A) V =>
    data.source.paperReindexedConstraintSum A hnormal data.hUsup
      (MainTheorem.Eq30.physicalSourceWeight data hnormal B F rows static)
  have hbatch :
      Probability.avg (fun static : HVertex (data.source.simultaneousStaticIndex A) V =>
          |sourceSum static|) =
        Probability.avg (fun outer : MainTheorem.Eq30.StaticOuter data V =>
          Probability.avg (fun gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V =>
            Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
              Probability.avg (fun deltaP : MainTheorem.Eq30.StaticDelta data V =>
                Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
                  |sourceSum
                    (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                      gammaBarValues psiValues deltaP deltaQ)|))))) := by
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
      (fun static => |sourceSum static|)
  calc
    |Probability.avg (fun static : HVertex (data.source.simultaneousStaticIndex A) V =>
        data.source.paperReindexedConstraintSum A hnormal data.hUsup
          (MainTheorem.Eq30.physicalSourceWeight data hnormal B F rows static))| ≤
        Probability.avg (fun static : HVertex (data.source.simultaneousStaticIndex A) V =>
          |sourceSum static|) := by
      exact abs_avg_le_avg_abs sourceSum
    _ = Probability.avg (fun outer : MainTheorem.Eq30.StaticOuter data V =>
        Probability.avg (fun gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V =>
          Probability.avg (fun deltaP : MainTheorem.Eq30.StaticDelta data V =>
            Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
              Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
                |sourceSum
                  (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                    gammaBarValues psiValues deltaP deltaQ)|))))) := by
      rw [hbatch]
      apply congrArg Probability.avg
      funext outer
      apply congrArg Probability.avg
      funext gammaBarValues
      calc
        Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
            Probability.avg (fun deltaP : MainTheorem.Eq30.StaticDelta data V =>
              Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
                |sourceSum
                  (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                    gammaBarValues psiValues deltaP deltaQ)|))) =
            Probability.avg (fun deltaP : MainTheorem.Eq30.StaticDelta data V =>
              Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
                Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
                  |sourceSum
                    (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                      gammaBarValues psiValues deltaP deltaQ)|))) := by
          exact Probability.avg_avg_comm _
        _ = Probability.avg (fun deltaP : MainTheorem.Eq30.StaticDelta data V =>
            Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
              Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
                |sourceSum
                  (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                    gammaBarValues psiValues deltaP deltaQ)|))) := by
          apply congrArg Probability.avg
          funext deltaP
          exact Probability.avg_avg_comm _
    _ ≤ Probability.avg (fun outer : MainTheorem.Eq30.StaticOuter data V =>
        Probability.avg (fun gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V =>
          Probability.avg (fun deltaP : MainTheorem.Eq30.StaticDelta data V =>
            Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
              MainTheorem.Eq30.psiCauchySum data hnormal B F rows outer
                gammaBarValues deltaP deltaQ)))) := by
      apply Probability.avg_le_avg
      intro outer
      apply Probability.avg_le_avg
      intro gammaBarValues
      apply Probability.avg_le_avg
      intro deltaP
      apply Probability.avg_le_avg
      intro deltaQ
      exact MainTheorem.Eq30.paperSourceSum_psiCauchy
        data hnormal B F rows hrows outer gammaBarValues deltaP deltaQ

end Grassmann.Pseudorandom
