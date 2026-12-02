import Grassmann.Pseudorandom.Eq30.Diagonal.SignedPaperReindex
import Grassmann.Pseudorandom.Eq30.Diagonal.SignedRoleReindex
import Grassmann.Pseudorandom.Eq30.StaticBatch.Basic

/-!
# Signed batch diagonal for equation (30)

Part of the proof of equation (30) (§7) in Khot–Minzer–Safra, *Pseudorandom sets in Grassmann
graph have near-perfect expansion* (ECCC TR18-006). The *static* coordinates of basis (26) are
those held fixed while the *live* `K_s` variables are Fourier-expanded, and a *batch* is a group
of static coordinates averaged in one Cauchy–Schwarz step of (30). The static/live correlation
`paperStaticLiveCorrelation` is rewritten exactly as an average over the static variables, taken
in the paper's order (the outer static variables, then the `GammaBar` batch `u_{Γ̄}`, the `Psi7b`
batch `z_{Ψ₇b}`, and the two private batches `p_{Δ[2:m]}` and `q_{Δ[2:m]}`), of a signed sum over
the eleven frequency roles `W, Y, Z, B, P, T, Q, N, S, D, X` of equation (29)
(`paperStaticLiveCorrelation_eq_signedBatchDiagonal`). The frequency sum is then regrouped into
the shared, left and residual roles of Lemma 7.2 (`Eq29.PaperFrequency.productEquivTermOneRoles`,
`signedBatchDiagonal_eq_signedBatchRoleDiagonal`). Both are identities, used before the
Cauchy–Schwarz estimates of the proof.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe v

/-- The signed sum over the eleven equation-(29) frequency roles of
`signedPaperFrequencyAmplitude`, averaged in the paper's order over the outer static variables and
the `GammaBar`, `Psi7b` and two private Delta batches. The fourth static frequency remains summed
inside `signedPaperFrequencyAmplitude`. -/
noncomputable def MainTheorem.Eq30.signedBatchDiagonal
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition)]
    [DecidableEq (Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension)) : ℝ :=
  Probability.avg (fun outer : MainTheorem.Eq30.StaticOuter data V =>
    Probability.avg (fun gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V =>
      Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
        Probability.avg (fun deltaP : MainTheorem.Eq30.StaticDelta data V =>
          Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
            ∑ paper : Eq29.PaperFrequency.Product V
                data.source.sharedA2.n1 data.source.sharedA2.n2
                data.source.sharedA2.n3 data.source.sharedA2.n4
                data.source.sharedA2.n5 data.source.sharedA2.n6
                data.source.a7Rank data.source.a7ComplementCount
                data.source.delta1Count,
              MainTheorem.Eq30.signedPaperFrequencyAmplitude
                data hnormal B F rows
                  (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                    gammaBarValues psiValues deltaP deltaQ)
                paper)))))

/-- If `B` is orthogonal and the four rows are presented by the basis-(26) row maps
(`hfirst`–`hfourth`), the static/live correlation `paperStaticLiveCorrelation` equals the signed
batch diagonal `signedBatchDiagonal`. -/
theorem MainTheorem.Eq30.paperStaticLiveCorrelation_eq_signedBatchDiagonal
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition)]
    [DecidableEq (Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (hfirst : data.paperLiveMap (rows 0) =
      (Basis26.FirstRow.k1Map data).comp (Basis26.FirstRow.sourceMap data))
    (hsecond : data.paperLiveMap (rows 1) =
      (Basis26.SecondRow.k2Map data).comp
        (Basis26.SecondRow.sourceMap data hnormal))
    (hthird : data.paperLiveMap (rows 2) =
      (Basis26.ThirdRow.k3Map data).comp
        (Basis26.ThirdRow.sourceMap data hnormal))
    (hfourth : data.paperLiveMap (rows 3) =
      (data.source.fourthSourceLiveMap A hnormal data.hUsup).comp
        (data.fourthCoefficientSourceMap hnormal)) :
    MainTheorem.Eq30.paperStaticLiveCorrelation data F rows =
      MainTheorem.Eq30.signedBatchDiagonal data hnormal B F rows := by
  classical
  unfold MainTheorem.Eq30.paperStaticLiveCorrelation
    MainTheorem.Eq30.signedBatchDiagonal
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
  apply congrArg Probability.avg
  funext outer
  apply congrArg Probability.avg
  funext gammaBarValues
  apply congrArg Probability.avg
  funext psiValues
  apply congrArg Probability.avg
  funext deltaP
  apply congrArg Probability.avg
  funext deltaQ
  change MainTheorem.Eq30.paperFixedStaticLiveAverage data F rows
      (MainTheorem.Eq30.staticAssignmentOfBatches data V outer gammaBarValues
        psiValues deltaP deltaQ) = _
  exact MainTheorem.Eq30.paperFixedStaticLiveAverage_eq_signedPaperSum
    data hnormal B hB F rows
      (MainTheorem.Eq30.staticAssignmentOfBatches data V outer gammaBarValues
        psiValues deltaP deltaQ)
      hfirst hsecond hthird hfourth

/-- `signedBatchDiagonal` with its frequency sum regrouped by
`Eq29.PaperFrequency.productEquivTermOneRoles` into separate sums over the shared, left and
residual role variables. The fourth static frequency remains inside
`signedPaperFrequencyAmplitude` until the later Cauchy–Schwarz steps. -/
noncomputable def MainTheorem.Eq30.signedBatchRoleDiagonal
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition)]
    [DecidableEq (Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension)) : ℝ :=
  Probability.avg (fun outer : MainTheorem.Eq30.StaticOuter data V =>
    Probability.avg (fun gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V =>
      Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
        Probability.avg (fun deltaP : MainTheorem.Eq30.StaticDelta data V =>
          Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
            ∑ shared : Eq29.ClearedFrequency.TermOneShared V
                data.source.sharedA2.n1 data.source.sharedA2.n2
                data.source.a7ComplementCount,
              ∑ left : Eq29.ClearedFrequency.TermOneLeft V
                  data.source.a7Rank data.source.delta1Count
                  data.source.sharedA2.n5 data.source.sharedA2.n6,
                ∑ residual : Eq29.PaperFrequency.TermOneResidual V
                    data.source.sharedA2.n3 data.source.sharedA2.n4
                    data.source.a7Rank data.source.delta1Count,
                  MainTheorem.Eq30.signedPaperFrequencyAmplitude
                    data hnormal B F rows
                    (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                      gammaBarValues psiValues deltaP deltaQ)
                    ((Eq29.PaperFrequency.productEquivTermOneRoles V
                      data.source.sharedA2.n1 data.source.sharedA2.n2
                      data.source.sharedA2.n3 data.source.sharedA2.n4
                      data.source.sharedA2.n5 data.source.sharedA2.n6
                      data.source.a7Rank data.source.a7ComplementCount
                      data.source.delta1Count).symm
                        (shared, left, residual)))))))

/-- The signed batch diagonal equals its regrouping `signedBatchRoleDiagonal` by the
eleven-role reindex `Eq29.PaperFrequency.productEquivTermOneRoles`. -/
theorem MainTheorem.Eq30.signedBatchDiagonal_eq_signedBatchRoleDiagonal
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition)]
    [DecidableEq (Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension)) :
    MainTheorem.Eq30.signedBatchDiagonal data hnormal B F rows =
      MainTheorem.Eq30.signedBatchRoleDiagonal data hnormal B F rows := by
  classical
  unfold MainTheorem.Eq30.signedBatchDiagonal
    MainTheorem.Eq30.signedBatchRoleDiagonal
  apply congrArg Probability.avg
  funext outer
  apply congrArg Probability.avg
  funext gammaBarValues
  apply congrArg Probability.avg
  funext psiValues
  apply congrArg Probability.avg
  funext deltaP
  apply congrArg Probability.avg
  funext deltaQ
  exact MainTheorem.Eq30.signedPaperSum_eq_termOneRoles
    data hnormal B F rows
      (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
        gammaBarValues psiValues deltaP deltaQ)

end Grassmann.Pseudorandom
