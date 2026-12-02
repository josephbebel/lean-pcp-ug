import Grassmann.Pseudorandom.Eq30.Delta.Cauchy
import Grassmann.Pseudorandom.Eq30.Psi.StaticAverage

/-!
# The `Δ_{[2:m]}` Cauchy–Schwarz step of equation (30), summed over frequencies

Part of the derivation of equation (30) in Section 7 of Khot–Minzer–Safra (KMS), "Pseudorandom
sets in Grassmann graph have near-perfect expansion" (ECCC TR18-006). This file averages the
per-frequency inequality `MainTheorem.Eq30.sourceWeight_delta_cauchySchwarz` over the paired
`Δ_{[2:m]}` batches, sums it over all frequency tuples of the equation-(29) reindexing
(`psiCauchySum_delta_cauchySchwarz`), and composes it with the `Ψ_{7b}` step
(`paperStaticAverage_deltaCauchy`).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe v

/-- The sum of `deltaCauchyWeight` over all frequency tuples `translatedSource static paper` of
the equation-(29) reindexing, where `static` is a frequency on the static block of the fourth row
and `paper` a frequency of (29). -/
def MainTheorem.Eq30.deltaCauchySum
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V) : ℝ := by
  classical
  exact ∑ static : Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition → V,
    ∑ paper : Eq29.PaperFrequency.Product V
        data.source.sharedA2.n1 data.source.sharedA2.n2
        data.source.sharedA2.n3 data.source.sharedA2.n4
        data.source.sharedA2.n5 data.source.sharedA2.n6
        data.source.a7Rank data.source.a7ComplementCount
        data.source.delta1Count,
      MainTheorem.Eq30.deltaCauchyWeight data hnormal B F rows outer
        gammaBarValues
        (MainTheorem.Eq30.translatedSource data hnormal static paper)

/-- The average over the two `Δ_{[2:m]}` batches of the post-`Ψ_{7b}` mass `psiCauchySum` is at
most `deltaCauchySum`. -/
theorem MainTheorem.Eq30.psiCauchySum_delta_cauchySchwarz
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
    (hfourth : rows 3 = data.paperRows hnormal 3)
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V) :
    Probability.avg (fun deltaP : MainTheorem.Eq30.StaticDelta data V =>
        Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
          MainTheorem.Eq30.psiCauchySum data hnormal B F rows outer
            gammaBarValues deltaP deltaQ)) ≤
      MainTheorem.Eq30.deltaCauchySum data hnormal B F rows outer
        gammaBarValues := by
  classical
  unfold MainTheorem.Eq30.psiCauchySum MainTheorem.Eq30.deltaCauchySum
  calc
    Probability.avg (fun deltaP : MainTheorem.Eq30.StaticDelta data V =>
        Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
          ∑ static, ∑ paper,
            MainTheorem.Eq30.psiCauchyWeight data hnormal B F rows outer
              gammaBarValues deltaP deltaQ
              (MainTheorem.Eq30.translatedSource data hnormal static paper))) =
        Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
          Probability.avg (fun deltaP : MainTheorem.Eq30.StaticDelta data V =>
            ∑ static, ∑ paper,
              MainTheorem.Eq30.psiCauchyWeight data hnormal B F rows outer
                gammaBarValues deltaP deltaQ
                (MainTheorem.Eq30.translatedSource data hnormal static paper))) := by
      exact Probability.avg_avg_comm _
    _ = Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
        ∑ static, ∑ paper,
          Probability.avg (fun deltaP : MainTheorem.Eq30.StaticDelta data V =>
            MainTheorem.Eq30.psiCauchyWeight data hnormal B F rows outer
              gammaBarValues deltaP deltaQ
              (MainTheorem.Eq30.translatedSource data hnormal static paper))) := by
      apply congrArg Probability.avg
      funext deltaQ
      rw [Probability.avg_sum_comm]
      apply Finset.sum_congr rfl
      intro static _
      rw [Probability.avg_sum_comm]
    _ = ∑ static, ∑ paper,
        Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
          Probability.avg (fun deltaP : MainTheorem.Eq30.StaticDelta data V =>
            MainTheorem.Eq30.psiCauchyWeight data hnormal B F rows outer
              gammaBarValues deltaP deltaQ
              (MainTheorem.Eq30.translatedSource data hnormal static paper))) := by
      rw [Probability.avg_sum_comm]
      apply Finset.sum_congr rfl
      intro static _
      rw [Probability.avg_sum_comm]
    _ ≤ ∑ static, ∑ paper,
        MainTheorem.Eq30.deltaCauchyWeight data hnormal B F rows outer
          gammaBarValues
          (MainTheorem.Eq30.translatedSource data hnormal static paper) := by
      apply Finset.sum_le_sum
      intro static _
      apply Finset.sum_le_sum
      intro paper _
      exact MainTheorem.Eq30.sourceWeight_delta_cauchySchwarz
        data hnormal B F rows hrows hfourth outer gammaBarValues
        (MainTheorem.Eq30.translatedSource data hnormal static paper)

/-- Equation (30) after the `Ψ_{7b}` and `Δ_{[2:m]}` Cauchy–Schwarz steps: for rows with the
rowspaces of `paperRows` and fourth row equal to `paperRows hnormal 3`, the absolute value of the
average over static assignments of the reindexed constraint sum is at most the average over the
outer static variables and the `Γ̄` values of `deltaCauchySum`. -/
theorem MainTheorem.Eq30.paperStaticAverage_deltaCauchy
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
    (hfourth : rows 3 = data.paperRows hnormal 3) :
    |Probability.avg (fun static : HVertex (data.source.simultaneousStaticIndex A) V =>
      data.source.paperReindexedConstraintSum A hnormal data.hUsup
        (MainTheorem.Eq30.physicalSourceWeight data hnormal B F rows static))| ≤
      Probability.avg (fun outer : MainTheorem.Eq30.StaticOuter data V =>
        Probability.avg (fun gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V =>
          MainTheorem.Eq30.deltaCauchySum data hnormal B F rows outer
            gammaBarValues)) := by
  apply (MainTheorem.Eq30.paperStaticAverage_psiCauchy
    data hnormal B F rows hrows).trans
  apply Probability.avg_le_avg
  intro outer
  apply Probability.avg_le_avg
  intro gammaBarValues
  exact MainTheorem.Eq30.psiCauchySum_delta_cauchySchwarz
    data hnormal B F rows hrows hfourth outer gammaBarValues

end Grassmann.Pseudorandom
