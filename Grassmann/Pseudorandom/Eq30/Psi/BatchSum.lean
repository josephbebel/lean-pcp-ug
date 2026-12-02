import Grassmann.Pseudorandom.Eq30.Psi.Cauchy
import Grassmann.Pseudorandom.Eq30.ResidualTranslation

/-!
# Cauchy–Schwarz over `Psi7b` in the equation-(29) frequency sum

Part of the proof of equation (30) (§7) of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann
graph have near-perfect expansion* (ECCC TR18-006). Equation (29) expresses the four-row
correlation as a sum over frequency tuples `translatedSource static paper`, indexed by a static
fourth-row frequency and the eleven frequency blocks of (29). This file applies the triangle
inequality to that sum and then, to each term, Cauchy–Schwarz over the `Psi7b` values
(`MainTheorem.Eq30.physicalSourceWeight_psi_cauchySchwarz`); the result is
`MainTheorem.Eq30.paperSourceSum_psiCauchy`.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe v

/-- The `Psi7b` average of the squared `M₂` fiber value of a frequency tuple, at fixed outer,
`GammaBar` and private-`Δ` values. -/
def MainTheorem.Eq30.secondPsiSquare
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
    (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V)
    (deltaP deltaQ : MainTheorem.Eq30.StaticDelta data V)
    (source : MainTheorem.Eq30.SourceTuple data V) : ℝ :=
  Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
    deltaFiberValue
      (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 1
        (MainTheorem.Eq30.staticAssignmentOfBatches data V outer gammaBarValues
          psiValues deltaP deltaQ))
      (MainTheorem.Eq30.Canonical.secondSource data hnormal) source.1.2.1 ^ 2)

/-- The weight of a frequency tuple after Cauchy–Schwarz over `Psi7b`: the absolute values of the
`M₁` and `M₃` fiber values at `Psi7b = 0`, times the square roots of the `Psi7b`-averaged squares
of the `M₂` and `M₄` fiber values. -/
def MainTheorem.Eq30.psiCauchyWeight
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
    (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V)
    (deltaP deltaQ : MainTheorem.Eq30.StaticDelta data V)
    (source : MainTheorem.Eq30.SourceTuple data V) : ℝ :=
  let staticAt := fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
    MainTheorem.Eq30.staticAssignmentOfBatches data V outer gammaBarValues
      psiValues deltaP deltaQ
  let first := fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
    deltaFiberValue
      (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 0
        (staticAt psiValues))
      (MainTheorem.Eq30.Canonical.firstSource data) source.1.1
  let third := fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
    deltaFiberValue
      (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 2
        (staticAt psiValues))
      (MainTheorem.Eq30.Canonical.thirdSource data hnormal) source.1.2.2.1
  let fourth := fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
    deltaFiberValue
      (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 3
        (staticAt psiValues))
      (MainTheorem.Eq30.Canonical.fourthSource data hnormal)
      (data.source.completeFourthFrequency source)
  |first 0| * Real.sqrt
      (MainTheorem.Eq30.secondPsiSquare data hnormal B F rows outer
        gammaBarValues deltaP deltaQ source) *
    |third 0| * Real.sqrt (Probability.avg (fun psiValues => fourth psiValues ^ 2))

/-- The sum of `psiCauchyWeight` over all frequency tuples `translatedSource static paper`, where
`static` is a static fourth-row frequency and `paper` runs over the eleven frequency blocks of
equation (29). -/
def MainTheorem.Eq30.psiCauchySum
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
    (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V)
    (deltaP deltaQ : MainTheorem.Eq30.StaticDelta data V) : ℝ := by
  classical
  exact ∑ static : Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition → V,
    ∑ paper : Eq29.PaperFrequency.Product V
        data.source.sharedA2.n1 data.source.sharedA2.n2
        data.source.sharedA2.n3 data.source.sharedA2.n4
        data.source.sharedA2.n5 data.source.sharedA2.n6
        data.source.a7Rank data.source.a7ComplementCount
        data.source.delta1Count,
      MainTheorem.Eq30.psiCauchyWeight data hnormal B F rows outer
        gammaBarValues deltaP deltaQ
        (MainTheorem.Eq30.translatedSource data hnormal static paper)

/-- For fixed outer, `GammaBar` and private-`Δ` values, the `Psi7b` average of the absolute value of
the reindexed equation-(29) sum is at most `psiCauchySum`. -/
theorem MainTheorem.Eq30.paperSourceSum_psiCauchy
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
    (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V)
    (deltaP deltaQ : MainTheorem.Eq30.StaticDelta data V) :
    Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
        |data.source.paperReindexedConstraintSum A hnormal data.hUsup
          (MainTheorem.Eq30.physicalSourceWeight data hnormal B F rows
            (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
              gammaBarValues psiValues deltaP deltaQ))|) ≤
      MainTheorem.Eq30.psiCauchySum data hnormal B F rows outer
        gammaBarValues deltaP deltaQ := by
  classical
  unfold Basis26.Source.paperReindexedConstraintSum
    MainTheorem.Eq30.psiCauchySum
  calc
    Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
        |∑ static, ∑ paper,
          MainTheorem.Eq30.physicalSourceWeight data hnormal B F rows
            (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
              gammaBarValues psiValues deltaP deltaQ)
            (MainTheorem.Eq30.translatedSource data hnormal static paper)|) ≤
        Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
          ∑ static, ∑ paper,
            |MainTheorem.Eq30.physicalSourceWeight data hnormal B F rows
              (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                gammaBarValues psiValues deltaP deltaQ)
              (MainTheorem.Eq30.translatedSource data hnormal static paper)|) := by
      apply Probability.avg_le_avg
      intro psiValues
      refine (Finset.abs_sum_le_sum_abs _ Finset.univ).trans ?_
      apply Finset.sum_le_sum
      intro static _
      exact Finset.abs_sum_le_sum_abs _ Finset.univ
    _ = ∑ static, ∑ paper,
        Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
          |MainTheorem.Eq30.physicalSourceWeight data hnormal B F rows
            (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
              gammaBarValues psiValues deltaP deltaQ)
            (MainTheorem.Eq30.translatedSource data hnormal static paper)|) := by
      rw [Probability.avg_sum_comm]
      apply Finset.sum_congr rfl
      intro static _
      rw [Probability.avg_sum_comm]
    _ ≤ ∑ static, ∑ paper,
        MainTheorem.Eq30.psiCauchyWeight data hnormal B F rows outer
          gammaBarValues deltaP deltaQ
          (MainTheorem.Eq30.translatedSource data hnormal static paper) := by
      apply Finset.sum_le_sum
      intro static _
      apply Finset.sum_le_sum
      intro paper _
      exact MainTheorem.Eq30.physicalSourceWeight_psi_cauchySchwarz
        data hnormal B F rows hrows outer gammaBarValues deltaP deltaQ
        (MainTheorem.Eq30.translatedSource data hnormal static paper)

end Grassmann.Pseudorandom
