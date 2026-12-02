import Grassmann.Pseudorandom.Eq30.Delta.BatchSum
import Grassmann.Pseudorandom.Eq30.FourthRow
import Grassmann.Pseudorandom.Eq30.FourthSquare.GammaBarSquare
import Grassmann.Pseudorandom.Eq30.Second.GammaBarSquare
import Grassmann.Pseudorandom.Eq30.Psi.CoefficientCauchy

/-!
# Cauchy–Schwarz over `GammaBar` in equation (30)

This file carries out the final Cauchy–Schwarz step that produces equation (30) (§7) of
Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion* (ECCC
TR18-006): the bound by `√Term₁ · √Term₂`, pairing the first and third rows against the fourth and
second. The `GammaBar` values are the variables `u_{Γ̄}` of the paper.

The square masses of the second and fourth rows `M₂`, `M₄` do not depend on `GammaBar`, while those
of `M₁` and `M₃` share the same `GammaBar` values. The file defines `Term₁`
(`MainTheorem.Eq30.firstThirdBatchMass`) and `Term₂` (`MainTheorem.Eq30.fourthSecondBatchMass`) as
in the paper, the corresponding masses of the expansion over frequency tuples
(`translatedFirstThirdBatchMass`, `sourceExpandedFourthSecondBatchMass`), and proves the
Cauchy–Schwarz bound `MainTheorem.Eq30.deltaCauchySum_sourceExpanded_gamma_cauchySchwarz` for the
latter. `Term₁` and `Term₂` are bounded by Lemmas 7.2 and 7.3 of the paper.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe v

/-- Four real numbers attached to one frequency tuple after the private-`Δ` averaging: the
averaged squared fiber values of the rows `M₁, M₂, M₃, M₄`. -/
structure MainTheorem.Eq30.SourceSquareMasses where
  first : ℝ
  second : ℝ
  third : ℝ
  fourth : ℝ

/-- Frequencies on the `K1` index `Eq29.ClearedK1Index` of equation (29), with values in `V`. -/
abbrev MainTheorem.Eq30.K1Frequency
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v) :=
  Eq29.ClearedK1Index data.source.sharedA2.n1 data.source.sharedA2.n2
    data.source.sharedA2.n5 data.source.sharedA2.n6 data.source.a7Rank
    data.source.a7ComplementCount data.source.delta1Count → V

/-- Frequencies on the `K3` index `Eq29.ClearedK3Index` of equation (29), with values in `V`. -/
abbrev MainTheorem.Eq30.K3Frequency
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v) :=
  Eq29.ClearedK3Index data.source.sharedA2.n1 data.source.sharedA2.n2
    data.source.sharedA2.n3 data.source.sharedA2.n4 data.source.a7Rank
    data.source.a7ComplementCount data.source.delta1Count → V

/-- The partial Fourier coefficient of the fourth-row factor in equation (29) at a `K4` frequency.
Its Fourier variables are the eight `K4` blocks; the complementary `J4` variables are fixed by
the static batch values. -/
noncomputable def MainTheorem.Eq30.paperFourthBatchFourierCoeff
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V)
    (psiValues : MainTheorem.Eq30.StaticPsi data V)
    (deltaP deltaQ : MainTheorem.Eq30.StaticDelta data V)
    (frequency : Basis26.FourthRow.K4Index
      data.source.sharedA2 data.source.finePartition → V) : ℝ :=
  fourierCoeff B
    (MainTheorem.Eq30.restrictedPaperRowFactor data F
      (data.paperRows hnormal 3) (data.fourthK4SourceMap hnormal)
      (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
        gammaBarValues psiValues deltaP deltaQ))
    frequency

/-- The square of the `M₁` fiber value of a `K1` frequency at the given outer and `GammaBar`
values and private-`P` values `delta`, all other static batches being zero. -/
noncomputable def MainTheorem.Eq30.firstDeltaFiberSquare
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V)
    (frequency : MainTheorem.Eq30.K1Frequency data V)
    (delta : MainTheorem.Eq30.StaticDelta data V) : ℝ :=
  deltaFiberValue
      (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 0
        (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
          gammaBarValues 0 delta 0))
      (MainTheorem.Eq30.Canonical.firstSource data) frequency ^ 2

/-- The square of the `M₃` fiber value of a `K3` frequency at the given outer and `GammaBar`
values and private-`Q` values `delta`, all other static batches being zero. -/
noncomputable def MainTheorem.Eq30.thirdDeltaFiberSquare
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
    (frequency : MainTheorem.Eq30.K3Frequency data V)
    (delta : MainTheorem.Eq30.StaticDelta data V) : ℝ :=
  deltaFiberValue
      (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 2
        (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
          gammaBarValues 0 0 delta))
      (MainTheorem.Eq30.Canonical.thirdSource data hnormal) frequency ^ 2

/-- The four square masses of a frequency tuple at fixed outer and `GammaBar` values: the
private-`Δ` averages of the squared `M₁` and `M₃` fiber values, of `secondPsiSquare` for `M₂`, and
of the `Psi7b`-averaged squared `M₄` fiber value. -/
noncomputable def MainTheorem.Eq30.sourceSquareMasses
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
    (source : MainTheorem.Eq30.SourceTuple data V) :
    MainTheorem.Eq30.SourceSquareMasses :=
  let second := fun delta : MainTheorem.Eq30.StaticDelta data V =>
    MainTheorem.Eq30.secondPsiSquare data hnormal B F rows outer
      gammaBarValues 0 delta source
  let fourth := fun delta : MainTheorem.Eq30.StaticDelta data V =>
    Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
      deltaFiberValue
        (MainTheorem.Eq30.paperRowSourceAmplitude data B F
          (data.paperRows hnormal) 3
          (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
            gammaBarValues psiValues 0 delta))
        (MainTheorem.Eq30.Canonical.fourthSource data hnormal)
        (data.source.completeFourthFrequency source) ^ 2)
  { first := Probability.avg (MainTheorem.Eq30.firstDeltaFiberSquare
      data B F rows outer gammaBarValues source.1.1)
    second := Probability.avg second
    third := Probability.avg (MainTheorem.Eq30.thirdDeltaFiberSquare
      data hnormal B F rows outer gammaBarValues source.1.2.2.1)
    fourth := Probability.avg fourth }

/-- `Term₁` of equation (30): the outer average of the sum, over frequencies of equation (29), of
the product of the `GammaBar`- and `deltaP`-averaged square of the `M₁` coefficient and the
`GammaBar`- and `deltaQ`-averaged square of the `M₃` coefficient. The `M₁` frequency still
contains the σ-translation of equation (29); it is removed by the reindexing in the proof of
Lemma 7.2. -/
noncomputable def MainTheorem.Eq30.firstThirdBatchMass
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension)) : ℝ := by
  classical
  exact Probability.avg (fun outer : MainTheorem.Eq30.StaticOuter data V =>
    ∑ paper : Eq29.PaperFrequency.Product V
        data.source.sharedA2.n1 data.source.sharedA2.n2
        data.source.sharedA2.n3 data.source.sharedA2.n4
        data.source.sharedA2.n5 data.source.sharedA2.n6
        data.source.a7Rank data.source.a7ComplementCount
        data.source.delta1Count,
      let source :=
        MainTheorem.Eq30.paperRoleTranslatedSource data hnormal paper
      let firstFrequency :=
        dualFrequencyAction (Basis26.FirstRow.k1Map data) source.1
      let thirdFrequency :=
        dualFrequencyAction
          (Basis26.ThirdRow.k3Map data) source.2.2.1
      Probability.avg (fun gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V =>
          Probability.avg (fun deltaP : MainTheorem.Eq30.StaticDelta data V =>
            MainTheorem.Eq30.paperBatchFourierCoeff data B F rows outer
              gammaBarValues deltaP 0 0 firstFrequency 0 ^ 2)) *
        Probability.avg (fun gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V =>
          Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
            MainTheorem.Eq30.paperBatchFourierCoeff data B F rows outer
              gammaBarValues 0 deltaQ 2 thirdFrequency 0 ^ 2)))

/-- The `M₁`/`M₃` mass of the expansion over frequency tuples `translatedSource static paper`: the
outer average of the sum, over static fourth-row frequencies and frequencies of (29), of the
product of the `GammaBar`-averaged `first` and `third` masses of `sourceSquareMasses`. It is not
the paper's `Term₁` (`firstThirdBatchMass`). -/
noncomputable def MainTheorem.Eq30.translatedFirstThirdBatchMass
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension)) : ℝ := by
  classical
  exact Probability.avg (fun outer : MainTheorem.Eq30.StaticOuter data V =>
    ∑ static : Basis26.FourthRow.StaticIndex
        data.source.sharedA2 data.source.finePartition → V,
      ∑ paper : Eq29.PaperFrequency.Product V
          data.source.sharedA2.n1 data.source.sharedA2.n2
          data.source.sharedA2.n3 data.source.sharedA2.n4
          data.source.sharedA2.n5 data.source.sharedA2.n6
          data.source.a7Rank data.source.a7ComplementCount
          data.source.delta1Count,
        let source := MainTheorem.Eq30.translatedSource data hnormal static paper
        Probability.avg (fun gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V =>
            (MainTheorem.Eq30.sourceSquareMasses data hnormal B F rows outer
              gammaBarValues source).first) *
          Probability.avg (fun gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V =>
            (MainTheorem.Eq30.sourceSquareMasses data hnormal B F rows outer
              gammaBarValues source).third))

/-- `Term₂` of equation (30): the outer average of the sum, over frequencies of equation (29), of
the product of the `deltaQ`- and `psiValues`-averaged squares of the `M₄` coefficient
`paperFourthBatchFourierCoeff` and of the `M₂` coefficient, at `GammaBar = 0`. `M₄` enters through
its single partial `K4` Fourier coefficient, not as a sum of squares over the full `K4 ⊕ Static`
index; the `M₂` frequency keeps the σ-translation of equation (29). -/
noncomputable def MainTheorem.Eq30.fourthSecondBatchMass
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension)) : ℝ := by
  classical
  exact Probability.avg (fun outer : MainTheorem.Eq30.StaticOuter data V =>
    ∑ paper : Eq29.PaperFrequency.Product V
        data.source.sharedA2.n1 data.source.sharedA2.n2
        data.source.sharedA2.n3 data.source.sharedA2.n4
        data.source.sharedA2.n5 data.source.sharedA2.n6
        data.source.a7Rank data.source.a7ComplementCount
        data.source.delta1Count,
      let source :=
        MainTheorem.Eq30.paperRoleTranslatedSource data hnormal paper
      let secondFrequency :=
        dualFrequencyAction (Basis26.SecondRow.k2Map data) source.2.1
      Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
          Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
            MainTheorem.Eq30.paperFourthBatchFourierCoeff data hnormal B F
              outer 0 psiValues 0 deltaQ source.2.2.2 ^ 2)) *
        Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
          Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
            MainTheorem.Eq30.paperBatchFourierCoeff data B F rows outer
              0 0 deltaQ 1 secondFrequency psiValues ^ 2)))

/-- The `M₄`/`M₂` mass of the expansion over frequency tuples `translatedSource static paper` at
`GammaBar = 0`: the outer average of the sum of `fourth * second` from `sourceSquareMasses`. It is
not the paper's `Term₂` (`fourthSecondBatchMass`). -/
noncomputable def MainTheorem.Eq30.sourceExpandedFourthSecondBatchMass
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension)) : ℝ := by
  classical
  exact Probability.avg (fun outer : MainTheorem.Eq30.StaticOuter data V =>
    ∑ static : Basis26.FourthRow.StaticIndex
        data.source.sharedA2 data.source.finePartition → V,
      ∑ paper : Eq29.PaperFrequency.Product V
          data.source.sharedA2.n1 data.source.sharedA2.n2
          data.source.sharedA2.n3 data.source.sharedA2.n4
          data.source.sharedA2.n5 data.source.sharedA2.n6
          data.source.a7Rank data.source.a7ComplementCount
          data.source.delta1Count,
        let source := MainTheorem.Eq30.translatedSource data hnormal static paper
        let mass := MainTheorem.Eq30.sourceSquareMasses
          data hnormal B F rows outer 0 source
        mass.fourth * mass.second)

/-- Cauchy–Schwarz over `GammaBar` and the frequency tuples: if `rows` has the same row spaces as
`data.paperRows hnormal`, the average over outer and `GammaBar` values of `deltaCauchySum` is at
most `√translatedFirstThirdBatchMass · √sourceExpandedFourthSecondBatchMass`. -/
theorem MainTheorem.Eq30.deltaCauchySum_sourceExpanded_gamma_cauchySchwarz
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
    Probability.avg (fun outer : MainTheorem.Eq30.StaticOuter data V =>
        Probability.avg (fun gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V =>
          MainTheorem.Eq30.deltaCauchySum data hnormal B F rows outer
            gammaBarValues)) ≤
      Real.sqrt (MainTheorem.Eq30.translatedFirstThirdBatchMass
          data hnormal B F rows) *
        Real.sqrt (MainTheorem.Eq30.sourceExpandedFourthSecondBatchMass
          data hnormal B F rows) := by
  classical
  let Freq :=
    (Basis26.FourthRow.StaticIndex
        data.source.sharedA2 data.source.finePartition → V) ×
      Eq29.PaperFrequency.Product V
        data.source.sharedA2.n1 data.source.sharedA2.n2
        data.source.sharedA2.n3 data.source.sharedA2.n4
        data.source.sharedA2.n5 data.source.sharedA2.n6
        data.source.a7Rank data.source.a7ComplementCount data.source.delta1Count
  let source : Freq → MainTheorem.Eq30.SourceTuple data V := fun freq =>
    MainTheorem.Eq30.translatedSource data hnormal freq.1 freq.2
  let mass : MainTheorem.Eq30.StaticOuter data V →
      MainTheorem.Eq30.StaticGammaBar data V → Freq →
        MainTheorem.Eq30.SourceSquareMasses :=
    fun outer gammaBarValues freq => MainTheorem.Eq30.sourceSquareMasses
      data hnormal B F rows outer gammaBarValues (source freq)
  let cleared : MainTheorem.Eq30.StaticOuter data V → Freq →
      MainTheorem.Eq30.SourceSquareMasses :=
    fun outer freq => MainTheorem.Eq30.sourceSquareMasses
      data hnormal B F rows outer 0 (source freq)
  let M1 := fun outer gammaBarValues freq =>
    (mass outer gammaBarValues freq).first
  let M2 := fun outer freq => (cleared outer freq).second
  let M3 := fun outer gammaBarValues freq =>
    (mass outer gammaBarValues freq).third
  let M4 := fun outer freq => (cleared outer freq).fourth
  have hsecond (outer : MainTheorem.Eq30.StaticOuter data V)
      (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V)
      (freq : Freq) (delta : MainTheorem.Eq30.StaticDelta data V) :
      MainTheorem.Eq30.secondPsiSquare data hnormal B F rows outer
          gammaBarValues 0 delta (source freq) =
        MainTheorem.Eq30.secondPsiSquare data hnormal B F rows outer
          0 0 delta (source freq) := by
    exact MainTheorem.Eq30.secondPsiSquare_gammaBar_independent
      data hnormal B F rows hrows outer gammaBarValues 0 0 delta (source freq)
  have hfourth (outer : MainTheorem.Eq30.StaticOuter data V)
      (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V)
      (freq : Freq) (delta : MainTheorem.Eq30.StaticDelta data V)
      (psiValues : MainTheorem.Eq30.StaticPsi data V) :
      (deltaFiberValue
          (MainTheorem.Eq30.paperRowSourceAmplitude data B F
            (data.paperRows hnormal) 3
            (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
              gammaBarValues psiValues 0 delta))
          (MainTheorem.Eq30.Canonical.fourthSource data hnormal)
          (data.source.completeFourthFrequency (source freq))) ^ 2 =
        deltaFiberValue
          (MainTheorem.Eq30.paperRowSourceAmplitude data B F
            (data.paperRows hnormal) 3
            (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
              0 psiValues 0 delta))
          (MainTheorem.Eq30.Canonical.fourthSource data hnormal)
          (data.source.completeFourthFrequency (source freq)) ^ 2 := by
    exact MainTheorem.Eq30.fourthRowFiber_sq_gammaBar_independent
      data hnormal B F outer gammaBarValues psiValues 0 delta
      (data.source.completeFourthFrequency (source freq))
  have hweight (outer : MainTheorem.Eq30.StaticOuter data V)
      (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V)
      (freq : Freq) :
      MainTheorem.Eq30.deltaCauchyWeight data hnormal B F rows outer
          gammaBarValues (source freq) =
        Real.sqrt (M1 outer gammaBarValues freq) *
          Real.sqrt (M2 outer freq) *
          Real.sqrt (M3 outer gammaBarValues freq) *
          Real.sqrt (M4 outer freq) := by
    unfold M1 M2 M3 M4 mass cleared
    unfold MainTheorem.Eq30.deltaCauchyWeight
      MainTheorem.Eq30.sourceSquareMasses
    dsimp only [MainTheorem.Eq30.firstDeltaFiberSquare,
      MainTheorem.Eq30.thirdDeltaFiberSquare]
    simp_rw [hsecond outer gammaBarValues freq]
    simp_rw [hfourth outer gammaBarValues freq]
    rfl
  have hM1 (outer : MainTheorem.Eq30.StaticOuter data V)
      (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V)
      (freq : Freq) : 0 ≤ M1 outer gammaBarValues freq := by
    unfold M1 mass MainTheorem.Eq30.sourceSquareMasses
    exact Probability.avg_nonneg fun _ => sq_nonneg _
  have hM2 (outer : MainTheorem.Eq30.StaticOuter data V)
      (freq : Freq) : 0 ≤ M2 outer freq := by
    unfold M2 cleared MainTheorem.Eq30.sourceSquareMasses
      MainTheorem.Eq30.secondPsiSquare
    exact Probability.avg_nonneg fun _ => Probability.avg_nonneg fun _ => sq_nonneg _
  have hM3 (outer : MainTheorem.Eq30.StaticOuter data V)
      (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V)
      (freq : Freq) : 0 ≤ M3 outer gammaBarValues freq := by
    unfold M3 mass MainTheorem.Eq30.sourceSquareMasses
    exact Probability.avg_nonneg fun _ => sq_nonneg _
  have hM4 (outer : MainTheorem.Eq30.StaticOuter data V)
      (freq : Freq) : 0 ≤ M4 outer freq := by
    unfold M4 cleared MainTheorem.Eq30.sourceSquareMasses
    exact Probability.avg_nonneg fun _ => Probability.avg_nonneg fun _ => sq_nonneg _
  let left := fun outer freq => Real.sqrt (M2 outer freq)
  let right := fun outer freq => Real.sqrt (M4 outer freq)
  let varyingFirst := fun outer gammaBarValues freq =>
    Real.sqrt (M1 outer gammaBarValues freq)
  let varyingThird := fun outer gammaBarValues freq =>
    Real.sqrt (M3 outer gammaBarValues freq)
  have hleft :
      Probability.avg (fun outer : MainTheorem.Eq30.StaticOuter data V =>
          Probability.avg (fun gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V =>
            MainTheorem.Eq30.deltaCauchySum data hnormal B F rows outer
              gammaBarValues)) =
        Probability.avg (fun outer : MainTheorem.Eq30.StaticOuter data V =>
          ∑ freq : Freq,
            Probability.avg (fun gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V =>
              MainTheorem.Eq30.deltaCauchyWeight data hnormal B F rows outer
                gammaBarValues (source freq))) := by
    apply congrArg Probability.avg
    funext outer
    unfold MainTheorem.Eq30.deltaCauchySum
    rw [Fintype.sum_prod_type]
    rw [Probability.avg_sum_comm]
    apply Finset.sum_congr rfl
    intro static _
    rw [Probability.avg_sum_comm]
  have hrewrite :
      Probability.avg (fun outer : MainTheorem.Eq30.StaticOuter data V =>
          ∑ freq : Freq,
            Probability.avg (fun gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V =>
              MainTheorem.Eq30.deltaCauchyWeight data hnormal B F rows outer
                gammaBarValues (source freq))) =
        Probability.avg (fun outer : MainTheorem.Eq30.StaticOuter data V =>
          ∑ freq : Freq,
            Probability.avg (fun gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V =>
              |left outer freq| * |varyingFirst outer gammaBarValues freq| *
                |right outer freq| *
                  |varyingThird outer gammaBarValues freq|)) := by
    apply congrArg Probability.avg
    funext outer
    apply Finset.sum_congr rfl
    intro freq _
    apply congrArg Probability.avg
    funext gammaBarValues
    rw [hweight outer gammaBarValues freq]
    simp only [left, right, varyingFirst, varyingThird,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    ring
  have hfirstMass :
      Probability.avg (fun outer : MainTheorem.Eq30.StaticOuter data V =>
          ∑ freq : Freq,
            Probability.avg (fun gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V =>
                varyingThird outer gammaBarValues freq ^ 2) *
              Probability.avg (fun gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V =>
                varyingFirst outer gammaBarValues freq ^ 2)) =
        MainTheorem.Eq30.translatedFirstThirdBatchMass
          data hnormal B F rows := by
    unfold MainTheorem.Eq30.translatedFirstThirdBatchMass
    apply congrArg Probability.avg
    funext outer
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro static _
    apply Finset.sum_congr rfl
    intro paper _
    let freq : Freq := (static, paper)
    have hthirdSq :
        (fun gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V =>
          varyingThird outer gammaBarValues freq ^ 2) =
          fun gammaBarValues => M3 outer gammaBarValues freq := by
      funext gammaBarValues
      unfold varyingThird
      rw [Real.sq_sqrt (hM3 outer gammaBarValues freq)]
    have hfirstSq :
        (fun gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V =>
          varyingFirst outer gammaBarValues freq ^ 2) =
          fun gammaBarValues => M1 outer gammaBarValues freq := by
      funext gammaBarValues
      unfold varyingFirst
      rw [Real.sq_sqrt (hM1 outer gammaBarValues freq)]
    rw [hthirdSq, hfirstSq]
    unfold M1 M3 mass
    dsimp only [freq, source]
    ring
  have hsecondMass :
      Probability.avg (fun outer : MainTheorem.Eq30.StaticOuter data V =>
          ∑ freq : Freq, left outer freq ^ 2 * right outer freq ^ 2) =
        MainTheorem.Eq30.sourceExpandedFourthSecondBatchMass
          data hnormal B F rows := by
    unfold MainTheorem.Eq30.sourceExpandedFourthSecondBatchMass
    apply congrArg Probability.avg
    funext outer
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro static _
    apply Finset.sum_congr rfl
    intro paper _
    let freq : Freq := (static, paper)
    unfold left right
    rw [Real.sq_sqrt (hM2 outer freq), Real.sq_sqrt (hM4 outer freq)]
    unfold M2 M4 cleared
    dsimp only [freq, source]
    ring
  rw [hleft, hrewrite]
  calc
    Probability.avg (fun outer : MainTheorem.Eq30.StaticOuter data V =>
        ∑ freq : Freq,
          Probability.avg (fun gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V =>
            |left outer freq| * |varyingFirst outer gammaBarValues freq| *
              |right outer freq| *
                |varyingThird outer gammaBarValues freq|)) ≤
      Real.sqrt (Probability.avg (fun outer : MainTheorem.Eq30.StaticOuter data V =>
        ∑ freq : Freq, left outer freq ^ 2 * right outer freq ^ 2)) *
      Real.sqrt (Probability.avg (fun outer : MainTheorem.Eq30.StaticOuter data V =>
        ∑ freq : Freq,
          Probability.avg (fun gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V =>
              varyingThird outer gammaBarValues freq ^ 2) *
            Probability.avg (fun gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V =>
              varyingFirst outer gammaBarValues freq ^ 2))) :=
        avg_sum_avg_const_abs_mul_abs_mul_le_sqrt_pair_terms
          left right varyingFirst varyingThird
    _ = Real.sqrt (MainTheorem.Eq30.translatedFirstThirdBatchMass
          data hnormal B F rows) *
        Real.sqrt (MainTheorem.Eq30.sourceExpandedFourthSecondBatchMass
          data hnormal B F rows) := by
      rw [hfirstMass, hsecondMass]
      ring

end Grassmann.Pseudorandom
