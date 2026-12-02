import Grassmann.Pseudorandom.Eq30.Physical.ConstraintReindex
import Grassmann.Pseudorandom.Eq30.Diagonal.PaperSource
import Grassmann.Pseudorandom.Eq30.ResidualTranslation

/-!
# Signed equation-(29) reindex of the fixed-static diagonal

Part of the proof of equation (30) (§7) in Khot–Minzer–Safra, *Pseudorandom sets in Grassmann
graph have near-perfect expansion* (ECCC TR18-006). At one fixed assignment of the *static*
coordinates (those held fixed while the *live* `K_s` variables are Fourier-expanded), the live
average of the four row factors (`paperFixedStaticLiveAverage`) is rewritten as a signed sum,
over the eleven frequency blocks `W, Y, Z, B, P, T, Q, N, S, D, X` of equation (29), of products
of the four restricted Fourier coefficients (`paperFixedStaticLiveAverage_eq_signedPaperSum`).
The fourth static frequency stays summed inside each block's amplitude
`signedPaperFrequencyAmplitude`; it is separated only once the static assignment is written with
each batch (group of static coordinates averaged in one Cauchy–Schwarz step) as a separate
argument (`Grassmann.Pseudorandom.Eq30.Diagonal.SignedBatch`).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe v

/-- The product of the four restricted Fourier coefficients at the four-source frequency
`translatedSource fourthStatic paper`, in which the fourth-row residual is absorbed by the coupled
equation-(29) shear. -/
noncomputable def MainTheorem.Eq30.paperCoefficientProduct
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition)]
    [staticDecidableEq : DecidableEq (Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (rowStatic : HVertex (data.source.simultaneousStaticIndex A) V)
    (paper : Eq29.PaperFrequency.Product V
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6
      data.source.a7Rank data.source.a7ComplementCount
      data.source.delta1Count)
    (fourthStatic : Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition → V) : ℝ :=
  MainTheorem.Eq30.restrictedSourceProduct data hnormal B F rows rowStatic
    (MainTheorem.Eq30.translatedSource data hnormal fourthStatic paper)

/-- For orthogonal `B`, the equation-(29) restricted coefficient product equals the signed product
of the four canonical source-fiber amplitudes (`physicalSourceWeight`) at the translated source. -/
theorem MainTheorem.Eq30.paperCoefficientProduct_eq_sourceProduct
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
    (rowStatic : HVertex (data.source.simultaneousStaticIndex A) V)
    (paper : Eq29.PaperFrequency.Product V
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6
      data.source.a7Rank data.source.a7ComplementCount
      data.source.delta1Count)
    (fourthStatic : Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition → V) :
    MainTheorem.Eq30.paperCoefficientProduct
        data hnormal B F rows rowStatic paper fourthStatic =
      MainTheorem.Eq30.physicalSourceWeight data hnormal B F rows rowStatic
        (MainTheorem.Eq30.translatedSource
          data hnormal fourthStatic paper) := by
  classical
  let source := MainTheorem.Eq30.translatedSource
    data hnormal fourthStatic paper
  change MainTheorem.Eq30.restrictedSourceProduct
      data hnormal B F rows rowStatic source =
    MainTheorem.Eq30.physicalSourceWeight
      data hnormal B F rows rowStatic source
  unfold MainTheorem.Eq30.restrictedSourceProduct
    MainTheorem.Eq30.normalizedCoefficientProduct
    MainTheorem.Eq30.physicalSourceWeight
  rw [MainTheorem.Eq30.restrictedPaperRowFactor_fourierCoeff_eq_sourceFiber
    data B hB F rows 3 (data.fourthCoefficientSourceMap hnormal) rowStatic]
  rw [MainTheorem.Eq30.restrictedPaperRowFactor_fourierCoeff_eq_sourceFiber
    data B hB F rows 2 (Basis26.ThirdRow.sourceMap data hnormal) rowStatic]
  rw [MainTheorem.Eq30.restrictedPaperRowFactor_fourierCoeff_eq_sourceFiber
    data B hB F rows 1 (Basis26.SecondRow.sourceMap data hnormal) rowStatic]
  rw [MainTheorem.Eq30.restrictedPaperRowFactor_fourierCoeff_eq_sourceFiber
    data B hB F rows 0 (Basis26.FirstRow.sourceMap data) rowStatic]
  unfold MainTheorem.Eq30.Canonical.fourthSource
    MainTheorem.Eq30.Canonical.thirdSource
    MainTheorem.Eq30.Canonical.secondSource
    MainTheorem.Eq30.Canonical.firstSource
  ring

/-- The signed contribution of one equation-(29) frequency block, with the
fourth static frequency still summed inside the amplitude. -/
noncomputable def MainTheorem.Eq30.signedPaperFrequencyAmplitude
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
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (rowStatic : HVertex (data.source.simultaneousStaticIndex A) V)
    (paper : Eq29.PaperFrequency.Product V
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6
      data.source.a7Rank data.source.a7ComplementCount
      data.source.delta1Count) : ℝ := by
  exact ∑ fourthStatic : Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition → V,
    MainTheorem.Eq30.paperCoefficientProduct
      data hnormal B F rows rowStatic paper fourthStatic

/-- For orthogonal `B` and rows presented by the basis-(26) row maps (`hfirst`–`hfourth`), the
live average of the four row factors at a fixed static assignment equals the sum, over the eleven
frequency blocks of equation (29), of the signed amplitudes `signedPaperFrequencyAmplitude`. -/
theorem MainTheorem.Eq30.paperFixedStaticLiveAverage_eq_signedPaperSum
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition)]
    [staticDecidableEq : DecidableEq (Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (static : HVertex (data.source.simultaneousStaticIndex A) V)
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
    MainTheorem.Eq30.paperFixedStaticLiveAverage data F rows static =
      ∑ paper : Eq29.PaperFrequency.Product V
          data.source.sharedA2.n1 data.source.sharedA2.n2
          data.source.sharedA2.n3 data.source.sharedA2.n4
          data.source.sharedA2.n5 data.source.sharedA2.n6
          data.source.a7Rank data.source.a7ComplementCount
          data.source.delta1Count,
        MainTheorem.Eq30.signedPaperFrequencyAmplitude
          data hnormal B F rows static paper := by
  classical
  have hstaticDecidableEq :
      staticDecidableEq = Classical.decEq
        (Basis26.FourthRow.StaticIndex
          data.source.sharedA2 data.source.finePartition) :=
    Subsingleton.elim _ _
  cases hstaticDecidableEq
  unfold MainTheorem.Eq30.paperFixedStaticLiveAverage
  rw [MainTheorem.Eq30.fixedStaticLiveAvg_eq_normalizedSourceDiagonal
    data hnormal B hB F rows hfirst hsecond hthird hfourth static]
  rw [MainTheorem.Eq30.normalizedSourceDiagonal_eq_physicalConstraint
    data hnormal B F rows static]
  rw [data.source.physicalFourSourceConstraint_reindex
    A hnormal data.hUsup B hB
      (MainTheorem.Eq30.restrictedSourceProduct
        data hnormal B F rows static)]
  unfold Basis26.Source.paperReindexedConstraintSum
  rw [Finset.sum_comm]
  unfold MainTheorem.Eq30.signedPaperFrequencyAmplitude
  apply Finset.sum_congr
  · ext paper
    simp
  intro paper _
  apply Finset.sum_congr
  · ext fourthStatic
    simp
  intro fourthStatic _
  unfold MainTheorem.Eq30.paperCoefficientProduct
  rw [MainTheorem.Eq30.translatedSource_eq_fullFourthResidualTranslation]

end Grassmann.Pseudorandom
