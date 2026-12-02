import Grassmann.Pseudorandom.Eq30.Diagonal.PaperSource
import Grassmann.Pseudorandom.Eq30.FirstRow
import Grassmann.Pseudorandom.Eq30.SecondRow
import Grassmann.Pseudorandom.Eq30.ThirdRow
import Grassmann.Pseudorandom.Eq30.FourthRow
import Grassmann.Pseudorandom.Section7.FiberReindex

/-!
# Grouping the four frequency sums by their `K`-frequencies

Part of the derivation of equation (30) in Section 7 of Khot–Minzer–Safra (KMS), "Pseudorandom
sets in Grassmann graph have near-perfect expansion" (ECCC TR18-006). There the inputs of
`M_s x` in (26) are split into `(J_s, K_s)`, and `λ_s = f_{=i}(J_s, ·)` is Fourier-expanded in
the `K_s` variables. For fixed static coordinates (the `J` parts), the sums over the four row
frequencies are regrouped by the frequencies they induce on the `K` variables: `K₁`, `K₂`, `K₃`,
and the full coefficient index `K₄ ⊕ Static` of the fourth row
(`MainTheorem.Eq30.canonicalSourceDiagonal`). This is the last finite Fubini step before the
sum is reindexed by the frequencies of equation (29).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe v

namespace MainTheorem.Eq30.Canonical

/-- The `Fintype` instance on frequencies on the `K₁` index, fixed once so that all sums for
equation (30) use the same enumeration. -/
@[reducible] noncomputable instance instFintypeFirstSource
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A) {V : Type v} [Fintype V] :
    Fintype (Eq29.ClearedK1Index data.source.sharedA2.n1
      data.source.sharedA2.n2 data.source.sharedA2.n5
      data.source.sharedA2.n6 data.source.a7Rank
      data.source.a7ComplementCount data.source.delta1Count → V) :=
  Pi.instFintype

/-- The `Fintype` instance on frequencies on the `K₂` index. -/
@[reducible] noncomputable instance instFintypeSecondSource
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A) {V : Type v} [Fintype V] :
    Fintype (Eq29.ClearedK2Index data.source.sharedA2.n1
      data.source.sharedA2.n3 data.source.sharedA2.n5 data.source.a7Rank
      data.source.a7ComplementCount data.source.delta1Count → V) :=
  Pi.instFintype

/-- The `Fintype` instance on frequencies on the `K₃` index. -/
@[reducible] noncomputable instance instFintypeThirdSource
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A) {V : Type v} [Fintype V] :
    Fintype (Eq29.ClearedK3Index data.source.sharedA2.n1
      data.source.sharedA2.n2 data.source.sharedA2.n3
      data.source.sharedA2.n4 data.source.a7Rank
      data.source.a7ComplementCount data.source.delta1Count → V) :=
  Pi.instFintype

/-- The `Fintype` instance on frequencies on the `K₄` index. -/
@[reducible] noncomputable instance instFintypeFourthSource
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A) {V : Type v} [Fintype V] :
    Fintype (Eq29.ClearedK4Index data.source.sharedA2.n1
      data.source.sharedA2.n2 data.source.sharedA2.n3
      data.source.sharedA2.n4 data.source.sharedA2.n5
      data.source.sharedA2.n6 data.source.a7Rank data.source.delta1Count → V) :=
  Pi.instFintype

/-- Frequencies on the full coefficient index `K₄ ⊕ Static` of the fourth row. -/
abbrev CompleteFourthFrequency
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v) :=
  Basis26.FourthRow.CoefficientSplitIndex
    data.source.sharedA2 data.source.finePartition → V

/-- The `Fintype` instance on `CompleteFourthFrequency` used by the sums of equation (30). -/
@[reducible] noncomputable def completeFourthFrequencyFintype
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v) [Fintype V] :
    Fintype (CompleteFourthFrequency data V) :=
  Fintype.ofFinite _

/-- The `K₁`-frequency induced by a frequency of the first row: its image under the dual of
`Basis26.FirstRow.sourceMap`. -/
noncomputable def firstSource
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommMonoid V] [Module F2 V]
    (data : Basis26.NormalForm A) (frequency : Fin idx.1 → V) :=
  dualFrequencyAction (Basis26.FirstRow.sourceMap data) frequency

/-- The `K₂`-frequency induced by a frequency of the second row: its image under the dual of
`Basis26.SecondRow.sourceMap`. -/
noncomputable def secondSource
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommMonoid V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (frequency : Fin idx.1 → V) :=
  dualFrequencyAction (Basis26.SecondRow.sourceMap data hnormal) frequency

/-- The `K₃`-frequency induced by a frequency of the third row: its image under the dual
of `Basis26.ThirdRow.sourceMap`. -/
noncomputable def thirdSource
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommMonoid V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (frequency : Fin idx.1 → V) :=
  dualFrequencyAction (Basis26.ThirdRow.sourceMap data hnormal) frequency

/-- The frequency on the full coefficient index `K₄ ⊕ Static` induced by a frequency of the
fourth row: its image under the dual of `fourthCoefficientSourceMap`. -/
noncomputable def fourthSource
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommMonoid V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (frequency : Fin idx.1 → V) :=
  dualFrequencyAction (data.fourthCoefficientSourceMap hnormal) frequency

/-- The indicator that the four `K`-frequencies, pushed to the live coordinates of basis (26) by
the duals of `fourthSourceLiveMap`, `k1Map`, `k2Map` and `k3Map`, sum to zero. -/
noncomputable def constraint
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (fourth : Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition → V)
    (first : Eq29.ClearedK1Index data.source.sharedA2.n1
      data.source.sharedA2.n2 data.source.sharedA2.n5
      data.source.sharedA2.n6 data.source.a7Rank
      data.source.a7ComplementCount data.source.delta1Count → V)
    (second : Eq29.ClearedK2Index data.source.sharedA2.n1
      data.source.sharedA2.n3 data.source.sharedA2.n5 data.source.a7Rank
      data.source.a7ComplementCount data.source.delta1Count → V)
    (third : Eq29.ClearedK3Index data.source.sharedA2.n1
      data.source.sharedA2.n2 data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.a7Rank data.source.a7ComplementCount
      data.source.delta1Count → V) : ℝ := by
  classical
  exact if
      dualFrequencyAction
            (data.source.fourthSourceLiveMap A hnormal data.hUsup) fourth +
          dualFrequencyAction (Basis26.FirstRow.k1Map data) first +
        dualFrequencyAction (Basis26.SecondRow.k2Map data) second +
      dualFrequencyAction (Basis26.ThirdRow.k3Map data) third = 0
    then 1 else 0

end MainTheorem.Eq30.Canonical

/-- For fixed static values `static`, the sum over the four `K`-frequencies of the product of
the four fiber values `deltaFiberValue` (each the sum of a row's amplitude over the row
frequencies inducing the given `K`-frequency) and the indicator `constraint`. -/
noncomputable def MainTheorem.Eq30.canonicalSourceDiagonal
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (static : HVertex (data.source.simultaneousStaticIndex A) V) : ℝ := by
  classical
  letI := MainTheorem.Eq30.Canonical.completeFourthFrequencyFintype data V
  exact ∑ fourth : Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition → V,
    ∑ first : Eq29.ClearedK1Index data.source.sharedA2.n1
        data.source.sharedA2.n2 data.source.sharedA2.n5
        data.source.sharedA2.n6 data.source.a7Rank
        data.source.a7ComplementCount data.source.delta1Count → V,
      ∑ second : Eq29.ClearedK2Index data.source.sharedA2.n1
          data.source.sharedA2.n3 data.source.sharedA2.n5
          data.source.a7Rank data.source.a7ComplementCount
          data.source.delta1Count → V,
        ∑ third : Eq29.ClearedK3Index data.source.sharedA2.n1
            data.source.sharedA2.n2 data.source.sharedA2.n3
            data.source.sharedA2.n4 data.source.a7Rank
            data.source.a7ComplementCount data.source.delta1Count → V,
          deltaFiberValue
              (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 3 static)
              (MainTheorem.Eq30.Canonical.fourthSource data hnormal) fourth *
            (deltaFiberValue
                (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 0 static)
                (MainTheorem.Eq30.Canonical.firstSource data) first *
              (deltaFiberValue
                  (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 1 static)
                  (MainTheorem.Eq30.Canonical.secondSource data hnormal)
                  second *
                (deltaFiberValue
                    (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 2 static)
                    (MainTheorem.Eq30.Canonical.thirdSource data hnormal) third *
                  MainTheorem.Eq30.Canonical.constraint
                    data hnormal fourth first second third)))

end Grassmann.Pseudorandom
