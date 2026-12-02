import Grassmann.Pseudorandom.Section7.PullbackDiagonal
import Grassmann.Pseudorandom.Eq30.FirstRow
import Grassmann.Pseudorandom.Eq30.SecondRow
import Grassmann.Pseudorandom.Eq30.ThirdRow
import Grassmann.Pseudorandom.Eq30.FourthRow
import Grassmann.Pseudorandom.Eq30.Diagonal.RestrictedRowPullback

/-!
# The fixed-static live average as a sum over `K`-frequencies of the restrictions

Part of the derivation of equation (30) in Section 7 of Khot–Minzer–Safra (KMS), "Pseudorandom sets
in Grassmann graph have near-perfect expansion" (ECCC TR18-006). The *live* coordinates of basis
(26) are the variables of the parts `K₁, …, K₄` of the §7 split `(J_s, K_s)`, on which the
restrictions `λ_s = f_{=i}(J_s, ·)` are Fourier-expanded; the *static* coordinates are the others,
held fixed. When the live part of each row `M_s` factors through its `K`-source map, the
fixed-static live average of the four row factors equals a signed sum, over `K₄ ⊕ Static`-, `K₁`-,
`K₂`- and `K₃`-frequencies with zero combined live frequency, of products of Fourier coefficients of
the restrictions `λ_s` (`MainTheorem.Eq30.fixedStaticLiveAvg_eq_normalizedSourceDiagonal`). Here
`K₄ ⊕ Static` is the full coefficient index of `M₄`, which also reads static coordinates. The
coefficients stay those of the restrictions; they are not expanded into sums over row frequencies.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe v

/-- A tuple of `K`-frequencies: on the full coefficient index `K₄ ⊕ Static` of the fourth row,
and on `K₁`, `K₂`, `K₃`, in this order. -/
abbrev MainTheorem.Eq30.NormalizedSource
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v) :=
  (Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition → V) ×
    (Eq29.ClearedK1Index data.source.sharedA2.n1 data.source.sharedA2.n2
        data.source.sharedA2.n5 data.source.sharedA2.n6 data.source.a7Rank
        data.source.a7ComplementCount data.source.delta1Count → V) ×
      (Eq29.ClearedK2Index data.source.sharedA2.n1 data.source.sharedA2.n3
          data.source.sharedA2.n5 data.source.a7Rank
          data.source.a7ComplementCount data.source.delta1Count → V) ×
        (Eq29.ClearedK3Index data.source.sharedA2.n1 data.source.sharedA2.n2
            data.source.sharedA2.n3 data.source.sharedA2.n4 data.source.a7Rank
            data.source.a7ComplementCount data.source.delta1Count → V)

/-- The combined live frequency of a `K`-frequency tuple: the sum of its images under the duals of
`fourthSourceLiveMap`, `k3Map`, `k2Map` and `k1Map`. -/
@[irreducible]
noncomputable def MainTheorem.Eq30.normalizedSourceFrequency
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype (Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition)]
    [DecidableEq (Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (source : MainTheorem.Eq30.NormalizedSource data V) :
    data.source.simultaneousLiveIndex → V :=
  dualFrequencyAction
          (data.source.fourthSourceLiveMap A hnormal data.hUsup) source.1 +
        dualFrequencyAction (Basis26.ThirdRow.k3Map data) source.2.2.2 +
      dualFrequencyAction (Basis26.SecondRow.k2Map data) source.2.2.1 +
    dualFrequencyAction (Basis26.FirstRow.k1Map data) source.2.1

/-- The product of the Fourier coefficients of the four restrictions `restrictedPaperRowFactor`
(for fixed static values `static`) at the frequencies `fourth`, `third`, `second`, `first`. -/
@[irreducible]
noncomputable def MainTheorem.Eq30.normalizedCoefficientProduct
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype (Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition)]
    [DecidableEq (Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (static : HVertex (data.source.simultaneousStaticIndex A) V)
    (fourth : Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition → V)
    (first : Eq29.ClearedK1Index data.source.sharedA2.n1
      data.source.sharedA2.n2 data.source.sharedA2.n5 data.source.sharedA2.n6
      data.source.a7Rank data.source.a7ComplementCount data.source.delta1Count → V)
    (second : Eq29.ClearedK2Index data.source.sharedA2.n1
      data.source.sharedA2.n3 data.source.sharedA2.n5 data.source.a7Rank
      data.source.a7ComplementCount data.source.delta1Count → V)
    (third : Eq29.ClearedK3Index data.source.sharedA2.n1
      data.source.sharedA2.n2 data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.a7Rank data.source.a7ComplementCount data.source.delta1Count → V) : ℝ :=
  fourierCoeff B
          (MainTheorem.Eq30.restrictedPaperRowFactor data F (rows 3)
            (data.fourthCoefficientSourceMap hnormal) static) fourth *
        fourierCoeff B
          (MainTheorem.Eq30.restrictedPaperRowFactor data F (rows 2)
            (Basis26.ThirdRow.sourceMap data hnormal) static) third *
      fourierCoeff B
          (MainTheorem.Eq30.restrictedPaperRowFactor data F (rows 1)
            (Basis26.SecondRow.sourceMap data hnormal) static) second *
        fourierCoeff B
          (MainTheorem.Eq30.restrictedPaperRowFactor data F (rows 0)
            (Basis26.FirstRow.sourceMap data) static) first

/-- `normalizedCoefficientProduct` at a `K`-frequency tuple, times the indicator that its combined
live frequency `normalizedSourceFrequency` is zero. -/
noncomputable def MainTheorem.Eq30.normalizedDiagonalSummand
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype (Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition)]
    [DecidableEq (Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (static : HVertex (data.source.simultaneousStaticIndex A) V)
    (source : MainTheorem.Eq30.NormalizedSource data V) : ℝ :=
  MainTheorem.Eq30.normalizedCoefficientProduct data hnormal B F rows static
        source.1 source.2.1 source.2.2.1 source.2.2.2 *
    (if MainTheorem.Eq30.normalizedSourceFrequency data hnormal source = 0
      then 1 else 0)

/-- For fixed static values `static`, the sum of `normalizedDiagonalSummand` over all
`K`-frequency tuples. -/
@[irreducible]
noncomputable def MainTheorem.Eq30.normalizedSourceDiagonal
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype (Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition)]
    [DecidableEq (Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (static : HVertex (data.source.simultaneousStaticIndex A) V) : ℝ :=
  ∑ fourth, ∑ first, ∑ second, ∑ third,
    MainTheorem.Eq30.normalizedDiagonalSummand
      data hnormal B F rows static (fourth, first, second, third)

/-- For an orthogonal pairing `B` and rows whose live parts factor through the `K`-source maps
(`hfirst`, …, `hfourth`), the fixed-static live average of the four row factors equals
`normalizedSourceDiagonal`. -/
theorem MainTheorem.Eq30.fixedStaticLiveAvg_eq_normalizedSourceDiagonal
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype (Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition)]
    [DecidableEq (Basis26.FourthRow.CoefficientSplitIndex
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
        (data.fourthCoefficientSourceMap hnormal))
    (static : HVertex (data.source.simultaneousStaticIndex A) V) :
    Probability.avg
        (fun live : HVertex data.source.simultaneousLiveIndex V =>
          ∏ s : Fin 4,
            MainTheorem.Eq30.paperSplitRowFactor data F rows s static live) =
      MainTheorem.Eq30.normalizedSourceDiagonal
        data hnormal B F rows static := by
  classical
  rw [MainTheorem.Eq30.fixedStaticLiveAvg_eq_fourierDiagonal
    data B hB F rows static]
  have hfactor1 :
      MainTheorem.Eq30.paperSplitRowFactor data F rows 0 static =
        fun live => MainTheorem.Eq30.restrictedPaperRowFactor data F (rows 0)
          (Basis26.FirstRow.sourceMap data) static
          (tupleLinearMapAction (Basis26.FirstRow.k1Map data) live) := by
    funext live
    exact MainTheorem.Eq30.paperSplitRowFactor_eq_restrictedPullback
      data F rows 0 (Basis26.FirstRow.sourceMap data)
        (Basis26.FirstRow.k1Map data) hfirst static live
  have hfactor2 :
      MainTheorem.Eq30.paperSplitRowFactor data F rows 1 static =
        fun live => MainTheorem.Eq30.restrictedPaperRowFactor data F (rows 1)
          (Basis26.SecondRow.sourceMap data hnormal) static
          (tupleLinearMapAction (Basis26.SecondRow.k2Map data) live) := by
    funext live
    exact MainTheorem.Eq30.paperSplitRowFactor_eq_restrictedPullback
      data F rows 1 (Basis26.SecondRow.sourceMap data hnormal)
        (Basis26.SecondRow.k2Map data) hsecond static live
  have hfactor3 :
      MainTheorem.Eq30.paperSplitRowFactor data F rows 2 static =
        fun live => MainTheorem.Eq30.restrictedPaperRowFactor data F (rows 2)
          (Basis26.ThirdRow.sourceMap data hnormal) static
          (tupleLinearMapAction (Basis26.ThirdRow.k3Map data) live) := by
    funext live
    exact MainTheorem.Eq30.paperSplitRowFactor_eq_restrictedPullback
      data F rows 2 (Basis26.ThirdRow.sourceMap data hnormal)
        (Basis26.ThirdRow.k3Map data) hthird static live
  have hfactor4 :
      MainTheorem.Eq30.paperSplitRowFactor data F rows 3 static =
        fun live => MainTheorem.Eq30.restrictedPaperRowFactor data F (rows 3)
          (data.fourthCoefficientSourceMap hnormal) static
          (tupleLinearMapAction
            (data.source.fourthSourceLiveMap A hnormal data.hUsup) live) := by
    funext live
    exact MainTheorem.Eq30.paperSplitRowFactor_eq_restrictedPullback
      data F rows 3 (data.fourthCoefficientSourceMap hnormal)
        (data.source.fourthSourceLiveMap A hnormal data.hUsup) hfourth static live
  rw [hfactor1, hfactor2, hfactor3, hfactor4]
  rw [MainTheorem.Eq30.normalizedSourceDiagonal]
  unfold MainTheorem.Eq30.normalizedDiagonalSummand
  unfold MainTheorem.Eq30.normalizedCoefficientProduct
  unfold MainTheorem.Eq30.normalizedSourceFrequency
  calc
    _ = ∑ fourthFrequency : data.source.simultaneousLiveIndex → V,
        ∑ thirdFrequency : data.source.simultaneousLiveIndex → V,
          ∑ secondFrequency : data.source.simultaneousLiveIndex → V,
            ∑ firstFrequency : data.source.simultaneousLiveIndex → V,
              fourierCoeff B
                    (fun live => MainTheorem.Eq30.restrictedPaperRowFactor
                      data F (rows 3) (data.fourthCoefficientSourceMap hnormal)
                        static (tupleLinearMapAction
                          (data.source.fourthSourceLiveMap A hnormal data.hUsup)
                          live)) fourthFrequency *
                  fourierCoeff B
                    (fun live => MainTheorem.Eq30.restrictedPaperRowFactor
                      data F (rows 2) (Basis26.ThirdRow.sourceMap data hnormal)
                        static (tupleLinearMapAction
                          (Basis26.ThirdRow.k3Map data) live))
                    thirdFrequency *
                fourierCoeff B
                    (fun live => MainTheorem.Eq30.restrictedPaperRowFactor
                      data F (rows 1) (Basis26.SecondRow.sourceMap data hnormal)
                        static (tupleLinearMapAction
                          (Basis26.SecondRow.k2Map data) live)) secondFrequency *
                  fourierCoeff B
                    (fun live => MainTheorem.Eq30.restrictedPaperRowFactor
                      data F (rows 0) (Basis26.FirstRow.sourceMap data)
                        static (tupleLinearMapAction
                          (Basis26.FirstRow.k1Map data) live)) firstFrequency *
                (if fourthFrequency + thirdFrequency + secondFrequency +
                      firstFrequency = 0 then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro fourthFrequency _
      apply Finset.sum_congr rfl
      intro thirdFrequency _
      apply Finset.sum_congr rfl
      intro secondFrequency _
      apply Finset.sum_congr rfl
      intro firstFrequency _
      by_cases hzero : ∀ live,
          firstFrequency live + secondFrequency live + thirdFrequency live +
            fourthFrequency live = 0
      · have hzero' : fourthFrequency + thirdFrequency + secondFrequency +
            firstFrequency = 0 := by
          funext live
          calc
            (fourthFrequency + thirdFrequency + secondFrequency +
                firstFrequency) live =
                firstFrequency live + secondFrequency live +
                  thirdFrequency live + fourthFrequency live := by
              simp only [Pi.add_apply]
              abel
            _ = 0 := hzero live
        rw [ite_eq_left hzero, ite_eq_left hzero']
        ring
      · have hzero' : fourthFrequency + thirdFrequency + secondFrequency +
            firstFrequency ≠ 0 := by
          intro h
          apply hzero
          intro live
          have hlive := congrFun h live
          simp only [Pi.add_apply, Pi.zero_apply] at hlive
          calc
            firstFrequency live + secondFrequency live + thirdFrequency live +
                fourthFrequency live =
                fourthFrequency live + thirdFrequency live +
                  secondFrequency live + firstFrequency live := by abel
            _ = 0 := hlive
        rw [ite_eq_right hzero, ite_eq_right hzero']
        ring
    _ = _ := fourierDiagonal_tupleLinearMapAction B hB
      (data.source.fourthSourceLiveMap A hnormal data.hUsup)
      (Basis26.ThirdRow.k3Map data)
      (Basis26.SecondRow.k2Map data)
      (Basis26.FirstRow.k1Map data)
      (MainTheorem.Eq30.restrictedPaperRowFactor data F (rows 3)
        (data.fourthCoefficientSourceMap hnormal) static)
      (MainTheorem.Eq30.restrictedPaperRowFactor data F (rows 2)
        (Basis26.ThirdRow.sourceMap data hnormal) static)
      (MainTheorem.Eq30.restrictedPaperRowFactor data F (rows 1)
        (Basis26.SecondRow.sourceMap data hnormal) static)
      (MainTheorem.Eq30.restrictedPaperRowFactor data F (rows 0)
        (Basis26.FirstRow.sourceMap data) static)

end Grassmann.Pseudorandom
