import Grassmann.Pseudorandom.Eq30.Diagonal.CanonicalSource

/-!
# Regrouping the row-frequency sum by `K`-frequencies

Part of the derivation of equation (30) in Section 7 of Khot–Minzer–Safra (KMS), "Pseudorandom
sets in Grassmann graph have near-perfect expansion" (ECCC TR18-006): the Fourier expansion of the
four restrictions `λ_s` that leads to equation (29). The *live* coordinates of basis (26) are the
variables of the parts `K₁, …, K₄` of the §7 split `(J_s, K_s)`, on which the `λ_s` are
Fourier-expanded; the *static* coordinates are the others, held fixed. The *live part* of a row
`M_s` is its coefficient map on the live coordinates. When it factors through the corresponding
`K`-source map (`k1Map ∘ sourceMap` for `M₁`, and so on; `fourthSourceLiveMap` for `M₄`), the
fixed-static sum over the four row frequencies (`paperFixedStaticSourceDiagonal`) equals the sum
over the four `K`-frequencies (`canonicalSourceDiagonal`); this is
`MainTheorem.Eq30.paperSourceDiagonal_eq_canonical`.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe v

/-- The sum over the four row frequencies of the product of the four row amplitudes
`paperRowSourceAmplitude` and the indicator `Canonical.constraint` of the induced `K`-frequencies,
with the sums ordered `M₄, M₁, M₂, M₃` for the Fubini step. -/
noncomputable def MainTheorem.Eq30.reorderedSourceDiagonal
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (static : HVertex (data.source.simultaneousStaticIndex A) V) : ℝ :=
  ∑ frequency4 : Fin idx.1 → V, ∑ frequency1 : Fin idx.1 → V,
    ∑ frequency2 : Fin idx.1 → V, ∑ frequency3 : Fin idx.1 → V,
      MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 3 static frequency4 *
        (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 0 static frequency1 *
          (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 1 static
              frequency2 *
            (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 2 static
                frequency3 *
              MainTheorem.Eq30.Canonical.constraint data hnormal
                (MainTheorem.Eq30.Canonical.fourthSource
                  data hnormal frequency4)
                (MainTheorem.Eq30.Canonical.firstSource data frequency1)
                (MainTheorem.Eq30.Canonical.secondSource
                  data hnormal frequency2)
                (MainTheorem.Eq30.Canonical.thirdSource
                  data hnormal frequency3))))

/-- If the live part of each row factors as the `K`-map composed with the row's source map
(`hfirst`, …, `hfourth`), then `paperFixedStaticSourceDiagonal` equals
`reorderedSourceDiagonal`. -/
theorem MainTheorem.Eq30.paperSourceDiagonal_eq_reordered
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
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
    MainTheorem.Eq30.paperFixedStaticSourceDiagonal data B F rows static =
      MainTheorem.Eq30.reorderedSourceDiagonal
        data hnormal B F rows static := by
  classical
  have hfrequency0 :
      MainTheorem.Eq30.paperRowSourceLiveFrequency data rows 0 =
        fun frequency : Fin idx.1 → V =>
          dualFrequencyAction (Basis26.FirstRow.k1Map data)
            (MainTheorem.Eq30.Canonical.firstSource data frequency) := by
    funext frequency
    unfold MainTheorem.Eq30.paperRowSourceLiveFrequency
      MainTheorem.Eq30.Canonical.firstSource
    rw [hfirst, ← dualFrequencyAction_comp]
  have hfrequency1 :
      MainTheorem.Eq30.paperRowSourceLiveFrequency data rows 1 =
        fun frequency : Fin idx.1 → V =>
          dualFrequencyAction (Basis26.SecondRow.k2Map data)
            (MainTheorem.Eq30.Canonical.secondSource
              data hnormal frequency) := by
    funext frequency
    unfold MainTheorem.Eq30.paperRowSourceLiveFrequency
      MainTheorem.Eq30.Canonical.secondSource
    rw [hsecond, ← dualFrequencyAction_comp]
  have hfrequency2 :
      MainTheorem.Eq30.paperRowSourceLiveFrequency data rows 2 =
        fun frequency : Fin idx.1 → V =>
          dualFrequencyAction (Basis26.ThirdRow.k3Map data)
            (MainTheorem.Eq30.Canonical.thirdSource
              data hnormal frequency) := by
    funext frequency
    unfold MainTheorem.Eq30.paperRowSourceLiveFrequency
      MainTheorem.Eq30.Canonical.thirdSource
    rw [hthird, ← dualFrequencyAction_comp]
  have hfrequency3 :
      MainTheorem.Eq30.paperRowSourceLiveFrequency data rows 3 =
        fun frequency : Fin idx.1 → V =>
          dualFrequencyAction
              (data.source.fourthSourceLiveMap A hnormal data.hUsup)
            (MainTheorem.Eq30.Canonical.fourthSource
              data hnormal frequency) := by
    funext frequency
    unfold MainTheorem.Eq30.paperRowSourceLiveFrequency
      MainTheorem.Eq30.Canonical.fourthSource
    rw [hfourth, ← dualFrequencyAction_comp]
  unfold MainTheorem.Eq30.paperFixedStaticSourceDiagonal
    MainTheorem.Eq30.reorderedSourceDiagonal
  rw [hfrequency0, hfrequency1, hfrequency2, hfrequency3]
  apply Finset.sum_congr rfl
  intro frequency4 _
  apply Finset.sum_congr rfl
  intro frequency1 _
  apply Finset.sum_congr rfl
  intro frequency2 _
  apply Finset.sum_congr rfl
  intro frequency3 _
  unfold MainTheorem.Eq30.Canonical.constraint
  have hzero :
      dualFrequencyAction
              (data.source.fourthSourceLiveMap A hnormal data.hUsup)
              (MainTheorem.Eq30.Canonical.fourthSource
                data hnormal frequency4) +
            dualFrequencyAction (Basis26.ThirdRow.k3Map data)
              (MainTheorem.Eq30.Canonical.thirdSource
                data hnormal frequency3) +
          dualFrequencyAction (Basis26.SecondRow.k2Map data)
            (MainTheorem.Eq30.Canonical.secondSource
              data hnormal frequency2) +
        dualFrequencyAction (Basis26.FirstRow.k1Map data)
            (MainTheorem.Eq30.Canonical.firstSource data frequency1) = 0 ↔
      dualFrequencyAction
              (data.source.fourthSourceLiveMap A hnormal data.hUsup)
              (MainTheorem.Eq30.Canonical.fourthSource
                data hnormal frequency4) +
            dualFrequencyAction (Basis26.FirstRow.k1Map data)
              (MainTheorem.Eq30.Canonical.firstSource data frequency1) +
          dualFrequencyAction (Basis26.SecondRow.k2Map data)
            (MainTheorem.Eq30.Canonical.secondSource
              data hnormal frequency2) +
        dualFrequencyAction (Basis26.ThirdRow.k3Map data)
            (MainTheorem.Eq30.Canonical.thirdSource
              data hnormal frequency3) = 0 := by
    constructor <;> intro h
    · rw [← h]
      abel
    · rw [← h]
      abel
  rw [if_congr hzero rfl rfl]
  ring

/-- Finite Fubini over the four fibers: `canonicalSourceDiagonal` equals
`reorderedSourceDiagonal`. -/
theorem MainTheorem.Eq30.canonicalSourceDiagonal_eq_reordered
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (static : HVertex (data.source.simultaneousStaticIndex A) V) :
    MainTheorem.Eq30.canonicalSourceDiagonal data hnormal B F rows static =
      MainTheorem.Eq30.reorderedSourceDiagonal
        data hnormal B F rows static := by
  classical
  let := MainTheorem.Eq30.Canonical.completeFourthFrequencyFintype data V
  unfold MainTheorem.Eq30.canonicalSourceDiagonal
    MainTheorem.Eq30.reorderedSourceDiagonal
  exact sum_four_deltaFiberValue_mul
    (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 3 static)
    (MainTheorem.Eq30.Canonical.fourthSource data hnormal)
    (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 0 static)
    (MainTheorem.Eq30.Canonical.firstSource data)
    (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 1 static)
    (MainTheorem.Eq30.Canonical.secondSource data hnormal)
    (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 2 static)
    (MainTheorem.Eq30.Canonical.thirdSource data hnormal)
    (MainTheorem.Eq30.Canonical.constraint data hnormal)

/-- If the live part of each row factors as the `K`-map composed with the row's source map
(`hfirst`, …, `hfourth`), the fixed-static sum over row frequencies
`paperFixedStaticSourceDiagonal` equals the sum over `K`-frequencies
`canonicalSourceDiagonal`. -/
theorem MainTheorem.Eq30.paperSourceDiagonal_eq_canonical
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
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
    MainTheorem.Eq30.paperFixedStaticSourceDiagonal data B F rows static =
      MainTheorem.Eq30.canonicalSourceDiagonal
        data hnormal B F rows static :=
  (MainTheorem.Eq30.paperSourceDiagonal_eq_reordered
    data hnormal B F rows static hfirst hsecond hthird hfourth).trans
      (MainTheorem.Eq30.canonicalSourceDiagonal_eq_reordered
        data hnormal B F rows static).symm

end Grassmann.Pseudorandom
