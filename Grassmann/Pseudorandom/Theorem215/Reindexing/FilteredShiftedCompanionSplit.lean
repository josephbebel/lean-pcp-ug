import Grassmann.Pseudorandom.Theorem215.Reindexing.IndicatorRankLayoutPairForm

/-!
# The filtered `Term₁` sum in rank-layout coordinates

Identities from the proof of Lemma 7.2 (the bound on `Term₁` in Theorem 2.15) of
Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion* (ECCC
TR18-006). The sum of `f̂(T₁)f̂(T₂)f̂(T₃)f̂(T₄)` over the frequency quadruples in
`SourceFourFreqStaticM1M3LiveFilter` (those satisfying the `(M₁, M₃)` paired-frequency
constraint) is rewritten with `T₁`, `T₃` in the Term₁ rank layout
`termOneRankLayoutFrequency data pref Qt shared left` (the Lemma 3.20 layout of a frequency of
`M₁` as a free prefix `pref`, the block `Qt` of coordinates private to `M₁`, and shared and left
tails). On the filter, the constraint on the
`K₃` coordinates (the seven inputs of `λ₃`) reads `m3K3SourceMap (T₂ + T₄) = s₁ + s₂` with
`sⱼ = termOneK1OnK3TargetPOfRoles sharedⱼ leftⱼ`; the file inserts this condition as an indicator
(or removes it, since the filter implies it) and splits the filter indicator into its static
part and the equality of the `M₁` and `M₃` live coefficient maps.

The hypothesis `hb : data.form18Basis = data.migratedForm18Basis` says that the coordinates
`form18Basis` are those of basis (26).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm

universe v

open Boolean
/--
For `T₁`, `T₃` in the Term₁ rank layout and arbitrary `T₂`, `T₄`, the filtered coefficient
`[q ∈ filter] f̂(T₁)f̂(T₂)f̂(T₃)f̂(T₄)` of `q = ((T₁,T₂),(T₃,T₄))` equals the same product times
the indicator of `m3K3SourceMap (T₂ + T₄) = s₁ + s₂` and the filter indicator, where
`sⱼ = termOneK1OnK3TargetPOfRoles sharedⱼ leftⱼ`. The filter implies the `K₃` condition.
-/
theorem MainTheorem.FrequencyFilters.rankLayoutPair_filteredCoeff_eq_m1Product_mul_m3ShiftedFiltered
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (pref1 pref2 :
      Fin (idx.1 -
        ((data.HN.carriers.r13 + data.HN.carriers.deltaTail +
            data.HN.carriers.omega1 + data.HN.carriers.omega2 +
            data.HN.carriers.v + data.HN.carriers.gammaBar) +
          ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
              data.HN.carriers.d0Right) +
            (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
              data.HN.carriers.phi5 + data.HN.carriers.phi6)))) → V)
    (Qt1 Qt2 : Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
        data.HN.carriers.omega1 + data.HN.carriers.omega2 +
        data.HN.carriers.v + data.HN.carriers.gammaBar) → V)
    (shared1 shared2 :
      Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.d0Right)
    (left1 left2 :
      Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
        data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6)
    (freq1 freq2 :
      Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
        data.HN.carriers.sigma4)
    (T2 T4 : Fin idx.1 → V) :
    let T1 : Fin idx.1 → V := termOneRankLayoutFrequency data pref1 Qt1 shared1 left1
    let T3 : Fin idx.1 → V := termOneRankLayoutFrequency data pref2 Qt2 shared2 left2
    let q : MainTheorem.FourierBounds.SourceFourFreq idx.1 V := ((T1, T2), (T3, T4))
    (if q ∈ MainTheorem.FourierBounds.SourceFourFreqStaticM1M3LiveFilter data then
      MainTheorem.FourierBounds.sourceFourFreqCoeff B F idx q
    else 0) =
      (fourierCoeff B (theorem213ZoomLevelTable F idx) T1 *
          fourierCoeff B (theorem213ZoomLevelTable F idx) T3) *
        (fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
          fourierCoeff B (theorem213ZoomLevelTable F idx) T4 *
            (if dualFrequencyAction data.m3K3SourceMap (fun k => T2 k + T4 k) =
                fun k =>
                  termOneK1OnK3TargetPOfRoles data shared1 left1 k +
                    termOneK1OnK3TargetPOfRoles data shared2 left2 k then
              (1 : ℝ) else 0)) *
        (if q ∈ MainTheorem.FourierBounds.SourceFourFreqStaticM1M3LiveFilter data then
          1 else 0) := by
  classical
  dsimp only
  by_cases hmem :
      (((Grassmann.Pseudorandom.termOneRankLayoutFrequency data pref1 Qt1 shared1 left1,
          T2),
        (Grassmann.Pseudorandom.termOneRankLayoutFrequency data pref2 Qt2 shared2 left2,
          T4)) :
        MainTheorem.FourierBounds.SourceFourFreq idx.1 V) ∈
        MainTheorem.FourierBounds.SourceFourFreqStaticM1M3LiveFilter data
  · have hsplit :=
      MainTheorem.FrequencyFilters.rankLayoutPair_sourceFourFreqCoeff_eq_m1Product_mul_m3Shifted
        data hb B F pref1 pref2 Qt1 Qt2 shared1 shared2 left1 left2
        freq1 freq2 T2 T4 hmem
    rw [ite_eq_left hmem, ite_eq_left hmem, hsplit]
    ring
  · rw [ite_eq_right hmem, ite_eq_right hmem]
    ring

open Boolean
/--
For `T₁`, `T₃` in the Term₁ rank layout, the filtered coefficient
`[q ∈ filter] f̂(T₁)f̂(T₂)f̂(T₃)f̂(T₄)` equals `f̂(T₁)f̂(T₃) · f̂(T₂)f̂(T₄)` times the filter
indicator.
-/
theorem MainTheorem.FrequencyFilters.rankLayoutPair_filteredCoeff_eq_m1Product_mul_filterIndicator
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (pref1 pref2 :
      Fin (idx.1 -
        ((data.HN.carriers.r13 + data.HN.carriers.deltaTail +
            data.HN.carriers.omega1 + data.HN.carriers.omega2 +
            data.HN.carriers.v + data.HN.carriers.gammaBar) +
          ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
              data.HN.carriers.d0Right) +
            (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
              data.HN.carriers.phi5 + data.HN.carriers.phi6)))) → V)
    (Qt1 Qt2 : Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
        data.HN.carriers.omega1 + data.HN.carriers.omega2 +
        data.HN.carriers.v + data.HN.carriers.gammaBar) → V)
    (shared1 shared2 :
      Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.d0Right)
    (left1 left2 :
      Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
        data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6)
    (freq1 freq2 :
      Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
        data.HN.carriers.sigma4)
    (T2 T4 : Fin idx.1 → V) :
    let T1 : Fin idx.1 → V :=
      Grassmann.Pseudorandom.termOneRankLayoutFrequency data pref1 Qt1 shared1 left1
    let T3 : Fin idx.1 → V :=
      Grassmann.Pseudorandom.termOneRankLayoutFrequency data pref2 Qt2 shared2 left2
    let q : MainTheorem.FourierBounds.SourceFourFreq idx.1 V := ((T1, T2), (T3, T4))
    (if q ∈ MainTheorem.FourierBounds.SourceFourFreqStaticM1M3LiveFilter data then
      MainTheorem.FourierBounds.sourceFourFreqCoeff B F idx q
    else 0) =
      (fourierCoeff B (theorem213ZoomLevelTable F idx) T1 *
          fourierCoeff B (theorem213ZoomLevelTable F idx) T3) *
        (fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
          fourierCoeff B (theorem213ZoomLevelTable F idx) T4) *
        (if q ∈ MainTheorem.FourierBounds.SourceFourFreqStaticM1M3LiveFilter data then
          1 else 0) := by
  classical
  dsimp only
  by_cases hmem :
      (((Grassmann.Pseudorandom.termOneRankLayoutFrequency data pref1 Qt1 shared1 left1,
          T2),
        (Grassmann.Pseudorandom.termOneRankLayoutFrequency data pref2 Qt2 shared2 left2,
          T4)) :
        MainTheorem.FourierBounds.SourceFourFreq idx.1 V) ∈
        MainTheorem.FourierBounds.SourceFourFreqStaticM1M3LiveFilter data
  · have hsplit :=
      MainTheorem.FrequencyFilters.rankLayoutPair_sourceFourFreqCoeff_eq_m1Product_mul_m3Shifted
        data hb B F pref1 pref2 Qt1 Qt2 shared1 shared2 left1 left2
        freq1 freq2 T2 T4 hmem
    have hguard :=
      MainTheorem.FrequencyFilters.rankLayoutPair_mem_staticM1M3LiveFilter_m3K3ShiftIndicator_eq_one
        data hb pref1 pref2 Qt1 Qt2 shared1 shared2 left1 left2
        freq1 freq2 T2 T4 hmem
    rw [ite_eq_left hmem, ite_eq_left hmem, hsplit, hguard]
    ring
  · rw [ite_eq_right hmem, ite_eq_right hmem]
    ring

open Boolean
/--
The identity of `rankLayoutPair_filteredCoeff_eq_m1Product_mul_filterIndicator` summed over
`T₂, T₄`.
-/
theorem MainTheorem.FrequencyFilters.rankLayoutPair_filteredCoeffSum_eq_m1Product_mul_filterIndicator
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (pref1 pref2 :
      Fin (idx.1 -
        ((data.HN.carriers.r13 + data.HN.carriers.deltaTail +
            data.HN.carriers.omega1 + data.HN.carriers.omega2 +
            data.HN.carriers.v + data.HN.carriers.gammaBar) +
          ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
              data.HN.carriers.d0Right) +
            (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
              data.HN.carriers.phi5 + data.HN.carriers.phi6)))) → V)
    (Qt1 Qt2 : Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
        data.HN.carriers.omega1 + data.HN.carriers.omega2 +
        data.HN.carriers.v + data.HN.carriers.gammaBar) → V)
    (shared1 shared2 :
      Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.d0Right)
    (left1 left2 :
      Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
        data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6)
    (freq1 freq2 :
      Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
        data.HN.carriers.sigma4) :
    let T1 : Fin idx.1 → V :=
      Grassmann.Pseudorandom.termOneRankLayoutFrequency data pref1 Qt1 shared1 left1
    let T3 : Fin idx.1 → V :=
      Grassmann.Pseudorandom.termOneRankLayoutFrequency data pref2 Qt2 shared2 left2
    (∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
        if (((T1, T2), (T3, T4)) : MainTheorem.FourierBounds.SourceFourFreq idx.1 V) ∈
            MainTheorem.FourierBounds.SourceFourFreqStaticM1M3LiveFilter data then
          MainTheorem.FourierBounds.sourceFourFreqCoeff B F idx ((T1, T2), (T3, T4))
        else 0) =
      ∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
        (fourierCoeff B (theorem213ZoomLevelTable F idx) T1 *
            fourierCoeff B (theorem213ZoomLevelTable F idx) T3) *
          (fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
            fourierCoeff B (theorem213ZoomLevelTable F idx) T4) *
          (if (((T1, T2), (T3, T4)) : MainTheorem.FourierBounds.SourceFourFreq idx.1 V) ∈
              MainTheorem.FourierBounds.SourceFourFreqStaticM1M3LiveFilter data then
            1 else 0) := by
  classical
  dsimp only
  apply Finset.sum_congr rfl
  intro T2 _
  apply Finset.sum_congr rfl
  intro T4 _
  exact
    MainTheorem.FrequencyFilters.rankLayoutPair_filteredCoeff_eq_m1Product_mul_filterIndicator
      data hb B F pref1 pref2 Qt1 Qt2 shared1 shared2 left1 left2
      freq1 freq2 T2 T4

open Boolean
/--
For `T₁`, `T₃` in the Term₁ rank layout, the filter indicator of `((T₁,T₂),(T₃,T₄))` is the
product of the indicator of the static part of the `(M₁, M₃)` paired-frequency constraint and
the indicator of `m1LiveCoeffMap (T₁ + T₃) = m3LiveCoeffMap (T₂ + T₄)`; the identity is stated
after multiplication by `f̂(T₁)f̂(T₃) · f̂(T₂)f̂(T₄)`.
-/
theorem MainTheorem.FrequencyFilters.rankLayoutPair_filterIndicatorSummand_eq_static_mul_live
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (pref1 pref2 :
      Fin (idx.1 -
        ((data.HN.carriers.r13 + data.HN.carriers.deltaTail +
            data.HN.carriers.omega1 + data.HN.carriers.omega2 +
            data.HN.carriers.v + data.HN.carriers.gammaBar) +
          ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
              data.HN.carriers.d0Right) +
            (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
              data.HN.carriers.phi5 + data.HN.carriers.phi6)))) → V)
    (Qt1 Qt2 : Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
        data.HN.carriers.omega1 + data.HN.carriers.omega2 +
        data.HN.carriers.v + data.HN.carriers.gammaBar) → V)
    (shared1 shared2 :
      Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.d0Right)
    (left1 left2 :
      Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
        data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6)
    (T2 T4 : Fin idx.1 → V) :
    let T1 : Fin idx.1 → V := termOneRankLayoutFrequency data pref1 Qt1 shared1 left1
    let T3 : Fin idx.1 → V := termOneRankLayoutFrequency data pref2 Qt2 shared2 left2
    let q : MainTheorem.FourierBounds.SourceFourFreq idx.1 V := ((T1, T2), (T3, T4))
    (fourierCoeff B (theorem213ZoomLevelTable F idx) T1 *
          fourierCoeff B (theorem213ZoomLevelTable F idx) T3) *
        (fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
          fourierCoeff B (theorem213ZoomLevelTable F idx) T4) *
        (if q ∈ MainTheorem.FourierBounds.SourceFourFreqStaticM1M3LiveFilter data then
          1 else 0) =
      (fourierCoeff B (theorem213ZoomLevelTable F idx) T1 *
          fourierCoeff B (theorem213ZoomLevelTable F idx) T3) *
        (fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
          fourierCoeff B (theorem213ZoomLevelTable F idx) T4) *
        ((if MainTheorem.FourierBounds.sourceFourFreqSplitPairEqStatic data 0 2 q then
          (1 : ℝ) else 0) *
          (if dualFrequencyAction data.m1LiveCoeffMap (fun k => T1 k + T3 k) =
              dualFrequencyAction data.m3LiveCoeffMap (fun k => T2 k + T4 k) then
            (1 : ℝ) else 0)) := by
  classical
  dsimp only
  rw [MainTheorem.FourierBounds.sourceFourFreqStaticM1M3LiveFilter_indicator_eq_static_mul_live]

open Boolean
/--
The identity of `rankLayoutPair_filterIndicatorSummand_eq_static_mul_live` summed over
`T₂, T₄`. This form is stated separately because rewriting with the pointwise identity under
the whole sum is too slow.
-/
theorem MainTheorem.FrequencyFilters.rankLayoutPair_filterIndicatorSum_eq_static_mul_live
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (pref1 pref2 :
      Fin (idx.1 -
        ((data.HN.carriers.r13 + data.HN.carriers.deltaTail +
            data.HN.carriers.omega1 + data.HN.carriers.omega2 +
            data.HN.carriers.v + data.HN.carriers.gammaBar) +
          ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
              data.HN.carriers.d0Right) +
            (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
              data.HN.carriers.phi5 + data.HN.carriers.phi6)))) → V)
    (Qt1 Qt2 : Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
        data.HN.carriers.omega1 + data.HN.carriers.omega2 +
        data.HN.carriers.v + data.HN.carriers.gammaBar) → V)
    (shared1 shared2 :
      Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.d0Right)
    (left1 left2 :
      Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
        data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6) :
    let T1 : Fin idx.1 → V := termOneRankLayoutFrequency data pref1 Qt1 shared1 left1
    let T3 : Fin idx.1 → V := termOneRankLayoutFrequency data pref2 Qt2 shared2 left2
    (∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
        (fourierCoeff B (theorem213ZoomLevelTable F idx) T1 *
            fourierCoeff B (theorem213ZoomLevelTable F idx) T3) *
          (fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
            fourierCoeff B (theorem213ZoomLevelTable F idx) T4) *
          (if (((T1, T2), (T3, T4)) : MainTheorem.FourierBounds.SourceFourFreq idx.1 V) ∈
              MainTheorem.FourierBounds.SourceFourFreqStaticM1M3LiveFilter data then
            1 else 0)) =
      ∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
        (fourierCoeff B (theorem213ZoomLevelTable F idx) T1 *
            fourierCoeff B (theorem213ZoomLevelTable F idx) T3) *
          (fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
            fourierCoeff B (theorem213ZoomLevelTable F idx) T4) *
          ((if MainTheorem.FourierBounds.sourceFourFreqSplitPairEqStatic data 0 2
                (((T1, T2), (T3, T4)) : MainTheorem.FourierBounds.SourceFourFreq idx.1 V) then
              (1 : ℝ) else 0) *
            (if dualFrequencyAction data.m1LiveCoeffMap (fun k => T1 k + T3 k) =
                dualFrequencyAction data.m3LiveCoeffMap (fun k => T2 k + T4 k) then
              (1 : ℝ) else 0)) := by
  classical
  dsimp only
  apply Finset.sum_congr rfl
  intro T2 _
  apply Finset.sum_congr rfl
  intro T4 _
  exact
    MainTheorem.FrequencyFilters.rankLayoutPair_filterIndicatorSummand_eq_static_mul_live
      data B F pref1 pref2 Qt1 Qt2 shared1 shared2 left1 left2 T2 T4

open Boolean
/--
The identity of `rankLayoutPair_filteredCoeff_eq_m1Product_mul_m3ShiftedFiltered` summed over
`T₂, T₄`: the filtered sum equals the sum of `f̂(T₁)f̂(T₃) · f̂(T₂)f̂(T₄)` times the indicator
of `m3K3SourceMap (T₂ + T₄) = s₁ + s₂` and the filter indicator.
-/
theorem MainTheorem.FrequencyFilters.rankLayoutPair_filteredCoeffSum_eq_m1Product_mul_m3ShiftedFiltered
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (pref1 pref2 :
      Fin (idx.1 -
        ((data.HN.carriers.r13 + data.HN.carriers.deltaTail +
            data.HN.carriers.omega1 + data.HN.carriers.omega2 +
            data.HN.carriers.v + data.HN.carriers.gammaBar) +
          ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
              data.HN.carriers.d0Right) +
            (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
              data.HN.carriers.phi5 + data.HN.carriers.phi6)))) → V)
    (Qt1 Qt2 : Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
        data.HN.carriers.omega1 + data.HN.carriers.omega2 +
        data.HN.carriers.v + data.HN.carriers.gammaBar) → V)
    (shared1 shared2 :
      Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.d0Right)
    (left1 left2 :
      Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
        data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6)
    (freq1 freq2 :
      Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
        data.HN.carriers.sigma4) :
    let T1 : Fin idx.1 → V := termOneRankLayoutFrequency data pref1 Qt1 shared1 left1
    let T3 : Fin idx.1 → V := termOneRankLayoutFrequency data pref2 Qt2 shared2 left2
    (∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
        if (((T1, T2), (T3, T4)) : MainTheorem.FourierBounds.SourceFourFreq idx.1 V) ∈
            MainTheorem.FourierBounds.SourceFourFreqStaticM1M3LiveFilter data then
          MainTheorem.FourierBounds.sourceFourFreqCoeff B F idx ((T1, T2), (T3, T4))
        else 0) =
      ∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
        (fourierCoeff B (theorem213ZoomLevelTable F idx) T1 *
            fourierCoeff B (theorem213ZoomLevelTable F idx) T3) *
          (fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
            fourierCoeff B (theorem213ZoomLevelTable F idx) T4 *
              (if dualFrequencyAction data.m3K3SourceMap (fun k => T2 k + T4 k) =
                  fun k =>
                    termOneK1OnK3TargetPOfRoles data shared1 left1 k +
                      termOneK1OnK3TargetPOfRoles data shared2 left2 k then
                (1 : ℝ) else 0)) *
          (if (((T1, T2), (T3, T4)) : MainTheorem.FourierBounds.SourceFourFreq idx.1 V) ∈
              MainTheorem.FourierBounds.SourceFourFreqStaticM1M3LiveFilter data then
            1 else 0) := by
  classical
  dsimp only
  apply Finset.sum_congr rfl
  intro T2 _
  apply Finset.sum_congr rfl
  intro T4 _
  exact
    MainTheorem.FrequencyFilters.rankLayoutPair_filteredCoeff_eq_m1Product_mul_m3ShiftedFiltered
      data hb B F pref1 pref2 Qt1 Qt2 shared1 shared2 left1 left2
      freq1 freq2 T2 T4

open Boolean
/--
The sum of `sourceFourFreqCoeff` over `SourceFourFreqStaticM1M3LiveFilter` equals the sum over
the rank-layout coordinates `(pref, Qt, shared, left)` of `T₁` and `T₃` and over `T₂, T₄` of
`f̂(T₁)f̂(T₃) · f̂(T₂)f̂(T₄)` times the indicator of `m3K3SourceMap (T₂ + T₄) = s₁ + s₂` and the
filter indicator.
-/
theorem MainTheorem.FrequencyFilters.sum_staticM1M3LiveFilter_eq_termOneRankLayoutPair_shifted
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) :
    (∑ q ∈ MainTheorem.FourierBounds.SourceFourFreqStaticM1M3LiveFilter data,
        MainTheorem.FourierBounds.sourceFourFreqCoeff B F idx q) =
      ∑ pref1 :
        Fin (idx.1 -
          ((data.HN.carriers.r13 + data.HN.carriers.deltaTail +
              data.HN.carriers.omega1 + data.HN.carriers.omega2 +
              data.HN.carriers.v + data.HN.carriers.gammaBar) +
            ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
                data.HN.carriers.d0Right) +
              (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
                data.HN.carriers.phi5 + data.HN.carriers.phi6)))) → V,
        ∑ Qt1 : Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
            data.HN.carriers.omega1 + data.HN.carriers.omega2 +
            data.HN.carriers.v + data.HN.carriers.gammaBar) → V,
          ∑ shared1 :
            Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
              data.HN.carriers.sigma2 data.HN.carriers.d0Right,
            ∑ left1 :
              Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
                data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6,
              ∑ pref2 :
                Fin (idx.1 -
                  ((data.HN.carriers.r13 + data.HN.carriers.deltaTail +
                      data.HN.carriers.omega1 + data.HN.carriers.omega2 +
                      data.HN.carriers.v + data.HN.carriers.gammaBar) +
                    ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
                        data.HN.carriers.d0Right) +
                      (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
                        data.HN.carriers.phi5 + data.HN.carriers.phi6)))) → V,
                ∑ Qt2 : Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
                    data.HN.carriers.omega1 + data.HN.carriers.omega2 +
                    data.HN.carriers.v + data.HN.carriers.gammaBar) → V,
                  ∑ shared2 :
                    Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
                      data.HN.carriers.sigma2 data.HN.carriers.d0Right,
                    ∑ left2 :
                      Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
                        data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6,
                      let T1 : Fin idx.1 → V :=
                        termOneRankLayoutFrequency data pref1 Qt1 shared1 left1
                      let T3 : Fin idx.1 → V :=
                        termOneRankLayoutFrequency data pref2 Qt2 shared2 left2
                      ∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
                        (fourierCoeff B (theorem213ZoomLevelTable F idx) T1 *
                            fourierCoeff B (theorem213ZoomLevelTable F idx) T3) *
                          (fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
                            fourierCoeff B (theorem213ZoomLevelTable F idx) T4 *
                              (if dualFrequencyAction data.m3K3SourceMap
                                  (fun k => T2 k + T4 k) =
                                  fun k =>
                                    termOneK1OnK3TargetPOfRoles data shared1 left1 k +
                                      termOneK1OnK3TargetPOfRoles data shared2 left2 k then
                                (1 : ℝ) else 0)) *
                          (if (((T1, T2), (T3, T4)) :
                                MainTheorem.FourierBounds.SourceFourFreq idx.1 V) ∈
                              MainTheorem.FourierBounds.SourceFourFreqStaticM1M3LiveFilter data then
                            1 else 0) := by
  classical
  let freq0 : Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
      data.HN.carriers.sigma4 := { Z := 0, B := 0 }
  rw [MainTheorem.FourierBounds.sum_staticM1M3LiveFilter_eq_termOneRankLayoutPair data B F]
  apply Finset.sum_congr rfl
  intro pref1 _
  apply Finset.sum_congr rfl
  intro Qt1 _
  apply Finset.sum_congr rfl
  intro shared1 _
  apply Finset.sum_congr rfl
  intro left1 _
  apply Finset.sum_congr rfl
  intro pref2 _
  apply Finset.sum_congr rfl
  intro Qt2 _
  apply Finset.sum_congr rfl
  intro shared2 _
  apply Finset.sum_congr rfl
  intro left2 _
  exact
    MainTheorem.FrequencyFilters.rankLayoutPair_filteredCoeffSum_eq_m1Product_mul_m3ShiftedFiltered
      data hb B F pref1 pref2 Qt1 Qt2 shared1 shared2 left1 left2
      freq0 freq0


end Grassmann.Pseudorandom
