import Grassmann.Pseudorandom.Theorem215.Reindexing.FilteredShiftedCompanionSplit

/-!
# Rewriting the Term₁ source filter

From the proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006). The first term Term₁ of the Cauchy–Schwarz bound (30),
which pairs `λ₁` (matrix `M₁`) with `λ₃` (`M₃`), is a sum of products
`f̂(T₁) f̂(T₃) f̂(T₂) f̂(T₄)` over the quadruples in the filter
`SourceFourFreqStaticM1M3LiveFilter`. The file rewrites this sum over rank-layout coordinates of
`T₁, T₃` (the presentation `(pref, Qt, shared, left)` of `termOneRankLayoutFrequency`, with the
Lemma 7.2 role blocks `shared = (W,Y,D)` and `left = (Q,N,P,T)` of equation (29)), splits the
filter indicator into a static indicator (on the coordinates held fixed in §7) and the condition
`M₁(T₁ + T₃) = M₃(T₂ + T₄)`, inserts the K₃ source condition on `T₂ + T₄` implied by these (the
frequency of `λ₃` on its `K₃` variables `(a, (p+q)_{Δ₀∪Δ₁})`), and bounds the inner sum over
`(T₂, T₄)` for fixed `T₁, T₃`.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm

universe v

open Boolean
/--
Under `hb`, the sum of `sourceFourFreqCoeff B F idx q` over the filter
`SourceFourFreqStaticM1M3LiveFilter data` equals the sum, over two copies of the rank-layout
coordinates (giving `T₁` and `T₃`) and over all `T₂, T₄`, of `f̂(T₁) f̂(T₃) f̂(T₂) f̂(T₄)` times
the indicator that `((T₁, T₂), (T₃, T₄))` lies in the filter.
-/
theorem MainTheorem.FrequencyFilters.sum_staticM1M3LiveFilter_eq_termOneRankLayoutPair_filterIndicator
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
                            fourierCoeff B (theorem213ZoomLevelTable F idx) T4) *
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
    MainTheorem.FrequencyFilters.rankLayoutPair_filteredCoeffSum_eq_m1Product_mul_filterIndicator
      data hb B F pref1 pref2 Qt1 Qt2 shared1 shared2 left1 left2
      freq0 freq0

open Boolean
/--
In the sum of
`MainTheorem.FrequencyFilters.sum_staticM1M3LiveFilter_eq_termOneRankLayoutPair_filterIndicator`,
the filter indicator may be replaced by the product of the static indicator
`sourceFourFreqSplitPairEqStatic data 0 2` and the indicator of
`M₁(T₁ + T₃) = M₃(T₂ + T₄)`; the two sums are equal.
-/
theorem MainTheorem.FrequencyFilters.termOneRankLayoutPair_filterIndicator_eq_staticLiveIndicators
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) :
    (∑ pref1 :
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
                            fourierCoeff B (theorem213ZoomLevelTable F idx) T4) *
                          (if (((T1, T2), (T3, T4)) :
                                MainTheorem.FourierBounds.SourceFourFreq idx.1 V) ∈
                              MainTheorem.FourierBounds.SourceFourFreqStaticM1M3LiveFilter data then
                            1 else 0)) =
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
                            fourierCoeff B (theorem213ZoomLevelTable F idx) T4) *
                          ((if MainTheorem.FourierBounds.sourceFourFreqSplitPairEqStatic data 0 2
                                (((T1, T2), (T3, T4)) :
                                  MainTheorem.FourierBounds.SourceFourFreq idx.1 V) then
                              (1 : ℝ) else 0) *
                            (if dualFrequencyAction data.m1LiveCoeffMap (fun k => T1 k + T3 k) =
                                dualFrequencyAction data.m3LiveCoeffMap
                                  (fun k => T2 k + T4 k) then
                              (1 : ℝ) else 0)) := by
  classical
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
    MainTheorem.FrequencyFilters.rankLayoutPair_filterIndicatorSum_eq_static_mul_live
      data B F pref1 pref2 Qt1 Qt2 shared1 shared2 left1 left2

open Boolean
/--
Under `hb`, in the sum after the static/live split
(`termOneRankLayoutPair_filterIndicator_eq_staticLiveIndicators`), one may insert the indicator
that the K₃ source `m3K3SourceMap (T₂ + T₄)` equals the sum of the first-factor readouts
`termOneK1OnK3TargetPOfRoles`; the two sums are equal. This is
`MainTheorem.FrequencyFilters.rankLayoutPair_staticLiveSum_eq_staticShiftLiveSum` applied to every
term.
-/
theorem MainTheorem.FrequencyFilters.termOneRankLayoutPair_staticLiveIndicators_eq_staticShiftLiveIndicators
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) :
    (∑ pref1 :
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
                            fourierCoeff B (theorem213ZoomLevelTable F idx) T4) *
                          ((if MainTheorem.FourierBounds.sourceFourFreqSplitPairEqStatic data 0 2
                                (((T1, T2), (T3, T4)) :
                                  MainTheorem.FourierBounds.SourceFourFreq idx.1 V) then
                              (1 : ℝ) else 0) *
                            (if dualFrequencyAction data.m1LiveCoeffMap (fun k => T1 k + T3 k) =
                                dualFrequencyAction data.m3LiveCoeffMap
                                  (fun k => T2 k + T4 k) then
                              (1 : ℝ) else 0))) =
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
                            fourierCoeff B (theorem213ZoomLevelTable F idx) T4) *
                          ((if MainTheorem.FourierBounds.sourceFourFreqSplitPairEqStatic data 0 2
                                (((T1, T2), (T3, T4)) :
                                  MainTheorem.FourierBounds.SourceFourFreq idx.1 V) then
                              (1 : ℝ) else 0) *
                            ((if dualFrequencyAction data.m3K3SourceMap
                                  (fun k => T2 k + T4 k) =
                                  fun k =>
                                    termOneK1OnK3TargetPOfRoles data shared1 left1 k +
                                      termOneK1OnK3TargetPOfRoles data shared2 left2 k then
                                (1 : ℝ) else 0) *
                              (if dualFrequencyAction data.m1LiveCoeffMap
                                    (fun k => T1 k + T3 k) =
                                  dualFrequencyAction data.m3LiveCoeffMap
                                    (fun k => T2 k + T4 k) then
                                (1 : ℝ) else 0))) := by
  classical
  let freq0 : Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
      data.HN.carriers.sigma4 := { Z := 0, B := 0 }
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
    MainTheorem.FrequencyFilters.rankLayoutPair_staticLiveSum_eq_staticShiftLiveSum
      data hb B F pref1 pref2 Qt1 Qt2 shared1 shared2 left1 left2
      freq0 freq0

open Boolean
/--
For fixed rank-layout frequencies `T₁` and `T₃`, the absolute value of the sum over `(T₂, T₄)` of
`f̂(T₁) f̂(T₃) f̂(T₂) f̂(T₄)`, restricted to `m3K3SourceMap (T₂ + T₄)` equal to the sum of the
first-factor readouts, is at most `|f̂(T₁) f̂(T₃)|` times the M₃ pullback mass
`E_x[f(m3K3SourceMap x)²]`. It follows from
`MainTheorem.FourierBounds.m3K3SourceMap_const_shiftedCoeffSum_abs_le`.
-/
theorem MainTheorem.FrequencyFilters.rankLayoutPair_m3ShiftedSum_abs_le_m1AbsProduct_mul_m3PullbackAvgSq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ)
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
    |∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
        (fourierCoeff B (theorem213ZoomLevelTable F idx) T1 *
          fourierCoeff B (theorem213ZoomLevelTable F idx) T3) *
          (fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
            fourierCoeff B (theorem213ZoomLevelTable F idx) T4 *
              (if dualFrequencyAction data.m3K3SourceMap (fun k => T2 k + T4 k) =
                  fun k =>
                    termOneK1OnK3TargetPOfRoles data shared1 left1 k +
                      termOneK1OnK3TargetPOfRoles data shared2 left2 k then
                (1 : ℝ) else 0))| ≤
      |fourierCoeff B (theorem213ZoomLevelTable F idx) T1 *
        fourierCoeff B (theorem213ZoomLevelTable F idx) T3| *
        Probability.avg
          (fun x :
              HVertex
                (Eq29.ClearedK3Index data.HN.carriers.sigma1
                  data.HN.carriers.sigma2 data.HN.carriers.sigma3
                  data.HN.carriers.sigma4 data.HN.carriers.psi7a
                  data.HN.carriers.d0Right data.HN.carriers.delta1) V =>
            (theorem213ZoomLevelTable F idx
              (tupleLinearMapAction data.m3K3SourceMap x)) ^ 2) := by
  classical
  dsimp only
  exact
    MainTheorem.FourierBounds.m3K3SourceMap_const_shiftedCoeffSum_abs_le
      data B hB F
      (fourierCoeff B (theorem213ZoomLevelTable F idx)
          (termOneRankLayoutFrequency data pref1 Qt1 shared1 left1) *
        fourierCoeff B (theorem213ZoomLevelTable F idx)
          (termOneRankLayoutFrequency data pref2 Qt2 shared2 left2))
      (fun k =>
        termOneK1OnK3TargetPOfRoles data shared1 left1 k +
          termOneK1OnK3TargetPOfRoles data shared2 left2 k)


end Grassmann.Pseudorandom
