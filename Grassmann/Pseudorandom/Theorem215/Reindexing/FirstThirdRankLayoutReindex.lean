import Grassmann.Pseudorandom.Theorem215.TermOneD1.RowZeroRangeReindex

/-!
# The filtered `Term₂` sum in rank-layout coordinates, and splitting a row equation

Identities from the proof of Theorem 2.15 in Section 7 of Khot–Minzer–Safra, *Pseudorandom
sets in Grassmann graph have near-perfect expansion* (ECCC TR18-006).

* For Lemma 7.3 (the bound on `Term₂`): the sum of `f̂(T₁)f̂(T₂)f̂(T₃)f̂(T₄)` over the frequency
  quadruples in `TermTwoD1SourceFilter` (those satisfying the `(M₄, M₂)` paired-frequency
  constraint) is rewritten with `T₁`, `T₃` in the Term₂ rank layout
  `termTwoRankLayoutFrequency` (the Lemma 3.20 layout of a frequency of `M₄` as a free prefix,
  the block `Qt` of coordinates private to `M₄`, and shared and left tails), and the filter
  indicator is split into its static part and the equality of the `M₄` and `M₂` live coefficient
  maps.
* For the coordinates `termOneCreprFin data` of basis (26): an equation
  `M_s T = freq` between frequencies on all coordinates holds if and only if it holds on the
  static and on the live coordinates (the `J`- and `K`-coordinates of Section 7).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm

universe v

open Boolean
/--
The sum of `sourceFourFreqCoeff` over `TermTwoD1SourceFilter` equals the sum over the Term₂
rank-layout coordinates `(pref, Qt, shared, left)` of `T₁` and `T₃` and over `T₂, T₄` of the
filtered coefficient of `((T₁,T₂),(T₃,T₄))`. This is the case of
`MainTheorem.FrequencyFilters.sum_sourceFourFreq_eq_termTwoRankLayoutPair` for the filtered
coefficient.
-/
theorem MainTheorem.RoleReindexing.sum_termTwoD1SourceFilter_eq_rankLayoutPair
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) :
    (∑ q ∈ MainTheorem.FourierBounds.TermTwoD1SourceFilter data,
        MainTheorem.FourierBounds.sourceFourFreqCoeff B F idx q) =
      ∑ pref1 :
        Fin (idx.1 -
          ((data.HN.carriers.r24 + data.HN.carriers.deltaTail +
              data.HN.carriers.omega1 + data.HN.carriers.omega2 +
              data.HN.carriers.gamma + data.HN.carriers.psi7b) +
            ((data.HN.carriers.sigma1 + data.HN.carriers.sigma3 +
                data.HN.carriers.phi5 + data.HN.carriers.psi7a) +
              (data.HN.carriers.sigma2 + data.HN.carriers.sigma4 +
                data.HN.carriers.phi6 + data.HN.carriers.delta1)))) → V,
        ∑ Qt1 : Fin (data.HN.carriers.r24 + data.HN.carriers.deltaTail +
            data.HN.carriers.omega1 + data.HN.carriers.omega2 +
            data.HN.carriers.gamma + data.HN.carriers.psi7b) → V,
          ∑ shared1 :
            Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
              data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a,
            ∑ left1 :
              Eq29.ClearedFrequency.TermTwoLeft V data.HN.carriers.sigma2
                data.HN.carriers.sigma4 data.HN.carriers.phi6 data.HN.carriers.delta1,
              ∑ pref2 :
                Fin (idx.1 -
                  ((data.HN.carriers.r24 + data.HN.carriers.deltaTail +
                      data.HN.carriers.omega1 + data.HN.carriers.omega2 +
                      data.HN.carriers.gamma + data.HN.carriers.psi7b) +
                    ((data.HN.carriers.sigma1 + data.HN.carriers.sigma3 +
                        data.HN.carriers.phi5 + data.HN.carriers.psi7a) +
                      (data.HN.carriers.sigma2 + data.HN.carriers.sigma4 +
                        data.HN.carriers.phi6 + data.HN.carriers.delta1)))) → V,
                ∑ Qt2 : Fin (data.HN.carriers.r24 + data.HN.carriers.deltaTail +
                    data.HN.carriers.omega1 + data.HN.carriers.omega2 +
                    data.HN.carriers.gamma + data.HN.carriers.psi7b) → V,
                  ∑ shared2 :
                    Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
                      data.HN.carriers.sigma3 data.HN.carriers.phi5
                      data.HN.carriers.psi7a,
                    ∑ left2 :
                      Eq29.ClearedFrequency.TermTwoLeft V data.HN.carriers.sigma2
                        data.HN.carriers.sigma4 data.HN.carriers.phi6
                        data.HN.carriers.delta1,
                      ∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
                        let T1 := termTwoRankLayoutFrequency data pref1 Qt1 shared1 left1
                        let T3 := termTwoRankLayoutFrequency data pref2 Qt2 shared2 left2
                        let q : MainTheorem.FourierBounds.SourceFourFreq idx.1 V := ((T1, T2), (T3, T4))
                        if q ∈ MainTheorem.FourierBounds.TermTwoD1SourceFilter data then
                          MainTheorem.FourierBounds.sourceFourFreqCoeff B F idx q
                        else 0 := by
  classical
  calc
    (∑ q ∈ MainTheorem.FourierBounds.TermTwoD1SourceFilter data,
        MainTheorem.FourierBounds.sourceFourFreqCoeff B F idx q)
        = ∑ q : MainTheorem.FourierBounds.SourceFourFreq idx.1 V,
            if q ∈ MainTheorem.FourierBounds.TermTwoD1SourceFilter data then
              MainTheorem.FourierBounds.sourceFourFreqCoeff B F idx q
            else 0 := by
          rw [← Finset.sum_filter]
          simp
    _ = _ :=
        MainTheorem.FrequencyFilters.sum_sourceFourFreq_eq_termTwoRankLayoutPair data
          (fun q =>
            if q ∈ MainTheorem.FourierBounds.TermTwoD1SourceFilter data then
              MainTheorem.FourierBounds.sourceFourFreqCoeff B F idx q
            else 0)

open Boolean
/--
For `T₁`, `T₃` in the Term₂ rank layout, the filtered coefficient of `q = ((T₁,T₂),(T₃,T₄))`
equals `f̂(T₁)f̂(T₃) · f̂(T₂)f̂(T₄)` times the indicator of the static part of the `(M₄, M₂)`
paired-frequency constraint and the indicator of
`m4LiveCoeffMap (T₁ + T₃) = secondForm18LiveCoordinates (T₂ + T₄)`.
-/
theorem MainTheorem.RoleReindexing.termTwoRankLayoutPair_filteredCoeff_eq_staticLive
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (pref1 pref2 :
      Fin (idx.1 -
        ((data.HN.carriers.r24 + data.HN.carriers.deltaTail +
            data.HN.carriers.omega1 + data.HN.carriers.omega2 +
            data.HN.carriers.gamma + data.HN.carriers.psi7b) +
          ((data.HN.carriers.sigma1 + data.HN.carriers.sigma3 +
              data.HN.carriers.phi5 + data.HN.carriers.psi7a) +
            (data.HN.carriers.sigma2 + data.HN.carriers.sigma4 +
              data.HN.carriers.phi6 + data.HN.carriers.delta1)))) → V)
    (Qt1 Qt2 : Fin (data.HN.carriers.r24 + data.HN.carriers.deltaTail +
        data.HN.carriers.omega1 + data.HN.carriers.omega2 +
        data.HN.carriers.gamma + data.HN.carriers.psi7b) → V)
    (shared1 shared2 :
      Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a)
    (left1 left2 :
      Eq29.ClearedFrequency.TermTwoLeft V data.HN.carriers.sigma2
        data.HN.carriers.sigma4 data.HN.carriers.phi6 data.HN.carriers.delta1)
    (T2 T4 : Fin idx.1 → V) :
    let T1 : Fin idx.1 → V := termTwoRankLayoutFrequency data pref1 Qt1 shared1 left1
    let T3 : Fin idx.1 → V := termTwoRankLayoutFrequency data pref2 Qt2 shared2 left2
    let q : MainTheorem.FourierBounds.SourceFourFreq idx.1 V := ((T1, T2), (T3, T4))
    (if q ∈ MainTheorem.FourierBounds.TermTwoD1SourceFilter data then
      MainTheorem.FourierBounds.sourceFourFreqCoeff B F idx q
    else 0) =
      (fourierCoeff B (theorem213ZoomLevelTable F idx) T1 *
          fourierCoeff B (theorem213ZoomLevelTable F idx) T3) *
        (fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
          fourierCoeff B (theorem213ZoomLevelTable F idx) T4) *
        ((if MainTheorem.FourierBounds.sourceFourFreqSplitPairEqStatic data 3 1 q then
            (1 : ℝ) else 0) *
          (if dualFrequencyAction data.m4LiveCoeffMap (fun k => T1 k + T3 k) =
              dualFrequencyAction data.secondForm18LiveCoordinates
                (fun k => T2 k + T4 k) then
            (1 : ℝ) else 0)) := by
  classical
  dsimp only
  let T1 : Fin idx.1 → V := termTwoRankLayoutFrequency data pref1 Qt1 shared1 left1
  let T3 : Fin idx.1 → V := termTwoRankLayoutFrequency data pref2 Qt2 shared2 left2
  let q : MainTheorem.FourierBounds.SourceFourFreq idx.1 V := ((T1, T2), (T3, T4))
  have hfilter :
      (if q ∈ MainTheorem.FourierBounds.TermTwoD1SourceFilter data then
        MainTheorem.FourierBounds.sourceFourFreqCoeff B F idx q
      else 0) =
        MainTheorem.FourierBounds.sourceFourFreqCoeff B F idx q *
          (if q ∈ MainTheorem.FourierBounds.TermTwoD1SourceFilter data then
            (1 : ℝ) else 0) := by
    by_cases hmem : q ∈ MainTheorem.FourierBounds.TermTwoD1SourceFilter data
    · simp [hmem]
    · simp [hmem]
  rw [hfilter]
  rw [MainTheorem.FrequencyFilters.termTwoD1SourceFilter_indicator_eq_static_mul_live
    data q]
  by_cases hlive :
      dualFrequencyAction data.m4LiveCoeffMap (fun k => T1 k + T3 k) =
        dualFrequencyAction data.secondForm18LiveCoordinates (fun k => T2 k + T4 k)
  · by_cases hstatic : MainTheorem.FourierBounds.sourceFourFreqSplitPairEqStatic data 3 1 q
    · simp [MainTheorem.FourierBounds.sourceFourFreqCoeff, q, T1, T3, hlive, hstatic]
      ring
    · simp [MainTheorem.FourierBounds.sourceFourFreqCoeff, q, T1, T3, hlive, hstatic]
  · simp [MainTheorem.FourierBounds.sourceFourFreqCoeff, q, T1, T3, hlive]

open Boolean
/--
The identity of `termTwoRankLayoutPair_filteredCoeff_eq_staticLive` summed over all the
rank-layout coordinates of `T₁`, `T₃` and over `T₂, T₄`, proved summand by summand with
`Finset.sum_congr` rather than by rewriting under the whole sum.
-/
theorem MainTheorem.RoleReindexing.termTwoRankLayoutPair_filterIndicator_eq_staticLiveIndicators
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) :
    (∑ pref1 :
        Fin (idx.1 -
          ((data.HN.carriers.r24 + data.HN.carriers.deltaTail +
              data.HN.carriers.omega1 + data.HN.carriers.omega2 +
              data.HN.carriers.gamma + data.HN.carriers.psi7b) +
            ((data.HN.carriers.sigma1 + data.HN.carriers.sigma3 +
                data.HN.carriers.phi5 + data.HN.carriers.psi7a) +
              (data.HN.carriers.sigma2 + data.HN.carriers.sigma4 +
                data.HN.carriers.phi6 + data.HN.carriers.delta1)))) → V,
        ∑ Qt1 : Fin (data.HN.carriers.r24 + data.HN.carriers.deltaTail +
            data.HN.carriers.omega1 + data.HN.carriers.omega2 +
            data.HN.carriers.gamma + data.HN.carriers.psi7b) → V,
          ∑ shared1 :
            Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
              data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a,
            ∑ left1 :
              Eq29.ClearedFrequency.TermTwoLeft V data.HN.carriers.sigma2
                data.HN.carriers.sigma4 data.HN.carriers.phi6 data.HN.carriers.delta1,
              ∑ pref2 :
                Fin (idx.1 -
                  ((data.HN.carriers.r24 + data.HN.carriers.deltaTail +
                      data.HN.carriers.omega1 + data.HN.carriers.omega2 +
                      data.HN.carriers.gamma + data.HN.carriers.psi7b) +
                    ((data.HN.carriers.sigma1 + data.HN.carriers.sigma3 +
                        data.HN.carriers.phi5 + data.HN.carriers.psi7a) +
                      (data.HN.carriers.sigma2 + data.HN.carriers.sigma4 +
                        data.HN.carriers.phi6 + data.HN.carriers.delta1)))) → V,
                ∑ Qt2 : Fin (data.HN.carriers.r24 + data.HN.carriers.deltaTail +
                    data.HN.carriers.omega1 + data.HN.carriers.omega2 +
                    data.HN.carriers.gamma + data.HN.carriers.psi7b) → V,
                  ∑ shared2 :
                    Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
                      data.HN.carriers.sigma3 data.HN.carriers.phi5
                      data.HN.carriers.psi7a,
                    ∑ left2 :
                      Eq29.ClearedFrequency.TermTwoLeft V data.HN.carriers.sigma2
                        data.HN.carriers.sigma4 data.HN.carriers.phi6
                        data.HN.carriers.delta1,
                      ∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
                        let T1 := termTwoRankLayoutFrequency data pref1 Qt1 shared1 left1
                        let T3 := termTwoRankLayoutFrequency data pref2 Qt2 shared2 left2
                        let q : MainTheorem.FourierBounds.SourceFourFreq idx.1 V := ((T1, T2), (T3, T4))
                        if q ∈ MainTheorem.FourierBounds.TermTwoD1SourceFilter data then
                          MainTheorem.FourierBounds.sourceFourFreqCoeff B F idx q
                        else 0) =
      ∑ pref1 :
        Fin (idx.1 -
          ((data.HN.carriers.r24 + data.HN.carriers.deltaTail +
              data.HN.carriers.omega1 + data.HN.carriers.omega2 +
              data.HN.carriers.gamma + data.HN.carriers.psi7b) +
            ((data.HN.carriers.sigma1 + data.HN.carriers.sigma3 +
                data.HN.carriers.phi5 + data.HN.carriers.psi7a) +
              (data.HN.carriers.sigma2 + data.HN.carriers.sigma4 +
                data.HN.carriers.phi6 + data.HN.carriers.delta1)))) → V,
        ∑ Qt1 : Fin (data.HN.carriers.r24 + data.HN.carriers.deltaTail +
            data.HN.carriers.omega1 + data.HN.carriers.omega2 +
            data.HN.carriers.gamma + data.HN.carriers.psi7b) → V,
          ∑ shared1 :
            Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
              data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a,
            ∑ left1 :
              Eq29.ClearedFrequency.TermTwoLeft V data.HN.carriers.sigma2
                data.HN.carriers.sigma4 data.HN.carriers.phi6 data.HN.carriers.delta1,
              ∑ pref2 :
                Fin (idx.1 -
                  ((data.HN.carriers.r24 + data.HN.carriers.deltaTail +
                      data.HN.carriers.omega1 + data.HN.carriers.omega2 +
                      data.HN.carriers.gamma + data.HN.carriers.psi7b) +
                    ((data.HN.carriers.sigma1 + data.HN.carriers.sigma3 +
                        data.HN.carriers.phi5 + data.HN.carriers.psi7a) +
                      (data.HN.carriers.sigma2 + data.HN.carriers.sigma4 +
                        data.HN.carriers.phi6 + data.HN.carriers.delta1)))) → V,
                ∑ Qt2 : Fin (data.HN.carriers.r24 + data.HN.carriers.deltaTail +
                    data.HN.carriers.omega1 + data.HN.carriers.omega2 +
                    data.HN.carriers.gamma + data.HN.carriers.psi7b) → V,
                  ∑ shared2 :
                    Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
                      data.HN.carriers.sigma3 data.HN.carriers.phi5
                      data.HN.carriers.psi7a,
                    ∑ left2 :
                      Eq29.ClearedFrequency.TermTwoLeft V data.HN.carriers.sigma2
                        data.HN.carriers.sigma4 data.HN.carriers.phi6
                        data.HN.carriers.delta1,
                      let T1 := termTwoRankLayoutFrequency data pref1 Qt1 shared1 left1
                      let T3 := termTwoRankLayoutFrequency data pref2 Qt2 shared2 left2
                      ∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
                        (fourierCoeff B (theorem213ZoomLevelTable F idx) T1 *
                            fourierCoeff B (theorem213ZoomLevelTable F idx) T3) *
                          (fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
                            fourierCoeff B (theorem213ZoomLevelTable F idx) T4) *
                          ((if MainTheorem.FourierBounds.sourceFourFreqSplitPairEqStatic data 3 1
                                (((T1, T2), (T3, T4)) :
                                  MainTheorem.FourierBounds.SourceFourFreq idx.1 V) then
                              (1 : ℝ) else 0) *
                            (if dualFrequencyAction data.m4LiveCoeffMap (fun k => T1 k + T3 k) =
                                dualFrequencyAction data.secondForm18LiveCoordinates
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
  apply Finset.sum_congr rfl
  intro T2 _
  apply Finset.sum_congr rfl
  intro T4 _
  exact
    MainTheorem.RoleReindexing.termTwoRankLayoutPair_filteredCoeff_eq_staticLive
      data B F pref1 pref2 Qt1 Qt2 shared1 shared2 left1 left2 T2 T4

open Boolean
/--
The paired-frequency constraint `sourceFourFreqSplitPairEq data s t q` is equivalent to
`M_s (T₁ + T₃) = M_t (T₂ + T₄)` for the coefficient maps of rows `s`, `t` of
`termOneCreprFin data`.
-/
theorem MainTheorem.RoleReindexing.sourceFourFreqSplitPairEq_iff_creprFin
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (s t : Fin 4) (q : MainTheorem.FourierBounds.SourceFourFreq idx.1 V) :
    MainTheorem.FourierBounds.sourceFourFreqSplitPairEq data s t q ↔
      dualFrequencyAction
          (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) s)
          (fun k => q.1.1 k + q.2.1 k) =
        dualFrequencyAction
          (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) t)
          (fun k => q.1.2 k + q.2.2 k) :=
  (dualFrequencyAction_termOneCreprFin_eq_iff_split data s t
    (fun k => q.1.1 k + q.2.1 k) (fun k => q.1.2 k + q.2.2 k)).symm

open Boolean
/--
For row `s` of `termOneCreprFin data`, the equation `M_s T = freq ∘ termOneReprSplit` holds if
and only if the coefficient of `T` at every static coordinate and at every live coordinate equals
the corresponding value of `freq`. The two-sided form is
`dualFrequencyAction_termOneCreprFin_eq_iff_split`.
-/
theorem dualFrequencyAction_termOneCreprFin_eq_splitFreq_iff
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (s : Fin 4) (T : Fin idx.1 → V)
    (freq :
      CleanKAmbientSplitIndex data.HN.carriers.g data.HN.carriers.rRows
        data.HN.carriers.v data.HN.carriers.deltaTail data.HN.carriers.omega1
        data.HN.carriers.omega2 data.HN.carriers.gamma data.HN.carriers.gammaBar
        data.HN.carriers.w data.HN.carriers.psi7b data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.sigma3 data.HN.carriers.sigma4
        data.HN.carriers.phi5 data.HN.carriers.phi6 data.HN.carriers.psi7a
        data.HN.carriers.d0Right data.HN.carriers.delta1 → V) :
    (dualFrequencyAction
        (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) s) T =
      fun j => freq ((termOneReprSplit data) j)) ↔
      (∀ static :
          CleanKAmbientStaticIndex data.HN.carriers.g data.HN.carriers.rRows
            data.HN.carriers.v data.HN.carriers.deltaTail data.HN.carriers.omega1
            data.HN.carriers.omega2 data.HN.carriers.gamma data.HN.carriers.gammaBar
            data.HN.carriers.w data.HN.carriers.psi7b,
        dualFrequencyAction
            (data.reprCoeffMapFun s :
              (Fin idx.1 → F2) →ₗ[F2] (data.form18BasisIndex → F2))
            T (data.blockSplitEquiv.symm (Sum.inl static)) =
          freq (Sum.inl static)) ∧
      (∀ live :
          CleanKVariableIndex data.HN.carriers.sigma1 data.HN.carriers.sigma2
            data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.phi5
            data.HN.carriers.phi6 data.HN.carriers.psi7a data.HN.carriers.d0Right
            data.HN.carriers.delta1,
        dualFrequencyAction
            (data.reprCoeffMapFun s :
              (Fin idx.1 → F2) →ₗ[F2] (data.form18BasisIndex → F2))
            T (data.blockSplitEquiv.symm (Sum.inr live)) =
          freq (Sum.inr live)) := by
  constructor
  · intro h
    constructor
    · intro static
      have hx := congrFun h ((termOneReprSplit data).symm (Sum.inl static))
      simpa [MainTheorem.Boundary.commonAmbientCoeffMap,
        termOneCreprFin_dualFrequencyAction_split_row] using hx
    · intro live
      have hx := congrFun h ((termOneReprSplit data).symm (Sum.inr live))
      simpa [MainTheorem.Boundary.commonAmbientCoeffMap,
        termOneCreprFin_dualFrequencyAction_split_row] using hx
  · rintro ⟨hstatic, hlive⟩
    funext j
    have hrow :
        dualFrequencyAction
            (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) s) T j =
          dualFrequencyAction
            (data.reprCoeffMapFun s :
              (Fin idx.1 → F2) →ₗ[F2] (data.form18BasisIndex → F2))
            T (data.blockSplitEquiv.symm ((termOneReprSplit data) j)) := by
      simpa [MainTheorem.Boundary.commonAmbientCoeffMap] using
        (termOneCreprFin_dualFrequencyAction_split_row data s T
          ((termOneReprSplit data) j))
    rw [hrow]
    cases hx : (termOneReprSplit data j) with
    | inl static =>
        simpa [hx] using hstatic static
    | inr live =>
        simpa [hx] using hlive live

open Boolean
/--
The indicator of `M_s T = freq ∘ termOneReprSplit` is the product of the indicators of the
equations on the static coordinates and on the live coordinates, as in
`dualFrequencyAction_termOneCreprFin_eq_splitFreq_iff`. Used in the sums of Lemma 7.2.
-/
theorem dualFrequencyAction_termOneCreprFin_eq_splitFreq_indicator
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (s : Fin 4) (T : Fin idx.1 → V)
    (freq :
      CleanKAmbientSplitIndex data.HN.carriers.g data.HN.carriers.rRows
        data.HN.carriers.v data.HN.carriers.deltaTail data.HN.carriers.omega1
        data.HN.carriers.omega2 data.HN.carriers.gamma data.HN.carriers.gammaBar
        data.HN.carriers.w data.HN.carriers.psi7b data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.sigma3 data.HN.carriers.sigma4
        data.HN.carriers.phi5 data.HN.carriers.phi6 data.HN.carriers.psi7a
        data.HN.carriers.d0Right data.HN.carriers.delta1 → V) :
    (if dualFrequencyAction
          (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) s) T =
        (fun j => freq ((termOneReprSplit data) j)) then
      (1 : ℝ) else 0) =
      (if ∀ static :
          CleanKAmbientStaticIndex data.HN.carriers.g data.HN.carriers.rRows
            data.HN.carriers.v data.HN.carriers.deltaTail data.HN.carriers.omega1
            data.HN.carriers.omega2 data.HN.carriers.gamma data.HN.carriers.gammaBar
            data.HN.carriers.w data.HN.carriers.psi7b,
        dualFrequencyAction
            (data.reprCoeffMapFun s :
              (Fin idx.1 → F2) →ₗ[F2] (data.form18BasisIndex → F2))
            T (data.blockSplitEquiv.symm (Sum.inl static)) =
          freq (Sum.inl static) then
        (1 : ℝ) else 0) *
      (if ∀ live :
          CleanKVariableIndex data.HN.carriers.sigma1 data.HN.carriers.sigma2
            data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.phi5
            data.HN.carriers.phi6 data.HN.carriers.psi7a data.HN.carriers.d0Right
            data.HN.carriers.delta1,
        dualFrequencyAction
            (data.reprCoeffMapFun s :
              (Fin idx.1 → F2) →ₗ[F2] (data.form18BasisIndex → F2))
            T (data.blockSplitEquiv.symm (Sum.inr live)) =
          freq (Sum.inr live) then
        (1 : ℝ) else 0) := by
  classical
  have hiff := dualFrequencyAction_termOneCreprFin_eq_splitFreq_iff data s T freq
  by_cases hfull :
      dualFrequencyAction
          (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) s) T =
        fun j => freq ((termOneReprSplit data) j)
  · have hsplit := hiff.mp hfull
    rw [ite_eq_left hfull, ite_eq_left hsplit.1, ite_eq_left hsplit.2]
    ring
  · have hnotSplit :
        ¬ ((∀ static :
            CleanKAmbientStaticIndex data.HN.carriers.g data.HN.carriers.rRows
              data.HN.carriers.v data.HN.carriers.deltaTail data.HN.carriers.omega1
              data.HN.carriers.omega2 data.HN.carriers.gamma data.HN.carriers.gammaBar
              data.HN.carriers.w data.HN.carriers.psi7b,
          dualFrequencyAction
              (data.reprCoeffMapFun s :
                (Fin idx.1 → F2) →ₗ[F2] (data.form18BasisIndex → F2))
              T (data.blockSplitEquiv.symm (Sum.inl static)) =
            freq (Sum.inl static)) ∧
          (∀ live :
            CleanKVariableIndex data.HN.carriers.sigma1 data.HN.carriers.sigma2
              data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.phi5
              data.HN.carriers.phi6 data.HN.carriers.psi7a data.HN.carriers.d0Right
              data.HN.carriers.delta1,
          dualFrequencyAction
              (data.reprCoeffMapFun s :
                (Fin idx.1 → F2) →ₗ[F2] (data.form18BasisIndex → F2))
              T (data.blockSplitEquiv.symm (Sum.inr live)) =
            freq (Sum.inr live))) := by
      intro hsplit
      exact hfull (hiff.mpr hsplit)
    by_cases hstatic :
        ∀ static :
          CleanKAmbientStaticIndex data.HN.carriers.g data.HN.carriers.rRows
            data.HN.carriers.v data.HN.carriers.deltaTail data.HN.carriers.omega1
            data.HN.carriers.omega2 data.HN.carriers.gamma data.HN.carriers.gammaBar
            data.HN.carriers.w data.HN.carriers.psi7b,
          dualFrequencyAction
              (data.reprCoeffMapFun s :
                (Fin idx.1 → F2) →ₗ[F2] (data.form18BasisIndex → F2))
              T (data.blockSplitEquiv.symm (Sum.inl static)) =
            freq (Sum.inl static)
    · have hlive :
          ¬ ∀ live :
            CleanKVariableIndex data.HN.carriers.sigma1 data.HN.carriers.sigma2
              data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.phi5
              data.HN.carriers.phi6 data.HN.carriers.psi7a data.HN.carriers.d0Right
              data.HN.carriers.delta1,
            dualFrequencyAction
                (data.reprCoeffMapFun s :
                  (Fin idx.1 → F2) →ₗ[F2] (data.form18BasisIndex → F2))
                T (data.blockSplitEquiv.symm (Sum.inr live)) =
              freq (Sum.inr live) := by
        intro hlive
        exact hnotSplit ⟨hstatic, hlive⟩
      rw [ite_eq_right hfull, ite_eq_left hstatic, ite_eq_right hlive]
      ring
    · rw [ite_eq_right hfull, ite_eq_right hstatic]
      ring


end Grassmann.Pseudorandom
