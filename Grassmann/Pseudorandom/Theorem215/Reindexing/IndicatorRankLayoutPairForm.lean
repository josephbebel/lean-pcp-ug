import Grassmann.Pseudorandom.Theorem215.TermOneD1.ThirdRoleWitness

/-!
# Consequences of the live equation of `Term₁`, as indicators

Identities from the proof of Lemma 7.2 (the bound on `Term₁` in Theorem 2.15) of
Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion* (ECCC
TR18-006). Let `T₁`, `T₃` be frequencies in the Term₁ rank layout `(pref, Qt, shared, left)` of
Lemma 3.20 with role blocks `(shared₁, left₁)` and `(shared₂, left₂)` (`shared = (W, Y, D)`,
`left = (Q, N, P, T)`, frequency blocks of (29)), and `T₂`, `T₄` arbitrary. The maps
`m1LiveCoeffMap` and `m3LiveCoeffMap` read the coefficients of an `M₁` or `M₃` frequency on the
*live* coordinates, the §7 variables `K_s` on which the factors are Fourier-expanded; since `M₃`
reads the sums `p + q`, each `(p+q)` coordinate of `K₃` has a `P` copy and a `Q` copy among
them. The *live equation* is `m1LiveCoeffMap (T₁ + T₃) = m3LiveCoeffMap (T₂ + T₄)`. It implies

* that the `M₃` live coefficients of `T₂ + T₄` on the `P` and `Q` copies of the `K₃`
  coordinates are those of a third-factor frequency `termOneThirdLiveFreqOfRoles`;
* the shifted `K₃` condition `m3K3SourceMap (T₂ + T₄) = s₁ + s₂`, with
  `sⱼ = termOneK1OnK3TargetPOfRoles sharedⱼ leftⱼ`.

The file states each implication as an identity of indicators (the indicator of the live
equation equals the product of the indicator of its consequence and itself) and inserts these
indicators into the sums over `T₂, T₄`. The hypothesis `hb` says that `form18Basis` is
basis (26).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm

universe v

open Boolean
/--
The indicator of the live equation equals the indicator of the existence of a shared block
`shared₃` and a residual frequency `freq₃` such that `termOneThirdLiveFreqOfRoles shared₃ left₁
freq₃` agrees with `m3LiveCoeffMap (T₂ + T₄)` on the `P` and `Q` copies of the `K₃` coordinates,
times the indicator of the live equation. This is the indicator form of
`MainTheorem.FourierBounds.rankLayoutPair_liveEq_imp_m3LiveCoeffMap_exists_termOneThirdRoles`.
-/
theorem MainTheorem.FrequencyFilters.rankLayoutPair_liveIndicator_eq_m3ThirdRoleRangeIndicator_mul_liveIndicator
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    (hb :
      data.form18Basis = data.migratedForm18Basis)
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
    (if dualFrequencyAction data.m1LiveCoeffMap
          (fun k =>
            termOneRankLayoutFrequency data pref1 Qt1 shared1 left1 k +
              termOneRankLayoutFrequency data pref2 Qt2 shared2 left2 k) =
        dualFrequencyAction data.m3LiveCoeffMap (fun k => T2 k + T4 k) then
      (1 : ℝ) else 0) =
      (if ∃ shared3 :
            Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
              data.HN.carriers.sigma2 data.HN.carriers.d0Right,
          ∃ freq3 :
            Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
              data.HN.carriers.sigma4,
            (∀ k :
              Eq29.ClearedK3Index data.HN.carriers.sigma1 data.HN.carriers.sigma2
                data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.psi7a
                data.HN.carriers.d0Right data.HN.carriers.delta1,
              termOneThirdLiveFreqOfRoles data shared3 left1 freq3
                  (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
                    (phi6 := data.HN.carriers.phi6) k) =
                dualFrequencyAction data.m3LiveCoeffMap (fun r => T2 r + T4 r)
                  (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
                    (phi6 := data.HN.carriers.phi6) k)) ∧
            (∀ k :
              Eq29.ClearedK3Index data.HN.carriers.sigma1 data.HN.carriers.sigma2
                data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.psi7a
                data.HN.carriers.d0Right data.HN.carriers.delta1,
              termOneThirdLiveFreqOfRoles data shared3 left1 freq3
                  (eq29ClearedK3TargetQ (phi5 := data.HN.carriers.phi5)
                    (phi6 := data.HN.carriers.phi6) k) =
                dualFrequencyAction data.m3LiveCoeffMap (fun r => T2 r + T4 r)
                  (eq29ClearedK3TargetQ (phi5 := data.HN.carriers.phi5)
                    (phi6 := data.HN.carriers.phi6) k)) then
        (1 : ℝ) else 0) *
        (if dualFrequencyAction data.m1LiveCoeffMap
              (fun k =>
                termOneRankLayoutFrequency data pref1 Qt1 shared1 left1 k +
                  termOneRankLayoutFrequency data pref2 Qt2 shared2 left2 k) =
            dualFrequencyAction data.m3LiveCoeffMap (fun k => T2 k + T4 k) then
          (1 : ℝ) else 0) := by
  classical
  by_cases hlive :
      dualFrequencyAction data.m1LiveCoeffMap
          (fun k =>
            termOneRankLayoutFrequency data pref1 Qt1 shared1 left1 k +
              termOneRankLayoutFrequency data pref2 Qt2 shared2 left2 k) =
        dualFrequencyAction data.m3LiveCoeffMap (fun k => T2 k + T4 k)
  · have hrole :=
      MainTheorem.FourierBounds.rankLayoutPair_liveEq_imp_m3LiveCoeffMap_exists_termOneThirdRoles
        data hb pref1 pref2 Qt1 Qt2 shared1 shared2 left1 left2
        freq1 freq2 T2 T4 hlive
    rw [ite_eq_left hlive, ite_eq_left hrole]
    ring
  · rw [ite_eq_right hlive]
    by_cases hrole :
        ∃ shared3 :
            Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
              data.HN.carriers.sigma2 data.HN.carriers.d0Right,
          ∃ freq3 :
            Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
              data.HN.carriers.sigma4,
            (∀ k :
              Eq29.ClearedK3Index data.HN.carriers.sigma1 data.HN.carriers.sigma2
                data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.psi7a
                data.HN.carriers.d0Right data.HN.carriers.delta1,
              termOneThirdLiveFreqOfRoles data shared3 left1 freq3
                  (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
                    (phi6 := data.HN.carriers.phi6) k) =
                dualFrequencyAction data.m3LiveCoeffMap (fun r => T2 r + T4 r)
                  (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
                    (phi6 := data.HN.carriers.phi6) k)) ∧
            (∀ k :
              Eq29.ClearedK3Index data.HN.carriers.sigma1 data.HN.carriers.sigma2
                data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.psi7a
                data.HN.carriers.d0Right data.HN.carriers.delta1,
              termOneThirdLiveFreqOfRoles data shared3 left1 freq3
                  (eq29ClearedK3TargetQ (phi5 := data.HN.carriers.phi5)
                    (phi6 := data.HN.carriers.phi6) k) =
                dualFrequencyAction data.m3LiveCoeffMap (fun r => T2 r + T4 r)
                  (eq29ClearedK3TargetQ (phi5 := data.HN.carriers.phi5)
                    (phi6 := data.HN.carriers.phi6) k))
    · rw [ite_eq_left hrole]
      ring
    · rw [ite_eq_right hrole]
      ring

open Boolean
/--
The indicator of the live equation equals the indicator of
`m3K3SourceMap (T₂ + T₄) = s₁ + s₂` times the indicator of the live equation. This is the
indicator form of `MainTheorem.FourierBounds.rankLayoutPair_liveEq_imp_m3K3Source_shift`.
-/
theorem MainTheorem.FrequencyFilters.rankLayoutPair_liveIndicator_eq_m3K3ShiftIndicator_mul_liveIndicator
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hb :
      data.form18Basis = data.migratedForm18Basis)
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
    (if dualFrequencyAction data.m1LiveCoeffMap
          (fun k =>
            termOneRankLayoutFrequency data pref1 Qt1 shared1 left1 k +
              termOneRankLayoutFrequency data pref2 Qt2 shared2 left2 k) =
        dualFrequencyAction data.m3LiveCoeffMap (fun k => T2 k + T4 k) then
      (1 : ℝ) else 0) =
      (if dualFrequencyAction data.m3K3SourceMap (fun k => T2 k + T4 k) =
          fun k =>
            termOneK1OnK3TargetPOfRoles data shared1 left1 k +
              termOneK1OnK3TargetPOfRoles data shared2 left2 k then
        (1 : ℝ) else 0) *
        (if dualFrequencyAction data.m1LiveCoeffMap
              (fun k =>
                termOneRankLayoutFrequency data pref1 Qt1 shared1 left1 k +
                  termOneRankLayoutFrequency data pref2 Qt2 shared2 left2 k) =
            dualFrequencyAction data.m3LiveCoeffMap (fun k => T2 k + T4 k) then
          (1 : ℝ) else 0) := by
  classical
  by_cases hlive :
      dualFrequencyAction data.m1LiveCoeffMap
          (fun k =>
            termOneRankLayoutFrequency data pref1 Qt1 shared1 left1 k +
              termOneRankLayoutFrequency data pref2 Qt2 shared2 left2 k) =
        dualFrequencyAction data.m3LiveCoeffMap (fun k => T2 k + T4 k)
  · have hshift :=
      MainTheorem.FourierBounds.rankLayoutPair_liveEq_imp_m3K3Source_shift
        data hb pref1 pref2 Qt1 Qt2 shared1 shared2 left1 left2
        freq1 freq2 T2 T4 hlive
    rw [ite_eq_left hlive, ite_eq_left hshift]
    ring
  · rw [ite_eq_right hlive]
    ring

open Boolean
/--
In the sum over `T₂, T₄` of `f̂(T₁)f̂(T₃) · f̂(T₂)f̂(T₄)` times the static indicator and the
indicator of the live equation, the indicator of `m3K3SourceMap (T₂ + T₄) = s₁ + s₂` can be
inserted.
-/
theorem MainTheorem.FrequencyFilters.rankLayoutPair_staticLiveSum_eq_staticShiftLiveSum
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
        (fourierCoeff B (theorem213ZoomLevelTable F idx) T1 *
            fourierCoeff B (theorem213ZoomLevelTable F idx) T3) *
          (fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
            fourierCoeff B (theorem213ZoomLevelTable F idx) T4) *
          ((if MainTheorem.FourierBounds.sourceFourFreqSplitPairEqStatic data 0 2
                (((T1, T2), (T3, T4)) : MainTheorem.FourierBounds.SourceFourFreq idx.1 V) then
              (1 : ℝ) else 0) *
            (if dualFrequencyAction data.m1LiveCoeffMap (fun k => T1 k + T3 k) =
                dualFrequencyAction data.m3LiveCoeffMap (fun k => T2 k + T4 k) then
              (1 : ℝ) else 0))) =
      ∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
        (fourierCoeff B (theorem213ZoomLevelTable F idx) T1 *
            fourierCoeff B (theorem213ZoomLevelTable F idx) T3) *
          (fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
            fourierCoeff B (theorem213ZoomLevelTable F idx) T4) *
          ((if MainTheorem.FourierBounds.sourceFourFreqSplitPairEqStatic data 0 2
                (((T1, T2), (T3, T4)) : MainTheorem.FourierBounds.SourceFourFreq idx.1 V) then
              (1 : ℝ) else 0) *
            ((if dualFrequencyAction data.m3K3SourceMap (fun k => T2 k + T4 k) =
                fun k =>
                  termOneK1OnK3TargetPOfRoles data shared1 left1 k +
                    termOneK1OnK3TargetPOfRoles data shared2 left2 k then
              (1 : ℝ) else 0) *
              (if dualFrequencyAction data.m1LiveCoeffMap (fun k => T1 k + T3 k) =
                  dualFrequencyAction data.m3LiveCoeffMap (fun k => T2 k + T4 k) then
                (1 : ℝ) else 0))) := by
  classical
  dsimp only
  apply Finset.sum_congr rfl
  intro T2 _
  apply Finset.sum_congr rfl
  intro T4 _
  by_cases hlive :
      dualFrequencyAction data.m1LiveCoeffMap
          (fun k =>
            termOneRankLayoutFrequency data pref1 Qt1 shared1 left1 k +
              termOneRankLayoutFrequency data pref2 Qt2 shared2 left2 k) =
        dualFrequencyAction data.m3LiveCoeffMap (fun k => T2 k + T4 k)
  · have hshift :=
      MainTheorem.FourierBounds.rankLayoutPair_liveEq_imp_m3K3Source_shift
        data hb pref1 pref2 Qt1 Qt2 shared1 shared2 left1 left2
        freq1 freq2 T2 T4 hlive
    rw [ite_eq_left hlive, ite_eq_left hshift]
    ring
  · rw [ite_eq_right hlive]
    ring

open Boolean
/--
In the sum over `T₂, T₄` of `f̂(T₁)f̂(T₃) · f̂(T₂)f̂(T₄)` times the static indicator and the
indicator of the live equation, the indicator of
`rankLayoutPair_liveIndicator_eq_m3ThirdRoleRangeIndicator_mul_liveIndicator` (that the `M₃`
live coefficients on the `P` and `Q` copies of the `K₃` coordinates come from a third-factor
frequency) can be inserted.
-/
theorem MainTheorem.FrequencyFilters.rankLayoutPair_staticLiveSum_eq_thirdRoleRangeLiveSum
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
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
        (fourierCoeff B (theorem213ZoomLevelTable F idx) T1 *
            fourierCoeff B (theorem213ZoomLevelTable F idx) T3) *
          (fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
            fourierCoeff B (theorem213ZoomLevelTable F idx) T4) *
          ((if MainTheorem.FourierBounds.sourceFourFreqSplitPairEqStatic data 0 2
                (((T1, T2), (T3, T4)) : MainTheorem.FourierBounds.SourceFourFreq idx.1 V) then
              (1 : ℝ) else 0) *
            (if dualFrequencyAction data.m1LiveCoeffMap (fun k => T1 k + T3 k) =
                dualFrequencyAction data.m3LiveCoeffMap (fun k => T2 k + T4 k) then
              (1 : ℝ) else 0))) =
      ∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
        (fourierCoeff B (theorem213ZoomLevelTable F idx) T1 *
            fourierCoeff B (theorem213ZoomLevelTable F idx) T3) *
          (fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
            fourierCoeff B (theorem213ZoomLevelTable F idx) T4) *
          ((if MainTheorem.FourierBounds.sourceFourFreqSplitPairEqStatic data 0 2
                (((T1, T2), (T3, T4)) : MainTheorem.FourierBounds.SourceFourFreq idx.1 V) then
              (1 : ℝ) else 0) *
            ((if ∃ shared3 :
                  Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
                    data.HN.carriers.sigma2 data.HN.carriers.d0Right,
                ∃ freq3 :
                  Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
                    data.HN.carriers.sigma4,
                  (∀ k :
                    Eq29.ClearedK3Index data.HN.carriers.sigma1
                      data.HN.carriers.sigma2 data.HN.carriers.sigma3
                      data.HN.carriers.sigma4 data.HN.carriers.psi7a
                      data.HN.carriers.d0Right data.HN.carriers.delta1,
                    termOneThirdLiveFreqOfRoles data shared3 left1 freq3
                        (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
                          (phi6 := data.HN.carriers.phi6) k) =
                      dualFrequencyAction data.m3LiveCoeffMap (fun r => T2 r + T4 r)
                        (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
                          (phi6 := data.HN.carriers.phi6) k)) ∧
                  (∀ k :
                    Eq29.ClearedK3Index data.HN.carriers.sigma1
                      data.HN.carriers.sigma2 data.HN.carriers.sigma3
                      data.HN.carriers.sigma4 data.HN.carriers.psi7a
                      data.HN.carriers.d0Right data.HN.carriers.delta1,
                    termOneThirdLiveFreqOfRoles data shared3 left1 freq3
                        (eq29ClearedK3TargetQ (phi5 := data.HN.carriers.phi5)
                          (phi6 := data.HN.carriers.phi6) k) =
                      dualFrequencyAction data.m3LiveCoeffMap (fun r => T2 r + T4 r)
                        (eq29ClearedK3TargetQ (phi5 := data.HN.carriers.phi5)
                          (phi6 := data.HN.carriers.phi6) k)) then
              (1 : ℝ) else 0) *
              (if dualFrequencyAction data.m1LiveCoeffMap (fun k => T1 k + T3 k) =
                  dualFrequencyAction data.m3LiveCoeffMap (fun k => T2 k + T4 k) then
                (1 : ℝ) else 0))) := by
  classical
  dsimp only
  apply Finset.sum_congr rfl
  intro T2 _
  apply Finset.sum_congr rfl
  intro T4 _
  by_cases hlive :
      dualFrequencyAction data.m1LiveCoeffMap
          (fun k =>
            termOneRankLayoutFrequency data pref1 Qt1 shared1 left1 k +
              termOneRankLayoutFrequency data pref2 Qt2 shared2 left2 k) =
        dualFrequencyAction data.m3LiveCoeffMap (fun k => T2 k + T4 k)
  · have hrole :=
      MainTheorem.FourierBounds.rankLayoutPair_liveEq_imp_m3LiveCoeffMap_exists_termOneThirdRoles
        data hb pref1 pref2 Qt1 Qt2 shared1 shared2 left1 left2
        freq1 freq2 T2 T4 hlive
    rw [ite_eq_left hlive, ite_eq_left hrole]
    ring
  · rw [ite_eq_right hlive]
    by_cases hrole :
        ∃ shared3 :
            Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
              data.HN.carriers.sigma2 data.HN.carriers.d0Right,
          ∃ freq3 :
            Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
              data.HN.carriers.sigma4,
            (∀ k :
              Eq29.ClearedK3Index data.HN.carriers.sigma1 data.HN.carriers.sigma2
                data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.psi7a
                data.HN.carriers.d0Right data.HN.carriers.delta1,
              termOneThirdLiveFreqOfRoles data shared3 left1 freq3
                  (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
                    (phi6 := data.HN.carriers.phi6) k) =
                dualFrequencyAction data.m3LiveCoeffMap (fun r => T2 r + T4 r)
                  (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
                    (phi6 := data.HN.carriers.phi6) k)) ∧
            (∀ k :
              Eq29.ClearedK3Index data.HN.carriers.sigma1 data.HN.carriers.sigma2
                data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.psi7a
                data.HN.carriers.d0Right data.HN.carriers.delta1,
              termOneThirdLiveFreqOfRoles data shared3 left1 freq3
                  (eq29ClearedK3TargetQ (phi5 := data.HN.carriers.phi5)
                    (phi6 := data.HN.carriers.phi6) k) =
                dualFrequencyAction data.m3LiveCoeffMap (fun r => T2 r + T4 r)
                  (eq29ClearedK3TargetQ (phi5 := data.HN.carriers.phi5)
                    (phi6 := data.HN.carriers.phi6) k))
    · rw [ite_eq_left hrole]
      ring
    · rw [ite_eq_right hrole]
      ring

open Boolean
/--
If `((T₁,T₂),(T₃,T₄))` lies in `SourceFourFreqStaticM1M3LiveFilter`, then the indicator of
`m3K3SourceMap (T₂ + T₄) = s₁ + s₂` equals `1`. This is the indicator form of
`MainTheorem.FourierBounds.rankLayoutPair_mem_staticM1M3LiveFilter_imp_m3K3Source_shift`.
-/
theorem MainTheorem.FrequencyFilters.rankLayoutPair_mem_staticM1M3LiveFilter_m3K3ShiftIndicator_eq_one
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hb :
      data.form18Basis = data.migratedForm18Basis)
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
    q ∈ MainTheorem.FourierBounds.SourceFourFreqStaticM1M3LiveFilter data →
      (if dualFrequencyAction data.m3K3SourceMap (fun k => T2 k + T4 k) =
          fun k =>
            termOneK1OnK3TargetPOfRoles data shared1 left1 k +
              termOneK1OnK3TargetPOfRoles data shared2 left2 k then
        (1 : ℝ) else 0) = 1 := by
  classical
  dsimp only
  intro hmem
  have hshift :=
    MainTheorem.FourierBounds.rankLayoutPair_mem_staticM1M3LiveFilter_imp_m3K3Source_shift
      data hb pref1 pref2 Qt1 Qt2 shared1 shared2 left1 left2 freq1 freq2
      T2 T4 hmem
  simp [hshift]

open Boolean
/--
If `q = ((T₁,T₂),(T₃,T₄))` lies in `SourceFourFreqStaticM1M3LiveFilter`, then its coefficient
`sourceFourFreqCoeff q` equals `f̂(T₁)f̂(T₃) · f̂(T₂)f̂(T₄)` times the indicator of
`m3K3SourceMap (T₂ + T₄) = s₁ + s₂`. For different role blocks `s₁ + s₂` need not vanish.
-/
theorem MainTheorem.FrequencyFilters.rankLayoutPair_sourceFourFreqCoeff_eq_m1Product_mul_m3Shifted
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
    q ∈ MainTheorem.FourierBounds.SourceFourFreqStaticM1M3LiveFilter data →
      MainTheorem.FourierBounds.sourceFourFreqCoeff B F idx q =
        (fourierCoeff B (theorem213ZoomLevelTable F idx) T1 *
            fourierCoeff B (theorem213ZoomLevelTable F idx) T3) *
          (fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
            fourierCoeff B (theorem213ZoomLevelTable F idx) T4 *
              (if dualFrequencyAction data.m3K3SourceMap (fun k => T2 k + T4 k) =
                  fun k =>
                    termOneK1OnK3TargetPOfRoles data shared1 left1 k +
                      termOneK1OnK3TargetPOfRoles data shared2 left2 k then
                (1 : ℝ) else 0)) := by
  classical
  dsimp only
  intro hmem
  have hindicator :=
    MainTheorem.FrequencyFilters.rankLayoutPair_mem_staticM1M3LiveFilter_m3K3ShiftIndicator_eq_one
      data hb pref1 pref2 Qt1 Qt2 shared1 shared2 left1 left2 freq1 freq2
      T2 T4 hmem
  rw [hindicator]
  simp [MainTheorem.FourierBounds.sourceFourFreqCoeff]
  ring


end Grassmann.Pseudorandom
