import Grassmann.Pseudorandom.Theorem215.TermOne.CorrectedFirstFactor

/-!
# Indicator rewrites for the Term₁ and Term₂ sums

Two indicator identities from the proofs of Lemmas 7.2 and 7.3 of Khot–Minzer–Safra,
*Pseudorandom sets in Grassmann graph have near-perfect expansion* (ECCC TR18-006), for the two
terms of the Cauchy–Schwarz bound (30): Term₁ pairs `λ₁` (matrix `M₁`) with `λ₃` (`M₃`), and
Term₂ pairs `λ₄` with `λ₂`. The coordinates of the coefficient maps split (`termOneReprSplit`)
into *static* coordinates, held fixed in §7 (`CleanKAmbientStaticIndex`), and *live*
coordinates, the variables of the `K_s` expansions (`CleanKVariableIndex`); a pair of frequency
conditions, one on each kind, combines into a single condition on a full row of the
common-ambient coefficient map `MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data)`.
Its row `s` is the coefficient map of `M_{s+1}` (Lean indices are 0-based), so the pair `(0,2)`
is `(M₁, M₃)` and `(3,1)` is `(M₄, M₂)`. *Rank-layout coordinates* present `T₁` and `T₃` as
`(pref, Qt, shared, left)` (`termOneRankLayoutFrequency`, the layout of Lemma 3.20): a free
prefix, the block `Qt` of private static batches, and the Lemma 7.2 role blocks
`shared = (W,Y,D)` and `left = (Q,N,P,T)` of equation (29).

* `MainTheorem.RoleReindexing.termOneRankLayoutPair_staticLiveIndicators_eq_rowZeroFilter`: in
  the four-frequency Term₁ sum over rank-layout coordinates, the static indicator times the
  indicator of `M₁(T₁ + T₃) = M₃(T₂ + T₄)` may be replaced by the indicator that row 2 of the
  common-ambient map at `T₂ + T₄` equals row 0 at `T₁ + T₃`.
* `MainTheorem.RoleReindexing.termTwoD1_indicator_eq_rowOne_shift`: for the `(3,1)` pairing of
  Term₂, the static indicator times the indicator of the M₄/M₂ live condition equals the
  indicator that row 1 of the common-ambient map at `T₂ + T₄` equals a shift read from
  `T₁ + T₃`.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm

universe v

open Boolean
/--
In the Term₁ four-frequency sum, with `T₁` and `T₃` written in rank-layout coordinates, the
product of the static indicator `sourceFourFreqSplitPairEqStatic data 0 2` and the indicator of
`M₁(T₁ + T₃) = M₃(T₂ + T₄)` may be replaced by the single indicator that
`commonAmbientCoeffMap (termOneCreprFin data) 2` at `T₂ + T₄` equals
`commonAmbientCoeffMap (termOneCreprFin data) 0` at `T₁ + T₃`; the two weighted sums are equal.
The last step is `MainTheorem.Boundary.termOneRankLayoutPair_rowTwoShift_eq_rowZeroFilter`.
-/
theorem MainTheorem.RoleReindexing.termOneRankLayoutPair_staticLiveIndicators_eq_rowZeroFilter
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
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
                        fourierCoeff B (theorem213ZoomLevelTable F idx) T1 *
                              fourierCoeff B (theorem213ZoomLevelTable F idx) T3 *
                            (fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
                              fourierCoeff B (theorem213ZoomLevelTable F idx) T4) *
                          ((if MainTheorem.FourierBounds.sourceFourFreqSplitPairEqStatic data 0 2
                                (((T1, T2), (T3, T4)) :
                                  MainTheorem.FourierBounds.SourceFourFreq idx.1 V) then
                              (1 : ℝ) else 0) *
                            (if dualFrequencyAction data.m1LiveCoeffMap
                                  (fun k => T1 k + T3 k) =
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
                        fourierCoeff B (theorem213ZoomLevelTable F idx) T1 *
                              fourierCoeff B (theorem213ZoomLevelTable F idx) T3 *
                            (fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
                              fourierCoeff B (theorem213ZoomLevelTable F idx) T4) *
                          if dualFrequencyAction
                                (MainTheorem.Boundary.commonAmbientCoeffMap
                                  (termOneCreprFin data) 2)
                                (fun k => T2 k + T4 k) =
                              dualFrequencyAction
                                (MainTheorem.Boundary.commonAmbientCoeffMap
                                  (termOneCreprFin data) 0)
                                (fun k => T1 k + T3 k) then
                            (1 : ℝ) else 0 := by
  classical
  calc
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
                        fourierCoeff B (theorem213ZoomLevelTable F idx) T1 *
                              fourierCoeff B (theorem213ZoomLevelTable F idx) T3 *
                            (fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
                              fourierCoeff B (theorem213ZoomLevelTable F idx) T4) *
                          ((if MainTheorem.FourierBounds.sourceFourFreqSplitPairEqStatic data 0 2
                                (((T1, T2), (T3, T4)) :
                                  MainTheorem.FourierBounds.SourceFourFreq idx.1 V) then
                              (1 : ℝ) else 0) *
                            (if dualFrequencyAction data.m1LiveCoeffMap
                                  (fun k => T1 k + T3 k) =
                                dualFrequencyAction data.m3LiveCoeffMap
                                  (fun k => T2 k + T4 k) then
                              (1 : ℝ) else 0)))
        =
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
                        fourierCoeff B (theorem213ZoomLevelTable F idx) T1 *
                              fourierCoeff B (theorem213ZoomLevelTable F idx) T3 *
                            (fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
                              fourierCoeff B (theorem213ZoomLevelTable F idx) T4) *
                          if dualFrequencyAction
                                (MainTheorem.Boundary.commonAmbientCoeffMap
                                  (termOneCreprFin data) 2)
                                (fun k => T2 k + T4 k) =
                              fun j =>
                                Sum.elim
                                  (fun static =>
                                    dualFrequencyAction
                                      (data.reprCoeffMapFun 0 :
                                        (Fin idx.1 → F2) →ₗ[F2]
                                          (data.form18BasisIndex → F2))
                                      (fun k => T1 k + T3 k)
                                      (data.blockSplitEquiv.symm (Sum.inl static)))
                                  (fun live =>
                                    dualFrequencyAction data.m1LiveCoeffMap
                                      (fun k => T1 k + T3 k) live)
                                  ((termOneReprSplit data) j) then
                            (1 : ℝ) else 0 := by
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
          dsimp only
          apply Finset.sum_congr rfl
          intro T2 _
          apply Finset.sum_congr rfl
          intro T4 _
          rw [MainTheorem.RoleReindexing.staticM1M3Live_indicator_eq_rowTwo_shift_indicator
            data
            (termOneRankLayoutFrequency data pref1 Qt1 shared1 left1) T2
            (termOneRankLayoutFrequency data pref2 Qt2 shared2 left2) T4]
    _ =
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
                        fourierCoeff B (theorem213ZoomLevelTable F idx) T1 *
                              fourierCoeff B (theorem213ZoomLevelTable F idx) T3 *
                            (fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
                              fourierCoeff B (theorem213ZoomLevelTable F idx) T4) *
                          if dualFrequencyAction
                                (MainTheorem.Boundary.commonAmbientCoeffMap
                                  (termOneCreprFin data) 2)
                                (fun k => T2 k + T4 k) =
                              dualFrequencyAction
                                (MainTheorem.Boundary.commonAmbientCoeffMap
                                  (termOneCreprFin data) 0)
                                (fun k => T1 k + T3 k) then
                            (1 : ℝ) else 0 :=
          MainTheorem.Boundary.termOneRankLayoutPair_rowTwoShift_eq_rowZeroFilter data B F

open Boolean
/--
For frequencies `T₁, T₂, T₃, T₄` in the `(3,1)` pairing of Term₂, the product of the static
indicator `sourceFourFreqSplitPairEqStatic data 3 1` and the indicator of the live condition
`M₄(T₁ + T₃) = secondForm18LiveCoordinates (T₂ + T₄)` equals the indicator that row 1 of
`commonAmbientCoeffMap (termOneCreprFin data)` at `T₂ + T₄` equals the shift read from
`T₁ + T₃`: `reprCoeffMapFun 3` on static coordinates and `m4LiveCoeffMap` on live coordinates.
-/
theorem MainTheorem.RoleReindexing.termTwoD1_indicator_eq_rowOne_shift
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (T1 T2 T3 T4 : Fin idx.1 → V) :
    ((if MainTheorem.FourierBounds.sourceFourFreqSplitPairEqStatic data 3 1
          (((T1, T2), (T3, T4)) : MainTheorem.FourierBounds.SourceFourFreq idx.1 V) then
        (1 : ℝ) else 0) *
      (if dualFrequencyAction data.m4LiveCoeffMap (fun k => T1 k + T3 k) =
          dualFrequencyAction data.secondForm18LiveCoordinates
            (fun k => T2 k + T4 k) then
        (1 : ℝ) else 0)) =
      (if dualFrequencyAction
            (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 1)
            (fun k => T2 k + T4 k) =
          fun j =>
            Sum.elim
              (fun static =>
                dualFrequencyAction
                  (data.reprCoeffMapFun 3 :
                    (Fin idx.1 → F2) →ₗ[F2] (data.form18BasisIndex → F2))
                  (fun k => T1 k + T3 k) (data.blockSplitEquiv.symm (Sum.inl static)))
              (fun live =>
                dualFrequencyAction data.m4LiveCoeffMap (fun k => T1 k + T3 k) live)
              (termOneReprSplit data j) then
        (1 : ℝ) else 0) := by
  classical
  let sourceShift :
      CleanKAmbientSplitIndex data.HN.carriers.g data.HN.carriers.rRows
        data.HN.carriers.v data.HN.carriers.deltaTail data.HN.carriers.omega1
        data.HN.carriers.omega2 data.HN.carriers.gamma data.HN.carriers.gammaBar
        data.HN.carriers.w data.HN.carriers.psi7b data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.sigma3 data.HN.carriers.sigma4
        data.HN.carriers.phi5 data.HN.carriers.phi6 data.HN.carriers.psi7a
        data.HN.carriers.d0Right data.HN.carriers.delta1 → V :=
    Sum.elim
      (fun static =>
        dualFrequencyAction
          (data.reprCoeffMapFun 3 :
            (Fin idx.1 → F2) →ₗ[F2] (data.form18BasisIndex → F2))
          (fun k => T1 k + T3 k) (data.blockSplitEquiv.symm (Sum.inl static)))
      (fun live =>
        dualFrequencyAction data.m4LiveCoeffMap (fun k => T1 k + T3 k) live)
  have hfull_iff :
      (dualFrequencyAction
          (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 1)
          (fun k => T2 k + T4 k) =
        fun j => sourceShift (termOneReprSplit data j)) ↔
        MainTheorem.FourierBounds.sourceFourFreqSplitPairEqStatic data 3 1
          (((T1, T2), (T3, T4)) : MainTheorem.FourierBounds.SourceFourFreq idx.1 V) ∧
          dualFrequencyAction data.m4LiveCoeffMap (fun k => T1 k + T3 k) =
            dualFrequencyAction data.secondForm18LiveCoordinates
              (fun k => T2 k + T4 k) := by
    rw [dualFrequencyAction_termOneCreprFin_eq_splitFreq_iff data 1
      (fun k => T2 k + T4 k) sourceShift]
    constructor
    · rintro ⟨hstatic, hlive⟩
      constructor
      · intro static
        exact (hstatic static).symm
      · funext live
        have hx := hlive live
        calc
          dualFrequencyAction data.m4LiveCoeffMap (fun k => T1 k + T3 k) live =
              dualFrequencyAction
                (data.reprCoeffMapFun 1 :
                  (Fin idx.1 → F2) →ₗ[F2] (data.form18BasisIndex → F2))
                (fun k => T2 k + T4 k) (data.blockSplitEquiv.symm (Sum.inr live)) := by
                exact hx.symm
          _ = dualFrequencyAction data.secondForm18LiveCoordinates
              (fun k => T2 k + T4 k) live := by
                rw [data.dualFrequencyAction_secondForm18LiveCoordinates]
    · rintro ⟨hstatic, hlive⟩
      constructor
      · intro static
        exact (hstatic static).symm
      · intro live
        have hx := congrFun hlive live
        calc
          dualFrequencyAction
              (data.reprCoeffMapFun 1 :
                (Fin idx.1 → F2) →ₗ[F2] (data.form18BasisIndex → F2))
              (fun k => T2 k + T4 k) (data.blockSplitEquiv.symm (Sum.inr live)) =
            dualFrequencyAction data.secondForm18LiveCoordinates
              (fun k => T2 k + T4 k) live := by
              rw [data.dualFrequencyAction_secondForm18LiveCoordinates]
          _ = dualFrequencyAction data.m4LiveCoeffMap (fun k => T1 k + T3 k) live := by
              exact hx.symm
  by_cases hstatic :
      MainTheorem.FourierBounds.sourceFourFreqSplitPairEqStatic data 3 1
        (((T1, T2), (T3, T4)) : MainTheorem.FourierBounds.SourceFourFreq idx.1 V)
  · by_cases hlive :
        dualFrequencyAction data.m4LiveCoeffMap (fun k => T1 k + T3 k) =
          dualFrequencyAction data.secondForm18LiveCoordinates (fun k => T2 k + T4 k)
    · rw [ite_eq_left hstatic, ite_eq_left hlive, ite_eq_left (hfull_iff.mpr ⟨hstatic, hlive⟩)]
      ring
    · have hnotFull :
          ¬ dualFrequencyAction
              (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 1)
              (fun k => T2 k + T4 k) =
            fun j => sourceShift (termOneReprSplit data j) := by
        intro hfull
        exact hlive (hfull_iff.mp hfull).2
      rw [ite_eq_left hstatic, ite_eq_right hlive, ite_eq_right hnotFull]
      ring
  · have hnotFull :
        ¬ dualFrequencyAction
            (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 1)
            (fun k => T2 k + T4 k) =
          fun j => sourceShift (termOneReprSplit data j) := by
      intro hfull
      exact hstatic (hfull_iff.mp hfull).1
    rw [ite_eq_right hstatic, ite_eq_right hnotFull]
    ring


end Grassmann.Pseudorandom
