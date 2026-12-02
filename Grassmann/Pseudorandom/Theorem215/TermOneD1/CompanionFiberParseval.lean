import Grassmann.Pseudorandom.Theorem215.TermOneD1.StaticBlockRoleAverage
import Grassmann.Pseudorandom.Theorem215.TermOneD1.StaticLiveAggregate
import Grassmann.Pseudorandom.Theorem215.TermOneD1.RowTwoShiftedCompanionMass

/-!
# Companion-fiber Parseval bounds for the D1 case of Term₁

Part of the proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), for the D1 case of Term₁ (the `termOneD1…`
declarations). Term₁ of the Cauchy–Schwarz bound (30) pairs `λ₁` (matrix `M₁`) with `λ₃`
(`M₃`). The four Fourier frequencies of a summand are grouped into the first/third pair
`(T₁, T₃)` (`termOneD1FirstPairIndex`, each given by its rank layout `(pref, Qt, shared, left)`
of Lemma 3.20) and the *companion pair* `(T₂, T₄)` (`termOneD1CompanionPairIndex`). *Static*
and *live* refer to the two coordinate blocks `CleanKAmbientStaticIndex` (held fixed in §7) and
`CleanKVariableIndex` (the variables of the `K_s` expansions) of basis (26), separated by
`termOneReprSplit`. The "index-2" (row-2) common-ambient frequency is the image under the
coefficient map of `M₃`, Lean indices being 0-based. The "third-role range guard" asks that the
`M₃` live readout of `T₂ + T₄` agree, on the `K₃` targets, with the live frequency
`termOneThirdLiveFreqOfRoles` of some shared and residual Lemma 7.2 role blocks.

The file proves:

* Parseval bounds: for each first/third pair `x`, the sum of `f̂(T₂) f̂(T₄)` over companion pairs
  whose index-2 common-ambient frequency equals the shift `termOneD1FirstPairRowZeroSplitShift x`
  is at most the average of `termOne_D1_rowTwoSq` (also with an absolute value);
* the third-role range guard of the M₃ map is redundant given the static and live constraints
  (`termOneD1ThirdRoleRangePairIndicator_eq_static_live`);
* the Term₁ D1 third-role aggregate `termOne_D1_staticLiveThirdRoleRangeAggregate` equals a sum
  over first/third pairs of `termOneD1FirstPairCoeff x` times the companion fiber at that shift.

Statements with the hypothesis `hb : data.form18Basis = data.migratedForm18Basis` assume that
the form-(18) coordinates are those of basis (26).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm

universe v

open Boolean
/--
For each first/third pair `x`, the sum of `f̂(T₂) f̂(T₄)` over companion pairs whose index-2
common-ambient frequency equals the shift `termOneD1FirstPairRowZeroSplitShift data x` is at most
the average of `termOne_D1_rowTwoSq` over the common ambient space. This is the companion-side
bound in the Lemma 7.2 argument.
-/
theorem termOneD1Companion_rowTwoShiftFiber_le_rowTwoSqAvg
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ)
    (x : termOneD1FirstPairIndex data V) :
    (∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
      fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
        fourierCoeff B (theorem213ZoomLevelTable F idx) T4 *
          (if dualFrequencyAction
                (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 2)
                (fun k => T2 k + T4 k) =
              termOneD1FirstPairRowZeroSplitShift data x then
            (1 : ℝ) else 0)) ≤
      Probability.avg
        (fun right : HVertex (Fin (Fintype.card data.form18BasisIndex)) V =>
          MainTheorem.StaticDecomposition.termOne_D1_rowTwoSq data F right) := by
  classical
  rw [MainTheorem.StaticDecomposition.termOne_D1_rowTwoSq_avg_eq_zoomAvgSq data F]
  unfold termOneD1FirstPairRowZeroSplitShift
  exact
    MainTheorem.Boundary.termOneCreprFin_sourcePair_shift_le_zoomAvgSq
      data B hB F 2
      (fun static =>
        dualFrequencyAction
          (data.reprCoeffMapFun 0 :
            (Fin idx.1 → F2) →ₗ[F2] (data.form18BasisIndex → F2))
          (fun k => termOneD1LayoutFrequency data x.1 k +
            termOneD1LayoutFrequency data x.2 k)
          (data.blockSplitEquiv.symm (Sum.inl static)))
      (fun live =>
        dualFrequencyAction data.m1LiveCoeffMap
          (fun k => termOneD1LayoutFrequency data x.1 k +
            termOneD1LayoutFrequency data x.2 k) live)

open Boolean
/--
The bound of `termOneD1Companion_rowTwoShiftFiber_le_rowTwoSqAvg`, stated for the fixed-static
companion mass `termOneD1RowTwoFixedStaticShiftedCompanionMass`.
-/
theorem termOneD1RowTwoFixedStaticShiftedCompanionMass_le_rowTwoSqAvg
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ)
    (x : termOneD1FirstPairIndex data V) :
    termOneD1RowTwoFixedStaticShiftedCompanionMass data B F x ≤
      Probability.avg
        (fun right : HVertex (Fin (Fintype.card data.form18BasisIndex)) V =>
          MainTheorem.StaticDecomposition.termOne_D1_rowTwoSq data F right) := by
  classical
  rw [← termOneD1Companion_rowTwoShiftFiber_eq_fixedStaticShifted data B hB F x]
  exact termOneD1Companion_rowTwoShiftFiber_le_rowTwoSqAvg data B hB F x

open Boolean
/--
The absolute value of the fixed-static companion mass
`termOneD1RowTwoFixedStaticShiftedCompanionMass data B F x` is at most the average of
`termOne_D1_rowTwoSq`.
-/
theorem termOneD1RowTwoFixedStaticShiftedCompanionMass_abs_le_rowTwoSqAvg
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ)
    (x : termOneD1FirstPairIndex data V) :
    |termOneD1RowTwoFixedStaticShiftedCompanionMass data B F x| ≤
      Probability.avg
        (fun right : HVertex (Fin (Fintype.card data.form18BasisIndex)) V =>
          MainTheorem.StaticDecomposition.termOne_D1_rowTwoSq data F right) := by
  classical
  rw [← termOneD1Companion_rowTwoShiftFiber_eq_fixedStaticShifted data B hB F x]
  rw [MainTheorem.StaticDecomposition.termOne_D1_rowTwoSq_avg_eq_zoomAvgSq data F]
  unfold termOneD1FirstPairRowZeroSplitShift
  exact
    MainTheorem.Boundary.termOneCreprFin_sourcePair_shift_abs_le_zoomAvgSq
      data B hB F 2
      (fun static =>
        dualFrequencyAction
          (data.reprCoeffMapFun 0 :
            (Fin idx.1 → F2) →ₗ[F2] (data.form18BasisIndex → F2))
          (fun k => termOneD1LayoutFrequency data x.1 k +
            termOneD1LayoutFrequency data x.2 k)
          (data.blockSplitEquiv.symm (Sum.inl static)))
      (fun live =>
        dualFrequencyAction data.m1LiveCoeffMap
          (fun k => termOneD1LayoutFrequency data x.1 k +
            termOneD1LayoutFrequency data x.2 k) live)

open Boolean
/--
The signed Term₁ D1 sum over first/third pairs `x` and companion pairs `y` of
`termOneD1FirstPairCoeff x * termOneD1CompanionPairCoeff y` against the static/live indicator
`termOneD1StaticLivePairIndicator x y` equals, for each `x`, `termOneD1FirstPairCoeff x` times the
companion fiber: the sum of `f̂(T₂) f̂(T₄)` over companion pairs whose index-2 common-ambient
frequency is `termOneD1FirstPairRowZeroSplitShift data x`.
-/
theorem MainTheorem.SignedSquare.termOne_D1_staticLiveRowPairSum_eq_shiftedCompanionFiberSum
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) :
    (∑ x : termOneD1FirstPairIndex data V,
      ∑ y : termOneD1CompanionPairIndex idx V,
        termOneD1FirstPairCoeff data B F x *
          termOneD1CompanionPairCoeff B F y *
            termOneD1StaticLivePairIndicator data x y) =
      ∑ x : termOneD1FirstPairIndex data V,
        termOneD1FirstPairCoeff data B F x *
          ∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
            fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
              fourierCoeff B (theorem213ZoomLevelTable F idx) T4 *
                (if dualFrequencyAction
                      (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 2)
                      (fun k => T2 k + T4 k) =
                    termOneD1FirstPairRowZeroSplitShift data x then
                  (1 : ℝ) else 0) := by
  classical
  apply Finset.sum_congr rfl
  intro x _
  calc
    (∑ y : termOneD1CompanionPairIndex idx V,
      termOneD1FirstPairCoeff data B F x *
        termOneD1CompanionPairCoeff B F y *
          termOneD1StaticLivePairIndicator data x y)
        =
      termOneD1FirstPairCoeff data B F x *
        (∑ y : termOneD1CompanionPairIndex idx V,
          termOneD1CompanionPairCoeff B F y *
            termOneD1StaticLivePairIndicator data x y) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro y _
          ring
    _ =
      termOneD1FirstPairCoeff data B F x *
        ∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
          fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
            fourierCoeff B (theorem213ZoomLevelTable F idx) T4 *
              (if dualFrequencyAction
                    (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 2)
                    (fun k => T2 k + T4 k) =
                  termOneD1FirstPairRowZeroSplitShift data x then
                (1 : ℝ) else 0) := by
          rw [termOneD1Companion_staticLivePairSum_eq_rowTwoShiftFiber]

open Boolean
/--
Given the static `(0,2)` constraint and the M₁/M₃ live equation, the M₃ third-role range guard
holds automatically: `termOneD1ThirdRoleRangePairIndicator` equals
`termOneD1StaticLivePairIndicator`. The third-role witness is supplied by
`MainTheorem.FrequencyFilters.rankLayoutPair_liveIndicator_eq_m3ThirdRoleRangeIndicator_mul_liveIndicator`.
The identity holds pointwise, so it can be used inside the signed sum.
-/
theorem termOneD1ThirdRoleRangePairIndicator_eq_static_live
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (x : termOneD1FirstPairIndex data V) (y : termOneD1CompanionPairIndex idx V) :
    termOneD1ThirdRoleRangePairIndicator data x y =
      termOneD1StaticLivePairIndicator data x y := by
  classical
  by_cases hstatic : termOneD1FirstCompanionPairStatic data x y
  · rcases x with ⟨⟨⟨pref1, Qt1⟩, ⟨shared1, left1⟩⟩,
      ⟨⟨pref2, Qt2⟩, ⟨shared2, left2⟩⟩⟩
    rcases y with ⟨T2, T4⟩
    let freq0 :
        Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
          data.HN.carriers.sigma4 := { Z := 0, B := 0 }
    unfold termOneD1ThirdRoleRangePairIndicator termOneD1StaticLivePairIndicator
    simp only [hstatic, ite_true, one_mul, termOneD1LayoutFrequency]
    convert
      (MainTheorem.FrequencyFilters.rankLayoutPair_liveIndicator_eq_m3ThirdRoleRangeIndicator_mul_liveIndicator
        data hb pref1 pref2 Qt1 Qt2 shared1 shared2 left1 left2
        freq0 freq0 T2 T4).symm using 1 <;> rfl
  · unfold termOneD1ThirdRoleRangePairIndicator termOneD1StaticLivePairIndicator
    simp [hstatic]

open Boolean
/--
In the signed Term₁ D1 sum over first/third and companion pairs, the third-role range indicator
`termOneD1ThirdRoleRangePairIndicator` can be replaced by the static/live indicator
`termOneD1StaticLivePairIndicator` (summed form of
`termOneD1ThirdRoleRangePairIndicator_eq_static_live`).
-/
theorem MainTheorem.SignedSquare.termOne_D1_rowPairRangeSum_eq_staticLiveRowPairSum
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) :
    (∑ x : termOneD1FirstPairIndex data V,
      ∑ y : termOneD1CompanionPairIndex idx V,
        termOneD1FirstPairCoeff data B F x *
          termOneD1CompanionPairCoeff B F y *
            termOneD1ThirdRoleRangePairIndicator data x y) =
      ∑ x : termOneD1FirstPairIndex data V,
        ∑ y : termOneD1CompanionPairIndex idx V,
          termOneD1FirstPairCoeff data B F x *
            termOneD1CompanionPairCoeff B F y *
              termOneD1StaticLivePairIndicator data x y := by
  classical
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  rw [termOneD1ThirdRoleRangePairIndicator_eq_static_live data hb x y]

open Boolean
/--
The signed Term₁ D1 sum over first/third and companion pairs with the third-role range indicator
equals the sum over first/third pairs `x` of `termOneD1FirstPairCoeff x` times the companion
fiber at the shift `termOneD1FirstPairRowZeroSplitShift data x`. The first factor is still
signed.
-/
theorem MainTheorem.SignedSquare.termOne_D1_rowPairRangeSum_eq_shiftedCompanionFiberSum
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) :
    (∑ x : termOneD1FirstPairIndex data V,
      ∑ y : termOneD1CompanionPairIndex idx V,
        termOneD1FirstPairCoeff data B F x *
          termOneD1CompanionPairCoeff B F y *
            termOneD1ThirdRoleRangePairIndicator data x y) =
      ∑ x : termOneD1FirstPairIndex data V,
        termOneD1FirstPairCoeff data B F x *
          ∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
            fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
              fourierCoeff B (theorem213ZoomLevelTable F idx) T4 *
                (if dualFrequencyAction
                      (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 2)
                      (fun k => T2 k + T4 k) =
                    termOneD1FirstPairRowZeroSplitShift data x then
                  (1 : ℝ) else 0) := by
  calc
    (∑ x : termOneD1FirstPairIndex data V,
      ∑ y : termOneD1CompanionPairIndex idx V,
        termOneD1FirstPairCoeff data B F x *
          termOneD1CompanionPairCoeff B F y *
            termOneD1ThirdRoleRangePairIndicator data x y)
        =
      ∑ x : termOneD1FirstPairIndex data V,
        ∑ y : termOneD1CompanionPairIndex idx V,
          termOneD1FirstPairCoeff data B F x *
            termOneD1CompanionPairCoeff B F y *
              termOneD1StaticLivePairIndicator data x y :=
        MainTheorem.SignedSquare.termOne_D1_rowPairRangeSum_eq_staticLiveRowPairSum
          data hb B F
    _ =
      ∑ x : termOneD1FirstPairIndex data V,
        termOneD1FirstPairCoeff data B F x *
          ∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
            fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
              fourierCoeff B (theorem213ZoomLevelTable F idx) T4 *
                (if dualFrequencyAction
                      (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 2)
                      (fun k => T2 k + T4 k) =
                    termOneD1FirstPairRowZeroSplitShift data x then
                  (1 : ℝ) else 0) :=
        MainTheorem.SignedSquare.termOne_D1_staticLiveRowPairSum_eq_shiftedCompanionFiberSum
          data B F

open Boolean
/--
The Term₁ D1 third-role aggregate `termOne_D1_staticLiveThirdRoleRangeAggregate` equals the signed
sum over first/third pairs `x` and companion pairs `y` of
`termOneD1FirstPairCoeff x * termOneD1CompanionPairCoeff y *
termOneD1ThirdRoleRangePairIndicator x y`. Compare
`termOneCorrectedFirstFactor_sharedRightAvg_eq_firstPairTailDiagonalRightWeightedSum` for the
corresponding form of the first factor.
-/
theorem MainTheorem.SignedSquare.termOne_D1_staticLiveThirdRoleRangeAggregate_eq_rowPairRangeSum
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) :
    MainTheorem.StaticDecomposition.termOne_D1_staticLiveThirdRoleRangeAggregate data B F =
      ∑ x : termOneD1FirstPairIndex data V,
        ∑ y : termOneD1CompanionPairIndex idx V,
          termOneD1FirstPairCoeff data B F x *
            termOneD1CompanionPairCoeff B F y *
              termOneD1ThirdRoleRangePairIndicator data x y := by
  classical
  unfold MainTheorem.StaticDecomposition.termOne_D1_staticLiveThirdRoleRangeAggregate
  let summand :
      termOneD1LayoutIndex data V → termOneD1LayoutIndex data V →
        (Fin idx.1 → V) → (Fin idx.1 → V) → ℝ :=
    fun first third T2 T4 =>
      let T1 : Fin idx.1 → V := termOneD1LayoutFrequency data first
      let T3 : Fin idx.1 → V := termOneD1LayoutFrequency data third
      (fourierCoeff B (theorem213ZoomLevelTable F idx) T1 *
          fourierCoeff B (theorem213ZoomLevelTable F idx) T3) *
        (fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
          fourierCoeff B (theorem213ZoomLevelTable F idx) T4) *
        ((if MainTheorem.FourierBounds.sourceFourFreqSplitPairEqStatic data 0 2
              (((T1, T2), (T3, T4)) :
                MainTheorem.FourierBounds.SourceFourFreq idx.1 V) then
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
                  termOneThirdLiveFreqOfRoles data shared3 first.2.2 freq3
                      (eq29ClearedK3TargetP
                        (phi5 := data.HN.carriers.phi5)
                        (phi6 := data.HN.carriers.phi6) k) =
                    dualFrequencyAction data.m3LiveCoeffMap
                      (fun r => T2 r + T4 r)
                      (eq29ClearedK3TargetP
                        (phi5 := data.HN.carriers.phi5)
                        (phi6 := data.HN.carriers.phi6) k)) ∧
                (∀ k :
                  Eq29.ClearedK3Index data.HN.carriers.sigma1
                    data.HN.carriers.sigma2 data.HN.carriers.sigma3
                    data.HN.carriers.sigma4 data.HN.carriers.psi7a
                    data.HN.carriers.d0Right data.HN.carriers.delta1,
                  termOneThirdLiveFreqOfRoles data shared3 first.2.2 freq3
                      (eq29ClearedK3TargetQ
                        (phi5 := data.HN.carriers.phi5)
                        (phi6 := data.HN.carriers.phi6) k) =
                    dualFrequencyAction data.m3LiveCoeffMap
                      (fun r => T2 r + T4 r)
                      (eq29ClearedK3TargetQ
                        (phi5 := data.HN.carriers.phi5)
                        (phi6 := data.HN.carriers.phi6) k)) then
              (1 : ℝ) else 0) *
            (if dualFrequencyAction data.m1LiveCoeffMap
                  (fun k => T1 k + T3 k) =
                dualFrequencyAction data.m3LiveCoeffMap
                  (fun k => T2 k + T4 k) then
              (1 : ℝ) else 0)))
  change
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
                      ∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
                        summand ((pref1, Qt1), (shared1, left1))
                          ((pref2, Qt2), (shared2, left2)) T2 T4) =
      ∑ x : termOneD1FirstPairIndex data V,
        ∑ y : termOneD1CompanionPairIndex idx V,
          termOneD1FirstPairCoeff data B F x *
            termOneD1CompanionPairCoeff B F y *
              termOneD1ThirdRoleRangePairIndicator data x y
  rw [sum_termOneD1LayoutPair_companionPair_eq data summand]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  simp [summand, termOneD1FirstPairCoeff, termOneD1CompanionPairCoeff,
    termOneD1ThirdRoleRangePairIndicator, termOneD1FirstCompanionPairStatic]
  split
  · split
    · split <;> simp_all
    · simp_all
  · simp_all

open Boolean
/--
The Term₁ D1 third-role aggregate `termOne_D1_staticLiveThirdRoleRangeAggregate` equals the sum
over first/third pairs `x` of `termOneD1FirstPairCoeff x` times the companion fiber, the sum of
`f̂(T₂) f̂(T₄)` over companion pairs whose index-2 common-ambient frequency is
`termOneD1FirstPairRowZeroSplitShift data x`. This is the starting identity for the Lemma 7.2
disintegration of Term₁ D1.
-/
theorem MainTheorem.SignedSquare.termOne_D1_staticLiveThirdRoleRangeAggregate_eq_shiftedCompanionFiberSum
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) :
    MainTheorem.StaticDecomposition.termOne_D1_staticLiveThirdRoleRangeAggregate data B F =
      ∑ x : termOneD1FirstPairIndex data V,
        termOneD1FirstPairCoeff data B F x *
          ∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
            fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
              fourierCoeff B (theorem213ZoomLevelTable F idx) T4 *
                (if dualFrequencyAction
                      (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 2)
                      (fun k => T2 k + T4 k) =
                    termOneD1FirstPairRowZeroSplitShift data x then
                  (1 : ℝ) else 0) := by
  calc
    MainTheorem.StaticDecomposition.termOne_D1_staticLiveThirdRoleRangeAggregate data B F =
        ∑ x : termOneD1FirstPairIndex data V,
          ∑ y : termOneD1CompanionPairIndex idx V,
            termOneD1FirstPairCoeff data B F x *
              termOneD1CompanionPairCoeff B F y *
                termOneD1ThirdRoleRangePairIndicator data x y :=
          MainTheorem.SignedSquare.termOne_D1_staticLiveThirdRoleRangeAggregate_eq_rowPairRangeSum
            data B F
    _ =
      ∑ x : termOneD1FirstPairIndex data V,
        termOneD1FirstPairCoeff data B F x *
          ∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
            fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
              fourierCoeff B (theorem213ZoomLevelTable F idx) T4 *
                (if dualFrequencyAction
                      (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 2)
                      (fun k => T2 k + T4 k) =
                    termOneD1FirstPairRowZeroSplitShift data x then
                  (1 : ℝ) else 0) :=
        MainTheorem.SignedSquare.termOne_D1_rowPairRangeSum_eq_shiftedCompanionFiberSum
          data hb B F


end Grassmann.Pseudorandom
