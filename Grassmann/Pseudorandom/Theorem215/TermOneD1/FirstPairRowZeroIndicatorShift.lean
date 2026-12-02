import Grassmann.Pseudorandom.Theorem215.Reindexing.StaticTailSourceSupportBound
import Grassmann.Pseudorandom.Basis26.Migrated.SecondThirdCoeff

/-!
# Pair indicators and the row-0 shift for the D1 case of Term₁

Definitions for the proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann
graph have near-perfect expansion* (ECCC TR18-006), D1 case of Term₁ (the `termOneD1…`
declarations). Term₁ of the Cauchy–Schwarz bound (30) pairs `λ₁` (matrix `M₁`) with `λ₃`
(`M₃`); with 0-based Lean indices the pair is `(0,2)`, and "row 0" is the coefficient map of
`M₁`. For a first/third pair `x = (T₁, T₃)` of frequencies, each given by its rank layout
(`termOneRankLayoutFrequency`), and a companion pair `y = (T₂, T₄)`, the file defines

* `termOneD1ThirdRoleRangePairIndicator x y`: the static `(0,2)` constraint, the existence of an
  M₃ third-role witness, and the M₁/M₃ live equation;
* `termOneD1StaticLivePairIndicator x y`: the static `(0,2)` constraint and the live equation;
* the shift `termOneD1FirstPairRowZeroSplitShift x` on the common ambient coordinates, with its
  static and live components.

*Static* and *live* are the two coordinate blocks `CleanKAmbientStaticIndex` (held fixed in §7)
and `CleanKVariableIndex` (the variables of the `K_s` expansions), separated by
`termOneReprSplit`. The one theorem shows that the static component of the shift vanishes
exactly when the static `(0,2)` constraint holds with zero companion frequencies.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm

universe v

open Boolean
/--
The `0/1` indicator on first/third pairs `x = (T₁, T₃)` and companion pairs `y = (T₂, T₄)` of
the conjunction of three constraints: the static `(0,2)` constraint
`termOneD1FirstCompanionPairStatic`; the existence of shared and frequency roles for the third
map whose live frequencies (`termOneThirdLiveFreqOfRoles`) agree with the M₃ live readout of
`T₂ + T₄` on the `P` and `Q` targets of every `K₃` index; and the live equation
`M₁(T₁ + T₃) = M₃(T₂ + T₄)` on the live coordinates.
-/
noncomputable def termOneD1ThirdRoleRangePairIndicator
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (x : termOneD1FirstPairIndex data V) (y : termOneD1CompanionPairIndex idx V) :
    ℝ := by
  classical
  let T1 : Fin idx.1 → V := termOneD1LayoutFrequency data x.1
  let T3 : Fin idx.1 → V := termOneD1LayoutFrequency data x.2
  exact
    (if termOneD1FirstCompanionPairStatic data x y then (1 : ℝ) else 0) *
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
              termOneThirdLiveFreqOfRoles data shared3 x.1.2.2 freq3
                  (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
                    (phi6 := data.HN.carriers.phi6) k) =
                dualFrequencyAction data.m3LiveCoeffMap (fun r => y.1 r + y.2 r)
                  (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
                    (phi6 := data.HN.carriers.phi6) k)) ∧
            (∀ k :
              Eq29.ClearedK3Index data.HN.carriers.sigma1
                data.HN.carriers.sigma2 data.HN.carriers.sigma3
                data.HN.carriers.sigma4 data.HN.carriers.psi7a
                data.HN.carriers.d0Right data.HN.carriers.delta1,
              termOneThirdLiveFreqOfRoles data shared3 x.1.2.2 freq3
                  (eq29ClearedK3TargetQ (phi5 := data.HN.carriers.phi5)
                    (phi6 := data.HN.carriers.phi6) k) =
                dualFrequencyAction data.m3LiveCoeffMap (fun r => y.1 r + y.2 r)
                  (eq29ClearedK3TargetQ (phi5 := data.HN.carriers.phi5)
                    (phi6 := data.HN.carriers.phi6) k)) then
          (1 : ℝ) else 0) *
        (if dualFrequencyAction data.m1LiveCoeffMap (fun k => T1 k + T3 k) =
            dualFrequencyAction data.m3LiveCoeffMap (fun k => y.1 k + y.2 k) then
          (1 : ℝ) else 0))

open Boolean
/--
The `0/1` indicator on first/third pairs `x` and companion pairs `y` of the static `(0,2)`
constraint together with the live equation `M₁(T₁ + T₃) = M₃(T₂ + T₄)`. When
`data.form18Basis = data.migratedForm18Basis` it equals `termOneD1ThirdRoleRangePairIndicator`
(`termOneD1ThirdRoleRangePairIndicator_eq_static_live`).
-/
noncomputable def termOneD1StaticLivePairIndicator
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (x : termOneD1FirstPairIndex data V) (y : termOneD1CompanionPairIndex idx V) :
    ℝ := by
  classical
  exact
    (if termOneD1FirstCompanionPairStatic data x y then (1 : ℝ) else 0) *
      (if dualFrequencyAction data.m1LiveCoeffMap
            (fun k => termOneD1LayoutFrequency data x.1 k +
              termOneD1LayoutFrequency data x.2 k) =
          dualFrequencyAction data.m3LiveCoeffMap (fun k => y.1 k + y.2 k) then
        (1 : ℝ) else 0)

open Boolean
/--
The row-0 shift of a Term₁ D1 first/third pair `x = (T₁, T₃)`, a frequency on the common
ambient coordinates: on a static coordinate it is the dual action of `reprCoeffMapFun 0` on
`T₁ + T₃`, and on a live coordinate the dual action of the M₁ live coefficient map
`m1LiveCoeffMap` on `T₁ + T₃`. The companion fiber of the row-2 Parseval bound is taken at this
frequency.
-/
def termOneD1FirstPairRowZeroSplitShift
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (x : termOneD1FirstPairIndex data V) :
    Fin (Fintype.card data.form18BasisIndex) → V :=
  fun j =>
    Sum.elim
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
      (termOneReprSplit data j)

open Boolean
/-- The static component of `termOneD1FirstPairRowZeroSplitShift`: on each static coordinate,
the dual action of `reprCoeffMapFun 0` on `T₁ + T₃`. -/
def termOneD1FirstPairRowZeroStaticShift
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (x : termOneD1FirstPairIndex data V) :
    CleanKAmbientStaticIndex data.HN.carriers.g data.HN.carriers.rRows
      data.HN.carriers.v data.HN.carriers.deltaTail data.HN.carriers.omega1
      data.HN.carriers.omega2 data.HN.carriers.gamma data.HN.carriers.gammaBar
      data.HN.carriers.w data.HN.carriers.psi7b → V :=
  fun static =>
    dualFrequencyAction
      (data.reprCoeffMapFun 0 :
        (Fin idx.1 → F2) →ₗ[F2] (data.form18BasisIndex → F2))
      (fun k => termOneD1LayoutFrequency data x.1 k +
        termOneD1LayoutFrequency data x.2 k)
      (data.blockSplitEquiv.symm (Sum.inl static))

open Boolean
/-- The live component of `termOneD1FirstPairRowZeroSplitShift`: the dual action of the M₁ live
coefficient map `m1LiveCoeffMap` on `T₁ + T₃`. -/
def termOneD1FirstPairRowZeroLiveShift
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (x : termOneD1FirstPairIndex data V) :
    CleanKVariableIndex data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.phi5
      data.HN.carriers.phi6 data.HN.carriers.psi7a data.HN.carriers.d0Right
      data.HN.carriers.delta1 → V :=
  fun live =>
    dualFrequencyAction data.m1LiveCoeffMap
      (fun k => termOneD1LayoutFrequency data x.1 k +
        termOneD1LayoutFrequency data x.2 k) live

open Boolean
/--
The static component of the row-0 shift `termOneD1FirstPairRowZeroStaticShift x` is zero exactly
when the static `(0,2)` constraint `sourceFourFreqSplitPairEqStatic data 0 2` holds for
`((T₁, 0), (T₃, 0))`, i.e. with both companion frequencies zero.
-/
theorem termOneD1FirstPairRowZeroStaticShift_zeroIndicator_eq_splitPairStatic
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (x : termOneD1FirstPairIndex data V) :
    (if termOneD1FirstPairRowZeroStaticShift data x = fun _ => (0 : V) then
        (1 : ℝ) else 0) =
      (if MainTheorem.FourierBounds.sourceFourFreqSplitPairEqStatic data 0 2
          (((termOneD1LayoutFrequency data x.1, fun _ => (0 : V)),
            (termOneD1LayoutFrequency data x.2, fun _ => (0 : V))) :
            MainTheorem.FourierBounds.SourceFourFreq idx.1 V) then
        (1 : ℝ) else 0) := by
  classical
  rcases x with
    ⟨⟨⟨pref1, Qt1⟩, ⟨shared1, left1⟩⟩,
      ⟨⟨pref2, Qt2⟩, ⟨shared2, left2⟩⟩⟩
  let T1 : Fin idx.1 → V := termOneRankLayoutFrequency data pref1 Qt1 shared1 left1
  let T3 : Fin idx.1 → V := termOneRankLayoutFrequency data pref2 Qt2 shared2 left2
  let q : MainTheorem.FourierBounds.SourceFourFreq idx.1 V :=
    ((T1, fun _ => (0 : V)), (T3, fun _ => (0 : V)))
  let xPack : termOneD1FirstPairIndex data V :=
    (((pref1, Qt1), (shared1, left1)), ((pref2, Qt2), (shared2, left2)))
  have hiff :
      (termOneD1FirstPairRowZeroStaticShift data
          xPack = fun _ => (0 : V)) ↔
        MainTheorem.FourierBounds.sourceFourFreqSplitPairEqStatic data 0 2 q := by
    constructor
    · intro hzero static
      calc
        dualFrequencyAction
            (data.reprCoeffMapFun 0 :
              (Fin idx.1 → F2) →ₗ[F2] (data.form18BasisIndex → F2))
            (fun k => q.1.1 k + q.2.1 k)
            (data.blockSplitEquiv.symm (Sum.inl static))
            =
          termOneD1FirstPairRowZeroStaticShift data
            xPack static := by
            rfl
        _ = 0 := congrFun hzero static
        _ =
          dualFrequencyAction
              (data.reprCoeffMapFun 2 :
                (Fin idx.1 → F2) →ₗ[F2] (data.form18BasisIndex → F2))
              (fun k => q.1.2 k + q.2.2 k)
              (data.blockSplitEquiv.symm (Sum.inl static)) := by
            rw [show (fun k => q.1.2 k + q.2.2 k) = fun _ => (0 : V) by
              funext k
              simp [q]]
            symm
            exact
              congrFun
                (dualFrequencyAction_zeroSource
                  (data.reprCoeffMapFun 2 :
                    (Fin idx.1 → F2) →ₗ[F2] (data.form18BasisIndex → F2)))
                (data.blockSplitEquiv.symm (Sum.inl static))
    · intro hstatic
      funext static
      calc
        termOneD1FirstPairRowZeroStaticShift data
            xPack static
            =
          dualFrequencyAction
              (data.reprCoeffMapFun 0 :
                (Fin idx.1 → F2) →ₗ[F2] (data.form18BasisIndex → F2))
              (fun k => q.1.1 k + q.2.1 k)
              (data.blockSplitEquiv.symm (Sum.inl static)) := by
            rfl
        _ =
          dualFrequencyAction
              (data.reprCoeffMapFun 2 :
                (Fin idx.1 → F2) →ₗ[F2] (data.form18BasisIndex → F2))
              (fun k => q.1.2 k + q.2.2 k)
              (data.blockSplitEquiv.symm (Sum.inl static)) :=
            hstatic static
        _ = 0 := by
            rw [show (fun k => q.1.2 k + q.2.2 k) = fun _ => (0 : V) by
              funext k
              simp [q]]
            exact
              congrFun
                (dualFrequencyAction_zeroSource
                  (data.reprCoeffMapFun 2 :
                    (Fin idx.1 → F2) →ₗ[F2] (data.form18BasisIndex → F2)))
                (data.blockSplitEquiv.symm (Sum.inl static))
  change
    (if termOneD1FirstPairRowZeroStaticShift data xPack = fun _ => (0 : V) then
        (1 : ℝ) else 0) =
      (if MainTheorem.FourierBounds.sourceFourFreqSplitPairEqStatic data 0 2 q then
        (1 : ℝ) else 0)
  by_cases hzero :
      termOneD1FirstPairRowZeroStaticShift data xPack = fun _ => (0 : V)
  · rw [ite_eq_left hzero, ite_eq_left (hiff.mp hzero)]
  · have hstatic :
        ¬ MainTheorem.FourierBounds.sourceFourFreqSplitPairEqStatic data 0 2 q := by
      intro h
      exact hzero (hiff.mpr h)
    rw [ite_eq_right hzero, ite_eq_right hstatic]

end Grassmann.Pseudorandom
