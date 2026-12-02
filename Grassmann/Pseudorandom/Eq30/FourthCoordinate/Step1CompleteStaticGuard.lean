import Grassmann.Pseudorandom.Eq30.Diagonal.SourceKernel
import Grassmann.Pseudorandom.Eq30.SourceConstraint
import Grassmann.Pseudorandom.Eq30.Diagonal.Step1SignedPaperReindex

/-!
# Complete-frequency Step-1 static guard

TR18-006 equations (29)--(30) apply Step 1 while the complete four-row
frequency and both intersection-frequency backgrounds are still present.  The
first result below is the exact guard covariance needed by that joint
background/role/`FourthStatic` reindex: once the equation-(29) live sum is
zero, the transformed and untransformed static zero guards are equivalent.

The proof transports the sum of all four complete paper-row frequencies by
one invertible dual action.  It does not project the fourth row to `K4`, fold
the `FourthStatic` fiber, or take an absolute value.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

universe v

/-- Under the equation-(29) live-zero constraint, Step 1 preserves the
complete static zero-frequency guard.  This is the static-character
orthogonality input for the kernel-refined signed aggregate reindex. -/
theorem MainTheorem.Eq30.step1PaperSourceStaticSum_eq_zero_iff_of_liveSum_eq_zero
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (fourth third second first : Fin idx.1 → V)
    (hLive : MainTheorem.Eq30.paperSourceLiveSum data rows
      fourth third second first = 0) :
    MainTheorem.Eq30.paperSourceStaticSum data
        (MainTheorem.Eq30.step1PaperRows data rows)
        fourth third second first = 0 ↔
      MainTheorem.Eq30.paperSourceStaticSum data rows
        fourth third second first = 0 := by
  let sourceSum :=
    dualFrequencyAction
          (MainTheorem.Boundary.commonAmbientCoeffMap rows 3) fourth +
        dualFrequencyAction
          (MainTheorem.Boundary.commonAmbientCoeffMap rows 2) third +
      dualFrequencyAction
        (MainTheorem.Boundary.commonAmbientCoeffMap rows 1) second +
    dualFrequencyAction
      (MainTheorem.Boundary.commonAmbientCoeffMap rows 0) first
  let step1Rows := MainTheorem.Eq30.step1PaperRows data rows
  let step1SourceSum :=
    dualFrequencyAction
          (MainTheorem.Boundary.commonAmbientCoeffMap step1Rows 3) fourth +
        dualFrequencyAction
          (MainTheorem.Boundary.commonAmbientCoeffMap step1Rows 2) third +
      dualFrequencyAction
        (MainTheorem.Boundary.commonAmbientCoeffMap step1Rows 1) second +
    dualFrequencyAction
      (MainTheorem.Boundary.commonAmbientCoeffMap step1Rows 0) first
  have hrow (s : Fin 4) (frequency : Fin idx.1 → V) :
      dualFrequencyAction
          (MainTheorem.Boundary.commonAmbientCoeffMap step1Rows s) frequency =
        dualFrequencyAction data.step1PaperCoordinateEquiv.toLinearMap
          (dualFrequencyAction
            (MainTheorem.Boundary.commonAmbientCoeffMap rows s) frequency) := by
    unfold step1Rows MainTheorem.Boundary.commonAmbientCoeffMap
      MainTheorem.Eq30.step1PaperRows
    rw [FullRowRankMap.coe_codomainLinEquivAction]
    rw [← dualFrequencyAction_comp]
  have hsum : step1SourceSum =
      dualFrequencyAction data.step1PaperCoordinateEquiv.toLinearMap
        sourceSum := by
    unfold step1SourceSum sourceSum
    rw [hrow 3 fourth, hrow 2 third, hrow 1 second, hrow 0 first]
    rw [dualFrequencyAction_add_four]
  have hdualZero (frequency : Fin data.paperDimension → V) :
      dualFrequencyAction data.step1PaperCoordinateEquiv.toLinearMap
          frequency = 0 ↔
        frequency = 0 := by
    exact dualFrequencyAction_linearEquiv_eq_zero_iff
      data.step1PaperCoordinateEquiv frequency
  have hsumZero : step1SourceSum = 0 ↔ sourceSum = 0 := by
    rw [hsum]
    exact hdualZero sourceSum
  have hsplit
      (currentRows :
        Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension)) :
      (dualFrequencyAction
              (MainTheorem.Boundary.commonAmbientCoeffMap currentRows 3)
              fourth +
            dualFrequencyAction
              (MainTheorem.Boundary.commonAmbientCoeffMap currentRows 2)
              third +
          dualFrequencyAction
            (MainTheorem.Boundary.commonAmbientCoeffMap currentRows 1)
            second +
        dualFrequencyAction
          (MainTheorem.Boundary.commonAmbientCoeffMap currentRows 0) first =
          0) ↔
        MainTheorem.Eq30.paperSourceStaticSum data currentRows
              fourth third second first = 0 ∧
          MainTheorem.Eq30.paperSourceLiveSum data currentRows
              fourth third second first = 0 := by
    unfold MainTheorem.Eq30.paperSourceStaticSum
      MainTheorem.Eq30.paperSourceLiveSum
    constructor
    · intro hzero
      constructor
      · funext static
        exact congrFun hzero (data.paperSplit.symm (Sum.inl static))
      · funext live
        exact congrFun hzero (data.paperSplit.symm (Sum.inr live))
    · rintro ⟨hstatic, hlive⟩
      funext coordinate
      rcases hcoordinate : data.paperSplit coordinate with static | live
      · have : coordinate = data.paperSplit.symm (Sum.inl static) := by
          calc
            coordinate = data.paperSplit.symm (data.paperSplit coordinate) :=
              (data.paperSplit.symm_apply_apply coordinate).symm
            _ = data.paperSplit.symm (Sum.inl static) := congrArg _ hcoordinate
        rw [this]
        exact congrFun hstatic static
      · have : coordinate = data.paperSplit.symm (Sum.inr live) := by
          calc
            coordinate = data.paperSplit.symm (data.paperSplit coordinate) :=
              (data.paperSplit.symm_apply_apply coordinate).symm
            _ = data.paperSplit.symm (Sum.inr live) := congrArg _ hcoordinate
        rw [this]
        exact congrFun hlive live
  have hstepLive :
      MainTheorem.Eq30.paperSourceLiveSum data step1Rows
          fourth third second first = 0 := by
    unfold MainTheorem.Eq30.paperSourceLiveSum
      MainTheorem.Eq30.paperRowSourceLiveFrequency step1Rows
    rw [MainTheorem.Eq30.paperLiveMap_step1PaperRows data rows 3,
      MainTheorem.Eq30.paperLiveMap_step1PaperRows data rows 2,
      MainTheorem.Eq30.paperLiveMap_step1PaperRows data rows 1,
      MainTheorem.Eq30.paperLiveMap_step1PaperRows data rows 0]
    exact hLive
  constructor
  · intro hstatic
    have hstepFull : step1SourceSum = 0 := by
      apply (hsplit step1Rows).mpr
      exact ⟨hstatic, hstepLive⟩
    have hsourceFull : sourceSum = 0 := hsumZero.mp hstepFull
    exact ((hsplit rows).mp hsourceFull).1
  · intro hstatic
    have hsourceFull : sourceSum = 0 := by
      apply (hsplit rows).mpr
      exact ⟨hstatic, hLive⟩
    have hstepFull : step1SourceSum = 0 := hsumZero.mpr hsourceFull
    exact ((hsplit step1Rows).mp hstepFull).1

end Grassmann.Pseudorandom
