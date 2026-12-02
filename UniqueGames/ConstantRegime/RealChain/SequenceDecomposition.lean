import UniqueGames.LongCodeMOO.RealChain.SplitModel
import UniqueGames.LongCodeMOO.RealChain.Increment
import UniqueGames.LongCodeMOO.RealChain.Ensemble.LocalHypercontractive

/-!
# UniqueGames.ConstantRegime.RealChain.SequenceDecomposition

Outer-state packaging for the corrected real-basis replacement chain.

For a fixed chain coordinate `k`, the stage-`k` and stage-`k+1` chain polynomials depend on:

* a discrete point `x`;
* the inactive Gaussian coordinates `yr`;
* one active coordinate, either discrete (`a`) or Gaussian (`ya`).

This file packages the inactive data into a reusable object and proves the exact affine
decomposition needed for the paper's join / tensorization induction:

* stage `k` is a one-coordinate discrete affine combination;
* stage `k + 1` is the matching one-coordinate Gaussian affine combination.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

/-- The outer state for the stage-`k` replacement step: the full discrete point together with the
inactive Gaussian coordinates. The active Gaussian coordinate is inserted separately. -/
structure LongCodePaperRealChainOuterState
    (q R : ℕ) [NeZero q] (k : Fin R) where
  x : LongCodePoint q R
  yr : longCodePaperRealInactiveIndex q R k → ℝ

namespace LongCodePaperRealChainOuterState

theorem longCodePaperRealSplitAssemble_apply_inactive
    {q R : ℕ} [NeZero q] (k : Fin R)
    (ya : LongCodePaperRealCoord q → ℝ)
    (yr : longCodePaperRealInactiveIndex q R k → ℝ)
    {j : Fin R} (hjk : j ≠ k)
    (u : LongCodePaperRealCoord q) :
    longCodePaperRealSplitAssemble (q := q) (R := R) k ya yr
      ((longCodePaperRealGaussianEquiv q R) (j, u))
      =
    yr ⟨(j, u), hjk⟩ := by
  unfold longCodePaperRealSplitAssemble longCodePaperRealSplitAssembleIndex
  simp [hjk]

/-- Reassemble the full Gaussian vector using zero on the active coordinate. -/
def inactiveGaussian
    {q R : ℕ} [NeZero q] {k : Fin R}
    (s : LongCodePaperRealChainOuterState q R k) :
    Fin (longCodePaperRealGaussianDim q R) → ℝ :=
  longCodePaperRealSplitAssemble (q := q) (R := R) k (fun _ => 0) s.yr

/-- Reassemble the full Gaussian vector from inactive coordinates `yr` and active coordinates
`ya`. -/
def extendActive
    {q R : ℕ} [NeZero q] {k : Fin R}
    (s : LongCodePaperRealChainOuterState q R k)
    (ya : LongCodePaperRealCoord q → ℝ) :
    Fin (longCodePaperRealGaussianDim q R) → ℝ :=
  longCodePaperRealSplitAssemble (q := q) (R := R) k ya s.yr

/-- Common affine base term for the stage-`k` local decomposition. -/
def base
    {q R : ℕ} [NeZero q] {k : Fin R}
    (s : LongCodePaperRealChainOuterState q R k)
    (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R) : ℝ :=
  longCodePaperRealChainBase (q := q) (R := R) γ d k h s.x s.inactiveGaussian

/-- Common real-basis coefficient family for the stage-`k` local decomposition. -/
def coeff
    {q R : ℕ} [NeZero q] {k : Fin R}
    (s : LongCodePaperRealChainOuterState q R k)
    (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R) :
    LongCodePaperRealCoord q → ℝ :=
  longCodePaperRealChainCoordCoeff (q := q) (R := R) γ d k h s.x s.inactiveGaussian

/-- The stage-`k` discrete affine local polynomial attached to an outer state. -/
def discreteAffine
    {q R : ℕ} [NeZero q] {k : Fin R}
    (s : LongCodePaperRealChainOuterState q R k)
    (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R) :
    LongCodeValue q → ℝ :=
  longCodePaperRealCoordAffineCombo (q := q) (s.base γ d h) (s.coeff γ d h)

/-- The stage-`k + 1` Gaussian affine local polynomial attached to an outer state. -/
def gaussianAffine
    {q R : ℕ} [NeZero q] {k : Fin R}
    (s : LongCodePaperRealChainOuterState q R k)
    (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R) :
    (LongCodePaperRealCoord q → ℝ) → ℝ :=
  fun ya =>
    longCodePaperRealGaussianAffineCombo (q := q) (s.base γ d h) (s.coeff γ d h)
      (longCodePaperRealActiveVec (q := q) ya)

@[simp] theorem extendActive_zero_eq_inactiveGaussian
    {q R : ℕ} [NeZero q] {k : Fin R}
    (s : LongCodePaperRealChainOuterState q R k) :
    s.extendActive (fun _ => 0) = s.inactiveGaussian := by
  rfl

theorem base_eq_extendActive
    {q R : ℕ} [NeZero q] {k : Fin R}
    (s : LongCodePaperRealChainOuterState q R k)
    (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    (ya : LongCodePaperRealCoord q → ℝ) :
    longCodePaperRealChainBase (q := q) (R := R) γ d k h s.x (s.extendActive ya)
      =
    s.base γ d h := by
  simpa [base, inactiveGaussian, extendActive] using
    longCodePaperRealChainBase_splitAssemble_eq_zeroActive
      (q := q) (R := R) γ d k h s.x ya s.yr

theorem coeff_eq_extendActive
    {q R : ℕ} [NeZero q] {k : Fin R}
    (s : LongCodePaperRealChainOuterState q R k)
    (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    (ya : LongCodePaperRealCoord q → ℝ)
    (u : LongCodePaperRealCoord q) :
    longCodePaperRealChainCoordCoeff (q := q) (R := R) γ d k h s.x (s.extendActive ya) u
      =
    s.coeff γ d h u := by
  simpa [coeff, inactiveGaussian, extendActive] using
    longCodePaperRealChainCoordCoeff_splitAssemble_eq_zeroActive
      (q := q) (R := R) γ d k h s.x ya s.yr u

theorem discreteBlock_update_eq_affine_linear
    {q R : ℕ} [NeZero q] {k : Fin R}
    (s : LongCodePaperRealChainOuterState q R k)
    (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    (ya : LongCodePaperRealCoord q → ℝ)
    (a : LongCodeValue q) :
    longCodePaperRealChainDiscreteBlock (q := q) (R := R) γ d k h
      (Function.update s.x k a) (s.extendActive ya)
      =
    longCodePaperRealCoordLinearCombo (q := q) (s.coeff γ d h) a := by
  rw [longCodePaperRealChainDiscreteBlock_update_eq_sum_realCoords
    (q := q) (R := R) γ d k h s.x (s.extendActive ya) a]
  unfold longCodePaperRealCoordLinearCombo
  simp_rw [coeff_eq_extendActive]

theorem poly_eq_discreteAffine
    {q R : ℕ} [NeZero q] {k : Fin R}
    (s : LongCodePaperRealChainOuterState q R k)
    (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    (ya : LongCodePaperRealCoord q → ℝ)
    (a : LongCodeValue q) :
    longCodePaperRealChainPoly (q := q) (R := R) γ d h k.1
      (Function.update s.x k a) (s.extendActive ya)
      =
    s.discreteAffine γ d h a := by
  rw [longCodePaperRealChainPoly_eq_base_add_discreteBlock
    (q := q) (R := R) γ d h k (Function.update s.x k a) (s.extendActive ya)]
  rw [longCodePaperRealChainBase_update_discrete_active
    (q := q) (R := R) γ d k h s.x a (s.extendActive ya)]
  rw [base_eq_extendActive]
  rw [discreteBlock_update_eq_affine_linear]
  unfold discreteAffine longCodePaperRealCoordAffineCombo
  rfl

theorem gaussianBlock_eq_affine_linear
    {q R : ℕ} [NeZero q] {k : Fin R}
    (s : LongCodePaperRealChainOuterState q R k)
    (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    (ya : LongCodePaperRealCoord q → ℝ) :
    longCodePaperRealChainGaussianBlock (q := q) (R := R) γ d k h s.x (s.extendActive ya)
      =
    longCodePaperRealGaussianLinearCombo (q := q) (s.coeff γ d h)
      (longCodePaperRealActiveVec (q := q) ya) := by
  rw [longCodePaperRealChainGaussianBlock_eq_realGaussianBlock
    (q := q) (R := R) γ d k h s.x (s.extendActive ya)]
  rw [show longCodePaperRealActiveSlice (q := q) (R := R) k (s.extendActive ya)
      =
    longCodePaperRealActiveVec (q := q) ya by
      simpa [extendActive] using
        longCodePaperRealActiveSlice_splitAssemble (q := q) (R := R) k ya s.yr]
  unfold longCodePaperRealGaussianBlock longCodePaperRealGaussianLinearCombo
  refine Finset.sum_congr rfl ?_
  intro u hu
  rw [coeff_eq_extendActive]
  change
    s.coeff γ d h u *
        longCodePaperRealActiveVec (q := q) ya ((longCodePaperRealActiveGaussianEquiv q) u)
      =
    s.coeff γ d h u *
        longCodePaperRealActiveVec (q := q) ya ((longCodePaperRealActiveGaussianEquiv q) u)
  rfl

theorem poly_succ_eq_gaussianAffine
    {q R : ℕ} [NeZero q] {k : Fin R}
    (s : LongCodePaperRealChainOuterState q R k)
    (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    (ya : LongCodePaperRealCoord q → ℝ) :
    longCodePaperRealChainPoly (q := q) (R := R) γ d h (k.1 + 1) s.x (s.extendActive ya)
      =
    s.gaussianAffine γ d h ya := by
  rw [longCodePaperRealChainPoly_succ_eq_base_add_gaussianBlock
    (q := q) (R := R) γ d h k s.x (s.extendActive ya)]
  rw [base_eq_extendActive]
  rw [gaussianBlock_eq_affine_linear]
  unfold gaussianAffine longCodePaperRealGaussianAffineCombo
  rfl

end LongCodePaperRealChainOuterState

end

end UniqueGames.ConstantRegime
