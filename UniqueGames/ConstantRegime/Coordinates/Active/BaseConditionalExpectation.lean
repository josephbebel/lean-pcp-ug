import UniqueGames.LongCodeMOO.Coordinates.Concrete.Gaussian
import UniqueGames.ConstantRegime.Coordinates.GaussianResamplingReduction

/-!
# UniqueGames.ConstantRegime.Coordinates.Active.BaseConditionalExpectation

Conditional-expectation identities for the paper-coordinate base.

The zero-active paper-coordinate base is the common part recovered by both active averages.
This file proves:

* averaging the discrete active polynomial over the active coordinate recovers the base;
* averaging the Gaussian active polynomial over the active label Gaussian block recovers the same
  zero-active base.

These identities stay inside the paper-coordinate model and do not identify it with the
distinct mixed-prefix Gaussian state.
-/

namespace UniqueGames.ConstantRegime

open MeasureTheory ProbabilityTheory Gaussian
open scoped BigOperators

noncomputable section

theorem longCodePaperCoordinateGaussianBlock_splitAssemble_eq_zeroActiveLabelLinear
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (ya : LongCodePaperGaussianLabel q → ℝ)
    (yr : longCodePaperGaussianInactiveIndex q R k → ℝ) :
    longCodePaperCoordinateGaussianBlock (q := q) (R := R) γ d k h x
      (longCodePaperGaussianSplitAssemble (q := q) (R := R) k ya yr)
      =
    ∑ a : LongCodePaperGaussianLabel q,
      longCodePaperCoordinateGaussianLabelCoeff (q := q) (R := R) γ d k h a x
        (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr) *
        ya a := by
  rw [longCodePaperCoordinateGaussianBlock_eq_sum_labels (q := q) (R := R) γ d k h x]
  refine Finset.sum_congr rfl ?_
  intro a ha
  rw [longCodePaperCoordinateGaussianLabelCoeff_splitAssemble_eq_zeroActive
    (q := q) (R := R) γ d k h a x ya yr]
  rw [longCodePaperGaussianSplitAssemble_apply_active (q := q) (R := R) k ya yr a]

theorem avg_longCodePaperCoordinateDiscretePoly_update_eq_base
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) :
    Probability.avg (fun a : LongCodeValue q =>
      longCodePaperCoordinateDiscretePoly (q := q) (R := R) γ d k h
        (Function.update x k a) z)
      =
    longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z := by
  have hsplit :
      (fun a : LongCodeValue q =>
        longCodePaperCoordinateDiscretePoly (q := q) (R := R) γ d k h
          (Function.update x k a) z)
        =
      (fun a : LongCodeValue q =>
        longCodePaperCoordinateBase (q := q) (R := R) γ d k h
            (Function.update x k a) z +
          longCodePaperCoordinateDiscreteBlock (q := q) (R := R) γ d k h
            (Function.update x k a) z) := by
    funext a
    rw [longCodePaperCoordinateDiscretePoly_eq_base_add_block]
  rw [hsplit, Probability.avg_add]
  have hbase :
      Probability.avg (fun a : LongCodeValue q =>
        longCodePaperCoordinateBase (q := q) (R := R) γ d k h
          (Function.update x k a) z)
        =
      longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z := by
    rw [show
        Probability.avg (fun a : LongCodeValue q =>
          longCodePaperCoordinateBase (q := q) (R := R) γ d k h
            (Function.update x k a) z)
          =
        Probability.avg (fun _ : LongCodeValue q =>
          longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) by
            refine Probability.avg_eq_of_const ?_
            intro a
            exact longCodePaperCoordinateBase_update_discrete_active
              (q := q) (R := R) γ d k h x a z]
    simpa using
      (avg_const (α := LongCodeValue q)
        (c := longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z))
  rw [hbase, avg_longCodePaperCoordinateDiscreteBlock_update_eq_zero]
  ring

lemma integrable_labelLinear
    {q : ℕ} [NeZero q]
    (c : LongCodePaperGaussianLabel q → ℝ) :
    Integrable
      (fun ya : LongCodePaperGaussianLabel q → ℝ =>
        ∑ a : LongCodePaperGaussianLabel q, c a * ya a)
      (Measure.pi (fun _ : LongCodePaperGaussianLabel q => gaussianReal 0 1)) := by
  refine MeasureTheory.integrable_finsetSum Finset.univ ?_
  intro a ha
  simpa [Gaussian.gaussianPi] using
    (MeasureTheory.integrable_comp_eval
      (μ := fun _ : LongCodePaperGaussianLabel q => gaussianReal 0 1)
      (i := a)
      (f := fun t : ℝ => c a * t)
      (_root_.Gaussian.integrable_id_gaussianReal.const_mul (c a)))

theorem gaussianMean_labelLinear_eq_zero
    {q : ℕ} [NeZero q]
    (c : LongCodePaperGaussianLabel q → ℝ) :
    (∫ ya : LongCodePaperGaussianLabel q → ℝ,
      ∑ a : LongCodePaperGaussianLabel q, c a * ya a
      ∂(Measure.pi (fun _ : LongCodePaperGaussianLabel q => gaussianReal 0 1)))
      =
    0 := by
  rw [MeasureTheory.integral_finsetSum]
  · refine Finset.sum_eq_zero ?_
    intro a ha
    have happly :
        ∫ ya : LongCodePaperGaussianLabel q → ℝ, ya a
          ∂(Measure.pi (fun _ : LongCodePaperGaussianLabel q => gaussianReal 0 1))
          =
        0 := by
      let n := Fintype.card (LongCodePaperGaussianLabel q)
      let e : LongCodePaperGaussianLabel q ≃ Fin n :=
        Fintype.equivFin (LongCodePaperGaussianLabel q)
      calc
        ∫ ya : LongCodePaperGaussianLabel q → ℝ, ya a
            ∂(Measure.pi (fun _ : LongCodePaperGaussianLabel q => gaussianReal 0 1))
          =
        ∫ y : Fin n → ℝ, y (e a) ∂Gaussian.gaussianPi n := by
            simpa [Gaussian.gaussianPi, e] using
              (integral_gaussianPi_comp_equiv
                (e := e)
                (F := fun y : Fin n → ℝ => y (e a)))
        _ = 0 := by
              rw [Gaussian.Multilinear.integral_pi_apply_gaussianPi]
    calc
      ∫ ya : LongCodePaperGaussianLabel q → ℝ, c a * ya a
          ∂(Measure.pi (fun _ : LongCodePaperGaussianLabel q => gaussianReal 0 1))
        =
      c a *
        ∫ ya : LongCodePaperGaussianLabel q → ℝ, ya a
          ∂(Measure.pi (fun _ : LongCodePaperGaussianLabel q => gaussianReal 0 1)) := by
            rw [MeasureTheory.integral_const_mul]
      _ = 0 := by
            rw [happly]
            ring
  · intro a ha
    simpa [Gaussian.gaussianPi] using
      (MeasureTheory.integrable_comp_eval
        (μ := fun _ : LongCodePaperGaussianLabel q => gaussianReal 0 1)
        (i := a)
        (f := fun t : ℝ => c a * t)
        (_root_.Gaussian.integrable_id_gaussianReal.const_mul (c a)))

theorem gaussianMean_longCodePaperCoordinateGaussianBlock_splitAssemble_eq_zero
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (yr : longCodePaperGaussianInactiveIndex q R k → ℝ) :
    (∫ ya : LongCodePaperGaussianLabel q → ℝ,
      longCodePaperCoordinateGaussianBlock (q := q) (R := R) γ d k h x
        (longCodePaperGaussianSplitAssemble (q := q) (R := R) k ya yr)
      ∂(Measure.pi (fun _ : LongCodePaperGaussianLabel q => gaussianReal 0 1)))
      =
    0 := by
  rw [show
      (fun ya : LongCodePaperGaussianLabel q → ℝ =>
        longCodePaperCoordinateGaussianBlock (q := q) (R := R) γ d k h x
          (longCodePaperGaussianSplitAssemble (q := q) (R := R) k ya yr))
        =
      (fun ya : LongCodePaperGaussianLabel q → ℝ =>
        ∑ a : LongCodePaperGaussianLabel q,
          longCodePaperCoordinateGaussianLabelCoeff (q := q) (R := R) γ d k h a x
            (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr) *
            ya a) by
      funext ya
      rw [longCodePaperCoordinateGaussianBlock_splitAssemble_eq_zeroActiveLabelLinear
        (q := q) (R := R) γ d k h x ya yr]]
  exact gaussianMean_labelLinear_eq_zero (q := q)
    (fun a =>
      longCodePaperCoordinateGaussianLabelCoeff (q := q) (R := R) γ d k h a x
        (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr))

theorem integral_longCodePaperCoordinateGaussianPoly_splitAssemble_eq_base
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (yr : longCodePaperGaussianInactiveIndex q R k → ℝ) :
    (∫ ya : LongCodePaperGaussianLabel q → ℝ,
      longCodePaperCoordinateGaussianPoly (q := q) (R := R) γ d k h x
        (longCodePaperGaussianSplitAssemble (q := q) (R := R) k ya yr)
      ∂(Measure.pi (fun _ : LongCodePaperGaussianLabel q => gaussianReal 0 1)))
      =
    longCodePaperCoordinateBase (q := q) (R := R) γ d k h x
      (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr) := by
  let B0 :=
    longCodePaperCoordinateBase (q := q) (R := R) γ d k h x
      (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr)
  let c : LongCodePaperGaussianLabel q → ℝ := fun a =>
    longCodePaperCoordinateGaussianLabelCoeff (q := q) (R := R) γ d k h a x
      (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr)
  have hpoly :
      (fun ya : LongCodePaperGaussianLabel q → ℝ =>
        longCodePaperCoordinateGaussianPoly (q := q) (R := R) γ d k h x
          (longCodePaperGaussianSplitAssemble (q := q) (R := R) k ya yr))
        =
      (fun ya : LongCodePaperGaussianLabel q → ℝ =>
        B0 + ∑ a : LongCodePaperGaussianLabel q, c a * ya a) := by
    funext ya
    rw [longCodePaperCoordinateGaussianPoly_eq_base_add_block]
    rw [longCodePaperCoordinateBase_splitAssemble_eq_zeroActive
      (q := q) (R := R) γ d k h x ya yr]
    rw [longCodePaperCoordinateGaussianBlock_splitAssemble_eq_zeroActiveLabelLinear
      (q := q) (R := R) γ d k h x ya yr]
  rw [hpoly]
  have hconst_int :
      Integrable
        (fun _ : LongCodePaperGaussianLabel q → ℝ => B0)
        (Measure.pi (fun _ : LongCodePaperGaussianLabel q => gaussianReal 0 1)) := by
    exact integrable_const B0
  have hlin_int :
      Integrable
        (fun ya : LongCodePaperGaussianLabel q → ℝ =>
          ∑ a : LongCodePaperGaussianLabel q, c a * ya a)
        (Measure.pi (fun _ : LongCodePaperGaussianLabel q => gaussianReal 0 1)) :=
    integrable_labelLinear (q := q) c
  calc
    ∫ ya : LongCodePaperGaussianLabel q → ℝ, B0 + ∑ a : LongCodePaperGaussianLabel q, c a * ya a
        ∂(Measure.pi (fun _ : LongCodePaperGaussianLabel q => gaussianReal 0 1))
      =
    (∫ _ : LongCodePaperGaussianLabel q → ℝ, B0
        ∂(Measure.pi (fun _ : LongCodePaperGaussianLabel q => gaussianReal 0 1))) +
      (∫ ya : LongCodePaperGaussianLabel q → ℝ,
        ∑ a : LongCodePaperGaussianLabel q, c a * ya a
        ∂(Measure.pi (fun _ : LongCodePaperGaussianLabel q => gaussianReal 0 1))) := by
          rw [MeasureTheory.integral_add hconst_int hlin_int]
    _ = B0 + 0 := by
          simp [B0, gaussianMean_labelLinear_eq_zero, c]
    _ = B0 := by ring

end

end UniqueGames.ConstantRegime
