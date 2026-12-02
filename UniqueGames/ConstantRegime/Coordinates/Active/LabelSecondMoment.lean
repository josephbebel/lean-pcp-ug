import UniqueGames.ConstantRegime.Coordinates.GaussianResamplingReduction
import Gaussian.Hypercontractivity.LinearFunctional

/-!
# UniqueGames.ConstantRegime.Coordinates.Active.LabelSecondMoment

Second-moment identities for the old paper active Gaussian label block.

This file isolates the purely one-coordinate Gaussian calculation on the active label block:
for fixed inactive Gaussian coordinates, the old paper active block is a linear form in
`ya : LongCodePaperGaussianLabel q → ℝ`, and its squared Gaussian mean is the sum of the
squared active label coefficients.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators
open MeasureTheory ProbabilityTheory Gaussian Gaussian

noncomputable section

theorem gaussianMean_sq_labelLinear_eq_sum_sq
    {q : ℕ} [NeZero q]
    (c : LongCodePaperGaussianLabel q → ℝ) :
    (∫ ya : LongCodePaperGaussianLabel q → ℝ,
      (∑ a : LongCodePaperGaussianLabel q, c a * ya a) ^ (2 : ℕ)
      ∂(Measure.pi (fun _ : LongCodePaperGaussianLabel q => gaussianReal 0 1)))
      =
    ∑ a : LongCodePaperGaussianLabel q, (c a) ^ (2 : ℕ) := by
  let n := Fintype.card (LongCodePaperGaussianLabel q)
  let e : LongCodePaperGaussianLabel q ≃ Fin n :=
    Fintype.equivFin (LongCodePaperGaussianLabel q)
  let a : Fin n → ℝ := fun i => c (e.symm i)
  calc
    (∫ ya : LongCodePaperGaussianLabel q → ℝ,
      (∑ b : LongCodePaperGaussianLabel q, c b * ya b) ^ (2 : ℕ)
      ∂(Measure.pi (fun _ : LongCodePaperGaussianLabel q => gaussianReal 0 1)))
      =
    ∫ ya : LongCodePaperGaussianLabel q → ℝ,
      (∑ i : Fin n, a i * ya (e.symm i)) ^ (2 : ℕ)
      ∂(Measure.pi (fun _ : LongCodePaperGaussianLabel q => gaussianReal 0 1)) := by
      refine integral_congr_ae ?_
      filter_upwards with ya
      congr 1
      exact Fintype.sum_equiv e
        (fun b : LongCodePaperGaussianLabel q => c b * ya b)
        (fun i : Fin n => a i * ya (e.symm i))
        (by
          intro b
          simp [a, e])
    _ =
    Gaussian.gaussianMean n (fun y => (∑ i : Fin n, a i * y i) ^ (2 : ℕ)) := by
      unfold Gaussian.gaussianMean
      exact integral_gaussianPi_comp_equiv
        (e := e)
        (F := fun y : Fin n → ℝ => (∑ i : Fin n, a i * y i) ^ (2 : ℕ))
    _ =
    ∑ i : Fin n, (a i) ^ (2 : ℕ) := by
      simpa [Gaussian.linearFunctional] using gaussianMean_sq_linearFunctional (n := n) a
    _ =
    ∑ b : LongCodePaperGaussianLabel q, (c b) ^ (2 : ℕ) := by
      exact (Fintype.sum_equiv e
        (fun b : LongCodePaperGaussianLabel q => (c b) ^ (2 : ℕ))
        (fun i : Fin n => (a i) ^ (2 : ℕ))
        (by
          intro b
          simp [a, e])).symm

theorem longCodePaperCoordinateGaussianBlock_splitAssemble_eq_labelLinear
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

theorem gaussianMean_sq_longCodePaperCoordinateGaussianBlock_splitAssemble_eq_sum_sq_labelCoeff
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (yr : longCodePaperGaussianInactiveIndex q R k → ℝ) :
    (∫ ya : LongCodePaperGaussianLabel q → ℝ,
      (longCodePaperCoordinateGaussianBlock (q := q) (R := R) γ d k h x
        (longCodePaperGaussianSplitAssemble (q := q) (R := R) k ya yr)) ^ (2 : ℕ)
      ∂(Measure.pi (fun _ : LongCodePaperGaussianLabel q => gaussianReal 0 1)))
      =
    ∑ a : LongCodePaperGaussianLabel q,
      (longCodePaperCoordinateGaussianLabelCoeff (q := q) (R := R) γ d k h a x
        (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr)) ^ (2 : ℕ) := by
  rw [show
      (fun ya : LongCodePaperGaussianLabel q → ℝ =>
        (longCodePaperCoordinateGaussianBlock (q := q) (R := R) γ d k h x
          (longCodePaperGaussianSplitAssemble (q := q) (R := R) k ya yr)) ^ (2 : ℕ))
        =
      (fun ya : LongCodePaperGaussianLabel q → ℝ =>
        (∑ a : LongCodePaperGaussianLabel q,
          longCodePaperCoordinateGaussianLabelCoeff (q := q) (R := R) γ d k h a x
            (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr) *
            ya a) ^ (2 : ℕ)) by
      funext ya
      rw [longCodePaperCoordinateGaussianBlock_splitAssemble_eq_labelLinear
        (q := q) (R := R) γ d k h x ya yr]]
  exact gaussianMean_sq_labelLinear_eq_sum_sq
    (q := q)
    (fun a =>
      longCodePaperCoordinateGaussianLabelCoeff (q := q) (R := R) γ d k h a x
        (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr))

end

end UniqueGames.ConstantRegime
