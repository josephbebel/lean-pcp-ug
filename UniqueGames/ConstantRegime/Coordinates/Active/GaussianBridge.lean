import UniqueGames.ConstantRegime.Coordinates.Active.GaussianEval
import UniqueGames.ConstantRegime.Coordinates.Active.GaussianBridgeInterface
import UniqueGames.LongCodeMOO.RealChain.Gaussian.ResamplingReduction
import Gaussian.Linear.FormLaw

/-!
# UniqueGames.ConstantRegime.Coordinates.Active.GaussianBridge

Measurable active-block Gaussian bridge for the paper-coordinate route.

Equality of squared coefficient masses implies equality of Gaussian expectations by the
finite-dimensional Gaussian linear-form law. This file applies that conditional implication
to the active label linear form and the corrected real active Gaussian block, at each fixed
inactive Gaussian slice.

Known false strengthening:
the naive pointwise identity that compares the corrected real block against
`∑ a, (longCodePaperCoordinateGaussianLabelCoeff ...) ^ 2` is too strong in general if one reads
it as a full replacement for the corrected real-basis route.  Those label coefficients keep only
the real parts of the old complex local coefficients, so they can drop imaginary mass.  The
corrected real-chain route avoids this identification. The squared-mass premise retained here
is refuted for `q > 2` in `UniqueGames.ConstantRegime.Coordinates.Active.SqMassObstruction`.
-/

namespace UniqueGames.ConstantRegime

open MeasureTheory ProbabilityTheory Gaussian
open scoped BigOperators

noncomputable section

/-- Historical pointwise active-block squared-mass premise, refuted for `q > 2` in
`ActiveSqMassObstruction`. -/
def MooUniformQaryPaperCoordinateActiveSqMassLaw
    (q : ℕ) [NeZero q] : Prop :=
  ∀ {R : ℕ} [NeZero R]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (yr : longCodePaperGaussianInactiveIndex q R k → ℝ),
      ∑ a : LongCodePaperGaussianLabel q,
        (longCodePaperCoordinateGaussianLabelCoeff (q := q) (R := R) γ d k h a x
          (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr)) ^ 2
        =
      ∑ u : LongCodePaperRealCoord q,
        (longCodePaperCoordinateDiscreteRealCoeff (q := q) (R := R) γ d k h x
          (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr) u) ^ 2

theorem gaussianMean_comp_affine_labelLinear_eq_realBlock_of_sum_sq_eq
    {q : ℕ} [NeZero q]
    (c : LongCodePaperGaussianLabel q → ℝ)
    (d : LongCodePaperRealCoord q → ℝ)
    (t : ℝ) (Ψ : ℝ → ℝ)
    (hΨ : Measurable Ψ)
    (hvar :
      ∑ a : LongCodePaperGaussianLabel q, (c a) ^ 2
        =
      ∑ u : LongCodePaperRealCoord q, (d u) ^ 2) :
    (∫ ya : LongCodePaperGaussianLabel q → ℝ,
      Ψ (t + ∑ a : LongCodePaperGaussianLabel q, c a * ya a)
      ∂(Measure.pi (fun _ : LongCodePaperGaussianLabel q => gaussianReal 0 1)))
      =
    Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
      (fun y => Ψ (t + longCodePaperRealGaussianBlock (q := q) d y)) := by
  let m := Fintype.card (LongCodePaperGaussianLabel q)
  let eLabel : LongCodePaperGaussianLabel q ≃ Fin m :=
    Fintype.equivFin (LongCodePaperGaussianLabel q)
  let a : Fin m → ℝ := fun i => c (eLabel.symm i)
  let n := longCodePaperRealActiveGaussianDim q
  let b : Fin n → ℝ := fun j => d ((longCodePaperRealActiveGaussianEquiv q).symm j)
  have hleft :
      (∫ ya : LongCodePaperGaussianLabel q → ℝ,
        Ψ (t + ∑ a' : LongCodePaperGaussianLabel q, c a' * ya a')
        ∂(Measure.pi (fun _ : LongCodePaperGaussianLabel q => gaussianReal 0 1)))
        =
      Gaussian.gaussianMean m (fun y => Ψ (t + ∑ i : Fin m, a i * y i)) := by
    calc
      (∫ ya : LongCodePaperGaussianLabel q → ℝ,
        Ψ (t + ∑ a' : LongCodePaperGaussianLabel q, c a' * ya a')
        ∂(Measure.pi (fun _ : LongCodePaperGaussianLabel q => gaussianReal 0 1)))
        =
      (∫ y : Fin m → ℝ,
        Ψ (t + ∑ a' : LongCodePaperGaussianLabel q, c a' * y (eLabel a'))
        ∂(Measure.pi (fun _ : Fin m => gaussianReal 0 1))) := by
          simpa [eLabel] using
            (integral_gaussianPi_comp_equiv
              (e := eLabel)
              (F := fun y : Fin m → ℝ =>
                Ψ (t + ∑ a' : LongCodePaperGaussianLabel q, c a' * y (eLabel a'))))
      _ =
      Gaussian.gaussianMean m (fun y => Ψ (t + ∑ i : Fin m, a i * y i)) := by
          unfold Gaussian.gaussianMean
          refine congrArg (fun r : (Fin m → ℝ) → ℝ => ∫ y : Fin m → ℝ, Ψ (t + r y)
            ∂(Measure.pi (fun _ : Fin m => gaussianReal 0 1))) ?_
          funext y
          symm
          exact Fintype.sum_equiv eLabel.symm
            (fun i : Fin m => a i * y i)
            (fun a' : LongCodePaperGaussianLabel q => c a' * y (eLabel a'))
            (by
              intro i
              simp [a])
  have hright :
      Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
        (fun y => Ψ (t + longCodePaperRealGaussianBlock (q := q) d y))
        =
      Gaussian.gaussianMean n (fun y => Ψ (t + ∑ j : Fin n, b j * y j)) := by
    refine Gaussian.gaussianMean_eq_of_pointwise ?_
    intro y
    apply congrArg Ψ
    congr 1
    exact Fintype.sum_equiv (longCodePaperRealActiveGaussianEquiv q)
      (fun u : LongCodePaperRealCoord q =>
        d u * y ((longCodePaperRealActiveGaussianEquiv q) u))
      (fun j : Fin n => b j * y j)
      (by
        intro u
        simp [b])
  have hvar' : ∑ i : Fin m, (a i) ^ 2 = ∑ j : Fin n, (b j) ^ 2 := by
    calc
      ∑ i : Fin m, (a i) ^ 2
        =
      ∑ a' : LongCodePaperGaussianLabel q, (c a') ^ 2 := by
          exact Fintype.sum_equiv eLabel.symm
            (fun i : Fin m => (a i) ^ 2)
            (fun a' : LongCodePaperGaussianLabel q => (c a') ^ 2)
            (by
              intro i
              simp [a])
      _ =
      ∑ u : LongCodePaperRealCoord q, (d u) ^ 2 := hvar
      _ =
      ∑ j : Fin n, (b j) ^ 2 := by
          exact Fintype.sum_equiv (longCodePaperRealActiveGaussianEquiv q)
            (fun u : LongCodePaperRealCoord q => (d u) ^ 2)
            (fun j : Fin n => (b j) ^ 2)
            (by
              intro u
              simp [b])
  rw [hleft, hright]
  exact gaussianMean_comp_affine_linearForm_eq_of_sum_sq_eq a b t Ψ hΨ hvar'

theorem longCodePaperCoordinateActiveGaussianBridge_measurable_of_sqMassLaw
    {q : ℕ} [NeZero q]
    (hsq : MooUniformQaryPaperCoordinateActiveSqMassLaw q)
    {R : ℕ} [NeZero R]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ)
    (hΨ : Measurable Ψ)
    (x : LongCodePoint q R)
    (yr : longCodePaperGaussianInactiveIndex q R k → ℝ) :
    (∫ ya : LongCodePaperGaussianLabel q → ℝ,
      Ψ (
        longCodePaperCoordinateBase (q := q) (R := R) γ d k h x
          (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr) +
        ∑ a : LongCodePaperGaussianLabel q,
          longCodePaperCoordinateGaussianLabelCoeff (q := q) (R := R) γ d k h a x
            (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr) *
            ya a)
      ∂(Measure.pi (fun _ : LongCodePaperGaussianLabel q => gaussianReal 0 1)))
      =
    Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
      (fun y =>
        Ψ (
          longCodePaperCoordinateBase (q := q) (R := R) γ d k h x
            (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr) +
          longCodePaperRealGaussianBlock (q := q)
            (longCodePaperCoordinateDiscreteRealCoeff (q := q) (R := R) γ d k h x
              (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr)) y)) := by
  exact gaussianMean_comp_affine_labelLinear_eq_realBlock_of_sum_sq_eq
    (q := q)
    (c := fun a =>
      longCodePaperCoordinateGaussianLabelCoeff (q := q) (R := R) γ d k h a x
        (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr))
    (d := longCodePaperCoordinateDiscreteRealCoeff (q := q) (R := R) γ d k h x
      (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr))
    (t := longCodePaperCoordinateBase (q := q) (R := R) γ d k h x
      (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr))
    Ψ hΨ
    (hsq (R := R) γ d k h x yr)

theorem longCodePaperCoordinateActiveGaussianBridge_of_sqMassLaw
    {q : ℕ} [NeZero q]
    (hsq : MooUniformQaryPaperCoordinateActiveSqMassLaw q)
    {R : ℕ} [NeZero R]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ) (M : ℝ)
    (hΨ : MooUniformThirdDerivBound Ψ M)
    (x : LongCodePoint q R)
    (yr : longCodePaperGaussianInactiveIndex q R k → ℝ) :
    (∫ ya : LongCodePaperGaussianLabel q → ℝ,
      Ψ (
        longCodePaperCoordinateBase (q := q) (R := R) γ d k h x
          (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr) +
        ∑ a : LongCodePaperGaussianLabel q,
          longCodePaperCoordinateGaussianLabelCoeff (q := q) (R := R) γ d k h a x
            (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr) *
            ya a)
      ∂(Measure.pi (fun _ : LongCodePaperGaussianLabel q => gaussianReal 0 1)))
      =
    Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
      (fun y =>
        Ψ (
          longCodePaperCoordinateBase (q := q) (R := R) γ d k h x
            (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr) +
          longCodePaperRealGaussianBlock (q := q)
            (longCodePaperCoordinateDiscreteRealCoeff (q := q) (R := R) γ d k h x
              (longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr)) y)) := by
  exact longCodePaperCoordinateActiveGaussianBridge_measurable_of_sqMassLaw
    (q := q) hsq γ d k h Ψ hΨ.1.continuous.measurable x yr

theorem mooUniformQaryPaperCoordinateActiveGaussianBridge_of_sqMassLaw
    {q : ℕ} [NeZero q]
    (hsq : MooUniformQaryPaperCoordinateActiveSqMassLaw q) :
    MooUniformQaryPaperCoordinateActiveGaussianBridge q := by
  unfold MooUniformQaryPaperCoordinateActiveGaussianBridge
  intro R _ γ d k h Ψ hΨ x yr
  exact longCodePaperCoordinateActiveGaussianBridge_measurable_of_sqMassLaw
    (q := q) hsq γ d k h Ψ hΨ x yr

end

end UniqueGames.ConstantRegime
