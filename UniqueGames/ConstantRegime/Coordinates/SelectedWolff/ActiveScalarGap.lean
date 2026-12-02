import UniqueGames.ConstantRegime.Coordinates.SelectedWolff.ActiveDiscreteImGap
import UniqueGames.ConstantRegime.RealChain.Gaussian.CenteredCubeLower
import Gaussian.Linear.FormLaw

/-!
# UniqueGames.ConstantRegime.Coordinates.SelectedWolff.ActiveScalarGap

Lower the current affine active-gap blocker to a one-dimensional Gaussian variance gap.

The previous file identified the exact left-hand weighted term as

`|B - 1 / q| * I_disc`.

This file rewrites the right-hand affine cube gap into a scalar Gaussian law depending only on
the two variances:

* `s_label = ∑ a (Re c_a)^2 = V - I_label`,
* `s_disc  = ∑ u d_u^2 = V - I_disc`.

So the remaining blocker is an explicit one-dimensional variance-gap theorem rather than a
high-dimensional label-vs-real Gaussian comparison.
-/

namespace UniqueGames.ConstantRegime

open MeasureTheory ProbabilityTheory Gaussian Gaussian
open scoped BigOperators

noncomputable section

lemma integral_abs_const_add_labelLinear_pow_three_eq_scalar
    {q : ℕ} [NeZero q]
    (c : LongCodePaperGaussianLabel q → ℝ)
    (t : ℝ) :
    (∫ ya : LongCodePaperGaussianLabel q → ℝ,
      |t + ∑ a : LongCodePaperGaussianLabel q, c a * ya a| ^ (3 : ℕ)
      ∂(Measure.pi (fun _ : LongCodePaperGaussianLabel q => gaussianReal 0 1)))
      =
    Gaussian.gaussianMean 1
      (fun y =>
        |t + Real.sqrt (∑ a : LongCodePaperGaussianLabel q, (c a) ^ (2 : ℕ)) * y 0| ^ (3 : ℕ)) := by
  let m := Fintype.card (LongCodePaperGaussianLabel q)
  let eLabel : LongCodePaperGaussianLabel q ≃ Fin m :=
    Fintype.equivFin (LongCodePaperGaussianLabel q)
  let a : Fin m → ℝ := fun i => c (eLabel.symm i)
  let b : Fin 1 → ℝ := fun _ =>
    Real.sqrt (∑ a' : LongCodePaperGaussianLabel q, (c a') ^ (2 : ℕ))
  have hleft :
      (∫ ya : LongCodePaperGaussianLabel q → ℝ,
        |t + ∑ a' : LongCodePaperGaussianLabel q, c a' * ya a'| ^ (3 : ℕ)
        ∂(Measure.pi (fun _ : LongCodePaperGaussianLabel q => gaussianReal 0 1)))
        =
      Gaussian.gaussianMean m (fun y => |t + ∑ i : Fin m, a i * y i| ^ (3 : ℕ)) := by
    calc
      (∫ ya : LongCodePaperGaussianLabel q → ℝ,
        |t + ∑ a' : LongCodePaperGaussianLabel q, c a' * ya a'| ^ (3 : ℕ)
        ∂(Measure.pi (fun _ : LongCodePaperGaussianLabel q => gaussianReal 0 1)))
        =
      (∫ y : Fin m → ℝ,
        |t + ∑ a' : LongCodePaperGaussianLabel q, c a' * y (eLabel a')| ^ (3 : ℕ)
        ∂(Measure.pi (fun _ : Fin m => gaussianReal 0 1))) := by
          simpa [eLabel] using
            (integral_gaussianPi_comp_equiv
              (e := eLabel)
              (F := fun y : Fin m → ℝ =>
                |t + ∑ a' : LongCodePaperGaussianLabel q, c a' * y (eLabel a')| ^ (3 : ℕ)))
      _ =
      Gaussian.gaussianMean m (fun y => |t + ∑ i : Fin m, a i * y i| ^ (3 : ℕ)) := by
          unfold Gaussian.gaussianMean
          refine congrArg
            (fun r : (Fin m → ℝ) → ℝ =>
              ∫ y : Fin m → ℝ, |t + r y| ^ (3 : ℕ)
                ∂(Measure.pi (fun _ : Fin m => gaussianReal 0 1))) ?_
          funext y
          symm
          exact Fintype.sum_equiv eLabel.symm
            (fun i : Fin m => a i * y i)
            (fun a' : LongCodePaperGaussianLabel q => c a' * y (eLabel a'))
            (by
              intro i
              simp [a])
  have hvar :
      ∑ i : Fin m, (a i) ^ (2 : ℕ)
        =
      ∑ j : Fin 1, (b j) ^ (2 : ℕ) := by
    have hsq_nonneg :
        0 ≤ ∑ a' : LongCodePaperGaussianLabel q, (c a') ^ (2 : ℕ) := by
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc
      ∑ i : Fin m, (a i) ^ (2 : ℕ)
        =
      ∑ a' : LongCodePaperGaussianLabel q, (c a') ^ (2 : ℕ) := by
          exact Fintype.sum_equiv eLabel.symm
            (fun i : Fin m => (a i) ^ (2 : ℕ))
            (fun a' : LongCodePaperGaussianLabel q => (c a') ^ (2 : ℕ))
            (by
              intro i
              simp [a])
      _ =
      ∑ j : Fin 1, (b j) ^ (2 : ℕ) := by
          simp [b, Real.sq_sqrt, hsq_nonneg]
  calc
    (∫ ya : LongCodePaperGaussianLabel q → ℝ,
      |t + ∑ a' : LongCodePaperGaussianLabel q, c a' * ya a'| ^ (3 : ℕ)
      ∂(Measure.pi (fun _ : LongCodePaperGaussianLabel q => gaussianReal 0 1)))
        =
      Gaussian.gaussianMean m (fun y => |t + ∑ i : Fin m, a i * y i| ^ (3 : ℕ)) := hleft
    _ =
      Gaussian.gaussianMean 1 (fun y => |t + ∑ j : Fin 1, b j * y j| ^ (3 : ℕ)) := by
        exact gaussianMean_comp_affine_linearForm_eq_of_sum_sq_eq
          a b t (fun s : ℝ => |s| ^ (3 : ℕ))
          (by simpa using (measurable_abs.pow_const (3 : ℕ)))
          hvar
    _ =
      Gaussian.gaussianMean 1
        (fun y =>
          |t + Real.sqrt (∑ a : LongCodePaperGaussianLabel q, (c a) ^ (2 : ℕ)) * y 0| ^ (3 : ℕ)) := by
        refine Gaussian.gaussianMean_eq_of_pointwise ?_
        intro y
        simp [b]

lemma gaussianMean_abs_const_add_longCodePaperRealGaussianBlock_pow_three_eq_scalar
    {q : ℕ} [NeZero q]
    (d : LongCodePaperRealCoord q → ℝ)
    (t : ℝ) :
    Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
      (fun y => |t + longCodePaperRealGaussianBlock (q := q) d y| ^ (3 : ℕ))
      =
    Gaussian.gaussianMean 1
      (fun y =>
        |t + Real.sqrt (∑ u : LongCodePaperRealCoord q, (d u) ^ (2 : ℕ)) * y 0| ^ (3 : ℕ)) := by
  let n := longCodePaperRealActiveGaussianDim q
  let a : Fin n → ℝ := fun j => d ((longCodePaperRealActiveGaussianEquiv q).symm j)
  let b : Fin 1 → ℝ := fun _ =>
    Real.sqrt (∑ u : LongCodePaperRealCoord q, (d u) ^ (2 : ℕ))
  have hleft :
      Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
        (fun y => |t + longCodePaperRealGaussianBlock (q := q) d y| ^ (3 : ℕ))
        =
      Gaussian.gaussianMean n (fun y => |t + ∑ j : Fin n, a j * y j| ^ (3 : ℕ)) := by
    refine Gaussian.gaussianMean_eq_of_pointwise ?_
    intro y
    rw [longCodePaperRealGaussianBlock_eq_linearFunctional_centered (q := q) d y]
    rfl
  have hvar :
      ∑ j : Fin n, (a j) ^ (2 : ℕ)
        =
      ∑ k : Fin 1, (b k) ^ (2 : ℕ) := by
    have hsq_nonneg :
        0 ≤ ∑ u : LongCodePaperRealCoord q, (d u) ^ (2 : ℕ) := by
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc
      ∑ j : Fin n, (a j) ^ (2 : ℕ)
        =
      ∑ u : LongCodePaperRealCoord q, (d u) ^ (2 : ℕ) := by
          exact (Fintype.sum_equiv (longCodePaperRealActiveGaussianEquiv q)
            (fun u : LongCodePaperRealCoord q => (d u) ^ (2 : ℕ))
            (fun j : Fin n => (a j) ^ (2 : ℕ))
            (by
              intro u
              simp [a])).symm
      _ =
      ∑ k : Fin 1, (b k) ^ (2 : ℕ) := by
          simp [b, Real.sq_sqrt, hsq_nonneg]
  calc
    Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
      (fun y => |t + longCodePaperRealGaussianBlock (q := q) d y| ^ (3 : ℕ))
        =
      Gaussian.gaussianMean n (fun y => |t + ∑ j : Fin n, a j * y j| ^ (3 : ℕ)) := hleft
    _ =
      Gaussian.gaussianMean 1 (fun y => |t + ∑ j : Fin 1, b j * y j| ^ (3 : ℕ)) := by
        exact gaussianMean_comp_affine_linearForm_eq_of_sum_sq_eq
          a b t (fun s : ℝ => |s| ^ (3 : ℕ))
          (by simpa using (measurable_abs.pow_const (3 : ℕ)))
          hvar
    _ =
      Gaussian.gaussianMean 1
        (fun y =>
          |t + Real.sqrt (∑ u : LongCodePaperRealCoord q, (d u) ^ (2 : ℕ)) * y 0| ^ (3 : ℕ)) := by
        refine Gaussian.gaussianMean_eq_of_pointwise ?_
        intro y
        simp [b]

/-- The scalar one-dimensional variance gap underlying the current affine active-gap blocker. -/
def longCodePaperCoordinateInactiveActiveScalarVarianceGapIntegrand
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (yr : longCodePaperGaussianInactiveIndex q R i → ℝ) : ℝ :=
  let z0 :=
    longCodePaperGaussianSplitAssemble (q := q) (R := R) i (fun _ => 0) yr
  let B := longCodePaperCoordinateBase (q := q) (R := R) γ d i h x z0
  let sLabel :=
    ∑ a : LongCodePaperGaussianLabel q,
      (longCodePaperCoordinateGaussianLabelCoeff
        (q := q) (R := R) γ d i h a x z0) ^ (2 : ℕ)
  let sDisc :=
    ∑ u : LongCodePaperRealCoord q,
      (longCodePaperCoordinateDiscreteRealCoeff
        (q := q) (R := R) γ d i h x z0 u) ^ (2 : ℕ)
  Gaussian.gaussianMean 1
      (fun y =>
        |(B - 1 / (q : ℝ)) + Real.sqrt sLabel * y 0| ^ (3 : ℕ)) -
    Gaussian.gaussianMean 1
      (fun y =>
        |(B - 1 / (q : ℝ)) + Real.sqrt sDisc * y 0| ^ (3 : ℕ))

lemma longCodePaperCoordinateInactiveActiveAffineCubeResidualGapIntegrand_eq_scalarVarianceGapIntegrand
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (yr : longCodePaperGaussianInactiveIndex q R i → ℝ) :
    longCodePaperCoordinateInactiveActiveAffineCubeResidualGapIntegrand
        (q := q) (R := R) γ d i h x yr
      =
    longCodePaperCoordinateInactiveActiveScalarVarianceGapIntegrand
        (q := q) (R := R) γ d i h x yr := by
  let z0 :=
    longCodePaperGaussianSplitAssemble (q := q) (R := R) i (fun _ => 0) yr
  let B := longCodePaperCoordinateBase (q := q) (R := R) γ d i h x z0
  let A : LongCodePaperGaussianLabel q → ℝ := fun a =>
    longCodePaperCoordinateGaussianLabelCoeff (q := q) (R := R) γ d i h a x z0
  let Ar :=
    longCodePaperCoordinateActiveCoeffC (q := q) (R := R) γ d i h x z0
  let dR : LongCodePaperRealCoord q → ℝ :=
    longCodePaperCoordinateDiscreteRealCoeff (q := q) (R := R) γ d i h x z0
  let sLabel := ∑ a : LongCodePaperGaussianLabel q, (A a) ^ (2 : ℕ)
  let sDisc := ∑ u : LongCodePaperRealCoord q, (dR u) ^ (2 : ℕ)
  have hleft :
      (∫ ya : LongCodePaperGaussianLabel q → ℝ,
        |(B - 1 / (q : ℝ)) + ∑ a : LongCodePaperGaussianLabel q, A a * ya a| ^ (3 : ℕ)
        ∂(Measure.pi (fun _ : LongCodePaperGaussianLabel q => gaussianReal 0 1)))
        =
      Gaussian.gaussianMean 1
        (fun y => |(B - 1 / (q : ℝ)) + Real.sqrt sLabel * y 0| ^ (3 : ℕ)) := by
    simpa [A, sLabel] using
      integral_abs_const_add_labelLinear_pow_three_eq_scalar
        (q := q) A (B - 1 / (q : ℝ))
  have hright :
      Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
        (fun y =>
          |(B - 1 / (q : ℝ)) + longCodePaperRealGaussianBlock (q := q) dR y| ^ (3 : ℕ))
        =
      Gaussian.gaussianMean 1
        (fun y => |(B - 1 / (q : ℝ)) + Real.sqrt sDisc * y 0| ^ (3 : ℕ)) := by
    simpa [dR, sDisc] using
      gaussianMean_abs_const_add_longCodePaperRealGaussianBlock_pow_three_eq_scalar
        (q := q) dR (B - 1 / (q : ℝ))
  have hdisc_eq :
      dR
        =
      longCodePaperRealActiveCoeff (q := q)
        Ar := by
    simpa [Ar, dR, z0] using
      longCodePaperCoordinateDiscreteRealCoeff_eq_activeCoeff
        (q := q) (R := R) γ d i h x z0
  unfold longCodePaperCoordinateInactiveActiveAffineCubeResidualGapIntegrand
  unfold longCodePaperCoordinateInactiveActiveScalarVarianceGapIntegrand
  dsimp [z0, B, A, Ar, dR, sLabel, sDisc]
  rw [← hdisc_eq]
  rw [hleft, hright]

/-- The exact scalar one-dimensional bridge below the affine active-gap surface. -/
def MooUniformQaryPaperCoordinateInactiveActiveScalarVarianceGapDiscreteImBridgeAtWolffGamma
    (q : ℕ) [NeZero q] : Prop :=
  ∀ d : ℕ, ∀ τ : ℝ,
    0 < τ →
    τ < 1 / 2 →
    ∀ {R : ℕ} [NeZero R] (h : LongCodeRealFunc q R),
      (∀ x, 0 ≤ h x) →
      (∀ x, h x ≤ 1) →
      longCodeMean h = 1 / q →
      (∀ i : Fin R,
        longCodeLowDegreeInfluence (q := q) (R := R) d h i ≤ τ) →
      ∀ i : Fin R,
        ∀ x : LongCodePoint q R,
          ∀ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
            3 *
                longCodePaperCoordinateInactiveBaseAbsDeviationDiscreteImWeightedIntegrand
                  (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr
              ≤
            longCodePaperCoordinateInactiveActiveScalarVarianceGapIntegrand
              (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr

theorem
    mooUniformQaryPaperCoordinateInactiveActiveAffineCubeDiscreteImBridgeAtWolffGamma_of_scalarVarianceGapBridge
    {q : ℕ} [NeZero q]
    (hgap :
      MooUniformQaryPaperCoordinateInactiveActiveScalarVarianceGapDiscreteImBridgeAtWolffGamma q) :
    MooUniformQaryPaperCoordinateInactiveActiveAffineCubeDiscreteImBridgeAtWolffGamma q := by
  intro d τ hτ0 hτ1 R _ h hh0 hh1 hmean hinf i x yr
  rw [longCodePaperCoordinateInactiveActiveAffineCubeResidualGapIntegrand_eq_scalarVarianceGapIntegrand
    (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr]
  exact hgap d τ hτ0 hτ1 h hh0 hh1 hmean hinf i x yr

theorem
    mooUniformQaryPaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementLocalLowerAtWolffGamma_of_scalarVarianceGapBridge
    {q : ℕ} [NeZero q]
    (hgap :
      MooUniformQaryPaperCoordinateInactiveActiveScalarVarianceGapDiscreteImBridgeAtWolffGamma q) :
    MooUniformQaryPaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementLocalLowerAtWolffGamma
      q := by
  apply
    mooUniformQaryPaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementLocalLowerAtWolffGamma_of_discreteImBridge
  exact
    mooUniformQaryPaperCoordinateInactiveActiveAffineCubeDiscreteImBridgeAtWolffGamma_of_scalarVarianceGapBridge
      hgap

end

end UniqueGames.ConstantRegime
