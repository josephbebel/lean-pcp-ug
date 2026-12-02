import UniqueGames.ConstantRegime.Coordinates.SelectedWolff.Centered
import UniqueGames.ConstantRegime.Coordinates.Active.ImagMass
import UniqueGames.ConstantRegime.RealChain.Gaussian.CenteredCubeLower
import Gaussian.Linear.FormLaw

/-!
# UniqueGames.ConstantRegime.Coordinates.SelectedWolff.LabelImGap

Lower the current selected Wolff-`γ` centered local theorem to the exact label-imaginary gap.

The centered inactive increment already controls the real label variance part

`|B - 1 / q| * ∑ a (Re c_a)^2`

by the one-dimensional Gaussian cubic lower bound. The only remaining local issue is therefore the
imaginary label mass

`|B - 1 / q| * ∑ a (Im c_a)^2`.

This file packages that exact reduction. It avoids the older discrete-im / scalar-variance detour
and isolates the actual leftover local theorem below the centered increment surface.
-/

namespace UniqueGames.ConstantRegime

open MeasureTheory ProbabilityTheory Gaussian Gaussian
open scoped BigOperators

noncomputable section

lemma integral_abs_const_add_labelLinear_pow_three_eq_scalar_local
    {q : ℕ} [NeZero q]
    (c : LongCodePaperGaussianLabel q → ℝ)
    (t : ℝ) :
    (∫ ya : LongCodePaperGaussianLabel q → ℝ,
      |t + ∑ a : LongCodePaperGaussianLabel q, c a * ya a| ^ (3 : ℕ)
      ∂(Measure.pi (fun _ : LongCodePaperGaussianLabel q => gaussianReal 0 1)))
      =
    Gaussian.gaussianMean 1
      (fun y =>
        |t + Real.sqrt (∑ a' : LongCodePaperGaussianLabel q, (c a') ^ (2 : ℕ)) * y 0| ^
          (3 : ℕ)) := by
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
  rw [hleft]
  calc
    Gaussian.gaussianMean m (fun y => |t + ∑ i : Fin m, a i * y i| ^ (3 : ℕ))
      =
    Gaussian.gaussianMean 1 (fun y => |t + ∑ j : Fin 1, b j * y j| ^ (3 : ℕ)) := by
        exact gaussianMean_comp_affine_linearForm_eq_of_sum_sq_eq
          a b t (fun s : ℝ => |s| ^ (3 : ℕ))
          (by simpa using (measurable_abs.pow_const (3 : ℕ)))
          hvar
    _ =
    Gaussian.gaussianMean 1
      (fun y =>
        |t + Real.sqrt (∑ a' : LongCodePaperGaussianLabel q, (c a') ^ (2 : ℕ)) * y 0| ^
          (3 : ℕ)) := by
        refine Gaussian.gaussianMean_eq_of_pointwise ?_
        intro y
        simp [b]

lemma gaussianMean_abs_const_add_longCodePaperRealGaussianBlock_pow_three_eq_scalar_local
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
    simpa [Gaussian.linearFunctional, a] using
      congrArg (fun s : ℝ => |t + s| ^ (3 : ℕ))
        (longCodePaperRealGaussianBlock_eq_linearFunctional_centered (q := q) d y)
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
          exact Fintype.sum_equiv (longCodePaperRealActiveGaussianEquiv q).symm
            (fun j : Fin n => (a j) ^ (2 : ℕ))
            (fun u : LongCodePaperRealCoord q => (d u) ^ (2 : ℕ))
            (by
              intro j
              simp [a])
      _ =
      ∑ k : Fin 1, (b k) ^ (2 : ℕ) := by
          simp [b, Real.sq_sqrt, hsq_nonneg]
  rw [hleft]
  calc
    Gaussian.gaussianMean n (fun y => |t + ∑ j : Fin n, a j * y j| ^ (3 : ℕ))
      =
    Gaussian.gaussianMean 1 (fun y => |t + ∑ k : Fin 1, b k * y k| ^ (3 : ℕ)) := by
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

def scalarGaussianLabel : LongCodePaperRealLabel 2 := by
  refine ⟨(1 : LongCodeValue 2), ?_⟩
  constructor
  · native_decide
  · have hneg : (-(1 : LongCodeValue 2)) = 1 := by
      native_decide
    simp [hneg]

def scalarGaussianCoord : LongCodePaperRealCoord 2 :=
  .re scalarGaussianLabel

lemma sum_sq_scalarGaussianCoord_eq
    (s : ℝ) (hs : 0 ≤ s) :
    ∑ u : LongCodePaperRealCoord 2,
      (if u = scalarGaussianCoord then Real.sqrt s else 0) ^ (2 : ℕ)
      =
    s := by
  classical
  rw [Finset.sum_eq_single scalarGaussianCoord]
  · simp [scalarGaussianCoord, Real.sq_sqrt, hs]
  · intro b hb hne
    simp [hne]
  · simp [scalarGaussianCoord]

lemma gaussianMean_abs_const_add_scalarGaussian_pow_three_ge_abs_cube_add_three_mul_sq
    (a0 s : ℝ)
    (hs : 0 ≤ s) :
    |a0| ^ (3 : ℕ) + 3 * |a0| * s
      ≤
    Gaussian.gaussianMean 1
      (fun y => |a0 + Real.sqrt s * y 0| ^ (3 : ℕ)) := by
  let c : LongCodePaperRealCoord 2 → ℝ := fun u =>
    if u = scalarGaussianCoord then Real.sqrt s else 0
  have hsum :
      ∑ u : LongCodePaperRealCoord 2, (c u) ^ (2 : ℕ) = s := by
    simpa [c] using sum_sq_scalarGaussianCoord_eq s hs
  have hscalar :
      Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim 2)
          (fun y => |a0 + longCodePaperRealGaussianBlock (q := 2) c y| ^ (3 : ℕ))
        =
      Gaussian.gaussianMean 1
        (fun y => |a0 + Real.sqrt s * y 0| ^ (3 : ℕ)) := by
    have htmp :=
      gaussianMean_abs_const_add_longCodePaperRealGaussianBlock_pow_three_eq_scalar_local
        (q := 2) c a0
    rw [hsum] at htmp
    exact htmp
  have hmain :=
    gaussianMean_abs_const_add_longCodePaperRealGaussianBlock_pow_three_ge_abs_cube_add_three_mul_sq
      (q := 2) a0 c
  rw [hsum] at hmain
  rw [hscalar] at hmain
  exact hmain

/-- The real label square-mass part of the mixed inactive weighted integrand. -/
def longCodePaperCoordinateInactiveBaseAbsDeviationLabelRealWeightedIntegrand
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (yr : longCodePaperGaussianInactiveIndex q R i → ℝ) : ℝ :=
  let z0 :=
    longCodePaperGaussianSplitAssemble (q := q) (R := R) i (fun _ => 0) yr
  longCodePaperCoordinateInactiveBaseAbsDeviationIntegrand
      (q := q) (R := R) γ d i h x yr *
    ∑ a : LongCodePaperGaussianLabel q,
      (longCodePaperCoordinateGaussianLabelCoeff
        (q := q) (R := R) γ d i h a x z0) ^ (2 : ℕ)

/-- The label-imaginary square-mass part of the mixed inactive weighted integrand. -/
def longCodePaperCoordinateInactiveBaseAbsDeviationLabelImWeightedIntegrand
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (yr : longCodePaperGaussianInactiveIndex q R i → ℝ) : ℝ :=
  let z0 :=
    longCodePaperGaussianSplitAssemble (q := q) (R := R) i (fun _ => 0) yr
  longCodePaperCoordinateInactiveBaseAbsDeviationIntegrand
      (q := q) (R := R) γ d i h x yr *
    longCodePaperCoordinateActiveLabelImSqMass
      (q := q) (R := R) γ d i h x z0

lemma longCodePaperCoordinateInactiveBaseAbsDeviationWeightedIntegrand_eq_labelReal_add_labelIm
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (yr : longCodePaperGaussianInactiveIndex q R i → ℝ) :
    longCodePaperCoordinateInactiveBaseAbsDeviationWeightedIntegrand
        (q := q) (R := R) γ d i h x yr
      =
    longCodePaperCoordinateInactiveBaseAbsDeviationLabelRealWeightedIntegrand
        (q := q) (R := R) γ d i h x yr
      +
    longCodePaperCoordinateInactiveBaseAbsDeviationLabelImWeightedIntegrand
        (q := q) (R := R) γ d i h x yr := by
  let z0 :=
    longCodePaperGaussianSplitAssemble (q := q) (R := R) i (fun _ => 0) yr
  have hmass :
      (∑ a : LongCodePaperGaussianLabel q,
          (longCodePaperCoordinateGaussianLabelCoeff
            (q := q) (R := R) γ d i h a x z0) ^ (2 : ℕ))
        +
        longCodePaperCoordinateActiveLabelImSqMass
          (q := q) (R := R) γ d i h x z0
        =
      longCodePaperCoordinateActiveLabelNormSqMass
        (q := q) (R := R) γ d i h x z0 := by
    simpa [longCodePaperCoordinateActiveLabelNormSqMass] using
      sum_sq_longCodePaperCoordinateGaussianLabelCoeff_add_imSqMass_eq_sum_normSq
        (q := q) (R := R) γ d i h x z0
  unfold longCodePaperCoordinateInactiveBaseAbsDeviationWeightedIntegrand
  unfold longCodePaperCoordinateInactiveBaseAbsDeviationLabelRealWeightedIntegrand
  unfold longCodePaperCoordinateInactiveBaseAbsDeviationLabelImWeightedIntegrand
  dsimp [z0]
  rw [← hmass]
  ring

lemma three_mul_longCodePaperCoordinateInactiveBaseAbsDeviationLabelRealWeightedIntegrand_le
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (yr : longCodePaperGaussianInactiveIndex q R i → ℝ) :
    3 *
        longCodePaperCoordinateInactiveBaseAbsDeviationLabelRealWeightedIntegrand
          (q := q) (R := R) γ d i h x yr
      ≤
    longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementIntegrand
      (q := q) (R := R) γ d i h x yr := by
  let z0 :=
    longCodePaperGaussianSplitAssemble (q := q) (R := R) i (fun _ => 0) yr
  let B := longCodePaperCoordinateBase (q := q) (R := R) γ d i h x z0
  let A : LongCodePaperGaussianLabel q → ℝ := fun a =>
    longCodePaperCoordinateGaussianLabelCoeff (q := q) (R := R) γ d i h a x z0
  let sLabel := ∑ a : LongCodePaperGaussianLabel q, (A a) ^ (2 : ℕ)
  have hsLabel_nonneg : 0 ≤ sLabel := by
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpoly :
      (∫ ya : LongCodePaperGaussianLabel q → ℝ,
        longCodePaperCoordinateGaussianPolyAbsDeviationCubeIntegrand
          (q := q) (R := R) γ d i h x
          (longCodePaperGaussianSplitAssemble (q := q) (R := R) i ya yr)
        ∂(Measure.pi (fun _ : LongCodePaperGaussianLabel q => gaussianReal 0 1)))
        =
      (∫ ya : LongCodePaperGaussianLabel q → ℝ,
        |(B - 1 / (q : ℝ)) + ∑ a : LongCodePaperGaussianLabel q, A a * ya a| ^ (3 : ℕ)
        ∂(Measure.pi (fun _ : LongCodePaperGaussianLabel q => gaussianReal 0 1))) := by
    refine integral_congr_ae ?_
    filter_upwards with ya
    simpa [longCodePaperCoordinateGaussianPolyAbsDeviationCubeIntegrand,
      z0, B, A, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
      longCodePaperCoordinateGaussianPointwise_splitAssemble_eq
        (q := q) (R := R) γ d i h
        (fun t : ℝ => |t - 1 / (q : ℝ)| ^ (3 : ℕ))
        x ya yr
  have hscalar :
      (∫ ya : LongCodePaperGaussianLabel q → ℝ,
        |(B - 1 / (q : ℝ)) + ∑ a : LongCodePaperGaussianLabel q, A a * ya a| ^ (3 : ℕ)
        ∂(Measure.pi (fun _ : LongCodePaperGaussianLabel q => gaussianReal 0 1)))
        =
      Gaussian.gaussianMean 1
        (fun y => |(B - 1 / (q : ℝ)) + Real.sqrt sLabel * y 0| ^ (3 : ℕ)) := by
    simpa [A, sLabel] using
      integral_abs_const_add_labelLinear_pow_three_eq_scalar_local
        (q := q) A (B - 1 / (q : ℝ))
  have hscalar_lower :
      |B - 1 / (q : ℝ)| ^ (3 : ℕ) + 3 * |B - 1 / (q : ℝ)| * sLabel
        ≤
      Gaussian.gaussianMean 1
        (fun y => |(B - 1 / (q : ℝ)) + Real.sqrt sLabel * y 0| ^ (3 : ℕ)) := by
    exact
      gaussianMean_abs_const_add_scalarGaussian_pow_three_ge_abs_cube_add_three_mul_sq
        (B - 1 / (q : ℝ)) sLabel hsLabel_nonneg
  have hleft :
      3 *
          longCodePaperCoordinateInactiveBaseAbsDeviationLabelRealWeightedIntegrand
            (q := q) (R := R) γ d i h x yr
        =
      3 * |B - 1 / (q : ℝ)| * sLabel := by
    unfold longCodePaperCoordinateInactiveBaseAbsDeviationLabelRealWeightedIntegrand
    unfold longCodePaperCoordinateInactiveBaseAbsDeviationIntegrand
    simp [z0, B, A, sLabel]
    ring
  have hright :
      longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementIntegrand
          (q := q) (R := R) γ d i h x yr
        =
      Gaussian.gaussianMean 1
        (fun y => |(B - 1 / (q : ℝ)) + Real.sqrt sLabel * y 0| ^ (3 : ℕ))
        -
      |B - 1 / (q : ℝ)| ^ (3 : ℕ) := by
    unfold longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementIntegrand
    rw [hpoly, hscalar]
    unfold longCodePaperCoordinateInactiveBaseAbsDeviationCubeIntegrand
    unfold longCodePaperCoordinateInactiveBaseAbsDeviationIntegrand
    simp [z0, B]
  rw [hleft, hright]
  linarith

/-- The exact leftover gap after subtracting the proved real-label lower contribution. -/
def longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementLabelImGapIntegrand
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (yr : longCodePaperGaussianInactiveIndex q R i → ℝ) : ℝ :=
  longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementIntegrand
      (q := q) (R := R) γ d i h x yr
    -
  3 *
    longCodePaperCoordinateInactiveBaseAbsDeviationLabelRealWeightedIntegrand
      (q := q) (R := R) γ d i h x yr

lemma
    longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementIntegrand_eq_three_mul_labelReal_add_labelImGap
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (yr : longCodePaperGaussianInactiveIndex q R i → ℝ) :
    longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementIntegrand
        (q := q) (R := R) γ d i h x yr
      =
    3 *
        longCodePaperCoordinateInactiveBaseAbsDeviationLabelRealWeightedIntegrand
          (q := q) (R := R) γ d i h x yr
      +
    longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementLabelImGapIntegrand
      (q := q) (R := R) γ d i h x yr := by
  unfold
    longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementLabelImGapIntegrand
  ring

/-- The exact remaining local blocker after the proved real-label centered cube lower bound. -/
def MooUniformQaryPaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementLabelImGapBridgeAtWolffGamma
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
                longCodePaperCoordinateInactiveBaseAbsDeviationLabelImWeightedIntegrand
                  (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr
              ≤
            longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementLabelImGapIntegrand
              (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr

theorem
    mooUniformQaryPaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementLocalLowerAtWolffGamma_of_labelImGapBridge
    {q : ℕ} [NeZero q]
    (hbridge :
      MooUniformQaryPaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementLabelImGapBridgeAtWolffGamma
        q) :
    MooUniformQaryPaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementLocalLowerAtWolffGamma
      q := by
  intro d τ hτ0 hτ1 R _ h hh0 hh1 hmean hinf i x yr
  have hreal :
      3 *
          longCodePaperCoordinateInactiveBaseAbsDeviationLabelRealWeightedIntegrand
            (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr
        ≤
      longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementIntegrand
        (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr := by
    exact three_mul_longCodePaperCoordinateInactiveBaseAbsDeviationLabelRealWeightedIntegrand_le
      (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr
  have him :
      3 *
          longCodePaperCoordinateInactiveBaseAbsDeviationLabelImWeightedIntegrand
            (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr
        ≤
      longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementLabelImGapIntegrand
        (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr := by
    exact hbridge d τ hτ0 hτ1 h hh0 hh1 hmean hinf i x yr
  have hsplit_weight :
      3 *
          longCodePaperCoordinateInactiveBaseAbsDeviationWeightedIntegrand
            (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr
        =
      3 *
          longCodePaperCoordinateInactiveBaseAbsDeviationLabelRealWeightedIntegrand
            (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr
        +
      3 *
          longCodePaperCoordinateInactiveBaseAbsDeviationLabelImWeightedIntegrand
            (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr := by
    rw [longCodePaperCoordinateInactiveBaseAbsDeviationWeightedIntegrand_eq_labelReal_add_labelIm
      (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr]
    ring
  have hsplit_inc :
      longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementIntegrand
          (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr
        =
      3 *
          longCodePaperCoordinateInactiveBaseAbsDeviationLabelRealWeightedIntegrand
            (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr
        +
      longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementLabelImGapIntegrand
        (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr := by
    exact
      longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementIntegrand_eq_three_mul_labelReal_add_labelImGap
        (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr
  rw [hsplit_weight, hsplit_inc]
  linarith

end

end UniqueGames.ConstantRegime
