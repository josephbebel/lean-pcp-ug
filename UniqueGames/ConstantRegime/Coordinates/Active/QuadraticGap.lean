import UniqueGames.ConstantRegime.Coordinates.Active.ImagMass
import UniqueGames.LongCodeMOO.Coordinates.Concrete.CommonApprox
import UniqueGames.ConstantRegime.Coordinates.RouteB.Witness
import UniqueGames.ConstantRegime.Coordinates.Active.LabelCoeffParseval

/-!
# UniqueGames.ConstantRegime.Coordinates.Active.QuadraticGap

Exact quadratic-gap identities for the paper-coordinate active block.

The historical paper-coordinate quadratic approximation compares

* the discrete square mass coming from the real active block, and
* the Gaussian square mass coming from the real parts of the complex active label coefficients.

Without additional symmetry, the exact gap is not just the label-side imaginary mass. There is
also a second obstruction coming from the imaginary part of the complex discrete active block.

This file proves the exact identity and the corresponding Gaussian majorant, then derives the
explicit-`ζ` quadratic-gap bound from a weighted-majorant estimate and integrability assumptions.
-/

namespace UniqueGames.ConstantRegime

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section

/-- The missing imaginary second moment on the discrete active block. -/
def longCodePaperCoordinateActiveDiscreteImSqMass
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) : ℝ :=
  Probability.avg (fun a : LongCodeValue q =>
    (Complex.im
      (longCodePaperCoordinateDiscreteBlockC (q := q) (R := R) γ d k h
        (Function.update x k a) z)) ^ (2 : ℕ))

/-- The exact local quadratic-gap majorant coming from the two imaginary-mass obstructions. -/
def longCodePaperCoordinateQuadraticGapMajorant
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) : ℝ :=
  |iteratedDeriv 2 Ψ
      (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) / 2| *
    (longCodePaperCoordinateActiveLabelImSqMass
        (q := q) (R := R) γ d k h x z +
      longCodePaperCoordinateActiveDiscreteImSqMass
        (q := q) (R := R) γ d k h x z)

/-- The "old" Gaussian quadratic integrand built from the real parts of the active label
coefficients. -/
def longCodePaperCoordinateOldGaussianQuadraticIntegrand
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) : ℝ :=
  Ψ (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) +
    (iteratedDeriv 2 Ψ
        (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) / 2) *
      ∑ a : LongCodePaperGaussianLabel q,
        (longCodePaperCoordinateGaussianLabelCoeff
          (q := q) (R := R) γ d k h a x z) ^ (2 : ℕ)

lemma longCodePaperCoordinateActiveDiscreteImSqMass_nonneg
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) :
    0 ≤ longCodePaperCoordinateActiveDiscreteImSqMass
      (q := q) (R := R) γ d k h x z := by
  unfold longCodePaperCoordinateActiveDiscreteImSqMass
  exact Probability.avg_nonneg fun a => sq_nonneg _

theorem avg_sq_longCodePaperCoordinateDiscreteBlock_update_add_activeDiscreteImSqMass_eq_activeLabelNormSqMass
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) :
    Probability.avg (fun a : LongCodeValue q =>
      (longCodePaperCoordinateDiscreteBlock (q := q) (R := R) γ d k h
        (Function.update x k a) z) ^ (2 : ℕ)) +
      longCodePaperCoordinateActiveDiscreteImSqMass
        (q := q) (R := R) γ d k h x z
      =
    longCodePaperCoordinateActiveLabelNormSqMass
      (q := q) (R := R) γ d k h x z := by
  calc
    Probability.avg (fun a : LongCodeValue q =>
        (longCodePaperCoordinateDiscreteBlock (q := q) (R := R) γ d k h
          (Function.update x k a) z) ^ (2 : ℕ)) +
        longCodePaperCoordinateActiveDiscreteImSqMass
          (q := q) (R := R) γ d k h x z
      =
    Probability.avg (fun a : LongCodeValue q =>
      (longCodePaperCoordinateDiscreteBlock (q := q) (R := R) γ d k h
        (Function.update x k a) z) ^ (2 : ℕ)) +
      Probability.avg (fun a : LongCodeValue q =>
        (Complex.im
          (longCodePaperCoordinateDiscreteBlockC (q := q) (R := R) γ d k h
            (Function.update x k a) z)) ^ (2 : ℕ)) := by
          rfl
    _ =
    Probability.avg (fun a : LongCodeValue q =>
      (longCodePaperCoordinateDiscreteBlock (q := q) (R := R) γ d k h
        (Function.update x k a) z) ^ (2 : ℕ) +
      (Complex.im
        (longCodePaperCoordinateDiscreteBlockC (q := q) (R := R) γ d k h
          (Function.update x k a) z)) ^ (2 : ℕ)) := by
          rw [Probability.avg_add]
    _ =
    Probability.avg (fun a : LongCodeValue q =>
      Complex.normSq
        (longCodePaperCoordinateDiscreteBlockC (q := q) (R := R) γ d k h
          (Function.update x k a) z)) := by
          refine Probability.avg_eq_of_const ?_
          intro a
          simp [longCodePaperCoordinateDiscreteBlock, Complex.normSq, pow_two]
    _ =
    longCodePaperCoordinateActiveLabelNormSqMass
      (q := q) (R := R) γ d k h x z := by
          exact avg_normSq_longCodePaperCoordinateDiscreteBlockC_update_eq_activeLabelNormSqMass
            (q := q) (R := R) γ d k h x z

theorem longCodePaperCoordinateDiscreteQuadraticApprox_eq_oldGaussianIntegrand_add_imSqMass_sub_discreteImSqMass
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) :
    longCodePaperCoordinateDiscreteQuadraticApprox (q := q) (R := R) γ d k h Ψ x z
      =
    longCodePaperCoordinateOldGaussianQuadraticIntegrand
      (q := q) (R := R) γ d k h Ψ x z +
      (iteratedDeriv 2 Ψ
          (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) / 2) *
        longCodePaperCoordinateActiveLabelImSqMass
          (q := q) (R := R) γ d k h x z -
      (iteratedDeriv 2 Ψ
          (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) / 2) *
        longCodePaperCoordinateActiveDiscreteImSqMass
          (q := q) (R := R) γ d k h x z := by
  let A : ℝ :=
    Probability.avg (fun a : LongCodeValue q =>
      (longCodePaperCoordinateDiscreteBlock (q := q) (R := R) γ d k h
        (Function.update x k a) z) ^ (2 : ℕ))
  let Rre : ℝ :=
    ∑ a : LongCodePaperGaussianLabel q,
      (longCodePaperCoordinateGaussianLabelCoeff
        (q := q) (R := R) γ d k h a x z) ^ (2 : ℕ)
  let Ilabel : ℝ :=
    longCodePaperCoordinateActiveLabelImSqMass
      (q := q) (R := R) γ d k h x z
  let Idisc : ℝ :=
    longCodePaperCoordinateActiveDiscreteImSqMass
      (q := q) (R := R) γ d k h x z
  have hdisc :
      A + Idisc =
        longCodePaperCoordinateActiveLabelNormSqMass
          (q := q) (R := R) γ d k h x z := by
    simpa [A, Idisc] using
      avg_sq_longCodePaperCoordinateDiscreteBlock_update_add_activeDiscreteImSqMass_eq_activeLabelNormSqMass
        (q := q) (R := R) γ d k h x z
  have hlabel :
      Rre + Ilabel =
        longCodePaperCoordinateActiveLabelNormSqMass
          (q := q) (R := R) γ d k h x z := by
    change
      Rre + Ilabel =
        ∑ a : LongCodePaperGaussianLabel q,
          Complex.normSq (longCodePaperCoordinateGaussianLabelCoeffC
            (q := q) (R := R) γ d k h a x z)
    simpa [Rre, Ilabel] using
      sum_sq_longCodePaperCoordinateGaussianLabelCoeff_add_imSqMass_eq_sum_normSq
        (q := q) (R := R) γ d k h x z
  have havg :
      A = Rre + Ilabel - Idisc := by
    linarith
  have havg' :
      Probability.avg (fun a : LongCodeValue q =>
        (longCodePaperCoordinateDiscreteBlock (q := q) (R := R) γ d k h
          (Function.update x k a) z) ^ (2 : ℕ))
        =
      ∑ a : LongCodePaperGaussianLabel q,
        (longCodePaperCoordinateGaussianLabelCoeff
          (q := q) (R := R) γ d k h a x z) ^ (2 : ℕ) +
        longCodePaperCoordinateActiveLabelImSqMass
          (q := q) (R := R) γ d k h x z -
        longCodePaperCoordinateActiveDiscreteImSqMass
          (q := q) (R := R) γ d k h x z := by
    simpa [A, Rre, Ilabel, Idisc] using havg
  unfold longCodePaperCoordinateDiscreteQuadraticApprox
  unfold longCodePaperCoordinateOldGaussianQuadraticIntegrand
  rw [havg']
  ring

theorem abs_longCodePaperCoordinateDiscreteQuadraticApprox_sub_oldGaussianIntegrand_le_quadraticGapMajorant
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) :
    |longCodePaperCoordinateDiscreteQuadraticApprox (q := q) (R := R) γ d k h Ψ x z -
      longCodePaperCoordinateOldGaussianQuadraticIntegrand
        (q := q) (R := R) γ d k h Ψ x z|
      ≤
    longCodePaperCoordinateQuadraticGapMajorant
      (q := q) (R := R) γ d k h Ψ x z := by
  let t : ℝ :=
    iteratedDeriv 2 Ψ
      (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) / 2
  let Ilabel : ℝ :=
    longCodePaperCoordinateActiveLabelImSqMass
      (q := q) (R := R) γ d k h x z
  let Idisc : ℝ :=
    longCodePaperCoordinateActiveDiscreteImSqMass
      (q := q) (R := R) γ d k h x z
  have hEq :=
    longCodePaperCoordinateDiscreteQuadraticApprox_eq_oldGaussianIntegrand_add_imSqMass_sub_discreteImSqMass
      (q := q) (R := R) γ d k h Ψ x z
  have hlabel_nonneg : 0 ≤ Ilabel := by
    dsimp [Ilabel]
    exact longCodePaperCoordinateActiveLabelImSqMass_nonneg
      (q := q) (R := R) γ d k h x z
  have hdisc_nonneg : 0 ≤ Idisc := by
    dsimp [Idisc]
    exact longCodePaperCoordinateActiveDiscreteImSqMass_nonneg
      (q := q) (R := R) γ d k h x z
  have hsub :
      longCodePaperCoordinateDiscreteQuadraticApprox (q := q) (R := R) γ d k h Ψ x z -
        longCodePaperCoordinateOldGaussianQuadraticIntegrand
          (q := q) (R := R) γ d k h Ψ x z
        =
      t * Ilabel - t * Idisc := by
    rw [hEq]
    simp [t, Ilabel, Idisc]
    ring
  rw [hsub]
  calc
    |t * Ilabel - t * Idisc|
      ≤ |t * Ilabel| + |t * Idisc| := by
          simpa using abs_sub_le (t * Ilabel) 0 (t * Idisc)
    _ = |t| * Ilabel + |t| * Idisc := by
          rw [abs_mul, abs_mul, abs_of_nonneg hlabel_nonneg, abs_of_nonneg hdisc_nonneg]
    _ = |t| * (Ilabel + Idisc) := by ring
    _ =
      longCodePaperCoordinateQuadraticGapMajorant
        (q := q) (R := R) γ d k h Ψ x z := by
          simp [longCodePaperCoordinateQuadraticGapMajorant, t, Ilabel, Idisc]

theorem abs_longCodePaperCoordinateDiscreteGaussianQuadraticApprox_sub_gaussianMean_oldGaussianIntegrand_le_quadraticGapMajorant
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ)
    (x : LongCodePoint q R)
    (hdisc_int :
      Integrable
        (fun z : Fin (longCodePaperGaussianDim q R) → ℝ =>
          longCodePaperCoordinateDiscreteQuadraticApprox
            (q := q) (R := R) γ d k h Ψ x z)
        (Measure.pi (fun _ : Fin (longCodePaperGaussianDim q R) => gaussianReal 0 1)))
    (hold_int :
      Integrable
        (fun z : Fin (longCodePaperGaussianDim q R) → ℝ =>
          longCodePaperCoordinateOldGaussianQuadraticIntegrand
            (q := q) (R := R) γ d k h Ψ x z)
        (Measure.pi (fun _ : Fin (longCodePaperGaussianDim q R) => gaussianReal 0 1)))
    (hmajor_int :
      Integrable
        (fun z : Fin (longCodePaperGaussianDim q R) → ℝ =>
          longCodePaperCoordinateQuadraticGapMajorant
            (q := q) (R := R) γ d k h Ψ x z)
        (Measure.pi (fun _ : Fin (longCodePaperGaussianDim q R) => gaussianReal 0 1))) :
    |longCodePaperCoordinateDiscreteGaussianQuadraticApprox
        (q := q) (R := R) γ d k h Ψ x -
      Gaussian.gaussianMean (longCodePaperGaussianDim q R)
        (fun z =>
          longCodePaperCoordinateOldGaussianQuadraticIntegrand
            (q := q) (R := R) γ d k h Ψ x z)|
      ≤
    Gaussian.gaussianMean (longCodePaperGaussianDim q R)
      (fun z =>
        longCodePaperCoordinateQuadraticGapMajorant
          (q := q) (R := R) γ d k h Ψ x z) := by
  have hsub :
      longCodePaperCoordinateDiscreteGaussianQuadraticApprox
          (q := q) (R := R) γ d k h Ψ x -
        Gaussian.gaussianMean (longCodePaperGaussianDim q R)
          (fun z =>
            longCodePaperCoordinateOldGaussianQuadraticIntegrand
              (q := q) (R := R) γ d k h Ψ x z)
        =
      Gaussian.gaussianMean (longCodePaperGaussianDim q R)
        (fun z =>
          longCodePaperCoordinateDiscreteQuadraticApprox
            (q := q) (R := R) γ d k h Ψ x z -
          longCodePaperCoordinateOldGaussianQuadraticIntegrand
            (q := q) (R := R) γ d k h Ψ x z) := by
    unfold longCodePaperCoordinateDiscreteGaussianQuadraticApprox
    exact (gaussianMean_sub hdisc_int hold_int).symm
  rw [hsub]
  refine abs_gaussianMean_le_gaussianMean_of_abs_le hmajor_int ?_
  intro z
  exact abs_longCodePaperCoordinateDiscreteQuadraticApprox_sub_oldGaussianIntegrand_le_quadraticGapMajorant
    (q := q) (R := R) γ d k h Ψ x z

/-- The remaining Route B quadratic frontier: control the averaged weighted obstruction term
for the explicit `zeta` family. -/
def MooUniformQaryPaperCoordinateExplicitZetaQuadraticMajorantBoundDirect
    (q : ℕ) [NeZero q] : Prop :=
  ∀ γ : ℝ, ∀ d : ℕ, ∀ τ : ℝ,
    0 < γ →
    γ < 1 →
    0 < τ →
    τ < 1 / 2 →
    ∀ {R : ℕ} [NeZero R] (h : LongCodeRealFunc q R),
      (∀ x, 0 ≤ h x) →
      (∀ x, h x ≤ 1) →
      longCodeMean h = 1 / q →
      (∀ i : Fin R,
        longCodeLowDegreeInfluence (q := q) (R := R) d h i ≤ τ) →
      ∀ lam : ℝ, 0 < lam →
      ∀ M : ℝ,
        MooUniformThirdDerivBound (mooExplicitZetaWitness lam) M →
        ∀ i : Fin R,
          (∀ x : LongCodePoint q R,
            Integrable
              (fun z : Fin (longCodePaperGaussianDim q R) → ℝ =>
                longCodePaperCoordinateDiscreteQuadraticApprox
                  (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x z)
              (Measure.pi (fun _ : Fin (longCodePaperGaussianDim q R) => gaussianReal 0 1)) ∧
            Integrable
              (fun z : Fin (longCodePaperGaussianDim q R) → ℝ =>
                longCodePaperCoordinateOldGaussianQuadraticIntegrand
                  (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x z)
              (Measure.pi (fun _ : Fin (longCodePaperGaussianDim q R) => gaussianReal 0 1)) ∧
            Integrable
              (fun z : Fin (longCodePaperGaussianDim q R) → ℝ =>
                longCodePaperCoordinateQuadraticGapMajorant
                  (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x z)
              (Measure.pi (fun _ : Fin (longCodePaperGaussianDim q R) => gaussianReal 0 1))) →
          Probability.avg (fun x : LongCodePoint q R =>
            Gaussian.gaussianMean (longCodePaperGaussianDim q R)
              (fun z =>
                longCodePaperCoordinateQuadraticGapMajorant
                  (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x z))
            ≤
          M * ((1 : ℝ) / 6) *
            (8 * Real.sqrt q) ^ d *
              (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ))

/-- Honest pointwise integrability package needed to use the corrected quadratic majorant route. -/
def MooUniformQaryPaperCoordinateExplicitZetaQuadraticMajorantIntegrable
    (q : ℕ) [NeZero q] : Prop :=
  ∀ γ : ℝ, ∀ d : ℕ, ∀ τ : ℝ,
    0 < γ →
    γ < 1 →
    0 < τ →
    τ < 1 / 2 →
    ∀ {R : ℕ} [NeZero R] (h : LongCodeRealFunc q R),
      (∀ x, 0 ≤ h x) →
      (∀ x, h x ≤ 1) →
      longCodeMean h = 1 / q →
      (∀ i : Fin R,
        longCodeLowDegreeInfluence (q := q) (R := R) d h i ≤ τ) →
      ∀ lam : ℝ, 0 < lam →
      ∀ M : ℝ,
        MooUniformThirdDerivBound (mooExplicitZetaWitness lam) M →
        ∀ i : Fin R,
          ∀ x : LongCodePoint q R,
            Integrable
              (fun z : Fin (longCodePaperGaussianDim q R) → ℝ =>
                longCodePaperCoordinateDiscreteQuadraticApprox
                  (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x z)
              (Measure.pi (fun _ : Fin (longCodePaperGaussianDim q R) => gaussianReal 0 1)) ∧
            Integrable
              (fun z : Fin (longCodePaperGaussianDim q R) → ℝ =>
                longCodePaperCoordinateOldGaussianQuadraticIntegrand
                  (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x z)
              (Measure.pi (fun _ : Fin (longCodePaperGaussianDim q R) => gaussianReal 0 1)) ∧
            Integrable
              (fun z : Fin (longCodePaperGaussianDim q R) → ℝ =>
                longCodePaperCoordinateQuadraticGapMajorant
                  (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x z)
              (Measure.pi (fun _ : Fin (longCodePaperGaussianDim q R) => gaussianReal 0 1))

theorem mooUniformQaryPaperCoordinateConcreteExplicitZetaQuadraticGapBoundDirect_of_quadraticMajorantBound
    {q : ℕ} [NeZero q]
    (hmajor :
      MooUniformQaryPaperCoordinateExplicitZetaQuadraticMajorantBoundDirect q)
    (hint :
      MooUniformQaryPaperCoordinateExplicitZetaQuadraticMajorantIntegrable q) :
    MooUniformQaryPaperCoordinateConcreteExplicitZetaQuadraticGapBoundDirect q := by
  intro γ d τ hγ0 hγ1 hτ0 hτ1 R _ h hh0 hh1 hmean hinf lam hlam M hC3 i
  have hmajor_i :=
    hmajor γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf lam hlam M hC3 i
  have hint_i :=
    hint γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf lam hlam M hC3 i
  calc
    Probability.avg (fun x : LongCodePoint q R =>
        |longCodePaperCoordinateDiscreteGaussianQuadraticApprox
            (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x -
          longCodePaperCoordinateGaussianQuadraticApprox
            (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x|)
      ≤
    Probability.avg (fun x : LongCodePoint q R =>
      Gaussian.gaussianMean (longCodePaperGaussianDim q R)
        (fun z =>
          longCodePaperCoordinateQuadraticGapMajorant
            (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x z)) := by
          refine Slice.avg_le_avg_of_mono ?_
          intro x _hx
          rcases hint_i x with ⟨hdisc_int, hold_int, hmajor_int⟩
          change
            |longCodePaperCoordinateDiscreteGaussianQuadraticApprox
                (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x -
              Gaussian.gaussianMean (longCodePaperGaussianDim q R)
                (fun z =>
                  longCodePaperCoordinateOldGaussianQuadraticIntegrand
                    (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x z)|
              ≤
            Gaussian.gaussianMean (longCodePaperGaussianDim q R)
              (fun z =>
                longCodePaperCoordinateQuadraticGapMajorant
                  (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x z)
          exact
            abs_longCodePaperCoordinateDiscreteGaussianQuadraticApprox_sub_gaussianMean_oldGaussianIntegrand_le_quadraticGapMajorant
              (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x
              hdisc_int hold_int hmajor_int
    _ ≤
      M * ((1 : ℝ) / 6) *
        (8 * Real.sqrt q) ^ d *
          (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ)) := by
          exact hmajor_i hint_i

end

end UniqueGames.ConstantRegime
