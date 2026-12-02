import Gaussian.Perimeter.TestField.Functions
import Gaussian.Perimeter.Basic
import Gaussian.Perimeter.DistributionalDerivative
import Gaussian.Perimeter.TestField.Normed
import Gaussian.Perimeter.TestField.C0Embedding
import Gaussian.Perimeter.TestField.C0EmbeddingCLM
import Gaussian.Perimeter.TestField.C1cDenseInC0
import ForMathlib.MeasureTheory.SignedRMK.Basic
import ForMathlib.MeasureTheory.SignedMeasure.C0Norm
import ForMathlib.MeasureTheory.SignedMeasure.Regularity
import ForMathlib.MeasureTheory.SignedMeasure.Jordan
import ForMathlib.MeasureTheory.SignedMeasure.Bounds
import ForMathlib.MeasureTheory.SignedMeasure.WithDensity
import ForMathlib.MeasureTheory.SignedMeasure.RnDerivCLM
import ForMathlib.MeasureTheory.SignedRMK.Bridge
import Mathlib.MeasureTheory.VectorMeasure.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Coordinate BV measures

When `A` has finite Gaussian perimeter, the coordinate functional
`φ ↦ ∫ 1_A div_γ(φ eᵢ) dγ` on scalar `C¹_c` test functions is continuous with operator norm at
most `gaussianPerimeter A`, extends to `C₀`, and is represented by a signed measure. This gives
the coordinate measures `Dχ_Aᵢ` as a regular measure `μ` with a density `g`, `|g| ≤ 1`, whose
total mass is bounded by the perimeter. These coordinate measures are the components of the
vector-valued distributional derivative of `χ_A`.
-/

namespace Gaussian
open ForMathlib

open scoped BigOperators
open scoped ZeroAtInfty
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

/-!
## Coordinate functional on `C¹_c` scalar tests

For a scalar test `φ` and coordinate `i`, consider the vector field `F = φ eᵢ`.
The functional `φ ↦ ∫ 1_A div_γ(φ eᵢ) dγ` is the `i`-th distributional derivative of `χ_A`.
-/

/-- The `i`-th coordinate distributional derivative of `χ_A` against a scalar test `φ`:
the Gaussian boundary functional `∫ 1_A div_γ(φ eᵢ) dγ` of the field `φ eᵢ`. -/
def coordDistDeriv (A : Set (Fin n → ℝ)) (i : Fin n) (φ : C1cScalar n) : ℝ :=
  gaussianBoundaryFunctional (n := n) (A := A) (F := (scalarToField i φ).toFun)

@[simp] lemma coordDistDeriv_zero (A : Set (Fin n → ℝ)) (i : Fin n) :
    coordDistDeriv (n := n) A i (0 : C1cScalar n) = 0 := by
  -- Everything is identically zero.
  simp [coordDistDeriv, gaussianBoundaryFunctional, scalarToField, euclideanDiv, gaussianDiv]

lemma integrable_coordDistDeriv_integrand
    (A : Set (Fin n → ℝ)) (i : Fin n) (φ : C1cScalar n) (hA : MeasurableSet A) :
    MeasureTheory.Integrable
        (fun x : Fin n → ℝ =>
          (A.indicator (fun _ : Fin n → ℝ => (1 : ℝ)) x) *
            gaussianDiv (n := n) (scalarToField i φ).toFun x)
        (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) := by
  -- Reduce to integrability of `gaussianDiv (φ eᵢ)`, then use integrability of indicators.
  have hdiv :
      MeasureTheory.Integrable (fun x : Fin n → ℝ => gaussianDiv (n := n) (scalarToField i φ).toFun x)
        (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) := by
    exact
      Gaussian.integrable_gaussianDiv_of_contDiff_hasCompactSupport (n := n)
        (F := (scalarToField i φ).toFun) (hFdiff := (scalarToField i φ).contDiff)
        (hF := (scalarToField i φ).hasCompactSupport)
  have hind :
      (fun x : Fin n → ℝ =>
          (A.indicator (fun _ : Fin n → ℝ => (1 : ℝ)) x) *
            gaussianDiv (n := n) (scalarToField i φ).toFun x) =
        fun x : Fin n → ℝ => A.indicator
          (fun x : Fin n → ℝ => gaussianDiv (n := n) (scalarToField i φ).toFun x) x := by
    funext x
    by_cases hx : x ∈ A <;> simp [Set.indicator, hx]
  simpa [hind] using hdiv.indicator hA

lemma coordDistDeriv_add_of_measurable
    (A : Set (Fin n → ℝ)) (hA : MeasurableSet A) (i : Fin n) (φ ψ : C1cScalar n) :
    coordDistDeriv (n := n) A i (φ + ψ) =
      coordDistDeriv (n := n) A i φ + coordDistDeriv (n := n) A i ψ := by
  classical
  have hintφ : MeasureTheory.Integrable
      (fun x : Fin n → ℝ =>
        (A.indicator (fun _ : Fin n → ℝ => (1 : ℝ)) x) *
          gaussianDiv (n := n) (scalarToField i φ).toFun x)
      (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) :=
    integrable_coordDistDeriv_integrand (n := n) A i φ hA
  have hintψ : MeasureTheory.Integrable
      (fun x : Fin n → ℝ =>
        (A.indicator (fun _ : Fin n → ℝ => (1 : ℝ)) x) *
          gaussianDiv (n := n) (scalarToField i ψ).toFun x)
      (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) :=
    integrable_coordDistDeriv_integrand (n := n) A i ψ hA
  have hintφψ : MeasureTheory.Integrable
      (fun x : Fin n → ℝ =>
        (A.indicator (fun _ : Fin n → ℝ => (1 : ℝ)) x) *
          gaussianDiv (n := n) (scalarToField i (φ + ψ)).toFun x)
      (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) :=
    integrable_coordDistDeriv_integrand (n := n) A i (φ + ψ) hA
  have hfield :
      (scalarToField i (φ + ψ)).toFun =
        (scalarToField i φ).toFun + (scalarToField i ψ).toFun := by
    funext x j
    by_cases hj : j = i <;> simp [scalarToField, hj]
  have hadd :
      (fun x : Fin n → ℝ =>
          (A.indicator (fun _ : Fin n → ℝ => (1 : ℝ)) x) *
            gaussianDiv (n := n) (scalarToField i (φ + ψ)).toFun x) =
        (fun x : Fin n → ℝ =>
            (A.indicator (fun _ : Fin n → ℝ => (1 : ℝ)) x) *
              gaussianDiv (n := n) (scalarToField i φ).toFun x) +
          fun x : Fin n → ℝ =>
            (A.indicator (fun _ : Fin n → ℝ => (1 : ℝ)) x) *
              gaussianDiv (n := n) (scalarToField i ψ).toFun x := by
    funext x
    have hφdiff : DifferentiableAt ℝ (scalarToField i φ).toFun x :=
      (by
        have h := (scalarToField i φ).contDiff.differentiable (by simp)
        exact h x)
    have hψdiff : DifferentiableAt ℝ (scalarToField i ψ).toFun x :=
      (by
        have h := (scalarToField i ψ).contDiff.differentiable (by simp)
        exact h x)
    simp [hfield, gaussianDiv_add (n := n) (F := (scalarToField i φ).toFun)
          (G := (scalarToField i ψ).toFun) (x := x) hφdiff hψdiff, mul_add]
  have :
      (∫ x : Fin n → ℝ,
          (A.indicator (fun _ : Fin n → ℝ => (1 : ℝ)) x) *
              gaussianDiv (n := n) (scalarToField i (φ + ψ)).toFun x
          ∂MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) =
        (∫ x : Fin n → ℝ,
            (A.indicator (fun _ : Fin n → ℝ => (1 : ℝ)) x) *
                gaussianDiv (n := n) (scalarToField i φ).toFun x
            ∂MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) +
          ∫ x : Fin n → ℝ,
              (A.indicator (fun _ : Fin n → ℝ => (1 : ℝ)) x) *
                gaussianDiv (n := n) (scalarToField i ψ).toFun x
              ∂MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1) := by
    rw [hadd]
    exact MeasureTheory.integral_add hintφ hintψ
  simpa [coordDistDeriv, gaussianBoundaryFunctional] using this

lemma coordDistDeriv_neg_of_measurable
    (A : Set (Fin n → ℝ)) (hA : MeasurableSet A) (i : Fin n) (φ : C1cScalar n) :
    coordDistDeriv (n := n) A i (-φ) = -coordDistDeriv (n := n) A i φ := by
  classical
  have hintφ : MeasureTheory.Integrable
      (fun x : Fin n → ℝ =>
        (A.indicator (fun _ : Fin n → ℝ => (1 : ℝ)) x) *
          gaussianDiv (n := n) (scalarToField i φ).toFun x)
      (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) :=
    integrable_coordDistDeriv_integrand (n := n) A i φ hA
  have hneg :
      (fun x : Fin n → ℝ =>
          (A.indicator (fun _ : Fin n → ℝ => (1 : ℝ)) x) *
            gaussianDiv (n := n) (scalarToField i (-φ)).toFun x) =
        fun x : Fin n → ℝ =>
          -((A.indicator (fun _ : Fin n → ℝ => (1 : ℝ)) x) *
            gaussianDiv (n := n) (scalarToField i φ).toFun x) := by
    funext x
    have hfield :
        (scalarToField i (-φ)).toFun = -(scalarToField i φ).toFun := by
      funext y j
      by_cases hj : j = i <;> simp [scalarToField, hj]
    simp only [hfield, gaussianDiv_neg, mul_neg]
  have :
      (∫ x : Fin n → ℝ,
          (A.indicator (fun _ : Fin n → ℝ => (1 : ℝ)) x) *
              gaussianDiv (n := n) (scalarToField i (-φ)).toFun x
          ∂MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) =
        -∫ x : Fin n → ℝ,
            (A.indicator (fun _ : Fin n → ℝ => (1 : ℝ)) x) *
              gaussianDiv (n := n) (scalarToField i φ).toFun x
            ∂MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1) := by
    simpa [hneg] using (MeasureTheory.integral_neg (f := fun x : Fin n → ℝ =>
      (A.indicator (fun _ : Fin n → ℝ => (1 : ℝ)) x) *
        gaussianDiv (n := n) (scalarToField i φ).toFun x))
  simpa [coordDistDeriv, gaussianBoundaryFunctional] using this

lemma coordDistDeriv_smul_of_measurable
    (A : Set (Fin n → ℝ)) (i : Fin n) (c : ℝ) (φ : C1cScalar n) :
    coordDistDeriv (n := n) A i (c • φ) = c * coordDistDeriv (n := n) A i φ := by
  classical
  have hfield :
      (scalarToField i (c • φ)).toFun = c • (scalarToField i φ).toFun := by
    funext x j
    by_cases hj : j = i <;> simp [scalarToField, hj]
  have hdiff : ∀ x, DifferentiableAt ℝ (scalarToField i φ).toFun x := by
    intro x
    have h := (scalarToField i φ).contDiff.differentiable (by simp)
    exact h x
  have hsmul :
      (fun x : Fin n → ℝ =>
          (A.indicator (fun _ : Fin n → ℝ => (1 : ℝ)) x) *
            gaussianDiv (n := n) (scalarToField i (c • φ)).toFun x) =
        fun x : Fin n → ℝ =>
          c * ((A.indicator (fun _ : Fin n → ℝ => (1 : ℝ)) x) *
            gaussianDiv (n := n) (scalarToField i φ).toFun x) := by
    funext x
    have hφx : DifferentiableAt ℝ (scalarToField i φ).toFun x := hdiff x
    simp only [hfield, gaussianDiv_smul (n := n) (c := c) (F := (scalarToField i φ).toFun) (x := x) hφx, mul_comm,
      mul_assoc]
  have :
      (∫ x : Fin n → ℝ,
          (A.indicator (fun _ : Fin n → ℝ => (1 : ℝ)) x) *
              gaussianDiv (n := n) (scalarToField i (c • φ)).toFun x
          ∂MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) =
        c * ∫ x : Fin n → ℝ,
            (A.indicator (fun _ : Fin n → ℝ => (1 : ℝ)) x) *
              gaussianDiv (n := n) (scalarToField i φ).toFun x
            ∂MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1) := by
    simpa [hsmul, mul_assoc] using
      (MeasureTheory.integral_const_mul c
        (fun x : Fin n → ℝ =>
          (A.indicator (fun _ : Fin n → ℝ => (1 : ℝ)) x) *
            gaussianDiv (n := n) (scalarToField i φ).toFun x))
  simpa [coordDistDeriv, gaussianBoundaryFunctional] using this

lemma coordDistDeriv_sub_of_measurable
    (A : Set (Fin n → ℝ)) (hA : MeasurableSet A) (i : Fin n) (φ ψ : C1cScalar n) :
    coordDistDeriv (n := n) A i (φ - ψ) =
      coordDistDeriv (n := n) A i φ - coordDistDeriv (n := n) A i ψ := by
  simp [sub_eq_add_neg,
    coordDistDeriv_add_of_measurable (n := n) (A := A) hA i (φ := φ) (ψ := -ψ),
    coordDistDeriv_neg_of_measurable (n := n) (A := A) hA i (φ := ψ)]

/-!
## The coordinate functional as a linear map (measurable `A`)

For measurable `A`, `coordDistDeriv A i` is an `ℝ`-linear map on `C1cScalar n`.
-/

/-- `coordDistDeriv A i` as an `ℝ`-linear map on `C1cScalar n`, for measurable `A`. -/
def coordDistDerivLinear (A : Set (Fin n → ℝ)) (hA : MeasurableSet A) (i : Fin n) :
    C1cScalar n →ₗ[ℝ] ℝ where
  toFun := fun φ => coordDistDeriv (n := n) A i φ
  map_add' := by
    intro φ ψ
    simpa using coordDistDeriv_add_of_measurable (n := n) (A := A) hA i φ ψ
  map_smul' := by
    intro c φ
    simpa [mul_comm] using coordDistDeriv_smul_of_measurable (n := n) (A := A) i c φ

@[simp] lemma coordDistDerivLinear_apply
    (A : Set (Fin n → ℝ)) (hA : MeasurableSet A) (i : Fin n) (φ : C1cScalar n) :
    coordDistDerivLinear (n := n) (A := A) hA i φ = coordDistDeriv (n := n) A i φ := rfl

/-!
The linearity facts for `coordDistDeriv` use a `MeasurableSet A`
assumption (`coordDistDeriv_add_of_measurable`, `coordDistDeriv_neg_of_measurable`,
`coordDistDeriv_smul_of_measurable`), since the proofs use indicator-integrability lemmas.

The continuous extension and signed-measure representation are constructed below.
-/

/-!
## A basic perimeter-dominance bound for coordinate tests

If `|φ| ≤ 1`, then the coordinate distributional derivative functional is bounded by
`gaussianPerimeter A`. This is a direct application of the perimeter dominance bound for
`GaussianTestField`s.
-/

lemma abs_coordDistDeriv_le_gaussianPerimeter_of_abs_le_one
    (A : Set (Fin n → ℝ)) (i : Fin n) (φ : C1cScalar n)
    (hφ : ∀ x, |φ x| ≤ 1) :
    ENNReal.ofReal |coordDistDeriv (n := n) (A := A) i φ| ≤ gaussianPerimeter (n := n) A := by
  classical
  -- Build a `GaussianTestField` from `φ eᵢ`.
  let F0 : C1cField n := scalarToField i φ
  have hnorm : ∀ x, l2Norm (n := n) (F0 x) ≤ 1 := by
    intro x
    -- For the coordinate field, the ℓ2 norm is exactly `|φ x|`.
    have hEq : l2Norm (n := n) (F0 x) = |φ x| := by
      classical
      have : Real.sqrt (φ x * φ x) = |φ x| := by
        simpa [pow_two] using (Real.sqrt_sq_eq_abs (φ x))
      simp only [l2Norm, scalarToField, ite_pow, pow_two, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, this,
        F0]
    simpa [hEq] using (hφ x)
  let F : GaussianTestField n :=
    { field := F0.toFun
      contDiff := F0.contDiff
      hasCompactSupport := F0.hasCompactSupport
      l2Norm_le_one := by
        intro x
        simpa [F0] using hnorm x }

  have hmain :=
    abs_distDerivFunctional_le_gaussianPerimeter (n := n) (A := A) (F := F)
  simpa [coordDistDeriv, distDerivFunctional, F, F0] using hmain

/-!
## A scaled bound (supremum scaling)

This is the homogeneous version of `abs_coordDistDeriv_le_gaussianPerimeter_of_abs_le_one`, used
to turn perimeter bounds into bounded linear functionals.
-/

lemma abs_coordDistDeriv_le_gaussianPerimeter_mul_supAbs
    (A : Set (Fin n → ℝ)) (i : Fin n) (φ : C1cScalar n) :
    ENNReal.ofReal |coordDistDeriv (n := n) (A := A) i φ| ≤
      gaussianPerimeter (n := n) A * ENNReal.ofReal (C1cScalar.supAbs (n := n) φ) := by
  classical
  set C : ℝ := C1cScalar.supAbs (n := n) φ
  have hC_nonneg : 0 ≤ C := by
    -- `C` is an upper bound of the set `{ |φ x| }`, which contains the nonnegative element `|φ 0|`.
    have h0 : |φ (0 : Fin n → ℝ)| ≤ C := by
      simpa [C] using C1cScalar.abs_le_supAbs (n := n) φ (0 : Fin n → ℝ)
    exact le_trans (abs_nonneg (φ (0 : Fin n → ℝ))) h0
  by_cases hC0 : C = 0
  · -- If `C = 0` then `φ = 0`, hence the functional is `0`.
    have hφ0 : φ = 0 := by
      ext x
      have : |φ x| ≤ 0 := by
        simpa [C, hC0] using C1cScalar.abs_le_supAbs (n := n) φ x
      have : φ x = 0 := by
        have : |φ x| = 0 := le_antisymm this (abs_nonneg (φ x))
        simpa using (abs_eq_zero.1 this)
      simp only [this, C1cScalar.zero_apply]
    subst hφ0
    simp [C, hC0]
  · have hCpos : 0 < C := lt_of_le_of_ne hC_nonneg (Ne.symm hC0)
    -- Scale `φ` to satisfy `|ψ| ≤ 1`.
    let ψ : C1cScalar n := (C⁻¹ : ℝ) • φ
    have hψ : ∀ x, |ψ x| ≤ 1 := by
      intro x
      have hx : |φ x| ≤ C := by
        simpa [C] using C1cScalar.abs_le_supAbs (n := n) φ x
      have hCinv_nonneg : 0 ≤ (C⁻¹ : ℝ) := le_of_lt (inv_pos.2 hCpos)
      have hCinv_abs : |(C⁻¹ : ℝ)| = (C⁻¹ : ℝ) := abs_of_nonneg hCinv_nonneg
      calc
        |ψ x| = |(C⁻¹ : ℝ) * φ x| := by simp [ψ, smul_eq_mul]
        _ = |(C⁻¹ : ℝ)| * |φ x| := by simp [abs_mul]
        _ = (C⁻¹ : ℝ) * |φ x| := by simp [hCinv_abs]
        _ ≤ (C⁻¹ : ℝ) * C := by
          exact mul_le_mul_of_nonneg_left hx hCinv_nonneg
        _ = 1 := by simpa using (inv_mul_cancel₀ (a := C) hC0)
    have hbase :
        ENNReal.ofReal |coordDistDeriv (n := n) (A := A) i ψ| ≤ gaussianPerimeter (n := n) A := by
      exact abs_coordDistDeriv_le_gaussianPerimeter_of_abs_le_one (n := n) (A := A) i ψ hψ
    have hφψ : (C : ℝ) • ψ = φ := by
      ext x
      simp [ψ, smul_smul, hC0]
    have hsmul := coordDistDeriv_smul_of_measurable (n := n) (A := A) i C ψ
    have habs :
        ENNReal.ofReal |coordDistDeriv (n := n) (A := A) i φ| =
          ENNReal.ofReal C * ENNReal.ofReal |coordDistDeriv (n := n) (A := A) i ψ| := by
      have : coordDistDeriv (n := n) A i φ = C * coordDistDeriv (n := n) A i ψ := by
        simpa [hφψ, mul_comm, mul_left_comm, mul_assoc] using hsmul
      have hCabs : |C| = C := abs_of_nonneg hC_nonneg
      calc
        ENNReal.ofReal |coordDistDeriv (n := n) (A := A) i φ|
            = ENNReal.ofReal (|C| * |coordDistDeriv (n := n) (A := A) i ψ|) := by
              simp [this, abs_mul]
        _ = ENNReal.ofReal |C| * ENNReal.ofReal |coordDistDeriv (n := n) (A := A) i ψ| := by
              simp
        _ = ENNReal.ofReal C * ENNReal.ofReal |coordDistDeriv (n := n) (A := A) i ψ| := by
              simp [hCabs]
    have hmul : ENNReal.ofReal C * ENNReal.ofReal |coordDistDeriv (n := n) (A := A) i ψ| ≤
        ENNReal.ofReal C * gaussianPerimeter (n := n) A := by
      exact mul_le_mul_right hbase (ENNReal.ofReal C)
    simpa [habs, C, mul_assoc, mul_left_comm, mul_comm] using hmul

lemma abs_coordDistDerivLinear_le_gaussianPerimeter_mul_supAbs
    (A : Set (Fin n → ℝ)) (hA : MeasurableSet A) (i : Fin n) (φ : C1cScalar n) :
    ENNReal.ofReal |coordDistDerivLinear (n := n) (A := A) hA i φ| ≤
      gaussianPerimeter (n := n) A * ENNReal.ofReal (C1cScalar.supAbs (n := n) φ) := by
  simpa [coordDistDerivLinear] using
    abs_coordDistDeriv_le_gaussianPerimeter_mul_supAbs (n := n) (A := A) i φ

lemma abs_coordDistDeriv_le_gaussianPerimeter_toReal_mul_norm
    (A : Set (Fin n → ℝ)) (i : Fin n) (φ : C1cScalar n)
    (hfin : gaussianPerimeter (n := n) A ≠ ⊤) :
    |coordDistDeriv (n := n) (A := A) i φ| ≤ (gaussianPerimeter (n := n) A).toReal * ‖φ‖ := by
  have hENN :
      ENNReal.ofReal |coordDistDeriv (n := n) (A := A) i φ| ≤
        gaussianPerimeter (n := n) A * ENNReal.ofReal (C1cScalar.supAbs (n := n) φ) :=
    abs_coordDistDeriv_le_gaussianPerimeter_mul_supAbs (n := n) (A := A) i φ
  have hENN' :
      (ENNReal.ofReal |coordDistDeriv (n := n) (A := A) i φ|).toReal ≤
        (gaussianPerimeter (n := n) A * ENNReal.ofReal (C1cScalar.supAbs (n := n) φ)).toReal := by
    have hleft : ENNReal.ofReal |coordDistDeriv (n := n) (A := A) i φ| ≠ ⊤ := by simp
    have hright : gaussianPerimeter (n := n) A * ENNReal.ofReal (C1cScalar.supAbs (n := n) φ) ≠ ⊤ := by
      simpa [hfin] using (ENNReal.mul_ne_top hfin (by simp : ENNReal.ofReal (C1cScalar.supAbs (n := n) φ) ≠ ⊤))
    exact (ENNReal.toReal_le_toReal hleft hright).2 hENN
  have habs : (ENNReal.ofReal |coordDistDeriv (n := n) (A := A) i φ|).toReal =
      |coordDistDeriv (n := n) (A := A) i φ| := by
    simp
  have hsup : (ENNReal.ofReal (C1cScalar.supAbs (n := n) φ)).toReal =
      C1cScalar.supAbs (n := n) φ := by
    have : 0 ≤ C1cScalar.supAbs (n := n) φ := C1cScalar.supAbs_nonneg (n := n) φ
    simpa using (ENNReal.toReal_ofReal this)
  have : |coordDistDeriv (n := n) (A := A) i φ| ≤
      (gaussianPerimeter (n := n) A).toReal * C1cScalar.supAbs (n := n) φ := by
    simpa [habs, ENNReal.toReal_mul, hsup, mul_assoc] using hENN'
  simpa [C1cScalar.norm_eq_supAbs (n := n) φ, mul_assoc] using this

/-- `coordDistDeriv A i` as a continuous linear functional on `C1cScalar n` (with the sup norm),
for measurable `A` of finite Gaussian perimeter; its operator norm is at most
`(gaussianPerimeter A).toReal`. -/
noncomputable def coordDistDerivCLM
    (A : Set (Fin n → ℝ)) (hA : MeasurableSet A) (i : Fin n)
    (hfin : gaussianPerimeter (n := n) A ≠ ⊤) :
    C1cScalar n →L[ℝ] ℝ :=
  (coordDistDerivLinear (n := n) (A := A) hA i).mkContinuous
    ((gaussianPerimeter (n := n) A).toReal) (by
      intro φ
      simpa [Real.norm_eq_abs, mul_assoc] using
        abs_coordDistDeriv_le_gaussianPerimeter_toReal_mul_norm (n := n) (A := A) i φ hfin)

@[simp] lemma coordDistDerivCLM_apply
    (A : Set (Fin n → ℝ)) (hA : MeasurableSet A) (i : Fin n)
    (hfin : gaussianPerimeter (n := n) A ≠ ⊤) (φ : C1cScalar n) :
    coordDistDerivCLM (n := n) (A := A) hA i hfin φ = coordDistDeriv (n := n) (A := A) i φ := rfl

lemma opNorm_coordDistDerivCLM_le
    (A : Set (Fin n → ℝ)) (hA : MeasurableSet A) (i : Fin n)
    (hfin : gaussianPerimeter (n := n) A ≠ ⊤) :
    ‖coordDistDerivCLM (n := n) (A := A) hA i hfin‖ ≤ (gaussianPerimeter (n := n) A).toReal := by
  -- This is immediate from the pointwise bound used to define `mkContinuous`.
  refine ContinuousLinearMap.opNorm_le_bound (coordDistDerivCLM (n := n) (A := A) hA i hfin)
    (hMp := by exact ENNReal.toReal_nonneg) ?_
  intro φ
  have :=
    abs_coordDistDeriv_le_gaussianPerimeter_toReal_mul_norm (n := n) (A := A) i φ hfin
  simpa [Real.norm_eq_abs, mul_assoc] using this

/-!
## Coordinate signed-measure representation

This section proves that there is a measure `μ` and a density `g` with `|g| ≤ 1` such that
`coordDistDeriv A i φ = ∫ φ g dμ` for all compactly supported `C¹` tests `φ`, with the total mass
of `μ` bounded by `gaussianPerimeter A`.
-/

/-- Signed Riesz–Markov–Kakutani representation of the coordinate functional: for measurable `A`
of finite Gaussian perimeter, there are a continuous linear functional `Λ0` on `C₀` extending
`coordDistDeriv A i`, with `‖Λ0‖ ≤ (gaussianPerimeter A).toReal`, and finite regular measures
`μPlus`, `μMinus` with `Λ0 f = ∫ f dμPlus - ∫ f dμMinus` for all `f ∈ C₀`. -/

theorem exists_coord_measure_sub_measure_of_finitePerimeter_aux
    (A : Set (Fin n → ℝ)) (hA : MeasurableSet A) (i : Fin n)
    (hfin : gaussianPerimeter (n := n) A ≠ ⊤) :
    ∃ (Λ0 : C₀((Fin n → ℝ), ℝ) →L[ℝ] ℝ) (μPlus μMinus : MeasureTheory.Measure (Fin n → ℝ)),
      MeasureTheory.IsFiniteMeasure μPlus ∧ MeasureTheory.IsFiniteMeasure μMinus ∧
        MeasureTheory.Measure.Regular μPlus ∧ MeasureTheory.Measure.Regular μMinus ∧
        (∀ φ : C1cScalar n, Λ0 (C1cScalar.toC0 (n := n) φ) = coordDistDeriv (n := n) (A := A) i φ) ∧
        (‖Λ0‖ ≤ (gaussianPerimeter (n := n) A).toReal) ∧
        (∀ f : C₀((Fin n → ℝ), ℝ),
          Λ0 f = (∫ x, f x ∂μPlus) - (∫ x, f x ∂μMinus)) := by
  classical
  -- Step 1: extend `coordDistDerivCLM : C¹_c →L ℝ` to `C₀ →L ℝ` using density.
  let Λc : C1cScalar n →L[ℝ] ℝ :=
    coordDistDerivCLM (n := n) (A := A) hA i hfin
  let e : C1cScalar n →L[ℝ] C₀((Fin n → ℝ), ℝ) :=
    C1cScalar.toC0CLM n
  have he_dense : DenseRange e := by
    change DenseRange (fun φ : C1cScalar n => C1cScalar.toC0 (n := n) φ)
    exact C1cScalar.denseRange_toC0 (n := n)
  have he_ui : IsUniformInducing e := by
    simpa [e] using (C1cScalar.isUniformInducing_toC0CLM (n := n))

  let Λ0 : C₀((Fin n → ℝ), ℝ) →L[ℝ] ℝ := Λc.extend e

  have hΛ0_on_tests :
      ∀ φ : C1cScalar n, Λ0 (C1cScalar.toC0 (n := n) φ) = coordDistDeriv (n := n) (A := A) i φ := by
    intro φ
    have := ContinuousLinearMap.extend_eq (f := Λc) (e := e) he_dense he_ui φ
    simpa [Λ0, Λc, e, C1cScalar.toC0CLM_apply] using this

  have hΛ0_opNorm_le : ‖Λ0‖ ≤ (gaussianPerimeter (n := n) A).toReal := by
    -- `toC0CLM` is an isometry, so the extension does not increase the operator norm.
    have hΛ0_le : ‖Λ0‖ ≤ ‖Λc‖ := by
      refine ContinuousLinearMap.opNorm_le_bound Λ0 (norm_nonneg _) ?_
      intro f
      -- It suffices to prove the estimate on the dense range of `e`.
      have hclosed :
          IsClosed {f : C₀((Fin n → ℝ), ℝ) | ‖Λ0 f‖ ≤ ‖Λc‖ * ‖f‖} := by
        exact isClosed_le ((Λ0.continuous).norm) (continuous_const.mul continuous_norm)
      have hrange :
          ∀ φ : C1cScalar n, ‖Λ0 (e φ)‖ ≤ ‖Λc‖ * ‖e φ‖ := by
        intro φ
        have hEq : Λ0 (e φ) = Λc φ := by
          simpa [Λ0] using (ContinuousLinearMap.extend_eq (f := Λc) (e := e) he_dense he_ui φ)
        have hnorm : ‖e φ‖ = ‖φ‖ := by
          simpa [e, C1cScalar.toC0CLM_apply] using (C1cScalar.norm_toC0_eq_norm (n := n) φ)
        calc
          ‖Λ0 (e φ)‖ = ‖Λc φ‖ := by simp [hEq]
          _ ≤ ‖Λc‖ * ‖φ‖ := by
            simpa using (Λc.le_opNorm φ)
          _ = ‖Λc‖ * ‖e φ‖ := by simp [hnorm]
      -- Now extend from `range e` to all of `C₀` by closedness.
      have hall :
          ∀ f : C₀((Fin n → ℝ), ℝ), ‖Λ0 f‖ ≤ ‖Λc‖ * ‖f‖ := by
        refine isClosed_property he_dense hclosed ?_
        intro φ
        simpa using hrange φ
      simpa using hall f
    have h2 : ‖Λc‖ ≤ (gaussianPerimeter (n := n) A).toReal := by
      simpa [Λc] using (opNorm_coordDistDerivCLM_le (n := n) (A := A) hA i hfin)
    exact le_trans hΛ0_le h2

  -- Step 2: signed RMK on `C₀` gives `μPlus, μMinus`.
  rcases SignedRMK.exists_measure_sub_measure_of_clm (X := (Fin n → ℝ)) (Λ := Λ0) with
    ⟨μPlus, μMinus, hμPlus_fin, hμMinus_fin, hμPlus_reg, hμMinus_reg, hrepr⟩

  refine ⟨Λ0, μPlus, μMinus, hμPlus_fin, hμMinus_fin, hμPlus_reg, hμMinus_reg,
    hΛ0_on_tests, hΛ0_opNorm_le, ?_⟩
  intro f
  simpa using hrepr f

/-- Coordinate representation by total variation: for measurable `A` of finite Gaussian
perimeter, there are a regular measure `μ` and an a.e. strongly measurable density `g` with
`|g| ≤ 1` `μ`-a.e., such that `coordDistDeriv A i φ = ∫ φ g dμ` for every `C¹_c` test `φ` and
`μ s ≤ gaussianPerimeter A` for every measurable `s`.

The measure `μ` is the total variation of the signed measure from
`exists_coord_measure_sub_measure_of_finitePerimeter_aux` and `g` its Radon–Nikodym density; the
mass bound comes from the norm bound on the `C₀` extension. -/

theorem exists_coord_signedMeasure_of_finitePerimeter_totalVariation
    (A : Set (Fin n → ℝ)) (hA : MeasurableSet A) (i : Fin n)
    (hfin : gaussianPerimeter (n := n) A ≠ ⊤) :
    ∃ (μ : MeasureTheory.Measure (Fin n → ℝ)) (g : (Fin n → ℝ) → ℝ),
      (∀ φ : C1cScalar n,
          coordDistDeriv (n := n) (A := A) i φ =
            ∫ x : Fin n → ℝ, (φ x) * (g x) ∂μ) ∧
        (∀ᵐ x ∂μ, |g x| ≤ 1) ∧
        MeasureTheory.AEStronglyMeasurable g μ ∧
        MeasureTheory.Measure.Regular μ ∧
        (∀ s : Set (Fin n → ℝ), MeasurableSet s → μ s ≤ gaussianPerimeter (n := n) A) := by
  classical
  rcases exists_coord_measure_sub_measure_of_finitePerimeter_aux (n := n) (A := A) hA i hfin with
    ⟨Λ0, μPlus, μMinus, hμPlusFin, hμMinusFin, hμPlusReg, hμMinusReg,
      hΛ0_on_tests, hΛ0_opNorm, hΛ0_repr⟩
  let : MeasureTheory.IsFiniteMeasure μPlus := hμPlusFin
  let : MeasureTheory.IsFiniteMeasure μMinus := hμMinusFin

  let sSM : MeasureTheory.SignedMeasure (Fin n → ℝ) := μPlus.toSignedMeasure - μMinus.toSignedMeasure
  let μ : MeasureTheory.Measure (Fin n → ℝ) := sSM.totalVariation
  let g : (Fin n → ℝ) → ℝ := fun x => sSM.rnDeriv μ x

  have habs_g : ∀ᵐ x ∂μ, |g x| ≤ 1 := by
    simpa [μ, g] using (SignedMeasure.ae_abs_rnDeriv_totalVariation_le_one (s := sSM))

  have hmeas_g : MeasureTheory.AEStronglyMeasurable g μ := by
    have hg : Measurable g := by
      simpa [g, μ] using (MeasureTheory.SignedMeasure.measurable_rnDeriv (s := sSM) (μ := μ))
    exact hg.stronglyMeasurable.aestronglyMeasurable

  have hμ_reg : MeasureTheory.Measure.Regular μ := by
    dsimp [μ]
    have : MeasureTheory.Measure.Regular sSM.toJordanDecomposition.posPart := by infer_instance
    have : MeasureTheory.Measure.Regular sSM.toJordanDecomposition.negPart := by infer_instance
    simpa [MeasureTheory.SignedMeasure.totalVariation] using
      (show MeasureTheory.Measure.Regular
          (sSM.toJordanDecomposition.posPart + sSM.toJordanDecomposition.negPart) from
        (by infer_instance))

  have hs_repr : ∀ f : C₀((Fin n → ℝ), ℝ),
      Λ0 f = SignedMeasure.c0SignedIntegralCLM (X := (Fin n → ℝ)) sSM f := by
    intro f
    have hEq :=
      congrArg (fun T => T f)
        (SignedRMK.clm_eq_c0SignedIntegralCLM_of_repr (X := (Fin n → ℝ)) (Λ := Λ0)
          (μPlus := μPlus) (μMinus := μMinus) hΛ0_repr)
    simpa [ForMathlib.SignedMeasure.c0SignedIntegralCLM_apply, sSM] using hEq

  have hcoord :
      ∀ φ : C1cScalar n,
        coordDistDeriv (n := n) (A := A) i φ = ∫ x, (φ x) * (g x) ∂μ := by
    intro φ
    have h0 : Λ0 (C1cScalar.toC0 (n := n) φ) = coordDistDeriv (n := n) (A := A) i φ :=
      hΛ0_on_tests φ
    have h1 :
        coordDistDeriv (n := n) (A := A) i φ =
          SignedMeasure.c0SignedIntegralCLM (X := (Fin n → ℝ)) sSM (C1cScalar.toC0 (n := n) φ) := by
      have hrepr := (hs_repr (C1cScalar.toC0 (n := n) φ))
      calc
        coordDistDeriv (n := n) (A := A) i φ = Λ0 (C1cScalar.toC0 (n := n) φ) := by
          simp [h0]
        _ = SignedMeasure.c0SignedIntegralCLM (X := (Fin n → ℝ)) sSM (C1cScalar.toC0 (n := n) φ) := by
          simp [hrepr]
    have hRN :
        SignedMeasure.c0SignedIntegralCLM (X := (Fin n → ℝ)) sSM (C1cScalar.toC0 (n := n) φ) =
          ∫ x, (g x) * (C1cScalar.toC0 (n := n) φ) x ∂μ := by
      have hEq :=
        congrArg (fun T => T (C1cScalar.toC0 (n := n) φ))
          (SignedMeasure.c0SignedIntegralCLM_rnDeriv_eq_c0SignedIntegralCLM (X := (Fin n → ℝ)) sSM)
      simp only [SignedMeasure.c0SignedIntegralCLM_rnDeriv_apply, C1cScalar.toC0_apply, mul_comm,
        SignedMeasure.c0SignedIntegralCLM_apply] at hEq
      simpa [μ, g, mul_assoc, mul_left_comm, mul_comm] using hEq.symm
    have : coordDistDeriv (n := n) (A := A) i φ =
        ∫ x, (g x) * (C1cScalar.toC0 (n := n) φ) x ∂μ := by
      simpa [h1] using (Eq.trans h1 hRN)
    simpa [mul_comm, μ, g] using this

  refine ⟨μ, g, hcoord, habs_g, hmeas_g, hμ_reg, ?_⟩
  intro s hs
  have hs_tv :
      ‖SignedMeasure.c0SignedIntegralCLM (X := (Fin n → ℝ)) sSM‖ =
        sSM.totalVariation.real Set.univ := by
    simpa using
      (SignedMeasure.opNorm_c0SignedIntegralCLM_eq_totalVariation_real_univ_of_regular
        (X := (Fin n → ℝ)) sSM)
  have hnorm :
      ‖SignedMeasure.c0SignedIntegralCLM (X := (Fin n → ℝ)) sSM‖ ≤ (gaussianPerimeter (n := n) A).toReal := by
    have : (SignedMeasure.c0SignedIntegralCLM (X := (Fin n → ℝ)) sSM) = Λ0 := by
      ext f
      simp only [SignedMeasure.c0SignedIntegralCLM_apply, hs_repr f]
    simpa [this] using hΛ0_opNorm
  have htv_le : sSM.totalVariation Set.univ ≤ ENNReal.ofReal (gaussianPerimeter (n := n) A).toReal := by
    have hreal :
        sSM.totalVariation.real Set.univ ≤ (gaussianPerimeter (n := n) A).toReal := by
      have : sSM.totalVariation.real Set.univ =
          ‖SignedMeasure.c0SignedIntegralCLM (X := (Fin n → ℝ)) sSM‖ := by
        simp only [hs_tv]
      simpa [this] using hnorm
    have htop : sSM.totalVariation Set.univ ≠ (⊤ : ENNReal) := by
      have hpos : sSM.toJordanDecomposition.posPart Set.univ ≠ (⊤ : ENNReal) := by
        simp only [ne_eq, MeasureTheory.measure_ne_top, not_false_eq_true]
      have hneg : sSM.toJordanDecomposition.negPart Set.univ ≠ (⊤ : ENNReal) := by
        simp only [ne_eq, MeasureTheory.measure_ne_top, not_false_eq_true]
      have hsum :
          sSM.toJordanDecomposition.posPart Set.univ +
              sSM.toJordanDecomposition.negPart Set.univ ≠ (⊤ : ENNReal) :=
        ENNReal.add_ne_top.2 ⟨hpos, hneg⟩
      simp only [MeasureTheory.SignedMeasure.totalVariation, MeasureTheory.Measure.coe_add, Pi.add_apply, ne_eq,
        ENNReal.add_eq_top, MeasureTheory.measure_ne_top, or_self, not_false_eq_true]
    have hnonneg : 0 ≤ (gaussianPerimeter (n := n) A).toReal := by
      simp only [ENNReal.toReal_nonneg]
    have hreal' :
        (sSM.totalVariation Set.univ).toReal ≤ (gaussianPerimeter (n := n) A).toReal := by
      simpa [MeasureTheory.Measure.real] using hreal
    exact (ENNReal.le_ofReal_iff_toReal_le htop hnonneg).2 hreal'
  have hμle : μ s ≤ μ Set.univ := MeasureTheory.measure_mono (by simp only [Set.subset_univ])
  have hμuniv : μ Set.univ ≤ gaussianPerimeter (n := n) A := by
    have : ENNReal.ofReal (gaussianPerimeter (n := n) A).toReal = gaussianPerimeter (n := n) A := by
      simp only [ENNReal.ofReal_toReal hfin]
    simpa [μ, this] using (le_trans htv_le (le_of_eq this))
  exact le_trans hμle hμuniv
/-- Coordinate measure representation for a measurable set `A` of finite Gaussian perimeter: a
regular measure `μ` and a density `g` with `|g| ≤ 1` `μ`-a.e. such that
`coordDistDeriv A i φ = ∫ φ g dμ` for every `C¹_c` test `φ`, and `μ s ≤ gaussianPerimeter A` for
every measurable `s`. -/

theorem exists_coord_signedMeasure_of_finitePerimeter
    (A : Set (Fin n → ℝ)) (hA : MeasurableSet A) (i : Fin n)
    (hfin : gaussianPerimeter (n := n) A ≠ ⊤) :
    ∃ (μ : MeasureTheory.Measure (Fin n → ℝ)) (g : (Fin n → ℝ) → ℝ),
      (∀ φ : C1cScalar n,
          coordDistDeriv (n := n) (A := A) i φ =
            ∫ x : Fin n → ℝ, (φ x) * (g x) ∂μ) ∧
        (∀ᵐ x ∂μ, |g x| ≤ 1) ∧
        MeasureTheory.Measure.Regular μ ∧
        (∀ s : Set (Fin n → ℝ), MeasurableSet s → μ s ≤ gaussianPerimeter (n := n) A) := by
  classical
  rcases exists_coord_signedMeasure_of_finitePerimeter_totalVariation (n := n) (A := A) hA i hfin with
    ⟨μ, g, hcoord, habs, _hg_meas, hμ_reg, hμ_le⟩
  exact ⟨μ, g, hcoord, habs, hμ_reg, hμ_le⟩

/-- `exists_coord_signedMeasure_of_finitePerimeter` with, in addition, a.e. strong measurability
of the density `g`. -/

theorem exists_coord_signedMeasure
    (A : Set (Fin n → ℝ)) (hA : MeasurableSet A) (i : Fin n)
    (hfin : gaussianPerimeter (n := n) A ≠ ⊤) :
    ∃ (μ : MeasureTheory.Measure (Fin n → ℝ)) (g : (Fin n → ℝ) → ℝ),
      (∀ φ : C1cScalar n,
          coordDistDeriv (n := n) (A := A) i φ =
            ∫ x : Fin n → ℝ, (φ x) * (g x) ∂μ) ∧
        (∀ᵐ x ∂μ, |g x| ≤ 1) ∧
        MeasureTheory.AEStronglyMeasurable g μ ∧
        MeasureTheory.Measure.Regular μ ∧
        (∀ s : Set (Fin n → ℝ), MeasurableSet s → μ s ≤ gaussianPerimeter (n := n) A) := by
  simpa using
    (exists_coord_signedMeasure_of_finitePerimeter_totalVariation
      (n := n) (A := A) hA (i := i) (hfin := hfin))

/-- Signed Riesz–Markov–Kakutani representation of the coordinate functional: the extension
`Λ0` of `coordDistDeriv A i` to `C₀`, with operator norm at most the Gaussian perimeter, is the
difference of integrals against two finite regular measures. -/

theorem exists_coord_measure_sub_measure_of_finitePerimeter
    (A : Set (Fin n → ℝ)) (hA : MeasurableSet A) (i : Fin n)
    (hfin : gaussianPerimeter (n := n) A ≠ ⊤) :
    ∃ (Λ0 : C₀((Fin n → ℝ), ℝ) →L[ℝ] ℝ) (μPlus μMinus : MeasureTheory.Measure (Fin n → ℝ)),
      MeasureTheory.IsFiniteMeasure μPlus ∧ MeasureTheory.IsFiniteMeasure μMinus ∧
        MeasureTheory.Measure.Regular μPlus ∧ MeasureTheory.Measure.Regular μMinus ∧
        (∀ φ : C1cScalar n, Λ0 (C1cScalar.toC0 (n := n) φ) = coordDistDeriv (n := n) (A := A) i φ) ∧
        (‖Λ0‖ ≤ (gaussianPerimeter (n := n) A).toReal) ∧
        (∀ f : C₀((Fin n → ℝ), ℝ),
          Λ0 f = (∫ x, f x ∂μPlus) - (∫ x, f x ∂μMinus)) := by
  simpa using
    (exists_coord_measure_sub_measure_of_finitePerimeter_aux (n := n) (A := A) hA i hfin)

end

end Gaussian
