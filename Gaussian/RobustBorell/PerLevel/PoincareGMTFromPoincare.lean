import Gaussian.RobustBorell.Poincare.HermiteData
import Gaussian.Hermite.Expansion.CoefficientBound

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

variable {n : ℕ}

noncomputable section

/-!
# Two-function Poincaré inequality with correlated gradients

The analytic Poincaré step behind the per-level argument of Section 6 of Mossel–Neeman, *Robust
optimality of Gaussian noise stability*. From the Hermite-expansion lemma
`poincare_gradient_correlated`: if `v` and `w` satisfy `HermitePoincareData` and have the same
Gaussian mean, then

`E[(v - w)²] ≤ (1/(1-ρ)) · E_ρ[|∇v(X) - ∇w(Y)|²]`,

where `(X, Y)` is a `ρ`-correlated Gaussian pair. The file also proves the versions without the
equal-mean hypothesis, with `v - w` replaced by `v - w - (E v - E w)`, or with the coarser bound
`(2/(1-ρ)) · E_ρ[...] + 2 (E v - E w)²`.

This is the function-level form of the per-level set inequality; the paper applies it to smooth
approximations of indicator functions of level sets and passes to finite-perimeter limits.
-/

/--
For `v`, `w` with `HermitePoincareData` and equal Gaussian means, and `0 < ρ < 1`,
`E[(v - w)²] ≤ (1/(1-ρ)) · E_ρ[|∇v(X) - ∇w(Y)|²]`.

The proof applies `poincare_gradient_correlated` to `v` and `w` with their common linear part
removed, and uses `(p - q)² ≤ 2(p² + q²)`.
-/
theorem l2dist_sq_le_one_div_one_sub_rho_mul_gradDiffEnergy_of_expectedValue_eq
    (v w : (Fin n → ℝ) → ℝ)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (hvData : HermitePoincareData n v)
    (hwData : HermitePoincareData n w)
    (hmean : expectedValue (n := n) v = expectedValue (n := n) w) :
    expectedValue (n := n) (fun x => (v x - w x) ^ 2) ≤
      (1 / (1 - ρ)) *
        gaussianExpectation ρ (fun x y => ∑ i, (gradient' v x i - gradient' w y i) ^ 2) := by
  classical
  let μ := gaussianPi n
  -- The vector `a = (E ∇v + E ∇w) / 2`, in the normal form that `simp` gives the statement of
  -- `poincare_gradient_correlated`.
  let a : Fin n → ℝ := fun i => (expectedGradient v i + expectedGradient w i) * (2⁻¹ : ℝ)
  let lin (u : (Fin n → ℝ) → ℝ) : (Fin n → ℝ) → ℝ :=
    fun x => u x - (∑ i : Fin n, x i * a i) - expectedValue (n := n) u
  have hlin_memLp (u : (Fin n → ℝ) → ℝ) (hu_L2 : MemLp u 2 μ) : MemLp (lin u) 2 μ := by
    have hcoord (i : Fin n) : MemLp (fun x : Fin n → ℝ => x i) 2 μ :=
      memLp_coord_gaussianPi (n := n) i
    have hsum : MemLp (fun x : Fin n → ℝ => ∑ i : Fin n, x i * a i) 2 μ := by
      refine MeasureTheory.memLp_finsetSum (p := (2 : ENNReal)) (μ := μ) Finset.univ ?_
      intro i hi
      have hi' : MemLp (fun x : Fin n → ℝ => (a i) * x i) 2 μ :=
        (hcoord i).const_smul (a i)
      simpa [smul_eq_mul, mul_assoc, mul_comm, mul_left_comm] using hi'
    have hconst :
        MemLp (fun _ : Fin n → ℝ => expectedValue (n := n) u) 2 μ := by
      simpa using
        (MeasureTheory.memLp_const (p := (2 : ENNReal)) (μ := μ) (expectedValue (n := n) u))
    change MemLp
      ((u - (fun x : Fin n → ℝ => ∑ i : Fin n, x i * a i)) -
        fun _ : Fin n → ℝ => expectedValue (n := n) u) 2 μ
    exact (hu_L2.sub hsum).sub hconst
  have hv_lin_L2 : MemLp (lin v) 2 μ := hlin_memLp v hvData.memLp
  have hw_lin_L2 : MemLp (lin w) 2 μ := hlin_memLp w hwData.memLp

  have hpoincare :
      expectedValue (n := n) (fun x => (lin v x) ^ 2) +
        expectedValue (n := n) (fun x => (lin w x) ^ 2) ≤
        (1 / (2 * (1 - ρ))) *
          gaussianExpectation ρ (fun x y => ∑ i, (gradient' v x i - gradient' w y i) ^ 2) := by
    simpa [a, lin, mul_add, sub_eq_add_neg, add_assoc, add_left_comm, add_comm,
      mul_assoc, mul_left_comm, mul_comm] using
      (poincare_gradient_correlated (n := n) (v := v) (w := w) (ρ := ρ) (hρ := hρ)
        (hv_L2 := hvData.memLp) (hw_L2 := hwData.memLp)
        (hgradv_L2 := hvData.gradMemLp) (hgradw_L2 := hwData.gradMemLp)
        (hv_deg1 := hvData.deg1) (hw_deg1 := hwData.deg1)
        (hv_gradCoeff := hvData.gradCoeff) (hw_gradCoeff := hwData.gradCoeff))

  have hsub_eq : (fun x => (v x - w x) ^ 2) = fun x => (lin v x - lin w x) ^ 2 := by
    funext x
    have : v x - w x = lin v x - lin w x := by
      -- Expand `lin` and use the matching-mean hypothesis.
      simp [lin, a, hmean, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
    simp [this]

  have hpoint :
      (fun x => (lin v x - lin w x) ^ 2) ≤ᵐ[μ]
        fun x => 2 * (lin v x) ^ 2 + 2 * (lin w x) ^ 2 := by
    refine Filter.Eventually.of_forall ?_
    intro x
    -- `2*v^2 + 2*w^2 - (v-w)^2 = (v+w)^2 ≥ 0`.
    have hnonneg : 0 ≤ (lin v x + lin w x) ^ 2 := sq_nonneg _
    have hid :
        2 * (lin v x) ^ 2 + 2 * (lin w x) ^ 2 - (lin v x - lin w x) ^ 2 =
          (lin v x + lin w x) ^ 2 := by
      ring
    have : 0 ≤ 2 * (lin v x) ^ 2 + 2 * (lin w x) ^ 2 - (lin v x - lin w x) ^ 2 := by
      simpa [hid] using hnonneg
    linarith

  have hInt_lin :
      Integrable (fun x => (lin v x) ^ 2) μ :=
    MeasureTheory.MemLp.integrable_sq (μ := μ) hv_lin_L2
  have hInt_win :
      Integrable (fun x => (lin w x) ^ 2) μ :=
    MeasureTheory.MemLp.integrable_sq (μ := μ) hw_lin_L2
  have hInt_sub :
      Integrable (fun x => (lin v x - lin w x) ^ 2) μ :=
    MeasureTheory.MemLp.integrable_sq (μ := μ) (hv_lin_L2.sub hw_lin_L2)

  have hmono :
      expectedValue (n := n) (fun x => (lin v x - lin w x) ^ 2) ≤
        expectedValue (n := n) (fun x => 2 * (lin v x) ^ 2 + 2 * (lin w x) ^ 2) := by
    -- `expectedValue` is the Gaussian integral.
    change
      (∫ x, (lin v x - lin w x) ^ 2 ∂μ) ≤
        ∫ x, 2 * (lin v x) ^ 2 + 2 * (lin w x) ^ 2 ∂μ
    exact
      MeasureTheory.integral_mono_ae (μ := μ) hInt_sub
        (hInt_lin.const_mul 2 |>.add (hInt_win.const_mul 2))
        hpoint

  have hlin_rhs :
      expectedValue (n := n) (fun x => 2 * (lin v x) ^ 2 + 2 * (lin w x) ^ 2) =
        2 * (expectedValue (n := n) (fun x => (lin v x) ^ 2) +
          expectedValue (n := n) (fun x => (lin w x) ^ 2)) := by
    -- Expand `expectedValue` and use linearity of the integral.
    unfold expectedValue gaussianMean
    have hadd :
        (∫ x : Fin n → ℝ, 2 * (lin v x) ^ 2 + 2 * (lin w x) ^ 2 ∂μ) =
          (∫ x : Fin n → ℝ, 2 * (lin v x) ^ 2 ∂μ) +
            ∫ x : Fin n → ℝ, 2 * (lin w x) ^ 2 ∂μ :=
      MeasureTheory.integral_add (hInt_lin.const_mul 2) (hInt_win.const_mul 2)
    have hv' :
        (∫ x : Fin n → ℝ, 2 * (lin v x) ^ 2 ∂μ) = 2 * ∫ x : Fin n → ℝ, (lin v x) ^ 2 ∂μ := by
      simpa [mul_assoc] using
        (MeasureTheory.integral_const_mul (μ := μ) (r := (2 : ℝ))
          (f := fun x : Fin n → ℝ => (lin v x) ^ 2))
    have hw' :
        (∫ x : Fin n → ℝ, 2 * (lin w x) ^ 2 ∂μ) = 2 * ∫ x : Fin n → ℝ, (lin w x) ^ 2 ∂μ := by
      simpa [mul_assoc] using
        (MeasureTheory.integral_const_mul (μ := μ) (r := (2 : ℝ))
          (f := fun x : Fin n → ℝ => (lin w x) ^ 2))
    have hI :
        (∫ x : Fin n → ℝ, 2 * (lin v x) ^ 2 + 2 * (lin w x) ^ 2 ∂μ) =
          (2 * ∫ x : Fin n → ℝ, (lin v x) ^ 2 ∂μ) + (2 * ∫ x : Fin n → ℝ, (lin w x) ^ 2 ∂μ) := by
      calc
        (∫ x : Fin n → ℝ, 2 * (lin v x) ^ 2 + 2 * (lin w x) ^ 2 ∂μ)
            = (∫ x : Fin n → ℝ, 2 * (lin v x) ^ 2 ∂μ) + ∫ x : Fin n → ℝ, 2 * (lin w x) ^ 2 ∂μ := hadd
        _ = (2 * ∫ x : Fin n → ℝ, (lin v x) ^ 2 ∂μ) + (2 * ∫ x : Fin n → ℝ, (lin w x) ^ 2 ∂μ) := by
              simp [hv', hw']
    calc
      (∫ x : Fin n → ℝ, 2 * (lin v x) ^ 2 + 2 * (lin w x) ^ 2 ∂μ)
          = (2 * ∫ x : Fin n → ℝ, (lin v x) ^ 2 ∂μ) + (2 * ∫ x : Fin n → ℝ, (lin w x) ^ 2 ∂μ) := hI
      _ = 2 * ((∫ x : Fin n → ℝ, (lin v x) ^ 2 ∂μ) + ∫ x : Fin n → ℝ, (lin w x) ^ 2 ∂μ) := by ring

  have hlin_bound :
      expectedValue (n := n) (fun x => (lin v x - lin w x) ^ 2) ≤
        (1 / (1 - ρ)) *
          gaussianExpectation ρ (fun x y => ∑ i, (gradient' v x i - gradient' w y i) ^ 2) := by
    have h2 : (2 : ℝ) * (1 / (2 * (1 - ρ))) = (1 / (1 - ρ)) := by
      have hne : (2 * (1 - ρ)) ≠ 0 := by nlinarith [hρ.2]
      field_simp [hne]
    calc
      expectedValue (n := n) (fun x => (lin v x - lin w x) ^ 2)
          ≤ expectedValue (n := n) (fun x => 2 * (lin v x) ^ 2 + 2 * (lin w x) ^ 2) := hmono
      _ = 2 * (expectedValue (n := n) (fun x => (lin v x) ^ 2) +
          expectedValue (n := n) (fun x => (lin w x) ^ 2)) := hlin_rhs
      _ ≤ 2 * ((1 / (2 * (1 - ρ))) *
          gaussianExpectation ρ (fun x y => ∑ i, (gradient' v x i - gradient' w y i) ^ 2)) := by
            exact mul_le_mul_of_nonneg_left hpoincare (by norm_num)
      _ = (1 / (1 - ρ)) *
          gaussianExpectation ρ (fun x y => ∑ i, (gradient' v x i - gradient' w y i) ^ 2) := by
            have hne : (1 - ρ) ≠ 0 := by nlinarith [hρ.2]
            field_simp [hne]

  simpa [hsub_eq] using hlin_bound

/-!
## Mean-mismatch variants

The paper's two-function Poincaré lemma is phrased after subtracting the individual means `E v`
and `E w`, so it does not need the hypothesis `E v = E w`. The next lemma is this form of
`l2dist_sq_le_one_div_one_sub_rho_mul_gradDiffEnergy_of_expectedValue_eq`.
-/

/--
`L²` control without equal means, after subtracting the mean difference: for `0 < ρ < 1`,

`E[(v-w-(E v - E w))²] ≤ (1/(1-ρ)) * E_ρ[|∇v(X) - ∇w(Y)|²]`.

This is the form of the paper's Poincaré step.
-/
theorem l2dist_sq_sub_meanDiff_le_one_div_one_sub_rho_mul_gradDiffEnergy
    (v w : (Fin n → ℝ) → ℝ)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (hvData : HermitePoincareData n v)
    (hwData : HermitePoincareData n w) :
    expectedValue (n := n)
        (fun x => (v x - w x - (expectedValue (n := n) v - expectedValue (n := n) w)) ^ 2) ≤
      (1 / (1 - ρ)) *
        gaussianExpectation ρ (fun x y => ∑ i, (gradient' v x i - gradient' w y i) ^ 2) := by
  classical
  let μ := gaussianPi n
  -- The vector `a = (E ∇v + E ∇w) / 2`, in the normal form that `simp` gives the statement of
  -- `poincare_gradient_correlated`.
  let a : Fin n → ℝ := fun i => (expectedGradient v i + expectedGradient w i) * (2⁻¹ : ℝ)
  let lin (u : (Fin n → ℝ) → ℝ) : (Fin n → ℝ) → ℝ :=
    fun x => u x - (∑ i : Fin n, x i * a i) - expectedValue (n := n) u
  have hlin_memLp (u : (Fin n → ℝ) → ℝ) (hu_L2 : MemLp u 2 μ) : MemLp (lin u) 2 μ := by
    have hcoord (i : Fin n) : MemLp (fun x : Fin n → ℝ => x i) 2 μ :=
      memLp_coord_gaussianPi (n := n) i
    have hsum : MemLp (fun x : Fin n → ℝ => ∑ i : Fin n, x i * a i) 2 μ := by
      refine MeasureTheory.memLp_finsetSum (p := (2 : ENNReal)) (μ := μ) Finset.univ ?_
      intro i hi
      have hi' : MemLp (fun x : Fin n → ℝ => (a i) * x i) 2 μ :=
        (hcoord i).const_smul (a i)
      simpa [smul_eq_mul, mul_assoc, mul_comm, mul_left_comm] using hi'
    have hconst :
        MemLp (fun _ : Fin n → ℝ => expectedValue (n := n) u) 2 μ := by
      simpa using
        (MeasureTheory.memLp_const (p := (2 : ENNReal)) (μ := μ) (expectedValue (n := n) u))
    change MemLp
      ((u - (fun x : Fin n → ℝ => ∑ i : Fin n, x i * a i)) -
        fun _ : Fin n → ℝ => expectedValue (n := n) u) 2 μ
    exact (hu_L2.sub hsum).sub hconst
  have hv_lin_L2 : MemLp (lin v) 2 μ := hlin_memLp v hvData.memLp
  have hw_lin_L2 : MemLp (lin w) 2 μ := hlin_memLp w hwData.memLp

  have hpoincare :
      expectedValue (n := n) (fun x => (lin v x) ^ 2) +
        expectedValue (n := n) (fun x => (lin w x) ^ 2) ≤
        (1 / (2 * (1 - ρ))) *
          gaussianExpectation ρ (fun x y => ∑ i, (gradient' v x i - gradient' w y i) ^ 2) := by
    simpa [a, lin, mul_add, sub_eq_add_neg, add_assoc, add_left_comm, add_comm,
      mul_assoc, mul_left_comm, mul_comm] using
      (poincare_gradient_correlated (n := n) (v := v) (w := w) (ρ := ρ) (hρ := hρ)
        (hv_L2 := hvData.memLp) (hw_L2 := hwData.memLp)
        (hgradv_L2 := hvData.gradMemLp) (hgradw_L2 := hwData.gradMemLp)
        (hv_deg1 := hvData.deg1) (hw_deg1 := hwData.deg1)
        (hv_gradCoeff := hvData.gradCoeff) (hw_gradCoeff := hwData.gradCoeff))

  have hsub_eq :
      (fun x =>
          (v x - w x - (expectedValue (n := n) v - expectedValue (n := n) w)) ^ 2) =
        fun x => (lin v x - lin w x) ^ 2 := by
    funext x
    -- Expand `lin` and cancel the linear part.
    simp [lin, a, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]

  have hpoint :
      (fun x => (lin v x - lin w x) ^ 2) ≤ᵐ[μ]
        fun x => 2 * (lin v x) ^ 2 + 2 * (lin w x) ^ 2 := by
    refine Filter.Eventually.of_forall ?_
    intro x
    -- `2*v^2 + 2*w^2 - (v-w)^2 = (v+w)^2 ≥ 0`.
    have hnonneg : 0 ≤ (lin v x + lin w x) ^ 2 := sq_nonneg _
    have hid :
        2 * (lin v x) ^ 2 + 2 * (lin w x) ^ 2 - (lin v x - lin w x) ^ 2 =
          (lin v x + lin w x) ^ 2 := by
      ring
    have : 0 ≤ 2 * (lin v x) ^ 2 + 2 * (lin w x) ^ 2 - (lin v x - lin w x) ^ 2 := by
      simpa [hid] using hnonneg
    linarith

  have hInt_lin :
      Integrable (fun x => (lin v x) ^ 2) μ :=
    MeasureTheory.MemLp.integrable_sq (μ := μ) hv_lin_L2
  have hInt_win :
      Integrable (fun x => (lin w x) ^ 2) μ :=
    MeasureTheory.MemLp.integrable_sq (μ := μ) hw_lin_L2
  have hInt_sub :
      Integrable (fun x => (lin v x - lin w x) ^ 2) μ :=
    MeasureTheory.MemLp.integrable_sq (μ := μ) (hv_lin_L2.sub hw_lin_L2)

  have hmono :
      expectedValue (n := n) (fun x => (lin v x - lin w x) ^ 2) ≤
        expectedValue (n := n) (fun x => 2 * (lin v x) ^ 2 + 2 * (lin w x) ^ 2) := by
    -- `expectedValue` is the Gaussian integral.
    change
      (∫ x, (lin v x - lin w x) ^ 2 ∂μ) ≤
        ∫ x, 2 * (lin v x) ^ 2 + 2 * (lin w x) ^ 2 ∂μ
    exact
      MeasureTheory.integral_mono_ae (μ := μ) hInt_sub
        (hInt_lin.const_mul 2 |>.add (hInt_win.const_mul 2))
        hpoint

  have hlin_rhs :
      expectedValue (n := n) (fun x => 2 * (lin v x) ^ 2 + 2 * (lin w x) ^ 2) =
        2 * (expectedValue (n := n) (fun x => (lin v x) ^ 2) +
          expectedValue (n := n) (fun x => (lin w x) ^ 2)) := by
    -- Expand `expectedValue` and use linearity of the integral.
    unfold expectedValue gaussianMean
    have hadd :
        (∫ x : Fin n → ℝ, 2 * (lin v x) ^ 2 + 2 * (lin w x) ^ 2 ∂μ) =
          (∫ x : Fin n → ℝ, 2 * (lin v x) ^ 2 ∂μ) +
            ∫ x : Fin n → ℝ, 2 * (lin w x) ^ 2 ∂μ :=
      MeasureTheory.integral_add (hInt_lin.const_mul 2) (hInt_win.const_mul 2)
    have hv' :
        (∫ x : Fin n → ℝ, 2 * (lin v x) ^ 2 ∂μ) = 2 * ∫ x : Fin n → ℝ, (lin v x) ^ 2 ∂μ := by
      simpa [mul_assoc] using
        (MeasureTheory.integral_const_mul (μ := μ) (r := (2 : ℝ))
          (f := fun x : Fin n → ℝ => (lin v x) ^ 2))
    have hw' :
        (∫ x : Fin n → ℝ, 2 * (lin w x) ^ 2 ∂μ) = 2 * ∫ x : Fin n → ℝ, (lin w x) ^ 2 ∂μ := by
      simpa [mul_assoc] using
        (MeasureTheory.integral_const_mul (μ := μ) (r := (2 : ℝ))
          (f := fun x : Fin n → ℝ => (lin w x) ^ 2))
    have hI :
        (∫ x : Fin n → ℝ, 2 * (lin v x) ^ 2 + 2 * (lin w x) ^ 2 ∂μ) =
          (2 * ∫ x : Fin n → ℝ, (lin v x) ^ 2 ∂μ) + (2 * ∫ x : Fin n → ℝ, (lin w x) ^ 2 ∂μ) := by
      calc
        (∫ x : Fin n → ℝ, 2 * (lin v x) ^ 2 + 2 * (lin w x) ^ 2 ∂μ)
            = (∫ x : Fin n → ℝ, 2 * (lin v x) ^ 2 ∂μ) + ∫ x : Fin n → ℝ, 2 * (lin w x) ^ 2 ∂μ := hadd
        _ = (2 * ∫ x : Fin n → ℝ, (lin v x) ^ 2 ∂μ) + (2 * ∫ x : Fin n → ℝ, (lin w x) ^ 2 ∂μ) := by
              simp [hv', hw']
    calc
      (∫ x : Fin n → ℝ, 2 * (lin v x) ^ 2 + 2 * (lin w x) ^ 2 ∂μ)
          = (2 * ∫ x : Fin n → ℝ, (lin v x) ^ 2 ∂μ) + (2 * ∫ x : Fin n → ℝ, (lin w x) ^ 2 ∂μ) := hI
      _ = 2 * ((∫ x : Fin n → ℝ, (lin v x) ^ 2 ∂μ) + ∫ x : Fin n → ℝ, (lin w x) ^ 2 ∂μ) := by ring

  have hlin_bound :
      expectedValue (n := n) (fun x => (lin v x - lin w x) ^ 2) ≤
        (1 / (1 - ρ)) *
          gaussianExpectation ρ (fun x y => ∑ i, (gradient' v x i - gradient' w y i) ^ 2) := by
    calc
      expectedValue (n := n) (fun x => (lin v x - lin w x) ^ 2)
          ≤ expectedValue (n := n) (fun x => 2 * (lin v x) ^ 2 + 2 * (lin w x) ^ 2) := hmono
      _ = 2 * (expectedValue (n := n) (fun x => (lin v x) ^ 2) +
          expectedValue (n := n) (fun x => (lin w x) ^ 2)) := hlin_rhs
      _ ≤ 2 * ((1 / (2 * (1 - ρ))) *
          gaussianExpectation ρ (fun x y => ∑ i, (gradient' v x i - gradient' w y i) ^ 2)) := by
            exact mul_le_mul_of_nonneg_left hpoincare (by norm_num)
      _ = (1 / (1 - ρ)) *
          gaussianExpectation ρ (fun x y => ∑ i, (gradient' v x i - gradient' w y i) ^ 2) := by
            have hne : (1 - ρ) ≠ 0 := by nlinarith [hρ.2]
            field_simp [hne]

  simpa [hsub_eq] using hlin_bound

/--
`L²` control without equal means, in a coarser form: for `0 < ρ < 1`,

`E[(v-w)²] ≤ (2/(1-ρ)) * E_ρ[|∇v(X) - ∇w(Y)|²] + 2*(E v - E w)²`.
-/
theorem l2dist_sq_le_two_div_one_sub_rho_mul_gradDiffEnergy_add_two_meanDiff_sq
    (v w : (Fin n → ℝ) → ℝ)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (hvData : HermitePoincareData n v)
    (hwData : HermitePoincareData n w) :
    expectedValue (n := n) (fun x => (v x - w x) ^ 2) ≤
      (2 / (1 - ρ)) *
          gaussianExpectation ρ (fun x y => ∑ i, (gradient' v x i - gradient' w y i) ^ 2) +
        2 * (expectedValue (n := n) v - expectedValue (n := n) w) ^ 2 := by
  classical
  let μ := gaussianPi n
  let c : ℝ := expectedValue (n := n) v - expectedValue (n := n) w
  have hvar :
      expectedValue (n := n) (fun x => (v x - w x - c) ^ 2) ≤
        (1 / (1 - ρ)) *
          gaussianExpectation ρ (fun x y => ∑ i, (gradient' v x i - gradient' w y i) ^ 2) :=
    l2dist_sq_sub_meanDiff_le_one_div_one_sub_rho_mul_gradDiffEnergy (n := n)
      (v := v) (w := w) (ρ := ρ) (hρ := hρ)
      (hvData := hvData) (hwData := hwData)
  have hpoint :
      (fun x => (v x - w x) ^ 2) ≤ᵐ[μ] fun x => 2 * (v x - w x - c) ^ 2 + 2 * c ^ 2 := by
    refine Filter.Eventually.of_forall ?_
    intro x
    -- `d = (d-c)+c`, so `d^2 ≤ 2*(d-c)^2 + 2*c^2`.
    set d : ℝ := v x - w x
    have hnonneg : 0 ≤ (d - c) ^ 2 := sq_nonneg _
    have hnonneg' : 0 ≤ c ^ 2 := sq_nonneg _
    have hineq :
        (d) ^ 2 ≤ 2 * (d - c) ^ 2 + 2 * c ^ 2 := by
      -- `2*(d-c)^2 + 2*c^2 - d^2 = (d-2c)^2 ≥ 0`.
      have hsq : 0 ≤ (d - 2 * c) ^ 2 := sq_nonneg _
      have hid : 2 * (d - c) ^ 2 + 2 * c ^ 2 - d ^ 2 = (d - 2 * c) ^ 2 := by
        ring
      have : 0 ≤ 2 * (d - c) ^ 2 + 2 * c ^ 2 - d ^ 2 := by
        simpa [hid] using hsq
      linarith
    simpa [d, sub_eq_add_neg, c, pow_two, mul_assoc, mul_left_comm, mul_comm] using hineq
  have hd_L2 : MemLp (fun x => v x - w x) 2 μ := hvData.memLp.sub hwData.memLp
  have hd_int : Integrable (fun x => (v x - w x) ^ 2) μ :=
    MeasureTheory.MemLp.integrable_sq hd_L2
  have hdc_int : Integrable (fun x => 2 * (v x - w x - c) ^ 2 + 2 * c ^ 2) μ := by
    have h1 : Integrable (fun x => (v x - w x - c) ^ 2) μ := by
      have : MemLp (fun x => v x - w x - c) 2 μ :=
        (hvData.memLp.sub hwData.memLp).sub (MeasureTheory.memLp_const _)
      exact MeasureTheory.MemLp.integrable_sq this
    have h2 : Integrable (fun _x : Fin n → ℝ => 2 * c ^ 2) μ := by
      simpa using MeasureTheory.integrable_const (2 * c ^ 2)
    exact ((h1.const_mul 2).add h2).congr (Filter.Eventually.of_forall fun _ => rfl)
  have hmono :
      expectedValue (n := n) (fun x => (v x - w x) ^ 2) ≤
        expectedValue (n := n) (fun x => 2 * (v x - w x - c) ^ 2 + 2 * c ^ 2) := by
    change
      (∫ x, (v x - w x) ^ 2 ∂μ) ≤
        ∫ x, 2 * (v x - w x - c) ^ 2 + 2 * c ^ 2 ∂μ
    exact MeasureTheory.integral_mono_ae (μ := μ) hd_int hdc_int hpoint
  have hconst :
      expectedValue (n := n) (fun x => 2 * (v x - w x - c) ^ 2 + 2 * c ^ 2) =
        2 * expectedValue (n := n) (fun x => (v x - w x - c) ^ 2) + 2 * c ^ 2 := by
    -- Pull out constants and evaluate the constant integral using `μ univ = 1`.
    let d : (Fin n → ℝ) → ℝ := fun x => (v x - w x - c) ^ 2
    unfold expectedValue gaussianMean
    have hprob : μ Set.univ = 1 := by simp [μ, gaussianPi]
    have hd_int : Integrable d μ := by
      have : MemLp (fun x => v x - w x - c) 2 μ :=
        (hvData.memLp.sub hwData.memLp).sub (MeasureTheory.memLp_const c)
      exact MeasureTheory.MemLp.integrable_sq this
    have hI_add :
        (∫ x : Fin n → ℝ, 2 * d x + 2 * c ^ 2 ∂μ) =
          (∫ x : Fin n → ℝ, 2 * d x ∂μ) + ∫ _x : Fin n → ℝ, 2 * c ^ 2 ∂μ := by
      exact MeasureTheory.integral_add (hd_int.const_mul 2) (by
        simpa using MeasureTheory.integrable_const (2 * c ^ 2))
    have hI_mul :
        (∫ x : Fin n → ℝ, 2 * d x ∂μ) = 2 * ∫ x : Fin n → ℝ, d x ∂μ := by
      simpa [mul_assoc] using
        (MeasureTheory.integral_const_mul (μ := μ) (r := (2 : ℝ)) (f := d))
    have hI_const :
        (∫ _x : Fin n → ℝ, 2 * c ^ 2 ∂μ) = 2 * c ^ 2 := by
      simp
    calc
      (∫ x : Fin n → ℝ, (2 * d x + 2 * c ^ 2) ∂μ)
          = (∫ x : Fin n → ℝ, 2 * d x ∂μ) + ∫ _x : Fin n → ℝ, 2 * c ^ 2 ∂μ := hI_add
      _ = 2 * (∫ x : Fin n → ℝ, d x ∂μ) + 2 * c ^ 2 := by simp [hI_mul, hI_const]
      _ = 2 * (∫ x : Fin n → ℝ, (v x - w x - c) ^ 2 ∂μ) + 2 * c ^ 2 := by rfl
  have :
      expectedValue (n := n) (fun x => (v x - w x) ^ 2) ≤
        (2 / (1 - ρ)) * gaussianExpectation ρ (fun x y => ∑ i, (gradient' v x i - gradient' w y i) ^ 2) +
          2 * c ^ 2 := by
    calc
      expectedValue (n := n) (fun x => (v x - w x) ^ 2)
          ≤ expectedValue (n := n) (fun x => 2 * (v x - w x - c) ^ 2 + 2 * c ^ 2) := hmono
      _ = 2 * expectedValue (n := n) (fun x => (v x - w x - c) ^ 2) + 2 * c ^ 2 := hconst
      _ ≤ 2 * ((1 / (1 - ρ)) *
            gaussianExpectation ρ (fun x y => ∑ i, (gradient' v x i - gradient' w y i) ^ 2)) + 2 * c ^ 2 := by
            exact add_le_add (mul_le_mul_of_nonneg_left hvar (by norm_num)) (le_rfl)
      _ = (2 / (1 - ρ)) *
            gaussianExpectation ρ (fun x y => ∑ i, (gradient' v x i - gradient' w y i) ^ 2) + 2 * c ^ 2 := by
            have hne : (1 - ρ) ≠ 0 := by nlinarith [hρ.2]
            field_simp [hne, mul_assoc, mul_left_comm, mul_comm]
  simpa [c, pow_two, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] using this

end

end Gaussian.RobustBorell
