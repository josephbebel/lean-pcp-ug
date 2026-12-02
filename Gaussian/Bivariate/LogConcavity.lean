import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Gaussian.Bivariate.Density.QuadraticForm
import Gaussian.Bivariate.Density.PDF
import Gaussian.Measure.StdNormal
open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

variable {n r : ℕ}

/-!
# Log-concavity of Gaussian densities

A function `f : ℝ → ℝ` with positive values is log-concave if `log f` is concave, equivalently
`f(λx + (1-λ)y) ≥ f(x)^λ · f(y)^{1-λ}` for `λ ∈ [0,1]`. This file proves:

* `logStdNormalPDF_strictConcaveOn`, `stdNormalPDF_logConcave`: the standard normal density
  `φ(x) = (2π)^{-1/2} exp(-x²/2)` is log-concave (its log `const - x²/2` is strictly concave);
* `bivariateGaussianPDF_logConcave`: for `|ρ| < 1` the log of the bivariate Gaussian density is
  strictly concave on `ℝ²`;
* `bivariateGaussian_marginal_eq_stdNormalPDF`: `∫ y, bivariateGaussianPDF ρ x y = φ(x)`;
* `gaussian_marginal_logConcave`, `gaussian_marginal_logConcave_mult`: consequently the marginal
  is log-concave.
-/


/-- For `b ≠ 0`, the maps `(z₁, z₂) ↦ (z₁, a z₁ + b z₂)` and `(x, y) ↦ (x, (y - a x)/b)` are
mutually inverse. -/
lemma affine_coupling_inverse (a b : ℝ) (hb : b ≠ 0) :
    (fun p : ℝ × ℝ => (p.1, (p.2 - a * p.1) / b)) ∘
    (fun p : ℝ × ℝ => (p.1, a * p.1 + b * p.2)) = id ∧
    (fun p : ℝ × ℝ => (p.1, a * p.1 + b * p.2)) ∘
    (fun p : ℝ × ℝ => (p.1, (p.2 - a * p.1) / b)) = id := by
  constructor <;> (funext ⟨z₁, z₂⟩; simp only [Function.comp_apply, id_eq, Prod.mk.injEq];
                   refine ⟨trivial, ?_⟩; field_simp; ring)

/-- The log of the standard normal PDF is strictly concave: its derivative `-x` is strictly
decreasing (`StrictAnti.strictConcaveOn_univ_of_deriv`). -/
lemma logStdNormalPDF_strictConcaveOn : StrictConcaveOn ℝ Set.univ logStdNormalPDF := by
  apply StrictAnti.strictConcaveOn_univ_of_deriv
  · -- Continuity of logStdNormalPDF
    unfold logStdNormalPDF
    continuity
  · -- deriv(logStdNormalPDF) = -x is strictly antitone
    have h_deriv : deriv logStdNormalPDF = fun x => -x := by
      ext x
      unfold logStdNormalPDF
      -- d/dx(-log(√(2π)) - x²/2) = -x
      have h1 : HasDerivAt (fun x => -Real.log (Real.sqrt (2 * Real.pi)) - x^2 / 2) (-x) x := by
        have hc : HasDerivAt (fun _ : ℝ => -Real.log (Real.sqrt (2 * Real.pi))) 0 x :=
          hasDerivAt_const x _
        have hp : HasDerivAt (fun x => x^2 / 2) x x := by
          have := hasDerivAt_pow 2 x
          simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at this
          simpa using this.div_const 2
        have h_fun : (fun x => -Real.log (Real.sqrt (2 * Real.pi)) - x^2 / 2) =
            (fun x => -Real.log (Real.sqrt (2 * Real.pi))) - (fun x => x^2 / 2) := by
          funext x
          rfl
        rw [h_fun]
        simpa using hc.sub hp
      exact h1.deriv
    rw [h_deriv]
    exact fun _ _ h => neg_lt_neg h

/-- **Log-concavity of the standard normal PDF.** For all `x, y ∈ ℝ` and `t ∈ (0, 1)`,
`φ(x)^t · φ(y)^{1-t} ≤ φ(tx + (1-t)y)`, by concavity of `log φ`. -/
lemma stdNormalPDF_logConcave {x y : ℝ} {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    stdNormalPDF x ^ t * stdNormalPDF y ^ (1 - t) ≤ stdNormalPDF (t * x + (1 - t) * y) := by
  -- Rewrite in terms of exp(log φ)
  rw [stdNormalPDF_eq_exp_log, stdNormalPDF_eq_exp_log, stdNormalPDF_eq_exp_log]
  rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  -- Concavity of log φ: t · log φ(x) + (1-t) · log φ(y) ≤ log φ(tx + (1-t)y)
  have h_concave : ConcaveOn ℝ Set.univ logStdNormalPDF :=
    logStdNormalPDF_strictConcaveOn.concaveOn
  have hx : x ∈ Set.univ := trivial
  have hy : y ∈ Set.univ := trivial
  have ht_pos : 0 ≤ t := le_of_lt ht
  have ht'_pos : 0 ≤ 1 - t := by linarith
  have hsum : t + (1 - t) = 1 := by ring
  have h_conc := h_concave.2 hx hy ht_pos ht'_pos hsum
  simp only [smul_eq_mul] at h_conc
  linarith





/-- For `|ρ| < 1`, `(x, y) ↦ log(bivariateGaussianPDF ρ x y)` is strictly concave on `ℝ²`: it
equals `const - Q(x,y)/(2(1-ρ²))` with `Q` strictly convex
(`bivariateQuadraticForm_strictConvexOn`). -/
lemma bivariateGaussianPDF_logConcave (ρ : ℝ) (hρ : |ρ| < 1) :
    StrictConcaveOn ℝ Set.univ (fun p : ℝ × ℝ => Real.log (bivariateGaussianPDF ρ p.1 p.2)) := by
  have h_rho_sq : 0 < 1 - ρ^2 := by
    have h_bounds := abs_lt.mp hρ
    nlinarith [sq_nonneg ρ]
  have h_denom : 0 < 2 * (1 - ρ^2) := by linarith
  -- log(PDF) = const - Q/(2(1-ρ²))
  have h_eq : (fun p : ℝ × ℝ => Real.log (bivariateGaussianPDF ρ p.1 p.2)) =
              (fun p => -Real.log (2 * Real.pi * Real.sqrt (1 - ρ^2)) -
                        bivariateQuadraticForm ρ p / (2 * (1 - ρ^2))) := by
    ext p
    unfold bivariateGaussianPDF bivariateQuadraticForm
    simp only
    have h_pos : 0 < 2 * Real.pi * Real.sqrt (1 - ρ^2) := by
      apply mul_pos
      apply mul_pos
      · norm_num
      · exact Real.pi_pos
      · exact Real.sqrt_pos_of_pos h_rho_sq
    rw [Real.log_mul (ne_of_gt (inv_pos.mpr h_pos)) (ne_of_gt (Real.exp_pos _))]
    rw [Real.log_inv, Real.log_exp]
    ring
  rw [h_eq]
  have h_neg_Q_concave := neg_bivariateQuadraticForm_strictConcaveOn ρ hρ
  -- -Q/(2(1-ρ²)) is strictly concave
  have h_scaled : StrictConcaveOn ℝ Set.univ
      (fun p => -bivariateQuadraticForm ρ p / (2 * (1 - ρ^2))) := by
    constructor
    · exact convex_univ
    · intro x _ y _ hxy a b ha hb hab
      have h_strict := h_neg_Q_concave.2 (Set.mem_univ x) (Set.mem_univ y) hxy ha hb hab
      simp only [smul_eq_mul] at h_strict ⊢
      rw [← mul_div_assoc, ← mul_div_assoc]
      rw [← add_div]
      exact div_lt_div_of_pos_right h_strict h_denom
  -- Adding a constant preserves strict concavity
  have h_const : StrictConcaveOn ℝ Set.univ
      (fun p => -Real.log (2 * Real.pi * Real.sqrt (1 - ρ^2)) -
                bivariateQuadraticForm ρ p / (2 * (1 - ρ^2))) := by
    have h_rewrite : (fun p => -Real.log (2 * Real.pi * Real.sqrt (1 - ρ^2)) -
                              bivariateQuadraticForm ρ p / (2 * (1 - ρ^2))) =
                     (fun p => (-bivariateQuadraticForm ρ p / (2 * (1 - ρ^2))) +
                              (-Real.log (2 * Real.pi * Real.sqrt (1 - ρ^2)))) := by
      ext p; ring
    rw [h_rewrite]
    exact h_scaled.add_const _
  exact h_const

/-- For every `x`, the marginal integral `∫ t, bivariateGaussianPDF ρ x t` is nonnegative, since
the density is pointwise nonnegative. -/
theorem prekopa_leindler_marginal_nonneg {ρ : ℝ} (_hρ : |ρ| < 1) (x : ℝ) :
    0 ≤ ∫ (t : ℝ), bivariateGaussianPDF ρ x t := by
  apply MeasureTheory.integral_nonneg
  intro t
  unfold bivariateGaussianPDF
  apply mul_nonneg
  · apply inv_nonneg_of_nonneg; positivity
  · exact le_of_lt (Real.exp_pos _)

/-- **The `x`-marginal of the bivariate Gaussian density.** For `|ρ| < 1`,
`∫ y, bivariateGaussianPDF ρ x y = stdNormalPDF x`.

Proof: complete the square, `x² - 2ρxy + y² = (y - ρx)² + (1-ρ²)x²`; the remaining Gaussian
integral `∫ exp(-(y-ρx)²/(2(1-ρ²))) dy` equals `√(2π(1-ρ²))` (`integral_gaussian`).
-/
lemma bivariateGaussian_marginal_eq_stdNormalPDF {ρ : ℝ} (hρ : |ρ| < 1) (x : ℝ) :
    ∫ (y : ℝ), bivariateGaussianPDF ρ x y = stdNormalPDF x := by
  have h_rho_sq_pos : 0 < 1 - ρ^2 := by
    have h := abs_lt.mp hρ
    nlinarith [sq_nonneg ρ]
  have h_sigma_pos : 0 < Real.sqrt (1 - ρ^2) := Real.sqrt_pos_of_pos h_rho_sq_pos
  -- Complete the square:
  -- f(x,y) = (2πσ)⁻¹ exp(-x²/2) exp(-(y-ρx)²/(2σ²)) where σ² = 1-ρ²
  have h_factor : ∀ y, bivariateGaussianPDF ρ x y =
      (2 * Real.pi * Real.sqrt (1 - ρ^2))⁻¹ * Real.exp (-x^2/2) *
      Real.exp (-(y - ρ*x)^2 / (2 * (1 - ρ^2))) := by
    intro y
    unfold bivariateGaussianPDF
    -- Complete the square: x² - 2ρxy + y² = (y - ρx)² + (1-ρ²)x²
    have h_complete : x^2 - 2*ρ*x*y + y^2 = (y - ρ*x)^2 + (1 - ρ^2)*x^2 := by ring
    rw [h_complete]
    -- Split the exponent
    have h_exp_split : Real.exp (-((y - ρ*x)^2 + (1 - ρ^2)*x^2) / (2 * (1 - ρ^2))) =
        Real.exp (-x^2/2) * Real.exp (-(y - ρ*x)^2 / (2 * (1 - ρ^2))) := by
      rw [← Real.exp_add]
      congr 1
      field_simp
      ring
    rw [h_exp_split]
    ring
  simp_rw [h_factor]
  -- Pull the constants out of the integral
  have h_pull_const : ∫ (y : ℝ), (2 * Real.pi * Real.sqrt (1 - ρ^2))⁻¹ * Real.exp (-x^2/2) *
      Real.exp (-(y - ρ*x)^2 / (2 * (1 - ρ^2))) =
      (2 * Real.pi * Real.sqrt (1 - ρ^2))⁻¹ * Real.exp (-x^2/2) *
      ∫ (y : ℝ), Real.exp (-(y - ρ*x)^2 / (2 * (1 - ρ^2))) := by
    rw [← MeasureTheory.integral_const_mul]
  rw [h_pull_const]
  -- ∫ exp(-(y-ρx)²/(2(1-ρ²))) dy = √(2π(1-ρ²))
  have h_gaussian_int : ∫ (y : ℝ), Real.exp (-(y - ρ*x)^2 / (2 * (1 - ρ^2))) =
      Real.sqrt (2 * Real.pi * (1 - ρ^2)) := by
    -- Change of variables u = y - ρx
    have h_shift : ∫ (y : ℝ), Real.exp (-(y - ρ*x)^2 / (2 * (1 - ρ^2))) =
        ∫ (u : ℝ), Real.exp (-u^2 / (2 * (1 - ρ^2))) := by
      simpa using
        (MeasureTheory.integral_sub_right_eq_self
          (μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ))
          (f := fun u : ℝ => Real.exp (-u^2 / (2 * (1 - ρ^2)))) (g := ρ * x))
    rw [h_shift]
    -- `integral_gaussian`: ∫ exp(-b u²) du = √(π/b) with b = 1/(2(1-ρ²))
    have h_rewrite : (fun u : ℝ => Real.exp (-u^2 / (2 * (1 - ρ^2)))) =
        (fun u => Real.exp (-(1 / (2 * (1 - ρ^2))) * u^2)) := by
      ext u
      congr 1
      ring
    rw [h_rewrite, integral_gaussian]
    -- √(π / (1/(2(1-ρ²)))) = √(2π(1-ρ²))
    congr 1
    field_simp
  rw [h_gaussian_int]
  -- (2π√(1-ρ²))⁻¹ * exp(-x²/2) * √(2π(1-ρ²)) = (√(2π))⁻¹ * exp(-x²/2) = stdNormalPDF x
  unfold stdNormalPDF
  have h_sigma_sqrt : Real.sqrt (2 * Real.pi * (1 - ρ^2)) =
      Real.sqrt (2 * Real.pi) * Real.sqrt (1 - ρ^2) := by
    rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi)]
  rw [h_sigma_sqrt]
  have h_2pi_pos : 0 < 2 * Real.pi := by positivity
  have h_sqrt_2pi_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos_of_pos h_2pi_pos
  field_simp
  rw [Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi)]

/-- **The marginal of the bivariate Gaussian density is log-concave.** For `|ρ| < 1`,
`x ↦ log(∫ y, bivariateGaussianPDF ρ x y)` is strictly concave, since the marginal is
`stdNormalPDF x` (`bivariateGaussian_marginal_eq_stdNormalPDF`). -/
theorem gaussian_marginal_logConcave (ρ : ℝ) (hρ : |ρ| < 1) :
    StrictConcaveOn ℝ Set.univ (fun x => Real.log (∫ y, bivariateGaussianPDF ρ x y)) := by
  -- The marginal equals stdNormalPDF, whose log is strictly concave
  have h_eq : (fun x => Real.log (∫ y, bivariateGaussianPDF ρ x y)) =
      (fun x => Real.log (stdNormalPDF x)) := by
    ext x
    rw [bivariateGaussian_marginal_eq_stdNormalPDF hρ]
  rw [h_eq]
  -- log(stdNormalPDF x) = logStdNormalPDF x
  have h_log_eq : (fun x => Real.log (stdNormalPDF x)) = logStdNormalPDF := by
    ext x
    rw [stdNormalPDF_eq_exp_log, Real.log_exp]
  rw [h_log_eq]
  exact logStdNormalPDF_strictConcaveOn

/-- Multiplicative form of `gaussian_marginal_logConcave`: for `|ρ| < 1`, `0 < t < 1` and all
`x₁, x₂`, `(∫ y, f(x₁,y))^t · (∫ y, f(x₂,y))^(1-t) ≤ ∫ y, f(t·x₁ + (1-t)·x₂, y)`, where
`f = bivariateGaussianPDF ρ`. -/
lemma gaussian_marginal_logConcave_mult {ρ : ℝ} (hρ : |ρ| < 1)
    {x₁ x₂ t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    (∫ y, bivariateGaussianPDF ρ x₁ y) ^ t * (∫ y, bivariateGaussianPDF ρ x₂ y) ^ (1 - t) ≤
    ∫ y, bivariateGaussianPDF ρ (t * x₁ + (1 - t) * x₂) y := by
  -- Use the marginal = stdNormalPDF identity
  simp_rw [bivariateGaussian_marginal_eq_stdNormalPDF hρ]
  exact stdNormalPDF_logConcave ht ht'

end Gaussian
