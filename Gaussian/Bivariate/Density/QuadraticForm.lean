import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Topology.Algebra.Module.ModuleTopology

/-!
# The bivariate quadratic form

The quadratic form `Q(x, y) = x² - 2ρxy + y²` in the exponent of the bivariate Gaussian
density: its sum-of-squares form, positive definiteness and strict convexity for `|ρ| < 1`,
and its partial derivatives.
-/

namespace Gaussian
/-- The quadratic form `Q(x,y) = x² - 2ρxy + y²` in the exponent of the bivariate Gaussian density.
It equals `(x - ρy)² + (1-ρ²)y²`, so it is positive definite when `|ρ| < 1`. -/
noncomputable def bivariateQuadraticForm (ρ : ℝ) (p : ℝ × ℝ) : ℝ :=
  p.1^2 - 2*ρ*p.1*p.2 + p.2^2

/-- Sum-of-squares form: `Q(x,y) = (x - ρy)² + (1 - ρ²)y²`. -/
lemma bivariateQuadraticForm_eq_sum_sq (ρ : ℝ) (p : ℝ × ℝ) :
    bivariateQuadraticForm ρ p = (p.1 - ρ*p.2)^2 + (1 - ρ^2)*p.2^2 := by
  unfold bivariateQuadraticForm
  ring

/-- For `|ρ| < 1`, `x² - 2ρxy + y² > 0` whenever `(x, y) ≠ (0, 0)`. -/
lemma quadraticForm_pos {ρ x y : ℝ} (hρ : |ρ| < 1) (hxy : (x, y) ≠ (0, 0)) :
    0 < x^2 - 2*ρ*x*y + y^2 := by
  -- Complete the square: x² - 2ρxy + y² = (x - ρy)² + (1-ρ²)y²
  have h_expand : x^2 - 2*ρ*x*y + y^2 = (x - ρ*y)^2 + (1 - ρ^2)*y^2 := by ring
  rw [h_expand]
  have h_rho_sq : 0 < 1 - ρ^2 := by
    have h1 : ρ^2 < 1 := by
      have h_bounds := abs_lt.mp hρ
      have h_neg : -1 < ρ := h_bounds.1
      have h_pos : ρ < 1 := h_bounds.2
      nlinarith [sq_nonneg ρ]
    linarith
  -- Either x ≠ ρy or y ≠ 0 (since (x,y) ≠ (0,0))
  by_cases hy : y = 0
  · -- y = 0, so x ≠ 0
    simp only [hy, mul_zero, sub_zero] at hxy ⊢
    have hx : x ≠ 0 := by
      intro hx_eq
      simp only [hx_eq, ne_eq, not_true_eq_false] at hxy
    positivity
  · -- y ≠ 0, so (1-ρ²)y² > 0
    have : 0 < (1 - ρ^2) * y^2 := by positivity
    positivity

/-- The `x`-derivative of `x² - 2axy + y²` is `2x - 2ay`. -/
lemma hasDerivAt_quadratic_form_x (a x y : ℝ) :
    HasDerivAt (fun u => u^2 - 2*a*u*y + y^2) (2*x - 2*a*y) x := by
  have ha : HasDerivAt (fun u => u^2) (2*x) x := by
    simpa using hasDerivAt_pow 2 x
  have hb : HasDerivAt (fun u => 2*a*u*y) (2*a*y) x := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using
      HasDerivAt.const_mul (2*a*y) (hasDerivAt_id x)
  simpa [sub_eq_add_neg] using (ha.sub hb).add_const (y^2)

/-- The `y`-derivative of `x² - 2axy + y²` is `-2ax + 2y`. -/
lemma hasDerivAt_quadratic_form_y (a x y : ℝ) :
    HasDerivAt (fun v => x^2 - 2*a*x*v + v^2) (-2*a*x + 2*y) y := by
  have h := hasDerivAt_quadratic_form_x a y x
  simpa [mul_assoc, mul_comm, mul_left_comm, sub_eq_add_neg, add_comm, add_left_comm,
    add_assoc] using h

/-- For every `ρ`, `t` and `p₁, p₂`,
`t·Q(p₁) + (1-t)·Q(p₂) - Q(t·p₁ + (1-t)·p₂) = t(1-t)·Q(p₁ - p₂)`.
With positive definiteness this gives strict convexity. -/
lemma quadraticForm_convexity_identity (ρ : ℝ) (p₁ p₂ : ℝ × ℝ) (t : ℝ) :
    t * bivariateQuadraticForm ρ p₁ + (1 - t) * bivariateQuadraticForm ρ p₂ -
    bivariateQuadraticForm ρ (t • p₁ + (1 - t) • p₂) =
    t * (1 - t) * bivariateQuadraticForm ρ (p₁ - p₂) := by
  unfold bivariateQuadraticForm
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
             Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- For `|ρ| < 1`, the quadratic form `Q(x,y) = x² - 2ρxy + y²` is strictly convex on `ℝ²`. -/
lemma bivariateQuadraticForm_strictConvexOn (ρ : ℝ) (hρ : |ρ| < 1) :
    StrictConvexOn ℝ Set.univ (bivariateQuadraticForm ρ) := by
  constructor
  · exact convex_univ
  · intro p₁ _ p₂ _ hp_ne a b ha hb hab
    -- Using the identity: a·Q(p₁) + b·Q(p₂) - Q(a·p₁ + b·p₂) = a·b·Q(p₁ - p₂)
    have hb_eq : b = 1 - a := by linarith
    simp only [smul_eq_mul] at *
    rw [hb_eq]
    rw [← sub_pos]
    have h_id := quadraticForm_convexity_identity ρ p₁ p₂ a
    rw [h_id]
    apply mul_pos
    apply mul_pos ha
    linarith
    -- Q(p₁ - p₂) > 0 since p₁ ≠ p₂
    have hp_diff : p₁ - p₂ ≠ (0, 0) := by
      intro h_eq
      apply hp_ne
      have h1 : p₁.1 - p₂.1 = 0 := congrArg Prod.fst h_eq
      have h2 : p₁.2 - p₂.2 = 0 := congrArg Prod.snd h_eq
      ext <;> linarith
    exact quadraticForm_pos hρ hp_diff

/-- For `|ρ| < 1`, `-Q` is strictly concave on `ℝ²`. -/
lemma neg_bivariateQuadraticForm_strictConcaveOn (ρ : ℝ) (hρ : |ρ| < 1) :
    StrictConcaveOn ℝ Set.univ (fun p => -bivariateQuadraticForm ρ p) := by
  have h := bivariateQuadraticForm_strictConvexOn ρ hρ
  rw [← neg_neg (bivariateQuadraticForm ρ)] at h
  exact neg_strictConvexOn_iff.mp h
end Gaussian
