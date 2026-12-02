import Gaussian.RobustBorell.DerivativeBound.D0Pow

/-!
# The reverse-Hölder weight moment: positivity and the `h_weight` inequality

Algebraic lemmas for the weight input of the one-function derivative lower bound in Section 6 of
Mossel–Neeman: positivity of the reverse-Hölder weight moment `E_ρ[exp(β Q(v(X), v(Y); ρ))]`,
antitonicity of `x ↦ x^z` for `z ≤ 0`, and the step from an upper bound `E ≤ D0` on the weight
moment to the lower bound `E^(-(1-r)/r) ≥ A` (the hypothesis `h_weight` of the derivative lower
bound, e.g. in `Gaussian.RobustBorell.DerivativeBound.OneFunc.Regularized`).
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

variable {n : ℕ}

/-! ## Positivity/nonnegativity of the reverse-Hölder weight moment -/

/-- If `exp(β Q(v(X), v(Y); ρ))` is integrable, its expectation under the `ρ`-correlated Gaussian
pair is positive. -/
lemma gaussianExpectation_exp_quadraticFormQ_pos
    (ρ β : ℝ)
    (v : (Fin n → ℝ) → ℝ)
    (h_int :
      Integrable
        (fun xy : Fin n → ℝ × ℝ =>
          Real.exp (β *
            quadraticFormQ (v (fun i => (xy i).1)) (v (fun i => (xy i).2)) ρ))
        (Measure.pi (fun _ : Fin n => bivariateGaussian ρ))) :
    0 <
      gaussianExpectation (n := n) ρ (fun x y =>
        Real.exp (β * quadraticFormQ (v x) (v y) ρ)) := by
  -- The integral of `exp` of an integrable function against a probability measure is positive.
  classical
  let μn : Measure (Fin n → ℝ × ℝ) := Measure.pi (fun _ : Fin n => bivariateGaussian ρ)
  have : IsProbabilityMeasure μn := by
    simpa [μn] using
      (MeasureTheory.Measure.pi.instIsProbabilityMeasure (fun _ : Fin n => bivariateGaussian ρ))
  have : NeZero μn := by infer_instance
  have h_int' :
      Integrable
        (fun xy : Fin n → ℝ × ℝ =>
          Real.exp (β *
            quadraticFormQ (v (fun i => (xy i).1)) (v (fun i => (xy i).2)) ρ)) μn := by
    simpa [μn] using h_int
  have hpos :
      0 < ∫ xy : Fin n → ℝ × ℝ,
        Real.exp (β *
          quadraticFormQ (v (fun i => (xy i).1)) (v (fun i => (xy i).2)) ρ) ∂μn :=
    MeasureTheory.integral_exp_pos (μ := μn)
      (f := fun xy => β *
        quadraticFormQ (v (fun i => (xy i).1)) (v (fun i => (xy i).2)) ρ)
      h_int'
  simpa [gaussianExpectation, μn] using hpos

/-! ## `rpow` monotonicity in the negative-exponent regime -/

/-- For `0 < x ≤ y` and `z ≤ 0`, `x^z ≥ y^z`. -/
lemma rpow_ge_rpow_of_le_of_neg_exp
    {x y z : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hz : z ≤ 0) :
    x ^ z ≥ y ^ z := by
  simpa [ge_iff_le] using (Real.rpow_le_rpow_of_nonpos hx hxy hz)

/-- For `0 < r < 1`: if the weight moment `E = E_ρ[exp((r/(1-r)) Q(v(X), v(Y); ρ))]` is integrable
with `E ≤ D0`, and `D0^(-(1-r)/r) ≥ A`, then `E^(-(1-r)/r) ≥ A` (the `h_weight` inequality). -/
lemma h_weight_of_weight_moment_upper_bound
    (ρ r : ℝ) (_hρ : 0 < ρ ∧ ρ < 1)
    (hr0 : 0 < r) (hr1 : r < 1)
    (v : (Fin n → ℝ) → ℝ)
    (D0 : ℝ)
    (h_int :
      Integrable
        (fun xy : Fin n → ℝ × ℝ =>
          Real.exp ((r / (1 - r)) *
            quadraticFormQ (v (fun i => (xy i).1)) (v (fun i => (xy i).2)) ρ))
        (Measure.pi (fun _ : Fin n => bivariateGaussian ρ)))
    (h_moment : gaussianExpectation (n := n) ρ (fun x y =>
        Real.exp ((r / (1 - r)) * quadraticFormQ (v x) (v y) ρ)) ≤ D0)
    (A : ℝ)
    (hD0_pow : D0 ^ (-(1 - r) / r) ≥ A) :
    (gaussianExpectation (n := n) ρ (fun x y =>
        Real.exp ((r / (1 - r)) * quadraticFormQ (v x) (v y) ρ))) ^
        (-(1 - r) / r) ≥
      A := by
  -- `E ≤ D0` gives `E^z ≥ D0^z` for `z = -(1-r)/r ≤ 0`; chain with `hD0_pow`.
  have hE_pos :
      0 <
        gaussianExpectation (n := n) ρ (fun x y =>
          Real.exp ((r / (1 - r)) * quadraticFormQ (v x) (v y) ρ)) :=
    gaussianExpectation_exp_quadraticFormQ_pos (n := n) (ρ := ρ) (β := (r / (1 - r))) v (h_int := h_int)
  have hneg : (-(1 - r) / r : ℝ) ≤ 0 := by
    have hnum : -(1 - r) ≤ 0 := by linarith
    exact div_nonpos_of_nonpos_of_nonneg hnum hr0.le
  have hE_pow_ge : (gaussianExpectation (n := n) ρ (fun x y =>
        Real.exp ((r / (1 - r)) * quadraticFormQ (v x) (v y) ρ))) ^ (-(1 - r) / r) ≥
        D0 ^ (-(1 - r) / r) :=
    rpow_ge_rpow_of_le_of_neg_exp (hx := hE_pos) (hxy := h_moment) (hz := hneg)
  exact ge_trans hE_pow_ge hD0_pow

end Gaussian.RobustBorell
