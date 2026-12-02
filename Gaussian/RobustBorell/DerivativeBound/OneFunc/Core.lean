import Gaussian.RobustBorell.ReverseHolder.WeightInput
import Gaussian.Measure.Variance
import Gaussian.Borell.RtDeriv.Formula
import Gaussian.RobustBorell.DerivativeBound.CorrelationCoefficients

/-!
# One-function derivative lower bound

Proposition 6.1 of Mossel–Neeman, *Robust optimality of Gaussian noise stability*, for one
function: a lower bound on `d/dt R_t(f, f; ρ)` by the `1/r`-th power of the `r`-th moment of the
correlated gradient difference `∑ᵢ (∂ᵢv_t(X) - ∂ᵢv_t(Y))²`, given the reverse-Hölder weight bound
and the `MemLp` hypotheses.
-/

open Finset

namespace Gaussian.RobustBorell

open BigOperators Real _root_.MeasureTheory Asymptotics

variable {n r : ℕ}

open Classical

/-- Proposition 6.1 of Mossel–Neeman, one-function case. Let `f` be `C³` with
`ε ≤ f ≤ 1 - ε` and polynomially growing first, second and third derivatives, let `0 < ρ < 1`,
`t > 0` and `0 < r < 1`. Assume the weight bound
`(E_ρ[exp((r/(1-r)) Q)])^{-(1-r)/r} ≥ (c·Var f)^{(1+k_t)²}` (`h_weight`), with
`Q = Q(v_t(X), v_t(Y); ρ)`, and the integrability hypotheses `h_memlp_f`, `h_memlp_g`. Then
`d/dt R_t(f, f; ρ) ≥ ρ/(2π√(1-ρ²)) · (c·Var f)^{(1+k_t)²} · (E_ρ[D^r])^{1/r}`, where
`D = ∑ᵢ (∂ᵢv_t(X) - ∂ᵢv_t(Y))²`. -/
theorem derivative_lower_bound_1_func
    (f : (Fin n → ℝ) → ℝ)
    (t : ℝ) (ρ : ℝ)
    (h_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (ε : ℝ) (hε : 0 < ε) (hε_half : ε ≤ 1/2)
    (hf_uniform_interior : ∀ x, ε ≤ f x ∧ f x ≤ 1 - ε)
    (hf_meas : Measurable f)
    (hf_smooth : ContDiff ℝ 3 f)
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖^m))
    (hf_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j y, ‖gradient' (gradient' f · i) y j‖ ≤ C * (1 + ‖y‖^m))
    (hf_third_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j k y, ‖gradient' (gradient' (gradient' f · i) · j) y k‖ ≤ C * (1 + ‖y‖^m))
    (hρ : 0 < ρ ∧ ρ < 1)
    (ht : 0 < t)
    (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (h_weight :
      (gaussianExpectation (n := n) ρ (fun x y =>
          Real.exp ((r / (1 - r)) * quadraticFormQ (v_t t f x) (v_t t f y) ρ))) ^
        (-(1 - r) / r) ≥ (c * gaussianVariance' n f) ^ ((1 + k_t t) ^ 2))
    (h_memlp_f :
      MemLp
        (fun xy : Fin n → ℝ × ℝ =>
          (Real.exp (-quadraticFormQ (v_t t f (fun i => (xy i).1)) (v_t t f (fun i => (xy i).2)) ρ) *
              (∑ i : Fin n,
                (gradient' (v_t t f) (fun i => (xy i).1) i -
                  gradient' (v_t t f) (fun i => (xy i).2) i) ^ 2)) ^ r)
        (ENNReal.ofReal (1 / r))
        (Measure.pi (fun _ : Fin n => bivariateGaussian ρ)))
    (h_memlp_g :
      MemLp
        (fun xy : Fin n → ℝ × ℝ =>
          (Real.exp (-quadraticFormQ (v_t t f (fun i => (xy i).1)) (v_t t f (fun i => (xy i).2)) ρ)) ^ (-r))
        (ENNReal.ofReal (1 / (1 - r)))
        (Measure.pi (fun _ : Fin n => bivariateGaussian ρ))) :
    -- The factor `2π` appears explicitly, as in `deriv_R_t_formula`.
    -- `∑ i, (...)^2` is the squared Euclidean norm `|∇v_t - ∇w_t|²` of the paper.
    deriv (fun s => R_t s f f ρ) t ≥
      (ρ / (2 * Real.pi * Real.sqrt (1 - ρ^2))) * (c * gaussianVariance' n f)^((1 + k_t t)^2) *
      (gaussianExpectation ρ (fun x y =>
        (∑ i, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2) ^ r)) ^ (1/r) := by
    /-
    Proof (Proposition 6.1 of Mossel–Neeman).

    1. `deriv_R_t_formula` gives
       dR_t/dt = (ρ / (2π√(1-ρ²))) · E_ρ[exp(-Q) |∇v_t(X) - ∇v_t(Y)|²],
       where Q = (v_t(X)² + v_t(Y)² - 2ρ v_t(X) v_t(Y))/(2(1-ρ²)).

    2. `reverse_holder_derivative_bound`, with the weight and `MemLp` hypotheses, gives
       E_ρ[exp(-Q) D] ≥ (c·Var f)^{(1+k_t)²} · E_ρ[D^r]^{1/r}.

    3. Multiply by the nonnegative coefficient ρ/(2π√(1-ρ²)).
    -/

    -- Step 1: the derivative formula with `g = f`.
    have h_deriv := deriv_R_t_formula f f t ρ hρ h_range h_range
        ε hε hε_half hf_uniform_interior ε hε hε_half hf_uniform_interior
        hf_meas hf_meas hf_smooth hf_smooth hf_grad_growth hf_grad_growth
        hf_hess_growth hf_hess_growth hf_third_growth hf_third_growth ht

    -- Step 2: reverse Hölder for the integrand,
    -- with `D0 = E[exp((r/(1-r))Q)]` itself.
    have h_reverse :=
      reverse_holder_derivative_bound (n := n) f t ρ r hr0 hr1
        (D0 :=
          gaussianExpectation (n := n) ρ (fun x y =>
            Real.exp ((r / (1 - r)) * quadraticFormQ (v_t t f x) (v_t t f y) ρ)))
        (hD0 := le_rfl) (hD0_pow := h_weight)
        h_memlp_f h_memlp_g

    -- Step 3: combine.
    have h_coeff_nonneg : 0 ≤ ρ / (2 * Real.pi * Real.sqrt (1 - ρ^2)) :=
      deriv_coeff_nonneg ρ hρ

    calc deriv (fun s => R_t s f f ρ) t
        = (ρ / (2 * Real.pi * Real.sqrt (1 - ρ^2))) *
          gaussianExpectation ρ (fun x y =>
            Real.exp (-((v_t t f x)^2 + (v_t t f y)^2 - 2*ρ*(v_t t f x)*(v_t t f y)) / (2*(1 - ρ^2))) *
            (∑ i, (gradient' (v_t t f) x i - gradient' (v_t t f) y i)^2)) := by
          simp only [gaussianExpectation]
          convert h_deriv using 3
      _ ≥ (ρ / (2 * Real.pi * Real.sqrt (1 - ρ^2))) *
          ((c * gaussianVariance' n f)^((1 + k_t t)^2) *
           (gaussianExpectation ρ (fun x y =>
             (∑ i, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2) ^ r)) ^ (1/r)) := by
          have h_reverse_le :
              (c * gaussianVariance' n f)^((1 + k_t t)^2) *
                  (gaussianExpectation ρ (fun x y =>
                    (∑ i, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2) ^ r)) ^ (1 / r) ≤
                gaussianExpectation ρ (fun x y =>
                  Real.exp (-((v_t t f x)^2 + (v_t t f y)^2 - 2*ρ*(v_t t f x)*(v_t t f y)) / (2*(1 - ρ^2))) *
                  (∑ i, (gradient' (v_t t f) x i - gradient' (v_t t f) y i)^2)) := by
            simpa [ge_iff_le, mul_assoc] using h_reverse
          exact mul_le_mul_of_nonneg_left h_reverse_le h_coeff_nonneg
      _ = (ρ / (2 * Real.pi * Real.sqrt (1 - ρ^2))) * (c * gaussianVariance' n f)^((1 + k_t t)^2) *
          (gaussianExpectation ρ (fun x y =>
            (∑ i, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2) ^ r)) ^ (1/r) := by ring

end Gaussian.RobustBorell
