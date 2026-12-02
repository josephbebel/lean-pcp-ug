import Gaussian.RobustBorell.DerivativeBound.OneFunc.Core
import Gaussian.RobustBorell.ReverseHolder.DerivativeBound

/-!
# One-function derivative lower bound with a general reverse-Hölder weight

`Gaussian.RobustBorell.derivative_lower_bound_1_func` assumes the reverse-Hölder weight bound in
the specific form

`(E_ρ exp(β Q))^(-(1-r)/r) ≥ (c * Var(f))^((1 + k_t t)^2)`, with `β = r/(1-r)`.

This file proves the same results for an arbitrary lower bound `W` in place of
`(c * Var(f))^((1 + k_t t)^2)`:

- `Gaussian.RobustBorell.reverse_holder_derivative_bound_with_weight`: the reverse-Hölder step
  `E_ρ[exp(-Q) D] ≥ W · (E_ρ[D^r])^{1/r}`, with `D` the squared gradient difference;
- `Gaussian.RobustBorell.derivative_lower_bound_1_func_with_weight`: the derivative bound
  `d/dt R_t(f, f; ρ) ≥ ρ/(2π√(1-ρ²)) · W · (E_ρ[D^r])^{1/r}`.
-/

namespace Gaussian.RobustBorell

open Classical
open scoped BigOperators
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

/-- `(E_ρ[(∑ᵢ (∂ᵢv(X) - ∂ᵢv(Y))²)^r])^{1/r}` is nonnegative. -/
lemma gaussianExpectation_gradEnergy_rpow_nonneg'
    (v : (Fin n → ℝ) → ℝ) (ρ r : ℝ) :
    0 ≤
      (gaussianExpectation (n := n) ρ (fun x y =>
        (∑ i : Fin n, (gradient' v x i - gradient' v y i) ^ 2) ^ r)) ^ (1 / r) := by
  refine Real.rpow_nonneg ?_ _
  have hnonneg :
      0 ≤ᵐ[Measure.pi (fun _ : Fin n => bivariateGaussian ρ)]
        (fun xy : Fin n → ℝ × ℝ =>
          (∑ i : Fin n,
              (gradient' v (fun i => (xy i).1) i - gradient' v (fun i => (xy i).2) i) ^ 2) ^ r) := by
    refine ae_of_all _ (fun xy => ?_)
    have : 0 ≤ ∑ i : Fin n,
        (gradient' v (fun i => (xy i).1) i - gradient' v (fun i => (xy i).2) i) ^ 2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    exact Real.rpow_nonneg this _
  simpa [gaussianExpectation] using MeasureTheory.integral_nonneg_of_ae hnonneg

/--
Reverse-Hölder lower bound for the derivative integrand with a general weight `W`: if `0 < r < 1`,
`(E_ρ exp(β Q))^(-(1-r)/r) ≥ W` with `β = r/(1-r)`, and the two `MemLp` hypotheses hold, then
`E_ρ[exp(-Q) D] ≥ W · (E_ρ[D^r])^{1/r}`, where `D = ∑ᵢ (∂ᵢv_t(X) - ∂ᵢv_t(Y))²`.

The proof applies `Gaussian.RobustBorell.reverse_holder_derivative_bound` with
`D0 = E_ρ exp(β Q)`.
-/
theorem reverse_holder_derivative_bound_with_weight
    (f : (Fin n → ℝ) → ℝ) (t ρ r : ℝ)
    (hr0 : 0 < r) (hr1 : r < 1)
    (W : ℝ)
    (h_weight :
      (gaussianExpectation (n := n) ρ (fun x y =>
          Real.exp ((r / (1 - r)) * quadraticFormQ (v_t t f x) (v_t t f y) ρ))) ^
        (-(1 - r) / r) ≥ W)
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
    gaussianExpectation (n := n) ρ (fun x y =>
          Real.exp (-quadraticFormQ (v_t t f x) (v_t t f y) ρ) *
            (∑ i, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2)) ≥
      W *
        (gaussianExpectation (n := n) ρ (fun x y =>
          (∑ i, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2) ^ r)) ^ (1 / r) := by
  -- Step 1: reverse Hölder with `D = E exp(β Q)`.
  set D : ℝ :=
    gaussianExpectation (n := n) ρ (fun x y =>
      Real.exp ((r / (1 - r)) * quadraticFormQ (v_t t f x) (v_t t f y) ρ))
  have hrev :=
    Gaussian.RobustBorell.ReverseHolderDerivativeBound.reverse_holder_gaussianExpectation_lower_bound
      (n := n) (v := v_t t f) (ρ := ρ) (r := r) hr0 hr1 D
      (h_weight := by
        simp [D])
      h_memlp_f h_memlp_g

  -- Step 2: rewrite `... / D^a` as `... * D^(-a)`, then use `D^(-a) ≥ W`.
  set a : ℝ := (1 - r) / r
  have hD_nonneg : 0 ≤ D := by
    have hnn :
        0 ≤ᵐ[Measure.pi (fun _ : Fin n => bivariateGaussian ρ)]
          (fun xy : Fin n → ℝ × ℝ =>
            Real.exp ((r / (1 - r)) *
              quadraticFormQ (v_t t f (fun i => (xy i).1)) (v_t t f (fun i => (xy i).2)) ρ)) := by
      refine ae_of_all _ (fun _ => Real.exp_nonneg _)
    have : 0 ≤ ∫ xy : Fin n → ℝ × ℝ,
        Real.exp ((r / (1 - r)) *
          quadraticFormQ (v_t t f (fun i => (xy i).1)) (v_t t f (fun i => (xy i).2)) ρ) ∂
          Measure.pi (fun _ : Fin n => bivariateGaussian ρ) :=
      MeasureTheory.integral_nonneg_of_ae hnn
    simpa [gaussianExpectation, D] using this

  have hDinv : (D ^ a)⁻¹ = D ^ (-a) := (Real.rpow_neg hD_nonneg a).symm
  have hgrad_nonneg :
      0 ≤
        (gaussianExpectation (n := n) ρ (fun x y =>
          (∑ i : Fin n, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2) ^ r)) ^ (1 / r) :=
    gaussianExpectation_gradEnergy_rpow_nonneg' (n := n) (v := v_t t f) ρ r

  have hrewrite :
      (gaussianExpectation (n := n) ρ (fun x y =>
          (∑ i : Fin n, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2) ^ r)) ^ (1 / r) /
          D ^ a =
        (gaussianExpectation (n := n) ρ (fun x y =>
          (∑ i : Fin n, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2) ^ r)) ^ (1 / r) *
          D ^ (-a) := by
    rw [div_eq_mul_inv, hDinv]

  have h_weight' : D ^ (-a) ≥ W := by
    have ha : (-(1 - r) / r : ℝ) = -a := by
      simp [a]
      ring
    have ha' : (-a : ℝ) = (r - 1) / r := by
      simp [a]
      ring
    simpa [D, ha, ha'] using h_weight

  have hmul :
      (gaussianExpectation (n := n) ρ (fun x y =>
          (∑ i : Fin n, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2) ^ r)) ^ (1 / r) *
          D ^ (-a) ≥
        (gaussianExpectation (n := n) ρ (fun x y =>
          (∑ i : Fin n, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2) ^ r)) ^ (1 / r) *
          W := by
    -- Multiply `D^(-a) ≥ W` by the nonnegative gradient factor.
    have := mul_le_mul_of_nonneg_left (by simpa [ge_iff_le] using h_weight') hgrad_nonneg
    simpa [ge_iff_le, mul_assoc, mul_left_comm, mul_comm] using this

  have hrev' :
      gaussianExpectation (n := n) ρ (fun x y =>
          Real.exp (-quadraticFormQ (v_t t f x) (v_t t f y) ρ) *
            (∑ i, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2)) ≥
        (gaussianExpectation (n := n) ρ (fun x y =>
          (∑ i, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2) ^ r)) ^ (1 / r) *
          D ^ (-a) := by
    have hrev_le :
        (gaussianExpectation (n := n) ρ (fun x y =>
            (∑ i, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2) ^ r)) ^ (1 / r) / D ^ a ≤
          gaussianExpectation (n := n) ρ (fun x y =>
            Real.exp (-quadraticFormQ (v_t t f x) (v_t t f y) ρ) *
              (∑ i, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2)) := by
      simpa [D, ge_iff_le] using hrev
    have hrev_le' :
        (gaussianExpectation (n := n) ρ (fun x y =>
            (∑ i, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2) ^ r)) ^ (1 / r) *
            D ^ (-a) ≤
          gaussianExpectation (n := n) ρ (fun x y =>
            Real.exp (-quadraticFormQ (v_t t f x) (v_t t f y) ρ) *
              (∑ i, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2)) := by
      rw [hrewrite] at hrev_le
      exact hrev_le
    simpa [ge_iff_le] using hrev_le'

  have hfinal := ge_trans hrev' hmul
  simpa [mul_assoc, mul_left_comm, mul_comm] using hfinal

/--
One-function derivative lower bound with a general reverse-Hölder weight `W`: under the hypotheses
of `Gaussian.RobustBorell.derivative_lower_bound_1_func`, with `h_weight` weakened to
`(E_ρ exp(β Q))^(-(1-r)/r) ≥ W`,
`d/dt R_t(f, f; ρ) ≥ ρ/(2π√(1-ρ²)) · W · (E_ρ[D^r])^{1/r}`.
-/
theorem derivative_lower_bound_1_func_with_weight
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
    (W : ℝ)
    (h_weight :
      (gaussianExpectation (n := n) ρ (fun x y =>
          Real.exp ((r / (1 - r)) * quadraticFormQ (v_t t f x) (v_t t f y) ρ))) ^
        (-(1 - r) / r) ≥ W)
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
    deriv (fun s => R_t s f f ρ) t ≥
      (ρ / (2 * Real.pi * Real.sqrt (1 - ρ^2))) * W *
        (gaussianExpectation (n := n) ρ (fun x y =>
          (∑ i, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2) ^ r)) ^ (1 / r) := by
  -- Step 1: derivative formula (as in `derivative_lower_bound_1_func`).
  have h_deriv := deriv_R_t_formula f f t ρ hρ h_range h_range
    ε hε hε_half hf_uniform_interior ε hε hε_half hf_uniform_interior
    hf_meas hf_meas hf_smooth hf_smooth hf_grad_growth hf_grad_growth
    hf_hess_growth hf_hess_growth hf_third_growth hf_third_growth ht

  -- Step 2: reverse-Hölder lower bound for the integrand.
  have h_reverse :=
    reverse_holder_derivative_bound_with_weight (n := n) (f := f) (t := t) (ρ := ρ) (r := r)
      hr0 hr1 (W := W) (h_weight := h_weight) h_memlp_f h_memlp_g

  -- Step 3: combine using coefficient positivity.
  have h_coeff_nonneg : 0 ≤ ρ / (2 * Real.pi * Real.sqrt (1 - ρ^2)) :=
    deriv_coeff_nonneg ρ hρ

  calc deriv (fun s => R_t s f f ρ) t
      = (ρ / (2 * Real.pi * Real.sqrt (1 - ρ^2))) *
          gaussianExpectation (n := n) ρ (fun x y =>
            Real.exp (-((v_t t f x)^2 + (v_t t f y)^2 - 2*ρ*(v_t t f x)*(v_t t f y)) / (2*(1 - ρ^2))) *
              (∑ i, (gradient' (v_t t f) x i - gradient' (v_t t f) y i)^2)) := by
          simp only [gaussianExpectation]
          convert h_deriv using 3
    _ ≥ (ρ / (2 * Real.pi * Real.sqrt (1 - ρ^2))) *
          (W *
            (gaussianExpectation (n := n) ρ (fun x y =>
              (∑ i, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2) ^ r)) ^ (1 / r)) := by
          have h_reverse_le :
              W *
                  (gaussianExpectation (n := n) ρ (fun x y =>
                    (∑ i, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2) ^ r)) ^ (1 / r) ≤
                gaussianExpectation (n := n) ρ (fun x y =>
                  Real.exp (-((v_t t f x)^2 + (v_t t f y)^2 - 2*ρ*(v_t t f x)*(v_t t f y)) / (2*(1 - ρ^2))) *
                    (∑ i, (gradient' (v_t t f) x i - gradient' (v_t t f) y i)^2)) := by
            have hexp :
                (fun x y =>
                    Real.exp (-quadraticFormQ (v_t t f x) (v_t t f y) ρ) *
                      (∑ i, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2)) =
                  (fun x y =>
                    Real.exp (-((v_t t f x)^2 + (v_t t f y)^2 - 2 * ρ * (v_t t f x) * (v_t t f y)) /
                        (2 * (1 - ρ ^ 2))) *
                      (∑ i, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2)) := by
              funext x y
              have hq :
                  -quadraticFormQ (v_t t f x) (v_t t f y) ρ =
                    -((v_t t f x) ^ 2 + (v_t t f y) ^ 2 - 2 * ρ * (v_t t f x) * (v_t t f y)) /
                      (2 * (1 - ρ ^ 2)) := by
                unfold quadraticFormQ
                ring_nf
              simp [hq, mul_assoc]
            simpa [hexp, ge_iff_le, mul_assoc, mul_left_comm, mul_comm] using h_reverse
          exact mul_le_mul_of_nonneg_left h_reverse_le h_coeff_nonneg
    _ = (ρ / (2 * Real.pi * Real.sqrt (1 - ρ^2))) * W *
          (gaussianExpectation (n := n) ρ (fun x y =>
            (∑ i, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2) ^ r)) ^ (1 / r) := by
          ring

end

end Gaussian.RobustBorell
