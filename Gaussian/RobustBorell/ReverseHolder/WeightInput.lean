import Gaussian.RobustBorell.ReverseHolder.DerivativeBound
import Gaussian.Measure.Variance

/-!
# Reverse-Hölder lower bound for the derivative integrand

`reverse_holder_derivative_bound` is the reverse-Hölder step of the one-function derivative
lower bound (Proposition 6.1 of Mossel–Neeman, *Robust optimality of Gaussian noise stability*).
The bound `D0` on the exponential weight moment, and the lower bound on its power, are
hypotheses.
-/

open Finset

namespace Gaussian.RobustBorell

open BigOperators Real _root_.MeasureTheory Asymptotics

variable {n r : ℕ}

open Classical

/-- Reverse-Hölder inequality for the derivative integrand.

Let `0 < r < 1` and `β = r/(1-r)`. Given a bound `E_ρ[exp(β Q)] ≤ D0` on the exponential weight
moment with `D0^(-(1-r)/r) ≥ (c·Var(f))^{(1+k_t)²}`, and the `Lᵖ` hypotheses for Hölder,
  E_ρ[exp(-Q) |∇v_t(X) - ∇v_t(Y)|²]
    ≥ (c·Var(f))^{(1+k_t)²} · E_ρ[|∇v_t(X) - ∇v_t(Y)|^{2r}]^{1/r},
where `Q = quadraticFormQ (v_t t f X) (v_t t f Y) ρ`.
-/
theorem reverse_holder_derivative_bound {n : ℕ} (f : (Fin n → ℝ) → ℝ) (t ρ : ℝ)
    (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    -- An upper bound on the exponential-weight moment.
    (D0 : ℝ)
    (hD0 :
      gaussianExpectation (n := n) ρ (fun x y =>
        Real.exp ((r / (1 - r)) * quadraticFormQ (v_t t f x) (v_t t f y) ρ)) ≤ D0)
    -- `D0` is small enough to give the variance factor `(c·Var(f))^{(1+k_t)²}`.
    (hD0_pow : D0 ^ (-(1 - r) / r) ≥ (c * gaussianVariance' n f) ^ ((1 + k_t t) ^ 2))
    -- Integrability hypotheses for Hölder's inequality.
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
    gaussianExpectation ρ (fun x y =>
          Real.exp (-((v_t t f x)^2 + (v_t t f y)^2 - 2*ρ*(v_t t f x)*(v_t t f y)) / (2*(1 - ρ^2))) *
      (∑ i, (gradient' (v_t t f) x i - gradient' (v_t t f) y i)^2)) ≥
    (c * gaussianVariance' n f)^((1 + k_t t)^2) *
    (gaussianExpectation ρ (fun x y =>
        (∑ i, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2) ^ r)) ^ (1/r) := by
  /-
  Proof: reverse Hölder (`reverse_holder_gaussianExpectation_lower_bound`) gives
    E[W * G] ≥ E[G^r]^(1/r) / D0^((1-r)/r)
  for the weight `W = exp(-Q)` and `G = |∇v_t(X) - ∇v_t(Y)|²`; then `hD0_pow` bounds
  `D0^(-(1-r)/r)` from below.
  -/
  classical
  have hD0_nonneg : 0 ≤ D0 := by
    have hD_nonneg :
        0 ≤ gaussianExpectation (n := n) ρ (fun x y =>
            Real.exp ((r / (1 - r)) * quadraticFormQ (v_t t f x) (v_t t f y) ρ)) := by
      unfold gaussianExpectation
      exact MeasureTheory.integral_nonneg (fun _ => Real.exp_nonneg _)
    exact le_trans hD_nonneg hD0

  have hrev :
      gaussianExpectation (n := n) ρ (fun x y =>
          Real.exp (-quadraticFormQ (v_t t f x) (v_t t f y) ρ) *
            (∑ i : Fin n, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2)) ≥
        (gaussianExpectation (n := n) ρ (fun x y =>
            (∑ i : Fin n, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2) ^ r)) ^ (1 / r) /
          D0 ^ ((1 - r) / r) := by
    simpa using
      (Gaussian.RobustBorell.ReverseHolderDerivativeBound.reverse_holder_gaussianExpectation_lower_bound
        (n := n) (v := v_t t f) (ρ := ρ) (r := r) hr0 hr1 D0 hD0 h_memlp_f h_memlp_g)

  set a : ℝ := (1 - r) / r
  have hDpow : (D0 ^ a)⁻¹ = D0 ^ (-a) := (Real.rpow_neg hD0_nonneg a).symm

  have hnum_nonneg :
      0 ≤ (gaussianExpectation (n := n) ρ (fun x y =>
            (∑ i : Fin n, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2) ^ r)) ^ (1 / r) := by
    refine Real.rpow_nonneg ?_ _
    have hnonneg :
        0 ≤ᵐ[Measure.pi (fun _ : Fin n => bivariateGaussian ρ)]
          (fun xy : Fin n → ℝ × ℝ =>
            ((∑ i : Fin n,
                (gradient' (v_t t f) (fun i => (xy i).1) i -
                  gradient' (v_t t f) (fun i => (xy i).2) i) ^ 2)) ^ r) := by
      refine ae_of_all _ (fun xy => ?_)
      have : 0 ≤ ∑ i : Fin n,
          (gradient' (v_t t f) (fun i => (xy i).1) i -
            gradient' (v_t t f) (fun i => (xy i).2) i) ^ 2 :=
        Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      exact Real.rpow_nonneg this _
    simpa [gaussianExpectation] using MeasureTheory.integral_nonneg_of_ae hnonneg

  -- `hrev` gives the bound with denominator `D0^((1-r)/r)`; replace `1/D0^((1-r)/r)` by its
  -- lower bound from `hD0_pow`.
  have : gaussianExpectation ρ (fun x y =>
        Real.exp (-quadraticFormQ (v_t t f x) (v_t t f y) ρ) *
          (∑ i : Fin n, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2)) ≥
      (gaussianExpectation (n := n) ρ (fun x y =>
          (∑ i : Fin n, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2) ^ r)) ^ (1 / r) *
        D0 ^ (-a) := by
    -- `A / (D^a) = A * (D^a)⁻¹ = A * D^(-a)`.
    have hrewrite :
        (gaussianExpectation (n := n) ρ (fun x y =>
            (∑ i : Fin n, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2) ^ r)) ^ (1 / r) /
          D0 ^ a =
          (gaussianExpectation (n := n) ρ (fun x y =>
              (∑ i : Fin n, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2) ^ r)) ^ (1 / r) *
            D0 ^ (-a) := by
      rw [div_eq_mul_inv, hDpow]
    have hrev_le :
        (gaussianExpectation (n := n) ρ (fun x y =>
              (∑ i : Fin n, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2) ^ r)) ^ (1 / r) /
            D0 ^ a ≤
          gaussianExpectation (n := n) ρ (fun x y =>
            Real.exp (-quadraticFormQ (v_t t f x) (v_t t f y) ρ) *
              (∑ i : Fin n, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2)) := by
      simpa [ge_iff_le] using hrev
    have hrev_le' :
        (gaussianExpectation (n := n) ρ (fun x y =>
              (∑ i : Fin n, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2) ^ r)) ^ (1 / r) *
            D0 ^ (-a) ≤
          gaussianExpectation (n := n) ρ (fun x y =>
            Real.exp (-quadraticFormQ (v_t t f x) (v_t t f y) ρ) *
              (∑ i : Fin n, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2)) := by
      have hEq :
          (gaussianExpectation (n := n) ρ (fun x y =>
                (∑ i : Fin n, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2) ^ r)) ^ (1 / r) *
              D0 ^ (-a) =
            (gaussianExpectation (n := n) ρ (fun x y =>
                (∑ i : Fin n, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2) ^ r)) ^ (1 / r) /
              D0 ^ a := by
        simpa [hrewrite] using hrewrite.symm
      rw [hEq]
      exact hrev_le
    simpa [ge_iff_le] using hrev_le'

  have hmul :
      (gaussianExpectation (n := n) ρ (fun x y =>
          (∑ i : Fin n, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2) ^ r)) ^ (1 / r) *
        D0 ^ (-a) ≥
      (gaussianExpectation (n := n) ρ (fun x y =>
          (∑ i : Fin n, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2) ^ r)) ^ (1 / r) *
        (c * gaussianVariance' n f) ^ ((1 + k_t t) ^ 2) := by
    have hD_lower' :
        (c * gaussianVariance' n f) ^ ((1 + k_t t) ^ 2) ≤ D0 ^ (-a) := by
      have hw :
          (c * gaussianVariance' n f) ^ ((1 + k_t t) ^ 2) ≤ D0 ^ (-(1 - r) / r) := by
        simpa [ge_iff_le] using hD0_pow
      have hw' :
          (c * gaussianVariance' n f) ^ ((1 + k_t t) ^ 2) ≤ D0 ^ ((r - 1) / r) := by
        simpa using hw
      have hab : (r - 1) / r = -a := by
        simp [a]
        ring
      simpa [hab] using hw'
    have := mul_le_mul_of_nonneg_left hD_lower' hnum_nonneg
    simpa [ge_iff_le, mul_assoc, mul_left_comm, mul_comm] using this

  -- Expand `quadraticFormQ` to match the statement.
  have hQ :
      gaussianExpectation ρ (fun x y =>
          Real.exp (-((v_t t f x) ^ 2 + (v_t t f y) ^ 2 - 2 * ρ * (v_t t f x) * (v_t t f y)) /
              (2 * (1 - ρ ^ 2))) *
            (∑ i : Fin n, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2)) =
        gaussianExpectation ρ (fun x y =>
          Real.exp (-quadraticFormQ (v_t t f x) (v_t t f y) ρ) *
            (∑ i : Fin n, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2)) := by
    refine congrArg (fun F => gaussianExpectation (n := n) ρ F) ?_
    funext x y
    unfold quadraticFormQ
    set A : ℝ :=
      (v_t t f x) ^ 2 + (v_t t f y) ^ 2 - 2 * ρ * (v_t t f x) * (v_t t f y)
    have harg : (-A) / (2 * (1 - ρ ^ 2)) = -(A / (2 * (1 - ρ ^ 2))) := by
      simp [neg_div]
    rw [harg]

  calc
    gaussianExpectation ρ (fun x y =>
        Real.exp (-((v_t t f x) ^ 2 + (v_t t f y) ^ 2 - 2 * ρ * (v_t t f x) * (v_t t f y)) /
            (2 * (1 - ρ ^ 2))) *
          (∑ i : Fin n, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2))
        = gaussianExpectation ρ (fun x y =>
          Real.exp (-quadraticFormQ (v_t t f x) (v_t t f y) ρ) *
            (∑ i : Fin n, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2)) := by
              exact hQ
    _ ≥ (gaussianExpectation (n := n) ρ (fun x y =>
          (∑ i : Fin n, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2) ^ r)) ^ (1 / r) *
        (c * gaussianVariance' n f) ^ ((1 + k_t t) ^ 2) := by
          exact ge_trans this hmul
    _ = (c * gaussianVariance' n f) ^ ((1 + k_t t) ^ 2) *
        (gaussianExpectation (n := n) ρ (fun x y =>
          (∑ i : Fin n, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2) ^ r)) ^ (1 / r) := by
          ring



end Gaussian.RobustBorell
