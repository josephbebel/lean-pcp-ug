import Gaussian.RobustBorell.DerivativeBound.D0Pow
import Gaussian.RobustBorell.ReverseHolder.DerivativeBound
open Finset

namespace Gaussian.RobustBorell

open Classical
open BigOperators Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

/-!
# Reverse-Hölder lower bound with the scaled constant `D0`

This file combines two estimates on the derivative integrand of the noise stability along the
Borell path (Mossel–Neeman, *Robust optimality of Gaussian noise stability*):

1. `ReverseHolderDerivativeBound.reverse_holder_gaussianExpectation_lower_bound`, which extracts
   a factor `D0 ^ (-(1-r)/r)` from the integrand by reverse Hölder;
2. `Gaussian.RobustBorell.D0_pow_lower_bound_of_scaled_D0`, a lower bound on that power when `D0`
   has the `β`-scaled form `(16π)^(β(1+L)^2) * exp(β M^2/2)` and `M` is a median of `v`.

The remaining analytic input is the scaled weight-moment inequality
`E_ρ[exp(β Q(v(X),v(Y),ρ))] ≤ D0` with `β = r/(1-r)`, which is a hypothesis.
-/

namespace ReverseHolderPipeline

variable {n : ℕ} {ρ r : ℝ}

/-- The standard Gaussian measure on `ℝⁿ`, as a product of `n` copies of `N(0,1)`. -/
private def γn (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => gaussianReal 0 1)

private lemma gaussianExpectation_gradEnergy_rpow_nonneg (v : (Fin n → ℝ) → ℝ) (ρ r : ℝ) :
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

/-- Lower bound on the derivative integrand. Let `v` be `L`-Lipschitz with median `M` under the
standard Gaussian, and `0 < r < 1`. If the weight moment `E_ρ[exp((r/(1-r)) Q(v x, v y, ρ))]` is at
most `D0 = (16π)^((r/(1-r))(1+L)^2) * exp((r/(1-r)) M^2/2)`, then
`E_ρ[exp(-Q) · G] ≥ (c · Var[Φ ∘ v])^((1+L)^2) · E_ρ[G^r]^(1/r)`, where
`G(x,y) = ∑ i, (∇v(x)_i - ∇v(y)_i)²` and `c` is the reverse-Hölder constant.
-/
theorem reverse_holder_gaussianExpectation_lower_bound_scaledD0
    (v : (Fin n → ℝ) → ℝ) (L : ℝ) (hL : 0 < L)
    (hv_meas : Measurable v)
    (hv_lip_euc : LipschitzWith ⟨L, hL.le⟩ (fun x : GaussianSpaceEuc n => v x.ofLp))
    (M : ℝ)
    (h_median_le : (1 / 2 : ENNReal) ≤ (γn n) {x | v x ≤ M})
    (h_median_ge : (1 / 2 : ENNReal) ≤ (γn n) {x | v x ≥ M})
    (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    -- Scaled weight-moment bound with `β = r/(1-r)`.
    (h_weight_scaled :
      gaussianExpectation (n := n) ρ (fun x y =>
        Real.exp ((r / (1 - r)) * quadraticFormQ (v x) (v y) ρ)) ≤
        (16 * Real.pi) ^ ((r / (1 - r)) * (1 + L) ^ 2) *
          Real.exp ((r / (1 - r)) * M ^ 2 / 2))
    -- Integrability of the two factors of the reverse-Hölder split.
    (h_memlp_f :
      MemLp
        (fun xy : Fin n → ℝ × ℝ =>
          (Real.exp (-quadraticFormQ (v (fun i => (xy i).1)) (v (fun i => (xy i).2)) ρ) *
              (∑ i : Fin n,
                (gradient' v (fun i => (xy i).1) i - gradient' v (fun i => (xy i).2) i) ^ 2)) ^ r)
        (ENNReal.ofReal (1 / r))
        (Measure.pi (fun _ : Fin n => bivariateGaussian ρ)))
    (h_memlp_g :
      MemLp
        (fun xy : Fin n → ℝ × ℝ =>
          (Real.exp (-quadraticFormQ (v (fun i => (xy i).1)) (v (fun i => (xy i).2)) ρ)) ^ (-r))
        (ENNReal.ofReal (1 / (1 - r)))
        (Measure.pi (fun _ : Fin n => bivariateGaussian ρ))) :
    gaussianExpectation (n := n) ρ (fun x y =>
        Real.exp (-quadraticFormQ (v x) (v y) ρ) *
          (∑ i : Fin n, (gradient' v x i - gradient' v y i) ^ 2)) ≥
      (c * gaussianVariance' n (fun x => stdNormalCDF (v x))) ^ ((1 + L) ^ 2) *
        (gaussianExpectation (n := n) ρ (fun x y =>
          (∑ i : Fin n, (gradient' v x i - gradient' v y i) ^ 2) ^ r)) ^ (1 / r) := by
  classical
  -- Instantiate the reverse-Hölder step with the explicit scaled constant `D0`.
  set D0 : ℝ :=
    (16 * Real.pi) ^ ((r / (1 - r)) * (1 + L) ^ 2) *
      Real.exp ((r / (1 - r)) * M ^ 2 / 2) with hD0_def
  have hrev :=
    Gaussian.RobustBorell.ReverseHolderDerivativeBound.reverse_holder_gaussianExpectation_lower_bound
      (n := n) (v := v) (ρ := ρ) (r := r) hr0 hr1 D0
      (by simpa [D0, hD0_def] using h_weight_scaled)
      h_memlp_f h_memlp_g

  -- Rewrite `/ D0 ^ ((1-r)/r)` as `* D0 ^ (-(1-r)/r)`.
  set a : ℝ := (1 - r) / r
  have hD0_nonneg : 0 ≤ D0 := by
    have hbase : 0 ≤ (16 * Real.pi : ℝ) := by nlinarith [Real.pi_pos.le]
    have h1 : 0 ≤ (16 * Real.pi) ^ ((r / (1 - r)) * (1 + L) ^ 2) := Real.rpow_nonneg hbase _
    have h2 : 0 ≤ Real.exp ((r / (1 - r)) * M ^ 2 / 2) := Real.exp_nonneg _
    simpa [D0, hD0_def] using mul_nonneg h1 h2
  have hDpow : (D0 ^ a)⁻¹ = D0 ^ (-a) := (Real.rpow_neg hD0_nonneg a).symm

  have hgrad_nonneg :
      0 ≤
        (gaussianExpectation (n := n) ρ (fun x y =>
          (∑ i : Fin n, (gradient' v x i - gradient' v y i) ^ 2) ^ r)) ^ (1 / r) :=
    gaussianExpectation_gradEnergy_rpow_nonneg (n := n) v ρ r

  have hrewrite :
      (gaussianExpectation (n := n) ρ (fun x y =>
          (∑ i : Fin n, (gradient' v x i - gradient' v y i) ^ 2) ^ r)) ^ (1 / r) /
        D0 ^ a =
        (gaussianExpectation (n := n) ρ (fun x y =>
          (∑ i : Fin n, (gradient' v x i - gradient' v y i) ^ 2) ^ r)) ^ (1 / r) *
          D0 ^ (-a) := by
    rw [div_eq_mul_inv, hDpow]

  have hrev' :
      gaussianExpectation (n := n) ρ (fun x y =>
          Real.exp (-quadraticFormQ (v x) (v y) ρ) *
            (∑ i : Fin n, (gradient' v x i - gradient' v y i) ^ 2)) ≥
        (gaussianExpectation (n := n) ρ (fun x y =>
          (∑ i : Fin n, (gradient' v x i - gradient' v y i) ^ 2) ^ r)) ^ (1 / r) *
          D0 ^ (-a) := by
    -- rewrite the RHS of `hrev` using `hrewrite`
    have hrev_le :
        (gaussianExpectation (n := n) ρ (fun x y =>
            (∑ i : Fin n, (gradient' v x i - gradient' v y i) ^ 2) ^ r)) ^ (1 / r) /
          D0 ^ a ≤
          gaussianExpectation (n := n) ρ (fun x y =>
            Real.exp (-quadraticFormQ (v x) (v y) ρ) *
              (∑ i : Fin n, (gradient' v x i - gradient' v y i) ^ 2)) := by
      simpa [ge_iff_le] using hrev
    have hrev_le' :
        (gaussianExpectation (n := n) ρ (fun x y =>
            (∑ i : Fin n, (gradient' v x i - gradient' v y i) ^ 2) ^ r)) ^ (1 / r) *
          D0 ^ (-a) ≤
          gaussianExpectation (n := n) ρ (fun x y =>
            Real.exp (-quadraticFormQ (v x) (v y) ρ) *
              (∑ i : Fin n, (gradient' v x i - gradient' v y i) ^ 2)) := by
      -- `rw` rather than `simp` to avoid coercion loops.
      rw [hrewrite] at hrev_le
      exact hrev_le
    simpa [ge_iff_le] using hrev_le'

  -- Discharge the `D0 ^ (-(1-r)/r)` factor from the median estimate.
  have hD0_pow :
      D0 ^ (-(1 - r) / r) ≥ (c * gaussianVariance' n (fun x => stdNormalCDF (v x))) ^ ((1 + L) ^ 2) := by
    have hab : (-a : ℝ) = (-(1 - r) / r) := by
      simp [a]
      ring
    have := Gaussian.RobustBorell.D0_pow_lower_bound_of_scaled_D0 (n := n)
      v L hL hv_meas hv_lip_euc M h_median_le h_median_ge r hr0 hr1
    simpa [D0, hD0_def, hab, mul_assoc, mul_left_comm, mul_comm] using this

  have hmul :
      (gaussianExpectation (n := n) ρ (fun x y =>
          (∑ i : Fin n, (gradient' v x i - gradient' v y i) ^ 2) ^ r)) ^ (1 / r) *
        D0 ^ (-a) ≥
      (gaussianExpectation (n := n) ρ (fun x y =>
          (∑ i : Fin n, (gradient' v x i - gradient' v y i) ^ 2) ^ r)) ^ (1 / r) *
        (c * gaussianVariance' n (fun x => stdNormalCDF (v x))) ^ ((1 + L) ^ 2) := by
    have hab : (-a : ℝ) = (-(1 - r) / r) := by
      simp [a]
      ring
    have hD_lower :
        (c * gaussianVariance' n (fun x => stdNormalCDF (v x))) ^ ((1 + L) ^ 2) ≤ D0 ^ (-a) := by
      simpa [ge_iff_le, hab] using hD0_pow
    have := mul_le_mul_of_nonneg_left hD_lower hgrad_nonneg
    simpa [ge_iff_le, mul_assoc, mul_left_comm, mul_comm] using this

  have hfinal := ge_trans hrev' hmul
  simpa [mul_assoc, mul_left_comm, mul_comm] using hfinal

end ReverseHolderPipeline

end

end Gaussian.RobustBorell
