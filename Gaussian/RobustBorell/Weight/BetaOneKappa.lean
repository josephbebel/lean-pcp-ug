import Gaussian.RobustBorell.Weight.MedianToVariance
import Gaussian.RobustBorell.Weight.Algebra
import Gaussian.RobustBorell.Weight.Bridge.BetaOne

/-!
# Robust Borell (one function): the β = 1 weight input with a general median exponent

For β = 1 (i.e. reverse-Hölder exponent `-1`), the weight input is an upper bound on
`E_ρ[exp(Q(v_t(X), v_t(Y), ρ))]`.

Mossel–Neeman state this bound as `≤ C * exp(M^2/2)`. This file allows a general coefficient
`κ` of `M^2`:

* from `E exp(Q) ≤ C * exp(κ * M^2)` obtain `(E exp(Q))⁻¹ ≥ (1/C) * exp(-κ * M^2)`, and
* convert `exp(-κ * M^2)` to a variance lower bound using the median-to-variance
  inequality `exp(-M^2/2) ≥ (c * Var(f))^((1+L)^2)`, where `c = reverseHolderConst`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

/-- The β = 1 weight input with median exponent `κ ≥ 0`. Let `f` be measurable with values in
`[0,1]`, `t > 0`, `P_t f` valued in `(0,1)`, `v_t t f` Euclidean `L`-Lipschitz (`L > 0`) with median
`M`, and `exp(Q(v_t(X), v_t(Y); ρ))` integrable. If `E_ρ exp(Q) ≤ C exp(κ M²)` with `C > 0`, then
`(E_ρ exp(Q))⁻¹ ≥ (1/C) (c Var(f))^((1+L)² · 2κ)`. -/
lemma vt_h_weight_beta_one_of_moment_upper_kappa
    (f : (Fin n → ℝ) → ℝ) (t ρ : ℝ)
    (hf_meas : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (ht : 0 < t)
    (L : ℝ) (hL : 0 < L)
    (hv_lip_euc :
      LipschitzWith ⟨L, hL.le⟩ (fun x : GaussianSpaceEuc n => v_t t f x.ofLp))
    (M : ℝ)
    (h_median_le :
      (1 / 2 : ENNReal) ≤
        (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) {x : Fin n → ℝ | v_t t f x ≤ M})
    (h_median_ge :
      (1 / 2 : ENNReal) ≤
        (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) {x : Fin n → ℝ | v_t t f x ≥ M})
    (hf_interior : ∀ x, ornsteinUhlenbeck' n t f x ∈ Set.Ioo (0 : ℝ) 1)
    (C κ : ℝ) (hC : 0 < C) (hκ : 0 ≤ κ)
    (h_int :
      Integrable
        (fun xy : Fin n → ℝ × ℝ =>
          Real.exp (quadraticFormQ
            (v_t t f (fun i => (xy i).1))
            (v_t t f (fun i => (xy i).2)) ρ))
        (Measure.pi (fun _ : Fin n => bivariateGaussian ρ)))
    (h_moment :
      gaussianExpectation (n := n) ρ (fun x y =>
          Real.exp (quadraticFormQ (v_t t f x) (v_t t f y) ρ)) ≤
        C * Real.exp (κ * M ^ 2)) :
    (gaussianExpectation (n := n) ρ (fun x y =>
        Real.exp (quadraticFormQ (v_t t f x) (v_t t f y) ρ)))⁻¹ ≥
      (1 / C) * (c * gaussianVariance' n f) ^ (((1 + L) ^ 2) * (2 * κ)) := by
  classical
  -- First convert the moment bound into a lower bound on `E⁻¹`.
  have hE_pos :
      0 < gaussianExpectation (n := n) ρ (fun x y =>
        Real.exp (quadraticFormQ (v_t t f x) (v_t t f y) ρ)) := by
    simpa using
      (Gaussian.RobustBorell.gaussianExpectation_exp_quadraticFormQ_pos (n := n) (ρ := ρ) (β := (1 : ℝ))
        (v := v_t t f) (h_int := by simpa using h_int))

  have hE_inv_ge :
      (gaussianExpectation (n := n) ρ (fun x y =>
          Real.exp (quadraticFormQ (v_t t f x) (v_t t f y) ρ)))⁻¹ ≥
        (C * Real.exp (κ * M ^ 2))⁻¹ := by
    have := one_div_le_one_div_of_le hE_pos h_moment
    simpa [one_div, ge_iff_le] using this

  have h_inv_simp :
      (C * Real.exp (κ * M ^ 2))⁻¹ = (1 / C) * Real.exp (-κ * M ^ 2) := by
    have hCne : C ≠ 0 := hC.ne'
    calc
      (C * Real.exp (κ * M ^ 2))⁻¹
          = (1 / C) * (Real.exp (κ * M ^ 2))⁻¹ := by
              simp [one_div, mul_inv_rev, mul_comm]
      _ = (1 / C) * Real.exp (-κ * M ^ 2) := by
            simp [one_div, (Real.exp_neg (κ * M ^ 2)).symm]

  -- Now bound `exp(-κ*M^2)` using the median→variance lemma at exponent `2κ`.
  have h_medVar :
      Real.exp (-(M ^ 2) / 2) ≥ (c * gaussianVariance' n f) ^ ((1 + L) ^ 2) :=
    vt_exp_neg_median_sq_half_ge_cVar (n := n)
      (f := f) (t := t) (hf_meas := hf_meas) (hf0 := hf0) (hf1 := hf1)
      (ht := ht) (L := L) hL (hv_lip_euc := hv_lip_euc)
      (M := M) (h_median_le := h_median_le) (h_median_ge := h_median_ge)
      (hf_interior := hf_interior)

  have h_exp_rewrite : Real.exp (-κ * M ^ 2) = (Real.exp (-(M ^ 2) / 2)) ^ (2 * κ) := by
    -- `exp(-κ M²) = (exp(-M²/2))^(2κ)`.
    have hpos : 0 < Real.exp (-(M ^ 2) / 2) := Real.exp_pos _
    simp [Real.rpow_def_of_pos hpos, Real.log_exp, mul_left_comm, mul_comm]
    ring_nf

  have hpow :
      (Real.exp (-(M ^ 2) / 2)) ^ (2 * κ) ≥
        ((c * gaussianVariance' n f) ^ ((1 + L) ^ 2)) ^ (2 * κ) := by
    have hκ' : 0 ≤ 2 * κ := by nlinarith
    have hbase :
        (c * gaussianVariance' n f) ^ ((1 + L) ^ 2) ≤ Real.exp (-(M ^ 2) / 2) := by
      simpa [ge_iff_le] using h_medVar
    have hnn :
        0 ≤ (c * gaussianVariance' n f) ^ ((1 + L) ^ 2) := by
      have : 0 ≤ (c * gaussianVariance' n f) := by
        exact mul_nonneg (le_of_lt reverseHolderConst_pos) (gaussianVariance'_nonneg (n := n) f)
      exact Real.rpow_nonneg this _
    exact (Real.rpow_le_rpow hnn hbase hκ').trans_eq (by simp)

  have h_var :
      Real.exp (-κ * M ^ 2) ≥ (c * gaussianVariance' n f) ^ (((1 + L) ^ 2) * (2 * κ)) := by
    have hR :
        ((c * gaussianVariance' n f) ^ ((1 + L) ^ 2)) ^ (2 * κ) =
          (c * gaussianVariance' n f) ^ (((1 + L) ^ 2) * (2 * κ)) := by
      have hbase_nonneg : 0 ≤ (c * gaussianVariance' n f) := by
        exact mul_nonneg (le_of_lt reverseHolderConst_pos) (gaussianVariance'_nonneg (n := n) f)
      simpa [Real.rpow_mul] using (Real.rpow_mul hbase_nonneg ((1 + L) ^ 2) (2 * κ)).symm
    have hpow' : (Real.exp (-(M ^ 2) / 2)) ^ (2 * κ) ≥
        (c * gaussianVariance' n f) ^ (((1 + L) ^ 2) * (2 * κ)) := by
      simpa [hR] using hpow
    have h_exp_rewrite' : (Real.exp (-(M ^ 2) / 2)) ^ (2 * κ) = Real.exp (-κ * M ^ 2) := by
      simpa using h_exp_rewrite.symm
    simpa [h_exp_rewrite'] using hpow'

  -- Finish by multiplying the variance bound by the positive factor `1/C`.
  refine ge_trans hE_inv_ge ?_
  rw [h_inv_simp]
  have hmul :
      (1 / C) * (c * gaussianVariance' n f) ^ (((1 + L) ^ 2) * (2 * κ)) ≤
        (1 / C) * Real.exp (-κ * M ^ 2) :=
    mul_le_mul_of_nonneg_left (by simpa [ge_iff_le] using h_var) (one_div_pos.2 hC).le
  simpa [ge_iff_le, mul_assoc, mul_left_comm, mul_comm] using hmul

end

end Gaussian.RobustBorell
