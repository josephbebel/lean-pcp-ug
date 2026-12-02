import Gaussian.RobustBorell.Weight.Algebra
import Gaussian.RobustBorell.Weight.MedianToVariance

/-!
# Robust Borell (one function): the weight input from a moment bound `C exp(M²/2)`

This file turns an exp-moment upper bound in the form stated by Mossel–Neeman,

`E_ρ exp(β * Q) ≤ C * exp(M^2/2)`,

into a lower bound on the reverse-Hölder weight factor

`(E_ρ exp(β * Q))^(-(1-r)/r) ≥ C^(-(1-r)/r) (c Var(f))^((1+L)² (1-r)/r)`,

using monotonicity of powers and the median-to-variance lemma for `v_t`.

Unlike the β-scaled `D0` form `vt_h_weight_of_scaled_D0`, the exponent `s := (1-r)/r` appears in
the final power of `gaussianVariance'`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

/-- Weight input from `E_ρ exp(β Q) ≤ C exp(M²/2)` (with `C > 0`) for a median `M` of `v_t t f`,
where `f` is measurable with values in `[0,1]`, `t > 0`, `0 < r < 1`, `P_t f ∈ (0,1)`, `v_t t f` is
Euclidean `L`-Lipschitz and the weight integrand is integrable:
`(E_ρ exp(β Q))^(-(1-r)/r) ≥ C^(-(1-r)/r) (c Var(f))^((1+L)² (1-r)/r)`. The hypotheses
`0 < ρ < 1` and `β = r/(1 - r)` are not used in the proof. -/
lemma vt_h_weight_paper_moment
    (f : (Fin n → ℝ) → ℝ)
    (t ρ r β : ℝ)
    (hf_meas : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (ht : 0 < t)
    (_hρ : 0 < ρ ∧ ρ < 1)
    (hr0 : 0 < r) (hr1 : r < 1)
    (_hβ : β = r / (1 - r))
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
    (C : ℝ) (hC : 0 < C)
    (h_int :
      Integrable
        (fun xy : Fin n → ℝ × ℝ =>
          Real.exp (β *
            quadraticFormQ (v_t t f (fun i => (xy i).1)) (v_t t f (fun i => (xy i).2)) ρ))
        (Measure.pi (fun _ : Fin n => bivariateGaussian ρ)))
    (h_moment :
      gaussianExpectation (n := n) ρ (fun x y =>
          Real.exp (β * quadraticFormQ (v_t t f x) (v_t t f y) ρ)) ≤
        C * Real.exp (M ^ 2 / 2)) :
    (gaussianExpectation (n := n) ρ (fun x y =>
        Real.exp (β * quadraticFormQ (v_t t f x) (v_t t f y) ρ))) ^
        (-(1 - r) / r) ≥
      (C ^ (-(1 - r) / r)) * (c * gaussianVariance' n f) ^ (((1 + L) ^ 2) * ((1 - r) / r)) := by
  classical
  have hE_pos :
      0 < gaussianExpectation (n := n) ρ (fun x y =>
        Real.exp (β * quadraticFormQ (v_t t f x) (v_t t f y) ρ)) := by
    simpa using
      (Gaussian.RobustBorell.gaussianExpectation_exp_quadraticFormQ_pos (n := n) (ρ := ρ) (β := β)
        (v := v_t t f) (h_int := by simpa using h_int))
  have hs_pos : 0 < (1 - r) / r := by
    have : 0 < 1 - r := sub_pos.2 hr1
    exact div_pos this hr0
  set s : ℝ := (1 - r) / r
  have hs_nn : 0 ≤ s := by simpa [s] using hs_pos.le
  have hz : (r - 1) / r = (-s : ℝ) := by
    dsimp [s]
    ring
  have hzle : ((r - 1) / r : ℝ) ≤ 0 := by
    nlinarith [hr0.le, hr1.le]

  -- Step 1: from `E ≤ C*exp(M^2/2)` obtain `E^(-s) ≥ (C*exp(M^2/2))^(-s)`.
  set E : ℝ :=
    gaussianExpectation (n := n) ρ (fun x y =>
      Real.exp (β * quadraticFormQ (v_t t f x) (v_t t f y) ρ))
  have hE_pow_ge : E ^ ((r - 1) / r) ≥ (C * Real.exp (M ^ 2 / 2)) ^ ((r - 1) / r) := by
    have hE : E ≤ C * Real.exp (M ^ 2 / 2) := by
      simpa [E] using h_moment
    exact
      Gaussian.RobustBorell.rpow_ge_rpow_of_le_of_neg_exp
        (hx := by simpa [E] using hE_pos) (hxy := hE) (hz := hzle)

  -- Step 2: simplify the RHS product power.
  have hC_nn : 0 ≤ C := hC.le
  have hExp_nn : 0 ≤ Real.exp (M ^ 2 / 2) := Real.exp_nonneg _
  have hmul_rpow :
      (C * Real.exp (M ^ 2 / 2)) ^ ((r - 1) / r) =
        (C ^ ((r - 1) / r)) * (Real.exp (M ^ 2 / 2)) ^ ((r - 1) / r) := by
    simp [Real.mul_rpow hC_nn hExp_nn]

  have hExp_pow :
      (Real.exp (M ^ 2 / 2)) ^ ((r - 1) / r) = Real.exp (-(M ^ 2) / 2 * s) := by
    have h0 :
        (Real.exp (M ^ 2 / 2)) ^ ((r - 1) / r) =
          Real.exp ((M ^ 2 / 2) * ((r - 1) / r)) := by
      simp [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    have hmul : (M ^ 2 / 2) * ((r - 1) / r) = (-(M ^ 2) / 2) * s := by
      calc
        (M ^ 2 / 2) * ((r - 1) / r) = (M ^ 2 / 2) * (-s) := by simp [hz]
        _ = (-(M ^ 2) / 2) * s := by ring_nf
    simpa [hmul, mul_assoc] using h0

  -- Step 3: use the median-to-variance bound `exp(-M^2/2) ≥ (c Var)^((1+L)^2)` and raise to `s`.
  have hmedVar :
      Real.exp (-(M ^ 2) / 2) ≥ (c * gaussianVariance' n f) ^ ((1 + L) ^ 2) :=
    vt_exp_neg_median_sq_half_ge_cVar_euc (n := n) (f := f) (t := t) ht hf_meas hf0 hf1
      (L := L) hL hv_lip_euc (M := M) h_median_le h_median_ge hf_interior

  have hmedVar_pow :
      Real.exp (-(M ^ 2) / 2) ^ s ≥ ((c * gaussianVariance' n f) ^ ((1 + L) ^ 2)) ^ s := by
    have hbase :
        0 ≤ (c * gaussianVariance' n f) ^ ((1 + L) ^ 2) := by
      have : 0 ≤ c * gaussianVariance' n f :=
        mul_nonneg (le_of_lt reverseHolderConst_pos) (gaussianVariance'_nonneg (n := n) f)
      exact Real.rpow_nonneg this _
    have hle :
        (c * gaussianVariance' n f) ^ ((1 + L) ^ 2) ≤ Real.exp (-(M ^ 2) / 2) := by
      simpa [ge_iff_le] using hmedVar
    have := Real.rpow_le_rpow hbase hle hs_nn
    simpa [ge_iff_le] using this

  have hright :
      Real.exp (-(M ^ 2) / 2 * s) ≥ (c * gaussianVariance' n f) ^ (((1 + L) ^ 2) * s) := by
    -- `exp(-M²/2 · s) = (exp(-M²/2))^s`; apply `hmedVar_pow` and `Real.rpow_mul`.
    have hLHS : Real.exp (-(M ^ 2) / 2 * s) = (Real.exp (-(M ^ 2) / 2)) ^ s := by
      simp [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    have hbase : 0 ≤ c * gaussianVariance' n f := by
      exact mul_nonneg (le_of_lt reverseHolderConst_pos) (gaussianVariance'_nonneg (n := n) f)
    have hRHS :
        ((c * gaussianVariance' n f) ^ ((1 + L) ^ 2)) ^ s = (c * gaussianVariance' n f) ^ (((1 + L) ^ 2) * s) := by
      simp [Real.rpow_mul hbase]
    rw [hLHS]
    have : (Real.exp (-(M ^ 2) / 2)) ^ s ≥ (c * gaussianVariance' n f) ^ (((1 + L) ^ 2) * s) := by
      have h' : (Real.exp (-(M ^ 2) / 2)) ^ s ≥ ((c * gaussianVariance' n f) ^ ((1 + L) ^ 2)) ^ s := by
        exact hmedVar_pow
      simpa [hRHS] using h'
    simpa using this

  -- Assemble (rewrite the target exponent `-(1-r)/r` as `-s`).
  have hE_pow_ge' :
      (gaussianExpectation (n := n) ρ (fun x y =>
          Real.exp (β * quadraticFormQ (v_t t f x) (v_t t f y) ρ))) ^ (-(1 - r) / r) ≥
        (C * Real.exp (M ^ 2 / 2)) ^ ((r - 1) / r) := by
    have : (-(1 - r) / r : ℝ) = (r - 1) / r := by ring_nf
    simpa [E, this] using hE_pow_ge
  refine ge_trans hE_pow_ge' ?_
  rw [hmul_rpow, hExp_pow]
  -- Multiply `hright` by `C^(-s) ≥ 0`.
  have hCpow_nn : 0 ≤ C ^ ((r - 1) / r) := Real.rpow_nonneg hC_nn _
  have hmul2 :
      (C ^ ((r - 1) / r)) * Real.exp (-(M ^ 2) / 2 * s) ≥
        (C ^ ((r - 1) / r)) * (c * gaussianVariance' n f) ^ (((1 + L) ^ 2) * s) :=
    mul_le_mul_of_nonneg_left (by simpa [ge_iff_le] using hright) hCpow_nn
  simpa [s, mul_assoc, mul_left_comm, mul_comm] using hmul2

end

end Gaussian.RobustBorell
