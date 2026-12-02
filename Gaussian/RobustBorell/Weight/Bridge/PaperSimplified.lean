import Gaussian.RobustBorell.Weight.Algebra
import Gaussian.RobustBorell.Weight.MedianToVariance

/-!
# Robust Borell (one function): the weight input from the explicit exp-square bound

The weight input of Section 6 of Mossel–Neeman from the explicit bound

`E_ρ exp(β Q) ≤ sqrt(2/(1-A)) * exp(β * M^2 / ((1+ρ) * (1-A)))`,

where `A := (4*β/(1+ρ)) * L^2` and `M` is a median of `v_t`. With `β = r/(1-r)` it gives
`(E_ρ exp(β Q))^(-(1-r)/r) ≥ sqrt(2/(1-A))^(-(1-r)/r) (c Var(f))^((1+L)² · 2/((1+ρ)(1-A)))`.

Reducing to the form `C * exp(M^2/2)` of `vt_h_weight_paper_moment` would need
`β / ((1+ρ)(1-A)) ≤ 1/2`. This follows from `β ≤ 1/6` together with `6 β L² ≤ 1` (which gives
`A ≤ 2/3`), but the paper does not assume `β ≤ 1/6`; this file works with the explicit bound
directly.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

/-- Weight input from the explicit exp-square bound. Let `f` be measurable with values in `[0,1]`,
`t > 0`, `0 < ρ < 1`, `0 < r < 1`, `β = r/(1-r)`, `P_t f ∈ (0,1)`, `v_t t f` Euclidean `L`-Lipschitz
with median `M`, `A < 1`, and the weight integrand integrable. If
`E_ρ exp(β Q) ≤ sqrt(2/(1-A)) exp(β M² / ((1+ρ)(1-A)))`, then
`(E_ρ exp(β Q))^(-(1-r)/r) ≥ sqrt(2/(1-A))^(-(1-r)/r) (c Var(f))^((1+L)² · 2/((1+ρ)(1-A)))`. -/
lemma vt_h_weight_paper_simplified
    (f : (Fin n → ℝ) → ℝ)
    (t ρ r β : ℝ)
    (hf_meas : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (ht : 0 < t)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hr0 : 0 < r) (hr1 : r < 1)
    (hβ : β = r / (1 - r))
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
    (A : ℝ)
    (hA_lt : A < 1)
    (h_int :
      Integrable
        (fun xy : Fin n → ℝ × ℝ =>
          Real.exp (β *
            quadraticFormQ (v_t t f (fun i => (xy i).1)) (v_t t f (fun i => (xy i).2)) ρ))
        (Measure.pi (fun _ : Fin n => bivariateGaussian ρ)))
    (h_moment :
      gaussianExpectation (n := n) ρ (fun x y =>
          Real.exp (β * quadraticFormQ (v_t t f x) (v_t t f y) ρ)) ≤
        Real.sqrt (2 / (1 - A)) *
          Real.exp (β * M ^ 2 / ((1 + ρ) * (1 - A)))) :
    (gaussianExpectation (n := n) ρ (fun x y =>
        Real.exp (β * quadraticFormQ (v_t t f x) (v_t t f y) ρ))) ^
        (-(1 - r) / r) ≥
      (Real.sqrt (2 / (1 - A))) ^ (-(1 - r) / r) *
        (c * gaussianVariance' n f) ^ (((1 + L) ^ 2) * (2 / ((1 + ρ) * (1 - A)))) := by
  classical
  -- Abbreviate the expectation we are powering.
  set E : ℝ :=
    gaussianExpectation (n := n) ρ (fun x y =>
      Real.exp (β * quadraticFormQ (v_t t f x) (v_t t f y) ρ))

  have hE_pos : 0 < E := by
    simpa [E] using
      (Gaussian.RobustBorell.gaussianExpectation_exp_quadraticFormQ_pos (n := n) (ρ := ρ) (β := β)
        (v := v_t t f) (h_int := by simpa using h_int))

  have hs_pos : 0 < (1 - r) / r := by
    have : 0 < 1 - r := sub_pos.2 hr1
    exact div_pos this hr0
  have hzle : ((r - 1) / r : ℝ) ≤ 0 := by
    have hnum : r - 1 ≤ 0 := sub_nonpos.2 hr1.le
    exact div_nonpos_of_nonpos_of_nonneg hnum hr0.le
  have hexp_id : (-(1 - r) / r : ℝ) = (r - 1) / r := by ring_nf

  -- Step 1: apply the monotonicity `x ≤ y` ⇒ `x^z ≥ y^z` for `z ≤ 0`.
  have hE_pow_ge :
      E ^ ((r - 1) / r) ≥
        (Real.sqrt (2 / (1 - A)) * Real.exp (β * M ^ 2 / ((1 + ρ) * (1 - A)))) ^ ((r - 1) / r) := by
    have hE : E ≤ Real.sqrt (2 / (1 - A)) * Real.exp (β * M ^ 2 / ((1 + ρ) * (1 - A))) := by
      simpa [E] using h_moment
    exact
      Gaussian.RobustBorell.rpow_ge_rpow_of_le_of_neg_exp
        (hx := by simpa [E] using hE_pos) (hxy := hE) (hz := hzle)

  have hsqrt_nn : 0 ≤ Real.sqrt (2 / (1 - A)) := Real.sqrt_nonneg _
  have hexp_nn : 0 ≤ Real.exp (β * M ^ 2 / ((1 + ρ) * (1 - A))) := Real.exp_nonneg _
  have hmul_rpow :
      (Real.sqrt (2 / (1 - A)) * Real.exp (β * M ^ 2 / ((1 + ρ) * (1 - A)))) ^ ((r - 1) / r) =
        (Real.sqrt (2 / (1 - A)) ^ ((r - 1) / r)) *
          (Real.exp (β * M ^ 2 / ((1 + ρ) * (1 - A))) ^ ((r - 1) / r)) := by
    simpa using (Real.mul_rpow hsqrt_nn hexp_nn (z := (r - 1) / r))

  -- Step 2: simplify the exponential factor after raising to the reverse-Hölder exponent.
  have hExp_pow :
      (Real.exp (β * M ^ 2 / ((1 + ρ) * (1 - A)))) ^ ((r - 1) / r) =
        Real.exp (-(M ^ 2) / ((1 + ρ) * (1 - A))) := by
    have h0 :
        (Real.exp (β * M ^ 2 / ((1 + ρ) * (1 - A)))) ^ ((r - 1) / r) =
          Real.exp ((β * M ^ 2 / ((1 + ρ) * (1 - A))) * ((r - 1) / r)) := by
      simp [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    have hs : (β * M ^ 2 / ((1 + ρ) * (1 - A))) * ((r - 1) / r) =
        (-(M ^ 2) / ((1 + ρ) * (1 - A))) := by
      -- `β = r/(1-r)` gives `β * ((r-1)/r) = -1`.
      have hβmul : β * ((r - 1) / r) = (-1 : ℝ) := by
        have hr_ne : (r : ℝ) ≠ 0 := ne_of_gt hr0
        have h1mr_pos : 0 < (1 - r : ℝ) := sub_pos.2 hr1
        have h1mr_ne : (1 - r : ℝ) ≠ 0 := ne_of_gt h1mr_pos
        calc
          β * ((r - 1) / r) = (r / (1 - r)) * ((r - 1) / r) := by simp [hβ]
          _ = ((r / (1 - r)) * ((r - 1))) / r := by ring_nf
          _ = ((r - 1) / (1 - r)) := by field_simp [hr_ne]
          _ = (-1 : ℝ) := by
            have : (r - 1 : ℝ) = -(1 - r) := by ring
            calc
              (r - 1) / (1 - r) = (-(1 - r)) / (1 - r) := by
                exact congrArg (fun x : ℝ => x / (1 - r)) this
              _ = (-1 : ℝ) := by
                have : (-(1 - r) : ℝ) = (-1 : ℝ) * (1 - r) := by ring
                rw [this, div_eq_mul_inv, mul_assoc, mul_inv_cancel₀ h1mr_ne, mul_one]
      calc
        (β * M ^ 2 / ((1 + ρ) * (1 - A))) * ((r - 1) / r)
            = (M ^ 2 / ((1 + ρ) * (1 - A))) * (β * ((r - 1) / r)) := by ring_nf
        _ = (M ^ 2 / ((1 + ρ) * (1 - A))) * (-1 : ℝ) := by simp [hβmul]
        _ = (-(M ^ 2) / ((1 + ρ) * (1 - A))) := by ring_nf
    simpa [hs] using h0

  -- Step 3: lower bound `exp(-M^2/((1+ρ)(1-A)))` using the median-to-variance lemma.
  have hmedVar :
      Real.exp (-(M ^ 2) / 2) ≥ (c * gaussianVariance' n f) ^ ((1 + L) ^ 2) :=
    vt_exp_neg_median_sq_half_ge_cVar_euc (n := n) (f := f) (t := t) ht hf_meas hf0 hf1
      (L := L) hL hv_lip_euc (M := M) h_median_le h_median_ge hf_interior

  -- Raise both sides to the nonnegative exponent `p := 2/((1+ρ)(1-A))`.
  set p : ℝ := 2 / ((1 + ρ) * (1 - A))
  have hp_nn : 0 ≤ p := by
    have hden_pos : 0 < (1 + ρ) * (1 - A) := by
      have h1ρ_pos : 0 < 1 + ρ := by linarith [hρ.1]
      have h1A_pos : 0 < 1 - A := sub_pos.2 hA_lt
      exact mul_pos h1ρ_pos h1A_pos
    exact (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hden_pos.le)

  have hbase_nn : 0 ≤ Real.exp (-(M ^ 2) / 2) := (Real.exp_pos _).le
  have hle : (c * gaussianVariance' n f) ^ ((1 + L) ^ 2) ≤ Real.exp (-(M ^ 2) / 2) := by
    simpa [ge_iff_le] using hmedVar
  have hpow_le :
      ((c * gaussianVariance' n f) ^ ((1 + L) ^ 2)) ^ p ≤
        (Real.exp (-(M ^ 2) / 2)) ^ p := by
    exact Real.rpow_le_rpow (Real.rpow_nonneg (by
      have : 0 ≤ c * gaussianVariance' n f :=
        mul_nonneg (le_of_lt reverseHolderConst_pos) (gaussianVariance'_nonneg (n := n) f)
      exact this) _) hle hp_nn

  have hExp_eq :
      Real.exp (-(M ^ 2) / ((1 + ρ) * (1 - A))) = (Real.exp (-(M ^ 2) / 2)) ^ p := by
    have : (Real.exp (-(M ^ 2) / 2)) ^ p = Real.exp ((-(M ^ 2) / 2) * p) := by
      simp [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    have hmulp : (-(M ^ 2) / 2) * p = (-(M ^ 2) / ((1 + ρ) * (1 - A))) := by
      dsimp [p]
      ring_nf
    simpa [hmulp] using this.symm

  have hVar_pow :
      (Real.exp (-(M ^ 2) / ((1 + ρ) * (1 - A)))) ≥
        (c * gaussianVariance' n f) ^ (((1 + L) ^ 2) * p) := by
    have hRHS :
        ((c * gaussianVariance' n f) ^ ((1 + L) ^ 2)) ^ p =
          (c * gaussianVariance' n f) ^ (((1 + L) ^ 2) * p) := by
      have hbase : 0 ≤ c * gaussianVariance' n f := by
        exact mul_nonneg (le_of_lt reverseHolderConst_pos) (gaussianVariance'_nonneg (n := n) f)
      simp [Real.rpow_mul hbase]
    have hLHS :
        (Real.exp (-(M ^ 2) / 2)) ^ p = Real.exp (-(M ^ 2) / ((1 + ρ) * (1 - A))) := by
      simp [hExp_eq]
    have : (c * gaussianVariance' n f) ^ (((1 + L) ^ 2) * p) ≤
        Real.exp (-(M ^ 2) / ((1 + ρ) * (1 - A))) := by
      have := hpow_le
      simpa [hRHS, hExp_eq] using this
    simpa [ge_iff_le] using this

  -- Assemble the chain.
  have hE_pow_ge' :
      E ^ (-(1 - r) / r) ≥
        (Real.sqrt (2 / (1 - A)) ^ ((r - 1) / r)) *
          Real.exp (-(M ^ 2) / ((1 + ρ) * (1 - A))) := by
    have hexp : (-(1 - r) / r : ℝ) = (r - 1) / r := by ring_nf
    have : E ^ (-(1 - r) / r) = E ^ ((r - 1) / r) := by simp
    rw [this]
    refine ge_trans hE_pow_ge ?_
    rw [hmul_rpow, hExp_pow]

  -- Combine with the variance lower bound.
  have hsqrt_pow_nn : 0 ≤ Real.sqrt (2 / (1 - A)) ^ ((r - 1) / r) :=
    Real.rpow_nonneg hsqrt_nn _
  have hmul2 :
      (Real.sqrt (2 / (1 - A)) ^ ((r - 1) / r)) *
          Real.exp (-(M ^ 2) / ((1 + ρ) * (1 - A))) ≥
        (Real.sqrt (2 / (1 - A)) ^ ((r - 1) / r)) *
          (c * gaussianVariance' n f) ^ (((1 + L) ^ 2) * p) := by
    exact mul_le_mul_of_nonneg_left (by simpa [ge_iff_le] using hVar_pow) hsqrt_pow_nn

  have hfinal :
      E ^ (-(1 - r) / r) ≥
        (Real.sqrt (2 / (1 - A)) ^ ((r - 1) / r)) *
          (c * gaussianVariance' n f) ^ (((1 + L) ^ 2) * p) := by
    exact ge_trans hE_pow_ge' hmul2

  have hp : p = 2 / ((1 + ρ) * (1 - A)) := by rfl
  have hpow : (Real.sqrt (2 / (1 - A)) ^ ((r - 1) / r)) =
      (Real.sqrt (2 / (1 - A))) ^ (-(1 - r) / r) := by
    congr 1
    ring_nf
  simpa [E, hp, hpow, mul_assoc, mul_left_comm, mul_comm]
    using hfinal

end

end Gaussian.RobustBorell
