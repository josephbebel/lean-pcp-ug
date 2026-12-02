import Gaussian.RobustBorell.ExpSquared.ScaledD0

/-!
# The one-function exp-squared lemma with numeric hypotheses

Lemma 6.4 of Mossel–Neeman (the one-function exp-squared lemma) states that for `t > 0` and
`β > 0` with `6 β k_t² ≤ 1`,

`E_ρ exp(β * Q(v_t(X), v_t(Y), ρ)) ≤ C * exp(M_t^2 / 2)`,

where `M_t` is a median of `v_t`. Under such numeric constraints on `β` and the Lipschitz
constant, the explicit exp-square bound
`Gaussian.RobustBorell.oneFuncExpSquared_bound_paper_simplified` reduces to a constant times
`exp(M^2/2)`. This file proves that reduction, with the scalar inequalities it needs as explicit
hypotheses.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

section

variable {ρ β L M : ℝ}

private lemma one_sub_A_pos_of_le_one_half {A : ℝ} (hA : A ≤ (1 / 2 : ℝ)) : 0 < 1 - A := by
  linarith

private lemma one_sub_A_pos_of_le_two_thirds {A : ℝ} (hA : A ≤ (2 / 3 : ℝ)) : 0 < 1 - A := by
  linarith

private lemma sqrt_two_div_one_sub_le_two {A : ℝ} (hA : A ≤ (1 / 2 : ℝ)) :
    Real.sqrt (2 / (1 - A)) ≤ 2 := by
  have h1A : 0 < 1 - A := one_sub_A_pos_of_le_one_half hA
  have hle : 2 / (1 - A) ≤ 4 := by
    -- since `1 - A ≥ 1/2`, we have `2/(1-A) ≤ 2/(1/2) = 4`.
    have hden : (1 / 2 : ℝ) ≤ 1 - A := by linarith
    have hinv : (1 / (1 - A) : ℝ) ≤ 1 / (1 / 2 : ℝ) := by
      -- `x ↦ 1/x` is decreasing on `ℝ_{>0}`.
      exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < (1 / 2 : ℝ)) hden
    have hmul := mul_le_mul_of_nonneg_left hinv (by norm_num : (0 : ℝ) ≤ (2 : ℝ))
    -- normalize `2 * (1/(1-A))` into `2/(1-A)` and `2*(1/(1/2))` into `4`.
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using (hmul.trans_eq (by norm_num))
  -- Take square roots (monotone on `ℝ≥0`).
  have hle_sqrt : Real.sqrt (2 / (1 - A)) ≤ Real.sqrt 4 :=
    Real.sqrt_le_sqrt hle
  have hs4 : Real.sqrt (4 : ℝ) = 2 := by norm_num
  simpa [hs4] using hle_sqrt

private lemma sqrt_two_div_one_sub_le_sqrt_six {A : ℝ} (hA : A ≤ (2 / 3 : ℝ)) :
    Real.sqrt (2 / (1 - A)) ≤ Real.sqrt 6 := by
  have h1A : 0 < 1 - A := one_sub_A_pos_of_le_two_thirds hA
  have hle : 2 / (1 - A) ≤ 6 := by
    -- since `1 - A ≥ 1/3`, we have `2/(1-A) ≤ 2/(1/3) = 6`.
    have hden : (1 / 3 : ℝ) ≤ 1 - A := by linarith
    have hinv : (1 / (1 - A) : ℝ) ≤ 1 / (1 / 3 : ℝ) := by
      exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < (1 / 3 : ℝ)) hden
    have hmul := mul_le_mul_of_nonneg_left hinv (by norm_num : (0 : ℝ) ≤ (2 : ℝ))
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using (hmul.trans_eq (by norm_num))
  have hle_sqrt : Real.sqrt (2 / (1 - A)) ≤ Real.sqrt 6 := Real.sqrt_le_sqrt hle
  exact hle_sqrt

/-- Coarse form of `oneFuncExpSquared_bound_paper_simplified`: if `v` is `L`-Lipschitz in the
Euclidean metric with median `M`, `A = (4β/(1+ρ)) L² ≤ 1/2` and `β / ((1+ρ)(1-A)) ≤ 1/2`, then
`E_ρ[exp(β Q(v(X), v(Y), ρ))] ≤ 2 exp(M²/2)`.

It is applied with `v = v_t t f`, `L = k_t t` and `β = r/(1-r)`.
-/
lemma oneFuncExpSquared_bound_borellTex_of_numeric
    (hρ : 0 < ρ ∧ ρ < 1) (hβ : 0 ≤ β)
    (v : (Fin n → ℝ) → ℝ) (hL : 0 < L)
    (hv_lip_euc :
      LipschitzWith ⟨L, hL.le⟩ (fun x : GaussianSpaceEuc n => v x.ofLp))
    (h_median_le :
      (1 / 2 : ENNReal) ≤
        (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) {x | v x ≤ M})
    (h_median_ge :
      (1 / 2 : ENNReal) ≤
        (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) {x | v x ≥ M})
    (hA : (4 * β / (1 + ρ)) * L ^ 2 < 1)
    (hA_le : (4 * β / (1 + ρ)) * L ^ 2 ≤ (1 / 2 : ℝ))
    (hcoef :
      β / ((1 + ρ) * (1 - (4 * β / (1 + ρ)) * L ^ 2)) ≤ (1 / 2 : ℝ)) :
    gaussianExpectation (n := n) ρ (fun x y => Real.exp (β * quadraticFormQ (v x) (v y) ρ)) ≤
      2 * Real.exp (M ^ 2 / 2) := by
  have hsimp :=
    oneFuncExpSquared_bound_paper_simplified (n := n) (ρ := ρ) (β := β) (L := L) (M := M)
      hρ hβ v hL hv_lip_euc h_median_le h_median_ge hA
  set A : ℝ := (4 * β / (1 + ρ)) * L ^ 2
  have hsqrt : Real.sqrt (2 / (1 - A)) ≤ 2 := sqrt_two_div_one_sub_le_two (A := A) (by simpa [A] using hA_le)
  have hexp :
      Real.exp (β * M ^ 2 / ((1 + ρ) * (1 - A))) ≤ Real.exp (M ^ 2 / 2) := by
    -- use the coefficient bound `hcoef`.
    have : β / ((1 + ρ) * (1 - A)) ≤ (1 / 2 : ℝ) := by simpa [A] using hcoef
    -- direct monotonicity of exp
    have hmul : β * M ^ 2 / ((1 + ρ) * (1 - A)) ≤ M ^ 2 / 2 := by
      have hpow : 0 ≤ M ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_right this hpow
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using this
    exact Real.exp_le_exp.2 hmul
  have hmul := mul_le_mul hsqrt hexp (Real.exp_nonneg _) (by positivity : 0 ≤ (2 : ℝ))
  exact le_trans hsimp (by simpa [A, mul_assoc, mul_left_comm, mul_comm] using hmul)

/-!
## The paper's condition `6 * β * L^2 ≤ 1`

Lemma 6.4 of Mossel–Neeman assumes `6 β k_t^2 ≤ 1`. Together with `β ≤ 1/6` (or with `L ≥ 1`,
which implies it), this condition gives `A ≤ 2/3` and a bound on the `M²` coefficient, and the
explicit bound `oneFuncExpSquared_bound_paper_simplified` becomes `√6 · exp(M²/2)`.
-/

/-- Lemma 6.4 of Mossel–Neeman for `L ≥ 1`: if `v` is `L`-Lipschitz in the Euclidean metric with
median `M`, `L ≥ 1` and `6 β L² ≤ 1`, then `E_ρ[exp(β Q(v(X), v(Y), ρ))] ≤ √6 · exp(M²/2)`. -/
lemma oneFuncExpSquared_bound_borellTex_of_beta_mul_L_sq_le_one_div_six_of_one_le_L
    (hρ : 0 < ρ ∧ ρ < 1) (hβ : 0 ≤ β)
    (v : (Fin n → ℝ) → ℝ) (hL : 0 < L)
    (hv_lip_euc :
      LipschitzWith ⟨L, hL.le⟩ (fun x : GaussianSpaceEuc n => v x.ofLp))
    (h_median_le :
      (1 / 2 : ENNReal) ≤
        (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) {x | v x ≤ M})
    (h_median_ge :
      (1 / 2 : ENNReal) ≤
        (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) {x | v x ≥ M})
    (hL_ge_one : (1 : ℝ) ≤ L)
    (hβL : 6 * β * L ^ 2 ≤ 1) :
    gaussianExpectation (n := n) ρ (fun x y => Real.exp (β * quadraticFormQ (v x) (v y) ρ)) ≤
      Real.sqrt 6 * Real.exp (M ^ 2 / 2) := by
  -- Define `A` as in the explicit bound.
  set A : ℝ := (4 * β / (1 + ρ)) * L ^ 2
  have hβL2 : β * L ^ 2 ≤ 1 / 6 := by
    nlinarith [hβL]
  have hβ_le : β ≤ 1 / 6 := by
    have hL2_ge_one : (1 : ℝ) ≤ L ^ 2 := by nlinarith [hL_ge_one, hL.le]
    have hmul : β ≤ β * (L ^ 2) := by
      have := mul_le_mul_of_nonneg_left hL2_ge_one hβ
      simpa [mul_assoc, mul_left_comm, mul_comm] using this
    exact hmul.trans hβL2

  have hA_le : A ≤ (2 / 3 : ℝ) := by
    have h1ρ_ge_one : (1 : ℝ) ≤ 1 + ρ := by linarith [hρ.1.le]
    have hdiv : (4 * β / (1 + ρ)) ≤ 4 * β :=
      div_le_self (by nlinarith [hβ]) h1ρ_ge_one
    have hmul :=
      mul_le_mul_of_nonneg_right hdiv (by nlinarith : 0 ≤ L ^ 2)
    have : (4 * β) * L ^ 2 ≤ (2 / 3 : ℝ) := by nlinarith [hβL2]
    exact le_trans (by simpa [A, mul_assoc, mul_left_comm, mul_comm] using hmul) this

  have hA : A < 1 := by linarith [hA_le]
  have hsqrt : Real.sqrt (2 / (1 - A)) ≤ Real.sqrt 6 := sqrt_two_div_one_sub_le_sqrt_six (A := A) hA_le

  have hcoef : β / ((1 + ρ) * (1 - A)) ≤ (1 / 2 : ℝ) := by
    have hden_ge : (1 / 3 : ℝ) ≤ (1 + ρ) * (1 - A) := by
      have h1ρ_ge_one : (1 : ℝ) ≤ 1 + ρ := by linarith [hρ.1.le]
      have h1A_ge_one_third : (1 / 3 : ℝ) ≤ 1 - A := by linarith [hA_le]
      have := mul_le_mul h1ρ_ge_one h1A_ge_one_third (by linarith) (by linarith)
      simpa [one_mul] using this
    -- `β ≤ 1/6` and denom ≥ 1/3 gives `β/denom ≤ (1/6)/(1/3) = 1/2`.
    have hden_inv : (1 / ((1 + ρ) * (1 - A)) : ℝ) ≤ 3 := by
      -- from denom ≥ 1/3
      have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < (1 / 3 : ℝ)) hden_ge
      -- `1 / (1/3) = 3`
      simpa using (this.trans_eq (by norm_num))
    have : β / ((1 + ρ) * (1 - A)) ≤ β * 3 := by
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
        mul_le_mul_of_nonneg_left hden_inv hβ
    have : β / ((1 + ρ) * (1 - A)) ≤ (1 / 6 : ℝ) * 3 := by
      exact le_trans this (mul_le_mul_of_nonneg_right hβ_le (by norm_num))
    simpa using (by
      -- `(1/6)*3 = 1/2`
      nlinarith)

  -- Start from the explicit simplified bound, then apply the two coarse bounds.
  have hsimp :=
    oneFuncExpSquared_bound_paper_simplified (n := n) (ρ := ρ) (β := β) (L := L) (M := M)
      hρ hβ v hL hv_lip_euc h_median_le h_median_ge (by simpa [A] using hA)

  have hexp :
      Real.exp (β * M ^ 2 / ((1 + ρ) * (1 - A))) ≤ Real.exp (M ^ 2 / 2) := by
    have hmul : β * M ^ 2 / ((1 + ρ) * (1 - A)) ≤ M ^ 2 / 2 := by
      have hpow : 0 ≤ M ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_right hcoef hpow
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using this
    exact Real.exp_le_exp.2 hmul

  have hmul := mul_le_mul hsqrt hexp (Real.exp_nonneg _) (Real.sqrt_nonneg _)
  refine le_trans hsimp ?_
  -- rewrite the RHS into the expected form
  simpa [mul_assoc, mul_left_comm, mul_comm, A] using hmul

/-- Lemma 6.4 of Mossel–Neeman with the explicit bound `β ≤ 1/6`: if `v` is `L`-Lipschitz in the
Euclidean metric with median `M`, `β ≤ 1/6` and `6 β L² ≤ 1`, then
`E_ρ[exp(β Q(v(X), v(Y), ρ))] ≤ √6 · exp(M²/2)`.

In Section 6, `β = r/(1-r)` is chosen explicitly, so `β ≤ 1/6` is assumed directly instead of the
lower bound `L ≥ 1` of the previous lemma (which serves only to deduce `β ≤ 1/6`). -/
lemma oneFuncExpSquared_bound_borellTex_of_beta_mul_L_sq_le_one_div_six_of_beta_le_one_div_six
    (hρ : 0 < ρ ∧ ρ < 1) (hβ : 0 ≤ β)
    (v : (Fin n → ℝ) → ℝ) (hL : 0 < L)
    (hv_lip_euc :
      LipschitzWith ⟨L, hL.le⟩ (fun x : GaussianSpaceEuc n => v x.ofLp))
    (h_median_le :
      (1 / 2 : ENNReal) ≤
        (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) {x | v x ≤ M})
    (h_median_ge :
      (1 / 2 : ENNReal) ≤
        (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) {x | v x ≥ M})
    (hβ_le : β ≤ (1 / 6 : ℝ))
    (hβL : 6 * β * L ^ 2 ≤ 1) :
    gaussianExpectation (n := n) ρ (fun x y => Real.exp (β * quadraticFormQ (v x) (v y) ρ)) ≤
      Real.sqrt 6 * Real.exp (M ^ 2 / 2) := by
  -- Define `A` as in the explicit bound.
  set A : ℝ := (4 * β / (1 + ρ)) * L ^ 2
  have hβL2 : β * L ^ 2 ≤ 1 / 6 := by
    nlinarith [hβL]

  have hA_le : A ≤ (2 / 3 : ℝ) := by
    have h1ρ_ge_one : (1 : ℝ) ≤ 1 + ρ := by linarith [hρ.1.le]
    have hdiv : (4 * β / (1 + ρ)) ≤ 4 * β :=
      div_le_self (by nlinarith [hβ]) h1ρ_ge_one
    have hmul :=
      mul_le_mul_of_nonneg_right hdiv (by nlinarith : 0 ≤ L ^ 2)
    have : (4 * β) * L ^ 2 ≤ (2 / 3 : ℝ) := by nlinarith [hβL2]
    exact le_trans (by simpa [A, mul_assoc, mul_left_comm, mul_comm] using hmul) this

  have hA : A < 1 := by linarith [hA_le]
  have hsqrt : Real.sqrt (2 / (1 - A)) ≤ Real.sqrt 6 :=
    sqrt_two_div_one_sub_le_sqrt_six (A := A) hA_le

  have hcoef : β / ((1 + ρ) * (1 - A)) ≤ (1 / 2 : ℝ) := by
    have hden_ge : (1 / 3 : ℝ) ≤ (1 + ρ) * (1 - A) := by
      have h1ρ_ge_one : (1 : ℝ) ≤ 1 + ρ := by linarith [hρ.1.le]
      have h1A_ge_one_third : (1 / 3 : ℝ) ≤ 1 - A := by linarith [hA_le]
      have := mul_le_mul h1ρ_ge_one h1A_ge_one_third (by linarith) (by linarith)
      simpa [one_mul] using this
    -- `β ≤ 1/6` and denom ≥ 1/3 gives `β/denom ≤ (1/6)/(1/3) = 1/2`.
    have hden_inv : (1 / ((1 + ρ) * (1 - A)) : ℝ) ≤ 3 := by
      have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < (1 / 3 : ℝ)) hden_ge
      simpa using (this.trans_eq (by norm_num))
    have : β / ((1 + ρ) * (1 - A)) ≤ β * 3 := by
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
        mul_le_mul_of_nonneg_left hden_inv hβ
    have : β / ((1 + ρ) * (1 - A)) ≤ (1 / 6 : ℝ) * 3 := by
      exact le_trans this (mul_le_mul_of_nonneg_right hβ_le (by norm_num))
    -- `(1/6)*3 = 1/2`
    nlinarith

  -- Start from the explicit simplified bound, then apply the two coarse bounds.
  have hsimp :=
    oneFuncExpSquared_bound_paper_simplified (n := n) (ρ := ρ) (β := β) (L := L) (M := M)
      hρ hβ v hL hv_lip_euc h_median_le h_median_ge (by simpa [A] using hA)

  have hexp :
      Real.exp (β * M ^ 2 / ((1 + ρ) * (1 - A))) ≤ Real.exp (M ^ 2 / 2) := by
    have hmul : β * M ^ 2 / ((1 + ρ) * (1 - A)) ≤ M ^ 2 / 2 := by
      have hpow : 0 ≤ M ^ 2 := by nlinarith
      have hmul' := mul_le_mul_of_nonneg_right hcoef hpow
      -- Reorder multiplications / divisions to match the target.
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hmul'
    exact Real.exp_le_exp.2 hmul

  have hmul := mul_le_mul hsqrt hexp (Real.exp_nonneg _) (Real.sqrt_nonneg _)
  refine le_trans hsimp ?_
  simpa [mul_assoc, mul_left_comm, mul_comm, A] using hmul

/-- Variant of `oneFuncExpSquared_bound_borellTex_of_numeric` that keeps the exact `M²`
coefficient: if `A = (4β/(1+ρ)) L² ≤ 1/2`, then
`E_ρ[exp(β Q(v(X), v(Y), ρ))] ≤ 2 exp(β M² / ((1+ρ)(1-A)))`. Only the prefactor is coarsened, to
`2`; no condition on the `M²` coefficient is needed. -/
lemma oneFuncExpSquared_bound_borellTex_coarse
    (hρ : 0 < ρ ∧ ρ < 1) (hβ : 0 ≤ β)
    (v : (Fin n → ℝ) → ℝ) (hL : 0 < L)
    (hv_lip_euc :
      LipschitzWith ⟨L, hL.le⟩ (fun x : GaussianSpaceEuc n => v x.ofLp))
    (h_median_le :
      (1 / 2 : ENNReal) ≤
        (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) {x | v x ≤ M})
    (h_median_ge :
      (1 / 2 : ENNReal) ≤
        (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) {x | v x ≥ M})
    (hA : (4 * β / (1 + ρ)) * L ^ 2 < 1)
    (hA_le : (4 * β / (1 + ρ)) * L ^ 2 ≤ (1 / 2 : ℝ)) :
    gaussianExpectation (n := n) ρ (fun x y => Real.exp (β * quadraticFormQ (v x) (v y) ρ)) ≤
      2 *
        Real.exp (β * M ^ 2 / ((1 + ρ) * (1 - (4 * β / (1 + ρ)) * L ^ 2))) := by
  have hsimp :=
    oneFuncExpSquared_bound_paper_simplified (n := n) (ρ := ρ) (β := β) (L := L) (M := M)
      hρ hβ v hL hv_lip_euc h_median_le h_median_ge hA
  set A : ℝ := (4 * β / (1 + ρ)) * L ^ 2
  have hsqrt : Real.sqrt (2 / (1 - A)) ≤ 2 :=
    sqrt_two_div_one_sub_le_two (A := A) (by simpa [A] using hA_le)
  have hmul :
      Real.sqrt (2 / (1 - A)) *
          Real.exp (β * M ^ 2 / ((1 + ρ) * (1 - A))) ≤
        2 * Real.exp (β * M ^ 2 / ((1 + ρ) * (1 - A))) := by
    exact mul_le_mul_of_nonneg_right hsqrt (Real.exp_nonneg _)
  exact le_trans hsimp (by
    simpa [A, mul_assoc, mul_left_comm, mul_comm] using hmul)

end

end

end Gaussian.RobustBorell
