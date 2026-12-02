import Gaussian.RobustBorell.ExpSquared.Paper

/-!
# From the explicit Hölder bound to the β-scaled moment bound

`Gaussian.RobustBorell.oneFuncExpSquared_bound_paper` bounds
`E_ρ[exp(β * Q(v(X),v(Y),ρ))]` explicitly in terms of a Lipschitz constant `L` and a median `M` of
`v`. This file simplifies that bound to

`sqrt(2/(1-A)) * exp(β M² / ((1+ρ)(1-A)))`, where `A := (4β/(1+ρ)) L²`

(`oneFuncExpSquared_bound_paper_simplified`), and derives from it, under two scalar hypotheses,
the β-scaled bound

`E_ρ[exp(β * Q)] ≤ (16π)^(β(1+L)²) * exp(β M²/2)`

that the reverse-Hölder weight lemma `vt_h_weight_of_scaled_D0` takes as its moment bound `D0`
(`oneFuncExpSquared_bound_paper_scaledD0_of_numeric`). The second scalar hypothesis,
`β M²/((1+ρ)(1-A)) ≤ β M²/2`, holds only when `β M² = 0`, since `(1+ρ)(1-A) < 2` for
`0 < ρ < 1` and `0 ≤ A < 1`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

-- The algebra in this file needs more heartbeats.
set_option maxHeartbeats 600000

variable {n : ℕ}

section

variable {ρ β L M : ℝ}

private lemma sqrt_mul_self (x : ℝ) (hx : 0 ≤ x) :
    Real.sqrt x * Real.sqrt x = x := by
  simpa [pow_two] using (Real.mul_self_sqrt hx)

/--
Simplification of the bound in `Gaussian.RobustBorell.oneFuncExpSquared_bound_paper`: if `v` is
`L`-Lipschitz on `GaussianSpaceEuc n`, `M` is a median of `v` and `A := (4β/(1+ρ)) L² < 1`, then
`E_ρ exp(β Q(v(X), v(Y), ρ)) ≤ sqrt(2/(1-A)) * exp(β M²/((1+ρ)(1-A)))`.
-/
lemma oneFuncExpSquared_bound_paper_simplified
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
    (hA : (4 * β / (1 + ρ)) * L ^ 2 < 1) :
    gaussianExpectation (n := n) ρ (fun x y => Real.exp (β * quadraticFormQ (v x) (v y) ρ)) ≤
      Real.sqrt (2 / (1 - (4 * β / (1 + ρ)) * L ^ 2)) *
        Real.exp (β * M ^ 2 / ((1 + ρ) * (1 - (4 * β / (1 + ρ)) * L ^ 2))) := by
  set A : ℝ := (4 * β / (1 + ρ)) * L ^ 2
  have hpaper :=
    oneFuncExpSquared_bound_paper_euc (n := n) (ρ := ρ) (β := β) hρ hβ
      (v := v) (L := L) hL hv_lip_euc (M := M) h_median_le h_median_ge
      (hA := by
        simpa [A, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hA)

  have h1A_pos : 0 < 1 - A := sub_pos.2 (by simpa [A] using hA)
  have h1A_nn : 0 ≤ 1 - A := h1A_pos.le
  have hsqrt_pos : 0 < Real.sqrt (1 - A) := Real.sqrt_pos.2 h1A_pos
  have hsqrt_ne : Real.sqrt (1 - A) ≠ 0 := hsqrt_pos.ne'

  -- Combine the two `^(1/2)` factors as a single `^(1/2)` on the product.
  have hnn1 : 0 ≤ (1 / Real.sqrt (1 - A) : ℝ) := (one_div_pos.2 hsqrt_pos).le
  have hnn2 :
      0 ≤
        (2 / Real.sqrt (1 - A) *
              Real.exp ((4 * β / (1 + ρ)) * M ^ 2 / (2 * (1 - A))) : ℝ) := by
    have : 0 ≤ (2 / Real.sqrt (1 - A) : ℝ) := div_nonneg (by norm_num) hsqrt_pos.le
    exact mul_nonneg this (Real.exp_nonneg _)
  have hmul_rpow :
      (1 / Real.sqrt (1 - A)) ^ (1 / 2 : ℝ) *
          ((2 / Real.sqrt (1 - A)) *
              Real.exp ((4 * β / (1 + ρ)) * M ^ 2 / (2 * (1 - A)))) ^ (1 / 2 : ℝ)
        =
        ((1 / Real.sqrt (1 - A)) *
            ((2 / Real.sqrt (1 - A)) *
              Real.exp ((4 * β / (1 + ρ)) * M ^ 2 / (2 * (1 - A))))) ^ (1 / 2 : ℝ) := by
    -- `(x^z)*(y^z) = (x*y)^z`
    simpa [mul_assoc] using (Real.mul_rpow hnn1 hnn2 (z := (1 / 2 : ℝ))).symm

  -- Simplify the product inside the single `^(1/2)`.
  have hsqrt_sq : Real.sqrt (1 - A) * Real.sqrt (1 - A) = 1 - A :=
    sqrt_mul_self (1 - A) h1A_nn
  have hprod :
      (1 / Real.sqrt (1 - A)) *
          ((2 / Real.sqrt (1 - A)) *
            Real.exp ((4 * β / (1 + ρ)) * M ^ 2 / (2 * (1 - A))))
        =
        (2 / (1 - A)) *
          Real.exp ((4 * β / (1 + ρ)) * M ^ 2 / (2 * (1 - A))) := by
    calc
      (1 / Real.sqrt (1 - A)) *
            ((2 / Real.sqrt (1 - A)) *
              Real.exp ((4 * β / (1 + ρ)) * M ^ 2 / (2 * (1 - A))))
          = ((1 / Real.sqrt (1 - A)) * (2 / Real.sqrt (1 - A))) *
              Real.exp ((4 * β / (1 + ρ)) * M ^ 2 / (2 * (1 - A))) := by
              ring_nf
      _ = (2 / ((Real.sqrt (1 - A)) * Real.sqrt (1 - A))) *
              Real.exp ((4 * β / (1 + ρ)) * M ^ 2 / (2 * (1 - A))) := by
              field_simp [hsqrt_ne]
      _ = (2 / (1 - A)) *
              Real.exp ((4 * β / (1 + ρ)) * M ^ 2 / (2 * (1 - A))) := by
              simp [hsqrt_sq]

  -- Split `(2/(1-A) * exp(u))^(1/2)` into `sqrt(2/(1-A)) * exp(u/2)`.
  have hnn_pref : 0 ≤ (2 / (1 - A) : ℝ) := div_nonneg (by norm_num) h1A_nn
  have hnn_exp : 0 ≤ Real.exp ((4 * β / (1 + ρ)) * M ^ 2 / (2 * (1 - A))) := Real.exp_nonneg _
  have hsplit :
      ((2 / (1 - A)) * Real.exp ((4 * β / (1 + ρ)) * M ^ 2 / (2 * (1 - A)))) ^ (1 / 2 : ℝ)
        =
        (2 / (1 - A)) ^ (1 / 2 : ℝ) *
          (Real.exp ((4 * β / (1 + ρ)) * M ^ 2 / (2 * (1 - A)))) ^ (1 / 2 : ℝ) := by
    simpa using (Real.mul_rpow hnn_pref hnn_exp (z := (1 / 2 : ℝ)))

  have hsqrt : (2 / (1 - A)) ^ (1 / 2 : ℝ) = Real.sqrt (2 / (1 - A)) := by
    simp [Real.sqrt_eq_rpow]

  have hexp_half :
      (Real.exp ((4 * β / (1 + ρ)) * M ^ 2 / (2 * (1 - A)))) ^ (1 / 2 : ℝ) =
        Real.exp (β * M ^ 2 / ((1 + ρ) * (1 - A))) := by
    have hu :
        ((4 * β / (1 + ρ)) * M ^ 2 / (2 * (1 - A))) / 2 =
          β * M ^ 2 / ((1 + ρ) * (1 - A)) := by
      field_simp
      ring_nf
    simpa [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, hu]

  have hA_form : 4 * (β / (1 + ρ)) * L ^ 2 = A := by
    unfold A
    ring_nf
  have hA_form' : (4 * β / (1 + ρ)) * L ^ 2 = A := by
    simp [A, div_eq_mul_inv, mul_left_comm, mul_comm]

  have hpaper' :
      gaussianExpectation (n := n) ρ (fun x y => Real.exp (β * quadraticFormQ (v x) (v y) ρ)) ≤
        (1 / Real.sqrt (1 - A)) ^ (1 / 2 : ℝ) *
          ((2 / Real.sqrt (1 - A)) *
              Real.exp ((4 * β / (1 + ρ)) * M ^ 2 / (2 * (1 - A)))) ^ (1 / 2 : ℝ) := by
    -- rewrite the `L²` denominators into the single abbreviation `A`
    simpa [hA_form, hA_form', A] using hpaper

  have hfinal :
      gaussianExpectation (n := n) ρ (fun x y => Real.exp (β * quadraticFormQ (v x) (v y) ρ)) ≤
        Real.sqrt (2 / (1 - A)) *
          Real.exp (β * M ^ 2 / ((1 + ρ) * (1 - A))) := by
    refine le_trans hpaper' ?_
    refine le_of_eq ?_
    calc
      (1 / Real.sqrt (1 - A)) ^ (1 / 2 : ℝ) *
            ((2 / Real.sqrt (1 - A)) *
                Real.exp ((4 * β / (1 + ρ)) * M ^ 2 / (2 * (1 - A)))) ^ (1 / 2 : ℝ)
          = ((2 / (1 - A)) *
              Real.exp ((4 * β / (1 + ρ)) * M ^ 2 / (2 * (1 - A)))) ^ (1 / 2 : ℝ) := by
              rw [hmul_rpow]
              -- raise the base equality `hprod` to the power `1/2`
              simpa using congrArg (fun z : ℝ => z ^ (1 / 2 : ℝ)) hprod
      _ = Real.sqrt (2 / (1 - A)) *
            Real.exp (β * M ^ 2 / ((1 + ρ) * (1 - A))) := by
            rw [hsplit, hsqrt, hexp_half]
  simpa [A] using hfinal

/--
The β-scaled moment bound `E_ρ exp(β Q) ≤ (16π)^(β(1+L)²) * exp(β M²/2)`, from
`oneFuncExpSquared_bound_paper_simplified` and the two scalar hypotheses

1. `sqrt(2/(1-A)) ≤ (16π)^(β(1+L)²)` and
2. `β M²/((1+ρ)(1-A)) ≤ β M²/2`.

Since `(1+ρ)(1-A) < 2`, hypothesis 2 holds only when `β M² = 0`.
-/
lemma oneFuncExpSquared_bound_paper_scaledD0_of_numeric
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
    (h_pref :
      Real.sqrt (2 / (1 - (4 * β / (1 + ρ)) * L ^ 2)) ≤ (16 * Real.pi) ^ (β * (1 + L) ^ 2))
    (h_M2 :
      β * M ^ 2 / ((1 + ρ) * (1 - (4 * β / (1 + ρ)) * L ^ 2)) ≤ β * M ^ 2 / 2) :
    gaussianExpectation (n := n) ρ (fun x y => Real.exp (β * quadraticFormQ (v x) (v y) ρ)) ≤
      (16 * Real.pi) ^ (β * (1 + L) ^ 2) * Real.exp (β * M ^ 2 / 2) := by
  classical
  have hsimp :=
    oneFuncExpSquared_bound_paper_simplified (n := n) (ρ := ρ) (β := β) (L := L) (M := M)
      hρ hβ v hL hv_lip_euc h_median_le h_median_ge hA
  have h_exp' :
      Real.exp (β * M ^ 2 / ((1 + ρ) * (1 - (4 * β / (1 + ρ)) * L ^ 2))) ≤
        Real.exp (β * M ^ 2 / 2) :=
    Real.exp_le_exp.2 h_M2
  have hmul :=
    mul_le_mul h_pref h_exp' (Real.exp_nonneg _) (by
      have hbase : 0 ≤ (16 * Real.pi : ℝ) := by nlinarith [Real.pi_pos.le]
      exact Real.rpow_nonneg hbase _)
  exact le_trans hsimp (by simpa [mul_assoc, mul_left_comm, mul_comm] using hmul)

end

end

end Gaussian.RobustBorell
