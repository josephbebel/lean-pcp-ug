import Invariance.FKMW.ParameterChoice.ChooseKDen
import Invariance.FKMW.Sigma.Expressions
open Finset

/-!
# Normalizing the denominator-smoothing term

With `x = xDenOf n σ = (√n / σ)^{1/4}` (the real quantity behind the smoothing index `kDenOf`),
`Invariance.FKMW.ParameterChoice.ChooseKDen` proves `x³ / √n = (1/σ)(1/x)`
(`xDenOf_pow_three_div_sqrt_eq`) and the resulting bound on the denominator error
(`Ed_triBump_SBool_le_of_kDenOf'`). This file rewrites that bound into the form used in
`Invariance.FKMW.Sigma.Endgame.Basic`:

* `denomFactor_eq_base`: `27 (A/√n) x³ + 2 (1/σ)(1/x) = (27A + 2)(1/σ)(1/x)`, with
  `A = sigmaKernelA p`;
* `base_div_sigma_div_32_eq`: `(1/σ)(1/x) / (σ/32) = 32 x⁷ / n`.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section

open LipschitzSmoothApprox1D

lemma denomFactor_eq_base
    {n : ℕ} {p σ : ℝ} (hn_pos : 0 < n) (hσ_pos : 0 < σ) :
    let A : ℝ := sigmaKernelA p
    ((27 : ℝ) * ((A / Real.sqrt (n : ℝ)) * (xDenOf n σ) ^ (3 : ℕ)) +
        2 * ((1 / σ : ℝ) * ((1 : ℝ) / xDenOf n σ))) =
      ((27 : ℝ) * A + 2) * ((1 / σ : ℝ) * ((1 : ℝ) / xDenOf n σ)) := by
  intro A
  have hx :
      (xDenOf n σ) ^ (3 : ℕ) / Real.sqrt (n : ℝ) = (1 / σ : ℝ) * ((1 : ℝ) / xDenOf n σ) :=
    xDenOf_pow_three_div_sqrt_eq (n := n) (σ := σ) hn_pos hσ_pos
  -- Rewrite `(A/√n) * x^3` as `A * (x^3/√n)` and then use `hx`.
  have hAx :
      (A / Real.sqrt (n : ℝ)) * (xDenOf n σ) ^ (3 : ℕ) =
        A * ((1 / σ : ℝ) * ((1 : ℝ) / xDenOf n σ)) := by
    calc
      (A / Real.sqrt (n : ℝ)) * (xDenOf n σ) ^ (3 : ℕ)
          = A * ((xDenOf n σ) ^ (3 : ℕ) / Real.sqrt (n : ℝ)) := by
              simp [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
      _ = A * ((1 / σ : ℝ) * ((1 : ℝ) / xDenOf n σ)) := by
            simpa using congrArg (fun t => A * t) hx
  calc
    (27 : ℝ) * ((A / Real.sqrt (n : ℝ)) * (xDenOf n σ) ^ (3 : ℕ)) +
        2 * ((1 / σ : ℝ) * ((1 : ℝ) / xDenOf n σ))
      = (27 : ℝ) * (A * ((1 / σ : ℝ) * ((1 : ℝ) / xDenOf n σ))) +
          2 * ((1 / σ : ℝ) * ((1 : ℝ) / xDenOf n σ)) := by
            simp [hAx]
    _ = ((27 : ℝ) * A + 2) * ((1 / σ : ℝ) * ((1 : ℝ) / xDenOf n σ)) := by
          ring

lemma base_div_sigma_div_32_eq
    {n : ℕ} {σ : ℝ} (hn_pos : 0 < n) (hσ_pos : 0 < σ) :
    let base : ℝ := (1 / σ : ℝ) * ((1 : ℝ) / xDenOf n σ)
    base / (σ / 32) = (32 : ℝ) * (xDenOf n σ) ^ (7 : ℕ) / (n : ℝ) := by
  intro base
  have hσ_ne : (σ : ℝ) ≠ 0 := hσ_pos.ne'
  have hn_posR : 0 < (n : ℝ) := by exact_mod_cast hn_pos
  have hn_ne : (n : ℝ) ≠ 0 := (ne_of_gt hn_posR)
  have hx_pos : 0 < xDenOf n σ := xDenOf_pos (n := n) (σ := σ) hn_pos hσ_pos
  have hx_ne : xDenOf n σ ≠ 0 := hx_pos.ne'

  have hx8 : (xDenOf n σ) ^ (8 : ℕ) = (n : ℝ) / (σ ^ (2 : ℕ)) := by
    have hx4 : (xDenOf n σ) ^ (4 : ℕ) = Real.sqrt (n : ℝ) / σ :=
      xDenOf_pow_four_eq (n := n) (σ := σ) hσ_pos
    have hn_nonneg : 0 ≤ (n : ℝ) := by positivity
    calc
      (xDenOf n σ) ^ (8 : ℕ) = ((xDenOf n σ) ^ (4 : ℕ)) ^ (2 : ℕ) := by
        -- `x^8 = (x^4)^2`.
        simpa [pow_mul] using (pow_mul (xDenOf n σ) 4 2)
      _ = (Real.sqrt (n : ℝ) / σ) ^ (2 : ℕ) := by simp [hx4]
      _ = (Real.sqrt (n : ℝ)) ^ (2 : ℕ) / (σ ^ (2 : ℕ)) := by simp [div_pow]
      _ = (n : ℝ) / (σ ^ (2 : ℕ)) := by
        simp [pow_two]

  have hinvσ2 : (1 : ℝ) / (σ ^ (2 : ℕ)) = (xDenOf n σ) ^ (8 : ℕ) / (n : ℝ) := by
    -- Divide `hx8 : x^8 = n / σ^2` by `n`.
    have h := congrArg (fun t : ℝ => t / (n : ℝ)) hx8
    have hcancel : ((n : ℝ) / (σ ^ (2 : ℕ))) / (n : ℝ) = (1 : ℝ) / (σ ^ (2 : ℕ)) := by
      -- cancel the `n` factor
      field_simp [hn_ne]
    have : (xDenOf n σ) ^ (8 : ℕ) / (n : ℝ) = (1 : ℝ) / (σ ^ (2 : ℕ)) := by
      simpa [hcancel] using h
    simpa using this.symm

  calc
    base / (σ / 32) = base * (32 : ℝ) / σ := by
      -- `a / (b/c) = a*c/b` (clear denominators).
      field_simp [hσ_ne]
    _ = (32 : ℝ) * ((1 : ℝ) / (σ ^ (2 : ℕ))) * ((1 : ℝ) / xDenOf n σ) := by
      simp [base, div_eq_mul_inv, pow_two, mul_assoc, mul_left_comm, mul_comm]
    _ = (32 : ℝ) * ((xDenOf n σ) ^ (8 : ℕ) / (n : ℝ)) * ((1 : ℝ) / xDenOf n σ) := by
      -- Replace `1/σ^2` using `hinvσ2`.
      simp [hinvσ2]
    _ = (32 : ℝ) * (xDenOf n σ) ^ (7 : ℕ) / (n : ℝ) := by
      -- Cancel one power of `xDenOf` from `x^8 * (1/x)`.
      have hx :
          (xDenOf n σ) ^ (8 : ℕ) * ((1 : ℝ) / xDenOf n σ) = (xDenOf n σ) ^ (7 : ℕ) := by
        -- `x^8 * (1/x) = x^7`.
        simp [one_div, pow_succ, mul_assoc, hx_ne]
      field_simp [hn_ne, hx_ne]

end

end

end

end Invariance.FKMW
