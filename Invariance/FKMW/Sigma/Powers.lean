import Invariance.FKMW.Sigma.Choice
import Mathlib.Analysis.SpecialFunctions.Pow.Real
open Finset

/-!
# The fifth power of `sigmaPaper`

`sigmaPaper_pow_five`: `σ⁵ = ρ_p^d (τ^{1/12} + n^{-1/24})² / d` for the paper's cutoff width
`σ = sigmaPaper p d τ n` and `τ ≥ 0`.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section

open CubeGaussian

/-- `sigmaPaper p d τ n ^ 5 = ρ_p^d (τ^{1/12} + n^{-1/24})² / d` for `τ ≥ 0`, with
`ρ_p = replaceOnK p`. -/
lemma sigmaPaper_pow_five
    (p : ℝ) (τ : ℝ) (n d : ℕ) (hτ_nonneg : 0 ≤ τ) :
    (Invariance.FKMW.sigmaPaper p d τ n) ^ (5 : ℕ) =
      (CubeGaussian.replaceOnK p) ^ (d : ℝ) *
          (τ ^ ((1 : ℝ) / 12) + (n : ℝ) ^ (-(1 : ℝ) / 24)) ^ (2 : ℝ) /
        (d : ℝ) := by
  have hρ_nonneg : 0 ≤ CubeGaussian.replaceOnK p := by
    have hρ_ge_one : (1 : ℝ) ≤ CubeGaussian.replaceOnK p := one_le_replaceOnK (p0 := p)
    linarith
  have hn_nonneg : 0 ≤ (n : ℝ) := by exact_mod_cast (Nat.zero_le n)
  have hd_nonneg : 0 ≤ (d : ℝ) := by exact_mod_cast (Nat.zero_le d)
  set s : ℝ := τ ^ ((1 : ℝ) / 12) + (n : ℝ) ^ (-(1 : ℝ) / 24)
  have hs_nonneg : 0 ≤ s := by
    have hτr : 0 ≤ τ ^ ((1 : ℝ) / 12) := Real.rpow_nonneg hτ_nonneg _
    have hnr : 0 ≤ (n : ℝ) ^ (-(1 : ℝ) / 24) := Real.rpow_nonneg hn_nonneg _
    simpa [s] using add_nonneg hτr hnr

  have rpow_pow_five (x : ℝ) (hx : 0 ≤ x) (a : ℝ) :
      (x ^ a) ^ (5 : ℕ) = x ^ (a * (5 : ℝ)) := by
    calc
      (x ^ a) ^ (5 : ℕ) = (x ^ a) ^ (5 : ℝ) := by
        simp
      _ = x ^ (a * (5 : ℝ)) := by
        simp [Real.rpow_mul hx]

  have hρ :
      ((CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 5)) ^ (5 : ℕ) =
        (CubeGaussian.replaceOnK p) ^ (d : ℝ) := by
    -- Expand `((d/5)*5) = d`.
    have : ((d : ℝ) / 5) * (5 : ℝ) = (d : ℝ) := by
      have : (5 : ℝ) ≠ 0 := by norm_num
      field_simp
    simpa [this] using (rpow_pow_five (x := CubeGaussian.replaceOnK p) hρ_nonneg ((d : ℝ) / 5))

  have hs :
      (s ^ ((2 : ℝ) / 5)) ^ (5 : ℕ) = s ^ (2 : ℝ) := by
    have : ((2 : ℝ) / 5) * (5 : ℝ) = (2 : ℝ) := by
      have : (5 : ℝ) ≠ 0 := by norm_num
      field_simp
    simpa [this] using (rpow_pow_five (x := s) hs_nonneg ((2 : ℝ) / 5))

  have hd' :
      ((d : ℝ) ^ ((1 : ℝ) / 5)) ^ (5 : ℕ) = (d : ℝ) := by
    have : ((1 : ℝ) / 5) * (5 : ℝ) = (1 : ℝ) := by
      have : (5 : ℝ) ≠ 0 := by norm_num
      field_simp
    -- `d^(1/5*5) = d^1 = d`.
    simpa [this] using (rpow_pow_five (x := (d : ℝ)) hd_nonneg ((1 : ℝ) / 5))
  have hd'' : ((d : ℝ) ^ ((5 : ℝ)⁻¹)) ^ (5 : ℕ) = (d : ℝ) := by
    simpa [one_div] using hd'

  -- `sigmaPaper = ρ^(d/5) * s^(2/5) / d^(1/5)`.
  set ρt : ℝ := (CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 5)
  set st : ℝ := s ^ ((2 : ℝ) / 5)
  set dt : ℝ := (d : ℝ) ^ ((1 : ℝ) / 5)
  have hσ : Invariance.FKMW.sigmaPaper p d τ n = ρt * st / dt := by
    simp [Invariance.FKMW.sigmaPaper, ρt, st, dt, s, mul_comm]
  -- Take 5th powers.
  calc
    (Invariance.FKMW.sigmaPaper p d τ n) ^ (5 : ℕ)
        = (ρt * st / dt) ^ (5 : ℕ) := by simp [hσ]
    _ = ((ρt * st) ^ (5 : ℕ)) / (dt ^ (5 : ℕ)) := by
          simp [div_pow]
    _ = (ρt ^ (5 : ℕ) * st ^ (5 : ℕ)) / (dt ^ (5 : ℕ)) := by
          simp [mul_pow, mul_comm]
    _ = ((CubeGaussian.replaceOnK p) ^ (d : ℝ) * s ^ (2 : ℝ)) / (d : ℝ) := by
          -- `ρt^5 = ρ^d`, `st^5 = s^2`, `dt^5 = d`.
          simp [ρt, st, dt, hρ, hs, hd'', mul_comm]
    _ = (CubeGaussian.replaceOnK p) ^ (d : ℝ) * s ^ (2 : ℝ) / (d : ℝ) := by
          ring
    _ = (CubeGaussian.replaceOnK p) ^ (d : ℝ) *
          (τ ^ ((1 : ℝ) / 12) + (n : ℝ) ^ (-(1 : ℝ) / 24)) ^ (2 : ℝ) /
        (d : ℝ) := by
          simp [s, mul_comm]

end

end

end

end Invariance.FKMW
