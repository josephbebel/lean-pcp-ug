import Invariance.FKMW.Sigma.SqrtBoundK120
import Mathlib.Tactic
open Finset

/-!
# The cutoff tail term for `K = 120`

In the error bound of the invariance principle of Filmus–Kindler–Mossel–Wimmer, the smooth
error term contains the cutoff tail `Real.sqrt (σ^3/64) / σ`, which equals `Real.sqrt σ / 8`.
This file bounds it by `2^(1/5) δ / 8` when `σ = sigmaPaper p d τ n` and the parameters
satisfy the regime conditions with `K = 120`, using the bound on `Real.sqrt (sigmaPaper ...)`
from `Invariance.FKMW.Sigma.SqrtBoundK120`.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section

open CubeGaussian

/-- For `σ > 0`, `Real.sqrt (σ^3/64) / σ ≤ Real.sqrt σ / 8` (in fact equality holds). -/
lemma sqrt_sigma_pow_three_div_sixtyfour_div_sigma_le
    {σ : ℝ} (hσ_pos : 0 < σ) :
    Real.sqrt (σ ^ (3 : ℕ) / 64) / σ ≤ Real.sqrt σ / 8 := by
  have hσ_nonneg : 0 ≤ σ := le_of_lt hσ_pos
  -- Rewrite `sqrt(σ^3/64)` as `sqrt(σ^3)/8`.
  have h64 : (Real.sqrt (64 : ℝ)) = 8 := by norm_num
  have hsqrt_div :
      Real.sqrt (σ ^ (3 : ℕ) / 64) = Real.sqrt (σ ^ (3 : ℕ)) / 8 := by
    simp [div_eq_mul_inv, h64, Real.sqrt_inv]
  -- `sqrt(σ^3) = σ * sqrt σ` for `σ ≥ 0`.
  have hsqrt_pow :
      Real.sqrt (σ ^ (3 : ℕ)) = σ * Real.sqrt σ := by
    have : σ ^ (3 : ℕ) = (σ ^ (2 : ℕ)) * σ := by ring
    calc
      Real.sqrt (σ ^ (3 : ℕ)) = Real.sqrt ((σ ^ (2 : ℕ)) * σ) := by simp [this]
      _ = Real.sqrt (σ ^ (2 : ℕ)) * Real.sqrt σ := by
            simpa using (Real.sqrt_mul (x := σ ^ (2 : ℕ)) (y := σ) (by positivity : 0 ≤ σ ^ (2 : ℕ)))
      _ = σ * Real.sqrt σ := by
            simp [Real.sqrt_sq_eq_abs, abs_of_nonneg hσ_nonneg]
  have hσ_ne : (σ : ℝ) ≠ 0 := ne_of_gt hσ_pos
  calc
    Real.sqrt (σ ^ (3 : ℕ) / 64) / σ
        = (Real.sqrt (σ ^ (3 : ℕ)) / 8) / σ := by simp [hsqrt_div]
    _ = (σ * Real.sqrt σ) / (8 * σ) := by
          simp [hsqrt_pow, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
    _ = Real.sqrt σ / 8 := by
          field_simp [hσ_ne]
    _ ≤ Real.sqrt σ / 8 := by rfl

/-- The cutoff tail term at `σ = sigmaPaper p d τ n` is at most `2^(1/5) δ / 8`, when
`0 < n`, `0 < d`, `0 ≤ τ`, `0 < δ ≤ 1`, `1 ≤ Ip`, `2 · (replaceOnK p)^(1/5) ≤ Ip^(1/60)`,
`τ ≤ Ip^(-d) δ^120` and `Ip^d / δ^120 ≤ n`. -/
lemma sqrt_tail_over_sigma_le_two_rpow_one_fifth_mul_delta_div_eight_of_paperRegime_K120
    {p τ δ Ip : ℝ} {n d : ℕ}
    (hn_pos : 0 < n) (hd_pos : 0 < d)
    (hτ_nonneg : 0 ≤ τ)
    (hδ_pos : 0 < δ) (hδ_le_one : δ ≤ 1)
    (hIp_ge_one : (1 : ℝ) ≤ Ip)
    (hIp_big : (2 : ℝ) * (replaceOnK p) ^ ((1 : ℝ) / 5) ≤ Ip ^ ((1 : ℝ) / 60))
    (hτ : τ ≤ Ip ^ (-(d : ℝ)) * δ ^ (120 : ℝ))
    (hn : Ip ^ (d : ℝ) / δ ^ (120 : ℝ) ≤ (n : ℝ)) :
    Real.sqrt ((Invariance.FKMW.sigmaPaper p d τ n) ^ (3 : ℕ) / 64) /
        (Invariance.FKMW.sigmaPaper p d τ n)
      ≤ ((2 : ℝ) ^ ((1 : ℝ) / 5) * δ) / 8 := by
  have hσ_pos :
      0 < Invariance.FKMW.sigmaPaper p d τ n :=
    Invariance.FKMW.sigmaPaper_pos (p := p) (τ := τ) (n := n) (d := d)
      hn_pos hd_pos hτ_nonneg
  have hsqrtσ :
      Real.sqrt (Invariance.FKMW.sigmaPaper p d τ n) ≤ (2 : ℝ) ^ ((1 : ℝ) / 5) * δ :=
    sqrt_sigmaPaper_le_two_rpow_one_fifth_mul_delta_of_paperRegime_K120
      (p := p) (τ := τ) (δ := δ) (Ip := Ip) (n := n) (d := d)
      hn_pos hd_pos hτ_nonneg hδ_pos hδ_le_one hIp_ge_one hIp_big hτ hn
  have htail_le :
      Real.sqrt ((Invariance.FKMW.sigmaPaper p d τ n) ^ (3 : ℕ) / 64) /
          (Invariance.FKMW.sigmaPaper p d τ n)
        ≤ Real.sqrt (Invariance.FKMW.sigmaPaper p d τ n) / 8 := by
    simpa using
      (sqrt_sigma_pow_three_div_sixtyfour_div_sigma_le (σ := Invariance.FKMW.sigmaPaper p d τ n) hσ_pos)
  have hdiv_le :
      Real.sqrt (Invariance.FKMW.sigmaPaper p d τ n) / 8 ≤
        ((2 : ℝ) ^ ((1 : ℝ) / 5) * δ) / 8 := by
    exact div_le_div_of_nonneg_right hsqrtσ (by norm_num)
  exact le_trans htail_le hdiv_le

end

end

end

end Invariance.FKMW
