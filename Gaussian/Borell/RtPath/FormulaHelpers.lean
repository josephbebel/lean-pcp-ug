import Mathlib.Analysis.Normed.Ring.Basic
open Finset

namespace Gaussian

open BigOperators Real

variable {n r : ℕ}

open Classical

/-! # The quadratic form in the derivative of `R_t`

The quadratic form `Q(v, w) = (v² + w² - 2ρvw)/(2(1-ρ²))` in the exponent of the formula for
`dR_t/dt` (Lemma 2.2 of Mossel–Neeman, *Robust optimality of Gaussian noise stability*), and
its nonnegativity. -/

/-- The quadratic form Q(v, w) = (v² + w² - 2ρvw)/(2(1-ρ²)) appearing in the bivariate Gaussian.

This is the exponent (up to sign) in the bivariate Gaussian density φ_ρ(v,w). -/
noncomputable def quadraticFormQ (v w ρ : ℝ) : ℝ :=
  (v^2 + w^2 - 2*ρ*v*w) / (2*(1 - ρ^2))

/-- The quadratic form Q is non-negative for |ρ| < 1, since
v² + w² - 2ρvw = (v - ρw)² + (1-ρ²)w² ≥ 0. -/
lemma quadraticFormQ_nonneg (v w ρ : ℝ) (hρ : |ρ| < 1) : 0 ≤ quadraticFormQ v w ρ := by
  unfold quadraticFormQ
  apply div_nonneg
  · -- v² + w² - 2ρvw = (v - ρw)² + (1-ρ²)w² ≥ 0
    have h : v^2 + w^2 - 2*ρ*v*w = (v - ρ*w)^2 + (1 - ρ^2)*w^2 := by ring
    rw [h]
    apply add_nonneg
    · exact sq_nonneg _
    · apply mul_nonneg
      · have h1 : ρ^2 < 1 := (sq_lt_one_iff_abs_lt_one ρ).mpr hρ
        linarith
      · exact sq_nonneg _
  · apply mul_nonneg
    · norm_num
    · have h1 : ρ^2 < 1 := (sq_lt_one_iff_abs_lt_one ρ).mpr hρ
      linarith



end Gaussian
