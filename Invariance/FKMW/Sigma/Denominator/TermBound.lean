import Invariance.FKMW.Sigma.Denominator.Term
import Invariance.FKMW.Sigma.Denominator.Bound
import Invariance.FKMW.Sigma.Expressions
import Mathlib.MeasureTheory.Integral.Bochner.Basic
open Finset

/-!
# Rate bound for the denominator-comparison term

At the cutoff width `σ = sigmaPaper p d τ n` of the proof of the invariance theorem of
Filmus–Kindler–Mossel–Wimmer, this file bounds the denominator-comparison term
`((27A + 2) · base) / (σ/32)` (with `A = sigmaKernelA p` and `base = (1/σ)(1/xDenOf n σ)`) by
`(27A + 2) · 32 d^{7/20} n^{-23/240}`. It combines `denomErrorTerm_eq_xDenOf_pow_seven` with
`xDenOf_pow_seven_div_n_sigmaPaper_le`. The bound is used to turn the explicit error bound into
one in terms of `δ`.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section

open CubeGaussian

/-- For `n, d > 0` and `τ ≥ 0`, with `σ = sigmaPaper p d τ n` and `A = sigmaKernelA p`:
`((27A + 2)(1/σ)(1/xDenOf n σ)) / (σ/32) ≤ (27A + 2) · 32 d^{7/20} n^{-23/240}`. -/
lemma denomErrorFactor_le_d_rpow_mul_n_rpow
    {n : ℕ} {p τ : ℝ} {d : ℕ}
    (hn_pos : 0 < n) (hd_pos : 0 < d) (hτ_nonneg : 0 ≤ τ) :
    let σ : ℝ := Invariance.FKMW.sigmaPaper p d τ n
    let A : ℝ := sigmaKernelA p
    let base : ℝ := (1 / σ : ℝ) * ((1 : ℝ) / xDenOf n σ)
    (((((27 : ℝ) * A + 2) * base) / (σ / 32)) : ℝ) ≤
      (((27 : ℝ) * A + 2) * ((32 : ℝ) * ((d : ℝ) ^ ((7 : ℝ) / 20) * (n : ℝ) ^ (-(23 : ℝ) / 240)))) := by
  intro σ A base
  have hσ_pos : 0 < σ := by
    simpa [σ] using
      (Invariance.FKMW.sigmaPaper_pos (p := p) (τ := τ) (n := n) (d := d) hn_pos hd_pos hτ_nonneg)
  have hA_nonneg : 0 ≤ A := by
    simpa [A] using sigmaKernelA_nonneg p
  have hcoeff_nonneg : 0 ≤ ((27 : ℝ) * A + 2) := by nlinarith [hA_nonneg]
  have hx :
      (((27 : ℝ) * A + 2) * base) / (σ / 32) =
        ((27 : ℝ) * A + 2) * ((32 : ℝ) * (xDenOf n σ) ^ (7 : ℕ) / (n : ℝ)) := by
    -- normalize using the `xDenOf`-power identity
    have := denomErrorTerm_eq_xDenOf_pow_seven (n := n) (σ := σ) (A := A) hn_pos hσ_pos
    -- the lemma is stated with a `let base := ...`; instantiate it and simplify.
    simpa [base, mul_assoc, mul_left_comm, mul_comm] using this
  -- bound `32 * xDenOf^7 / n` by the `n,d` rate
  have hxDen :
      (32 : ℝ) * (xDenOf n σ) ^ (7 : ℕ) / (n : ℝ) ≤
        (32 : ℝ) * ((d : ℝ) ^ ((7 : ℝ) / 20) * (n : ℝ) ^ (-(23 : ℝ) / 240)) := by
    have hmain :
        (xDenOf n σ) ^ (7 : ℕ) / (n : ℝ) ≤
          (d : ℝ) ^ ((7 : ℝ) / 20) * (n : ℝ) ^ (-(23 : ℝ) / 240) := by
      simpa [σ] using
        xDenOf_pow_seven_div_n_sigmaPaper_le (p := p) (τ := τ) (n := n) (d := d)
          hn_pos hd_pos hτ_nonneg
    have h32 : 0 ≤ (32 : ℝ) := by norm_num
    have := mul_le_mul_of_nonneg_left hmain h32
    simpa [mul_assoc, mul_left_comm, mul_comm, div_eq_mul_inv] using this
  -- multiply by the nonnegative coefficient `27*A+2`
  have hmul :
      ((27 : ℝ) * A + 2) * ((32 : ℝ) * (xDenOf n σ) ^ (7 : ℕ) / (n : ℝ)) ≤
        ((27 : ℝ) * A + 2) * ((32 : ℝ) * ((d : ℝ) ^ ((7 : ℝ) / 20) * (n : ℝ) ^ (-(23 : ℝ) / 240))) := by
    exact mul_le_mul_of_nonneg_left hxDen hcoeff_nonneg
  calc
    ((((27 : ℝ) * A + 2) * base) / (σ / 32) : ℝ)
        = ((27 : ℝ) * A + 2) * ((32 : ℝ) * (xDenOf n σ) ^ (7 : ℕ) / (n : ℝ)) := hx
    _ ≤ ((27 : ℝ) * A + 2) * ((32 : ℝ) * ((d : ℝ) ^ ((7 : ℝ) / 20) * (n : ℝ) ^ (-(23 : ℝ) / 240))) := hmul

end

end

end

end Invariance.FKMW
