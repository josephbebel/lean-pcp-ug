import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Gaussian.RobustBorell

open Real

noncomputable section

/-!
# The β-scaled form of the one-function exponential-moment bound

In the reverse-Hölder step of Mossel–Neeman, *Robust optimality of Gaussian noise stability*, the
exponential weight moment appears as

`(E_ρ exp(β Q))^{-1/β}` where `β = r/(1-r)`.

To compare this term with `exp(-M²/2)` (with `M` a median of `v_t`), one needs an upper bound on
the moment of the form

`E_ρ exp(β Q) ≤ (C0)^β * exp(β * M²/2)`.

Raising to the power `-1/β` then gives

`(E_ρ exp(β Q))^{-1/β} ≥ (1/C0) * exp(-M²/2)`.

The paper states Lemma 6.4 as

`E_ρ exp(β Q) ≤ C * exp(M²/2)`

with `C` not depending on `β`. Substituting this into the reverse-Hölder bound gives

`(E_ρ exp(β Q))^{-1/β} ≥ C^{-1/β} * exp(-M²/(2β))`,

which is not comparable to `exp(-M²/2)` uniformly in `β` (and is far too small for small `β`).

This file proves the algebraic conversion from the β-scaled estimate
(`expSquared_pow_lower_bound_of_le`); the β-scaled estimate itself, for the `Q` arising from `v_t`,
is not proved here.
-/

section

/-- For `E, C0, β > 0`: if `E ≤ (C0)^β * exp(β M²/2)`, then `E^(-1/β) ≥ (1/C0) * exp(-M²/2)`. -/
lemma expSquared_pow_lower_bound_of_le
    {E C0 β M : ℝ} (hE : 0 < E) (hC0 : 0 < C0) (hβ : 0 < β)
    (h_le : E ≤ C0 ^ β * Real.exp (β * (M ^ 2 / 2))) :
    E ^ (-1 / β) ≥ (1 / C0) * Real.exp (-(M ^ 2) / 2) := by
  have hβ_ne : β ≠ 0 := hβ.ne'
  have hexp_nonpos : (-1 / β : ℝ) ≤ 0 := by
    have hpos : 0 < (1 / β : ℝ) := one_div_pos.mpr hβ
    -- `-(1/β) < 0`
    have : (-(1 / β) : ℝ) < 0 := neg_neg_of_pos hpos
    simpa [neg_div] using (le_of_lt this)

  -- Since `x ↦ x^(-1/β)` is decreasing on `(0,∞)` for `β>0`, raise `h_le` to `(-1/β)`.
  have hRpos : 0 < C0 ^ β * Real.exp (β * (M ^ 2 / 2)) :=
    mul_pos (Real.rpow_pos_of_pos hC0 _) (Real.exp_pos _)
  have hpow_le :
      (C0 ^ β * Real.exp (β * (M ^ 2 / 2))) ^ (-1 / β) ≤ E ^ (-1 / β) := by
    -- `rpow_le_rpow_of_nonpos` reverses inequalities for negative exponents.
    exact Real.rpow_le_rpow_of_nonpos hE h_le hexp_nonpos

  have hC0_simp : (C0 ^ β) ^ (-1 / β) = 1 / C0 := by
    have : (C0 ^ β) ^ (-1 / β) = C0 ^ (β * (-1 / β)) := by
      simpa using (Real.rpow_mul hC0.le β (-1 / β)).symm
    -- `β * (-1/β) = -1`
    have hmul : β * (-1 / β) = (-1 : ℝ) := by
      field_simp [hβ_ne]
    -- `C0^(-1) = 1/C0`
    simp [this, hmul, Real.rpow_neg_one]

  have hexp_simp : (Real.exp (β * (M ^ 2 / 2))) ^ (-1 / β) = Real.exp (-(M ^ 2) / 2) := by
    -- `exp (x*y) = (exp x)^y`
    have h := (Real.exp_mul (β * (M ^ 2 / 2)) (-1 / β))
    have : (β * (M ^ 2 / 2)) * (-1 / β) = (-(M ^ 2) / 2) := by
      field_simp [hβ_ne]
    simpa [this] using h.symm

  have hmul_simp :
      (C0 ^ β * Real.exp (β * (M ^ 2 / 2))) ^ (-1 / β) =
        (1 / C0) * Real.exp (-(M ^ 2) / 2) := by
    -- `mul_rpow` needs nonnegativity
    have hC0β_nn : 0 ≤ C0 ^ β := (Real.rpow_nonneg hC0.le _)
    have hexp_nn : 0 ≤ Real.exp (β * (M ^ 2 / 2)) := Real.exp_nonneg _
    simp [Real.mul_rpow hC0β_nn hexp_nn, hC0_simp, hexp_simp]

  have : (1 / C0) * Real.exp (-(M ^ 2) / 2) ≤ E ^ (-1 / β) := by
    simpa [hmul_simp] using hpow_le
  exact this

end

end

end Gaussian.RobustBorell
