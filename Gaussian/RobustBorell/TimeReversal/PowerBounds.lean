import Gaussian.RobustBorell.TimeReversal.FactorFacts

/-!
# Deterministic power bounds for the time-reversal right-hand side

In the final step of the Mossel–Neeman argument, time reversal is applied at a correlation `θ`
in the compact window `θ ∈ [sin(ε/2), sin ε]`. On this window,
`(exp(2 * (-log θ)) - 1)^(1/4)` is bounded above by its value at `θ = sin(ε/2)`, a constant
depending only on `ε`.

The main result, `timeRev_RHS_le_thetaWindow_borellScale`, converts

* a bound on the `L²` closeness `εcloseTR` at the base time of the form
  `εcloseTR ≤ Cclose * X^(2*q)` with `q = 1/4 - ε`,
* plus the time-reversal right-hand side
  `8 * max εcloseTR (Kθ * sqrt εcloseTR)`, with `Kθ = (exp(2 * (-log θ)) - 1)^(1/4)`,

into a bound `≤ C(ε) * X^q` for `0 ≤ X ≤ 1`. The file also bounds
`smallSSetWitnessMeanHalf t ε₁ ε₂` linearly in `ε₁ + ε₂`, and by `X^(1/2 - 2ε)` when both
`εᵢ ≤ Cᵢ X^(1/2 - 2ε)`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

namespace BorellTexUniform

lemma gaussianIsoProfile_half_pos : 0 < gaussianIsoProfile (1 / 2 : ℝ) := by
  have : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
    constructor <;> norm_num
  simpa using gaussianIsoProfile_pos (u := (1 / 2 : ℝ)) this

/-- `smallSSetWitnessMeanHalf t ε₁ ε₂ ≤ (C(t) / I(1/2)^{2C(t)}) (ε₁ + ε₂)`, with
`C(t) = smallS_Csync t` and `I = gaussianIsoProfile` (in fact equality). -/
lemma smallSSetWitnessMeanHalf_le_mul_add
    {t ε₁ ε₂ : ℝ}
    (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) :
    smallSSetWitnessMeanHalf t ε₁ ε₂ ≤
      (smallS_Csync t /
          ((gaussianIsoProfile (1 / 2 : ℝ) * gaussianIsoProfile (1 / 2 : ℝ)) ^ (smallS_Csync t))) *
        (ε₁ + ε₂) := by
  dsimp [smallSSetWitnessMeanHalf]
  have hden_pos :
      0 < (gaussianIsoProfile (1 / 2 : ℝ) * gaussianIsoProfile (1 / 2 : ℝ)) ^ (smallS_Csync t) := by
    have hbase_pos :
        0 < gaussianIsoProfile (1 / 2 : ℝ) * gaussianIsoProfile (1 / 2 : ℝ) := by
      exact mul_pos gaussianIsoProfile_half_pos gaussianIsoProfile_half_pos
    exact Real.rpow_pos_of_pos hbase_pos _
  have hden_nonneg :
      0 ≤ (gaussianIsoProfile (1 / 2 : ℝ) * gaussianIsoProfile (1 / 2 : ℝ)) ^ (smallS_Csync t) :=
    (le_of_lt hden_pos)
  have hsum_nonneg : 0 ≤ ε₁ + ε₂ := by linarith
  -- `a / d = (1 / d) * a`.
  have : smallS_Csync t * (ε₁ + ε₂) /
        (gaussianIsoProfile (1 / 2 : ℝ) * gaussianIsoProfile (1 / 2 : ℝ)) ^ (smallS_Csync t) =
      (smallS_Csync t /
          ((gaussianIsoProfile (1 / 2 : ℝ) * gaussianIsoProfile (1 / 2 : ℝ)) ^ (smallS_Csync t))) *
        (ε₁ + ε₂) := by
    field_simp [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
  exact le_of_eq this

/-- If `0 ≤ εᵢ ≤ Cᵢ X^(1/2 - 2ε)` for `i = 1, 2`, then `smallSSetWitnessMeanHalf t ε₁ ε₂` is at
most `(C(t) / I(1/2)^{2C(t)}) (C₁ + C₂) X^(1/2 - 2ε)`. -/
lemma smallSSetWitnessMeanHalf_le_of_le_closeTR_and_delta_borellScale
    {t ε₁ ε₂ C₁ C₂ X ε : ℝ}
    (hX0 : 0 ≤ X)
    (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (hε₁_le : ε₁ ≤ C₁ * X ^ (1 / 2 - 2 * ε))
    (hε₂_le : ε₂ ≤ C₂ * X ^ (1 / 2 - 2 * ε)) :
    smallSSetWitnessMeanHalf t ε₁ ε₂ ≤
      (smallS_Csync t /
          ((gaussianIsoProfile (1 / 2 : ℝ) * gaussianIsoProfile (1 / 2 : ℝ)) ^ (smallS_Csync t))) *
        (C₁ + C₂) * X ^ (1 / 2 - 2 * ε) := by
  have hXpow_nonneg : 0 ≤ X ^ (1 / 2 - 2 * ε) := by
    exact Real.rpow_nonneg hX0 _
  have hsum_le :
      ε₁ + ε₂ ≤ (C₁ + C₂) * X ^ (1 / 2 - 2 * ε) := by
    calc
      ε₁ + ε₂ ≤ C₁ * X ^ (1 / 2 - 2 * ε) + C₂ * X ^ (1 / 2 - 2 * ε) := by
        exact add_le_add hε₁_le hε₂_le
      _ = (C₁ + C₂) * X ^ (1 / 2 - 2 * ε) := by ring
  -- Monotonicity in `ε₁+ε₂`.
  have hcoef_nonneg :
      0 ≤ (smallS_Csync t /
          ((gaussianIsoProfile (1 / 2 : ℝ) * gaussianIsoProfile (1 / 2 : ℝ)) ^ (smallS_Csync t))) := by
    have hden_pos :
        0 < (gaussianIsoProfile (1 / 2 : ℝ) * gaussianIsoProfile (1 / 2 : ℝ)) ^ (smallS_Csync t) := by
      have hbase_pos :
          0 < gaussianIsoProfile (1 / 2 : ℝ) * gaussianIsoProfile (1 / 2 : ℝ) := by
        exact mul_pos gaussianIsoProfile_half_pos gaussianIsoProfile_half_pos
      exact Real.rpow_pos_of_pos hbase_pos _
    exact div_nonneg (smallS_Csync_pos t).le (le_of_lt hden_pos)
  have hmain :
      smallSSetWitnessMeanHalf t ε₁ ε₂ ≤
        (smallS_Csync t /
            ((gaussianIsoProfile (1 / 2 : ℝ) * gaussianIsoProfile (1 / 2 : ℝ)) ^ (smallS_Csync t))) *
          (ε₁ + ε₂) := by
    simpa [mul_assoc] using (smallSSetWitnessMeanHalf_le_mul_add (t := t) hε₁ hε₂)
  refine le_trans hmain ?_
  -- Multiply `hsum_le` by the nonnegative coefficient.
  have := mul_le_mul_of_nonneg_left hsum_le hcoef_nonneg
  simpa [mul_add, mul_assoc, mul_left_comm, mul_comm] using this

/-- On the window `θ ∈ [sin(ε/2), sin ε]` (with `0 < ε < π/2`), the time-reversal factor
`(exp(2 * (-log θ)) - 1)^(1/4)` is at most its value at `θ = sin(ε/2)`. -/
lemma timeRev_factor_rpow_quarter_le_of_mem_Icc
    {ε θ : ℝ}
    (hε : 0 < ε) (hε_lt_piDiv2 : ε < Real.pi / 2)
    (hθ : θ ∈ Set.Icc (Real.sin (ε / 2)) (Real.sin ε)) :
    (Real.exp (2 * (-Real.log θ)) - 1) ^ ((1 : ℝ) / 4) ≤
      (Real.exp (2 * (-Real.log (Real.sin (ε / 2)))) - 1) ^ ((1 : ℝ) / 4) := by
  have hθ_lower : Real.sin (ε / 2) ≤ θ := hθ.1
  have hθ_pos : 0 < θ := by
    have hsin_pos : 0 < Real.sin (ε / 2) := by
      have hε2 : 0 < ε / 2 := by linarith
      have hε2_lt_pi : ε / 2 < Real.pi := by
        have : ε / 2 < Real.pi / 2 := by nlinarith [hε_lt_piDiv2]
        exact lt_of_lt_of_le this (by nlinarith [Real.pi_pos])
      exact Real.sin_pos_of_pos_of_lt_pi hε2 hε2_lt_pi
    exact lt_of_lt_of_le hsin_pos hθ_lower
  have hθ_lt_one : θ < 1 := by
    have hsin_lt : Real.sin ε < Real.sin (Real.pi / 2) := by
      have hε_lb : -(Real.pi / 2) ≤ ε := by
        have : 0 ≤ ε := le_of_lt hε
        linarith [this, Real.pi_pos]
      exact Real.sin_lt_sin_of_lt_of_le_pi_div_two hε_lb (le_rfl) hε_lt_piDiv2
    have hsin_lt_one : Real.sin ε < 1 := by
      simpa [Real.sin_pi_div_two] using hsin_lt
    exact lt_of_le_of_lt hθ.2 hsin_lt_one
  exact timeRev_factor_rpow_quarter_le_of_ge
    (θ := θ) (θMin := Real.sin (ε / 2))
    (hθMin := by
      have hε2 : 0 < ε / 2 := by linarith
      have hε2_lt_pi : ε / 2 < Real.pi := by
        have : ε / 2 < Real.pi / 2 := by nlinarith [hε_lt_piDiv2]
        exact lt_of_lt_of_le this (by nlinarith [Real.pi_pos])
      exact Real.sin_pos_of_pos_of_lt_pi hε2 hε2_lt_pi)
    hθ_lower hθ_lt_one

/-- For `0 < θ < 1`, `0 ≤ X ≤ 1`, `Cclose ≥ 0`, `q ≥ 0` and `εcloseTR ≤ Cclose X^(2q)`:
`8 max(εcloseTR, Kθ √εcloseTR) ≤ 8 (Cclose + Kθ √Cclose) X^q`, where
`Kθ = (exp(2 * (-log θ)) - 1)^(1/4)`. -/
lemma timeRev_RHS_le_of_le_closeTR
    {θ εcloseTR Cclose X q : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hX0 : 0 ≤ X) (hX1 : X ≤ 1)
    (hCclose0 : 0 ≤ Cclose)
    (hq0 : 0 ≤ q)
    (hclose : εcloseTR ≤ Cclose * X ^ (2 * q)) :
    8 * max εcloseTR
        ((Real.exp (2 * (-Real.log θ)) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt εcloseTR) ≤
      8 *
        (Cclose +
            (Real.exp (2 * (-Real.log θ)) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt Cclose) *
          X ^ q := by
  have hmax_le :=
    max_le_add_factor_mul_rpow
      (θ := θ) (εcloseTR := εcloseTR) (Cclose := Cclose) (X := X) (q := q)
      hθ0 hθ1 hX0 hX1 hCclose0 hq0 hclose
  nlinarith

/-- The bound of `timeRev_RHS_le_of_le_closeTR` with `Kθ` replaced by its upper bound on the
window `θ ∈ [sin(ε/2), sin ε]`. -/
lemma timeRev_RHS_le_of_mem_thetaWindow_of_le_closeTR
    {ε θ εcloseTR Cclose X q : ℝ}
    (hε : 0 < ε) (hε_lt_piDiv2 : ε < Real.pi / 2)
    (hθ : θ ∈ Set.Icc (Real.sin (ε / 2)) (Real.sin ε))
    (hX0 : 0 ≤ X) (hX1 : X ≤ 1)
    (hCclose0 : 0 ≤ Cclose)
    (hq0 : 0 ≤ q)
    (hclose : εcloseTR ≤ Cclose * X ^ (2 * q)) :
    8 * max εcloseTR
        ((Real.exp (2 * (-Real.log θ)) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt εcloseTR) ≤
      8 *
        (Cclose +
            (Real.exp (2 * (-Real.log (Real.sin (ε / 2)))) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt Cclose) *
          X ^ q := by
  have hθ_pos : 0 < θ := (theta_mem_timeRevWindow_pos_lt_one hε hε_lt_piDiv2 hθ).1
  have hθ_lt_one : θ < 1 := (theta_mem_timeRevWindow_pos_lt_one hε hε_lt_piDiv2 hθ).2

  have hK_le :
      (Real.exp (2 * (-Real.log θ)) - 1) ^ ((1 : ℝ) / 4) ≤
        (Real.exp (2 * (-Real.log (Real.sin (ε / 2)))) - 1) ^ ((1 : ℝ) / 4) :=
    timeRev_factor_rpow_quarter_le_of_mem_Icc (ε := ε) (θ := θ) hε hε_lt_piDiv2 hθ

  have hmain :=
    timeRev_RHS_le_of_le_closeTR
      (θ := θ) (εcloseTR := εcloseTR) (Cclose := Cclose) (X := X) (q := q)
      hθ_pos hθ_lt_one hX0 hX1 hCclose0 hq0 hclose

  -- Replace `Kθ` by its window upper bound.
  refine le_trans hmain ?_
  have hXq_nonneg : 0 ≤ X ^ q := Real.rpow_nonneg hX0 q
  have hsqrtC_nonneg : 0 ≤ Real.sqrt Cclose := Real.sqrt_nonneg _
  have hmul_le :
      (Cclose +
            (Real.exp (2 * (-Real.log θ)) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt Cclose) *
          X ^ q ≤
        (Cclose +
            (Real.exp (2 * (-Real.log (Real.sin (ε / 2)))) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt Cclose) *
          X ^ q := by
    have hcoef_le :
        Cclose + (Real.exp (2 * (-Real.log θ)) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt Cclose ≤
          Cclose +
            (Real.exp (2 * (-Real.log (Real.sin (ε / 2)))) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt Cclose := by
      have :=
        add_le_add_left (mul_le_mul_of_nonneg_right hK_le hsqrtC_nonneg) Cclose
      simpa [add_comm, add_left_comm, add_assoc] using this
    exact mul_le_mul_of_nonneg_right hcoef_le hXq_nonneg
  nlinarith

/-!
## Specialization to `q = 1/4 - ε`

Set `q := 1/4 - ε` and assume `ε < 1/4` so `q ≥ 0`.  Then a bound of the form
`εcloseTR ≤ Cclose * X^(1/2 - 2ε)` (i.e. `X^(2q)`) implies a time-reversal bound of the form
`≤ C(ε) * X^q` for `0 ≤ X ≤ 1`.
-/

/-- For `0 < ε < 1/4` (and `ε < π/2`), `θ ∈ [sin(ε/2), sin ε]`, `0 ≤ X ≤ 1` and
`εcloseTR ≤ Cclose X^(1/2 - 2ε)`:
`8 max(εcloseTR, Kθ √εcloseTR) ≤ 8 (Cclose + K √Cclose) X^(1/4 - ε)`,
with `K = (exp(2 * (-log (sin(ε/2)))) - 1)^(1/4)`. -/
lemma timeRev_RHS_le_thetaWindow_borellScale
    {ε θ εcloseTR Cclose X : ℝ}
    (hε : 0 < ε) (hε_lt_quarter : ε < (1 / 4 : ℝ)) (hε_lt_piDiv2 : ε < Real.pi / 2)
    (hθ : θ ∈ Set.Icc (Real.sin (ε / 2)) (Real.sin ε))
    (hX0 : 0 ≤ X) (hX1 : X ≤ 1)
    (hCclose0 : 0 ≤ Cclose)
    (hclose : εcloseTR ≤ Cclose * X ^ (1 / 2 - 2 * ε)) :
    8 * max εcloseTR
        ((Real.exp (2 * (-Real.log θ)) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt εcloseTR) ≤
      8 *
        (Cclose +
            (Real.exp (2 * (-Real.log (Real.sin (ε / 2)))) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt Cclose) *
          X ^ (1 / 4 - ε) := by
  have hq0 : 0 ≤ (1 / 4 - ε : ℝ) := by linarith
  -- Rewrite the hypothesis into the `X^(2*q)` form and apply the generic lemma.
  have h2q : (2⁻¹ - 2 * ε : ℝ) = 2 * (4⁻¹ - ε) := by ring
  have hclose' : εcloseTR ≤ Cclose * X ^ (2 * (1 / 4 - ε)) := by
    simpa [h2q] using hclose
  simpa using
    (timeRev_RHS_le_of_mem_thetaWindow_of_le_closeTR
      (ε := ε) (θ := θ) (εcloseTR := εcloseTR) (Cclose := Cclose) (X := X) (q := (1 / 4 - ε))
      hε hε_lt_piDiv2 hθ hX0 hX1 hCclose0 hq0 hclose')

end BorellTexUniform

end

end Gaussian.RobustBorell
