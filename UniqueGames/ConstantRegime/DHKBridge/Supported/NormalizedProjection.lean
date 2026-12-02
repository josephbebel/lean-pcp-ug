import Mathlib.Tactic

/-!
# Normalized projection route: the repaired constant gap (note §VII)

The no-subsampling additive `hAccept` route is false (see the no-go theorems in
`ProjectionNoSubNoGo.lean`).  The honest repair uses the *sampled* projection game with the
normalized decoder bound

  `V_P ≤ τP + (1 − τP) · (χ + s_List + σ_L + σ_R)`,    `τP ≤ 1/2 + γ`,

which already matches the full-atlas/list-cover surface.  This file proves the resulting scalar
constant gap `V_mix ≤ 1 − wP/4` (note §VII.1) — weaker than the false additive route's `1 − 3wP/4`,
but a genuine constant gap, sufficient for UGC after fixed-alphabet parallel repetition.
-/

namespace UniqueGames.ConstantRegime
namespace NormalizedProjectionRoute

noncomputable section

/-- The normalized projection bound plus the `τP ≤ 1/2 + γ` decoder floor and the `γ + B ≤ 1/4`
budget give `V_P ≤ 3/4`. -/
theorem projectionValue_le_three_quarter
    {VP τP B γ : ℝ} (hB0 : 0 ≤ B) (hτP0 : 0 ≤ τP)
    (hVP : VP ≤ τP + (1 - τP) * B) (hτgap : τP ≤ 1 / 2 + γ)
    (hbudget : γ + B ≤ 1 / 4) :
    VP ≤ 3 / 4 := by
  have h1 : (1 - τP) * B ≤ B := by nlinarith
  linarith

/-- With `V_L, V_R ≤ 1` and `V_P ≤ 3/4`, the balanced mixed value is at most `1 − wP/4`. -/
theorem mixedValue_le_of_projection_three_quarter
    {VL VR VP wP : ℝ}
    (hVL1 : VL ≤ 1) (hVR1 : VR ≤ 1) (hVP : VP ≤ 3 / 4)
    (hwP0 : 0 ≤ wP) (hwP1 : wP ≤ 1) :
    (1 - wP) / 2 * VL + (1 - wP) / 2 * VR + wP * VP ≤ 1 - wP / 4 := by
  have hwhalf : (0 : ℝ) ≤ (1 - wP) / 2 := by linarith
  have t1 : (0 : ℝ) ≤ (1 - wP) / 2 * (1 - VL) := mul_nonneg hwhalf (by linarith)
  have t2 : (0 : ℝ) ≤ (1 - wP) / 2 * (1 - VR) := mul_nonneg hwhalf (by linarith)
  have t3 : (0 : ℝ) ≤ wP * (3 / 4 - VP) := mul_nonneg hwP0 (by linarith)
  nlinarith [t1, t2, t3]

/--
**Theorem VII.1 — the repaired normalized projection route gives a constant gap.**

Under the normalized projection bound `V_P ≤ τP + (1 − τP)·B` with `B = χ + s_List + σ_L + σ_R ≥ 0`,
the decoder floor `τP ≤ 1/2 + γ`, and the budget `γ + B ≤ 1/4`, the balanced mixed value
(`wL = wR = (1−wP)/2`) is at most `1 − wP/4`. -/
theorem mixedValue_le_constantGap_normalized
    {VL VR VP τP χ sList σL σR γ wP : ℝ}
    (hχ : 0 ≤ χ) (hs : 0 ≤ sList) (hσL : 0 ≤ σL) (hσR : 0 ≤ σR)
    (hτP0 : 0 ≤ τP)
    (hVP : VP ≤ τP + (1 - τP) * (χ + sList + σL + σR))
    (hτgap : τP ≤ 1 / 2 + γ)
    (hbudget : γ + (χ + sList + σL + σR) ≤ 1 / 4)
    (hVL1 : VL ≤ 1) (hVR1 : VR ≤ 1)
    (hwP0 : 0 ≤ wP) (hwP1 : wP ≤ 1) :
    (1 - wP) / 2 * VL + (1 - wP) / 2 * VR + wP * VP ≤ 1 - wP / 4 := by
  have hB0 : 0 ≤ χ + sList + σL + σR := by positivity
  have hVP34 : VP ≤ 3 / 4 :=
    projectionValue_le_three_quarter hB0 hτP0 hVP hτgap hbudget
  exact mixedValue_le_of_projection_three_quarter hVL1 hVR1 hVP34 hwP0 hwP1

/-- The repaired base soundness `1 − wP/4` is strictly below `1` when `wP > 0`. -/
theorem normalized_s0_lt_one {wP : ℝ} (hwP : 0 < wP) : 1 - wP / 4 < 1 := by
  linarith

/-! ### General `τ < 1` scalar route

The `3/4` lemmas above bake in `τ ≤ 1/2`.  For a general local-decoder threshold `τ < 1` (e.g.
`τ = 61/64` from the list route), the same normalized bound `V_P ≤ τ + (1 − τ)·B` with `B ≤ 1/4`
gives the `τ`-parameterized projection bound `V_P ≤ 1 − (3/4)(1 − τ)` and the constant mixed gap
`V_mix ≤ 1 − wP·(3/4)(1 − τ)`. -/

/-- `V_P ≤ τ + (1 − τ)·B` with `B ≤ 1/4` and `τ ≤ 1` gives `V_P ≤ 1 − (3/4)(1 − τ)`. -/
theorem projectionValue_le_oneMinus_threeQuarter_tau
    {VP τ B : ℝ} (hB14 : B ≤ 1 / 4) (hτ1 : τ ≤ 1)
    (hVP : VP ≤ τ + (1 - τ) * B) :
    VP ≤ 1 - 3 / 4 * (1 - τ) := by
  have h1 : (1 - τ) * B ≤ (1 - τ) * (1 / 4) :=
    mul_le_mul_of_nonneg_left hB14 (by linarith)
  nlinarith [hVP, h1]

/-- With `V_L, V_R ≤ 1` and `V_P ≤ 1 − (3/4)(1 − τ)`, the balanced mixed value is at most
`1 − wP·(3/4)(1 − τ)`. -/
theorem mixedValue_le_of_projection_oneMinus_tau
    {VL VR VP τ wP : ℝ}
    (hVL1 : VL ≤ 1) (hVR1 : VR ≤ 1) (hVP : VP ≤ 1 - 3 / 4 * (1 - τ))
    (hwP0 : 0 ≤ wP) (hwP1 : wP ≤ 1) :
    (1 - wP) / 2 * VL + (1 - wP) / 2 * VR + wP * VP ≤ 1 - wP * (3 / 4) * (1 - τ) := by
  have hwhalf : (0 : ℝ) ≤ (1 - wP) / 2 := by linarith
  have t1 : (0 : ℝ) ≤ (1 - wP) / 2 * (1 - VL) := mul_nonneg hwhalf (by linarith)
  have t2 : (0 : ℝ) ≤ (1 - wP) / 2 * (1 - VR) := mul_nonneg hwhalf (by linarith)
  have t3 : (0 : ℝ) ≤ wP * ((1 - 3 / 4 * (1 - τ)) - VP) := mul_nonneg hwP0 (by linarith)
  nlinarith [t1, t2, t3]

/--
**General `τ < 1` constant-gap mixed value.**  From the normalized projection bound
`V_P ≤ τ + (1 − τ)·B`, `0 ≤ B ≤ 1/4`, `τ ≤ 1`, and `V_L, V_R ≤ 1`, the balanced mixed value
(`wL = wR = (1−wP)/2`) is at most `1 − wP·(3/4)(1 − τ)`.  At `τ = 61/64` this is `1 − wP·9/256`. -/
theorem mixedValue_le_constantGap_of_tau_lt_one
    {VL VR VP τ B wP : ℝ}
    (hB14 : B ≤ 1 / 4) (hτ1 : τ ≤ 1)
    (hVP : VP ≤ τ + (1 - τ) * B)
    (hVL1 : VL ≤ 1) (hVR1 : VR ≤ 1) (hwP0 : 0 ≤ wP) (hwP1 : wP ≤ 1) :
    (1 - wP) / 2 * VL + (1 - wP) / 2 * VR + wP * VP ≤ 1 - wP * (3 / 4) * (1 - τ) :=
  mixedValue_le_of_projection_oneMinus_tau hVL1 hVR1
    (projectionValue_le_oneMinus_threeQuarter_tau hB14 hτ1 hVP) hwP0 hwP1

/-- The general base soundness `1 − wP·(3/4)(1 − τ)` is strictly below `1` when `wP > 0` and
`τ < 1`. -/
theorem general_s0_lt_one {wP τ : ℝ} (hwP : 0 < wP) (hτ : τ < 1) :
    1 - wP * (3 / 4) * (1 - τ) < 1 := by
  have : 0 < wP * (3 / 4) * (1 - τ) := by positivity
  linarith

end

end NormalizedProjectionRoute
end UniqueGames.ConstantRegime
