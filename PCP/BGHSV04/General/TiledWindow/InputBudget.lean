import PCP.BGHSV04.General.Window.Threshold

/-!
# The tiling parameter for the input term of the tiled verifier

`PCP.BGHSV04.General.Tiled.Claim85Arm` proves the case split of Claim 8.5 (Ben-Sasson, Goldreich,
Harsha, Sudan and Vadhan, *Robust PCPs of Proximity, Shorter PCPs and Applications to Coding*) for
the tiling of fixed width `generalWindowInputWidth C η = ⌈6C/η⌉`, with the conclusion of the input
case weakened from `τ` to `τ - η/6`, where `η` is a free parameter. This file determines which `η`
the robustness threshold can afford: no `η` proportional to `γ` alone works, and `η = γ·δ/2` does.

`bundledPhysicalGeneralWindowWeightedRobustThreshold` uses the lower bound of the input case at
`τ = inputFarDelta - samplingDelta/324` with `inputFarDelta = δ`, and the construction runs at
`δ ≤ γ/(4c)` for the universal constant `c` (`hδγ`). So `δ` is smaller than `γ` by an unbounded
factor, and an additive loss of `γ/24`, which the width `⌈6C/(γ/4)⌉` would cost, makes `τ`
negative: `tiledInputArm_absoluteLoss_fails` shows that the resulting bound is strictly below
`(1 - γ/3)²·δ`.

At `η = γ·δ/2` the loss is `η/6 = γ·δ/12`. Together with `samplingDelta/324 ≤ γ·δ/648` (from
`samplingDelta ≤ γ·δ/2`), `tiledInputArm_ge_expectedRobustness_half` shows that the input term is
still at least `(1 - γ/3)²·δ`, under the same share hypothesis `1 - γ/6` as
`baseInputArm_ge_expectedRobustness_half`. The cost is in queries only: the width becomes
`⌈12·C/(γ·δ)⌉` instead of `⌈24·C/γ⌉`, a further factor `⌈1/δ⌉`, which is a fixed extra power of
the base `m + log₂ n + ⌈1/γ⌉ + ⌈1/δ⌉ + 2` of the Main Construct's query bound.
-/

namespace PCP.BGHSV04
section

noncomputable section

/-- The tiling parameter `η = γ·δ/2`. The Claim-8.5 tiling loss is `η/6`, so this choice makes it
`γ·δ/12`, proportional to the input term's `τ ≈ δ` rather than to `γ`. -/
def generalWindowTilingEta (γ δ : ℝ) : ℝ := γ * δ / 2

theorem generalWindowTilingEta_pos {γ δ : ℝ} (hγ0 : 0 < γ) (hδ0 : 0 < δ) :
    0 < generalWindowTilingEta γ δ := by
  unfold generalWindowTilingEta; positivity

/-- `γ·δ/2 < 1/2` for `0 < γ < 1/2` and `δ ≤ 1`, so `η` is an
admissible Claim-8.5 tiling parameter. -/
theorem generalWindowTilingEta_lt_half {γ δ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2)
    (hδ1 : δ ≤ 1) : generalWindowTilingEta γ δ < 1 / 2 := by
  unfold generalWindowTilingEta; nlinarith

/-! ### A loss proportional to `γ` is too large -/

/-- If `δ ≤ γ/24`, then for every share `share ≥ 0` and `0 ≤ samplingDelta ≤ 1`,
`share·(δ - samplingDelta/324 - γ/24)·(1 - samplingDelta/2) < (1 - γ/3)²·δ`.

At the width `⌈6C/(γ/4)⌉` the tiling costs `γ/24`, an additive loss that does not scale with `δ`.
Since the construction runs at `δ ≤ γ/(4c)`, in particular at `δ ≤ γ/24` for `c ≥ 6`, the factor
`τ - γ/24` is nonpositive and the input term falls below the expected robustness whatever the
share. So the width must depend on `δ`. -/
theorem tiledInputArm_absoluteLoss_fails {share δ γ samplingDelta : ℝ}
    (hγ1 : γ < 1 / 2) (hδ0 : 0 < δ)
    (hshare : 0 ≤ share) (hsd0 : 0 ≤ samplingDelta) (hsd : samplingDelta ≤ 1)
    (hδγ : δ ≤ γ / 24) :
    share * (δ - samplingDelta / 324 - γ / 24) * (1 - samplingDelta / 2) <
      (1 - γ / 3) ^ 2 * δ := by
  have hmid : δ - samplingDelta / 324 - γ / 24 ≤ 0 := by linarith
  have htail : (0 : ℝ) ≤ 1 - samplingDelta / 2 := by linarith
  have hleft : share * (δ - samplingDelta / 324 - γ / 24) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hshare hmid
  have hprod : share * (δ - samplingDelta / 324 - γ / 24) * (1 - samplingDelta / 2) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hleft htail
  have hpos : 0 < (1 - γ / 3) ^ 2 * δ := by
    have : (0 : ℝ) < 1 - γ / 3 := by linarith
    positivity
  linarith

/-! ### The loss at `η = γ·δ/2` is absorbed -/

/-- `(1 - γ/3)²·δ ≤ (1 - γ/6)·(δ - γδ/648 - γδ/12)·(1 - γδ/4)` for `0 < γ < 1/2` and
`0 < δ ≤ 1`. -/
theorem tiledInputArm_core {γ δ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) :
    (1 - γ / 3) ^ 2 * δ ≤ (1 - γ / 6) * (δ - γ * δ / 648 - γ * δ / 12) * (1 - γ * δ / 4) := by
  nlinarith [sq_nonneg γ, sq_nonneg (γ * δ), mul_pos hγ0 hδ0,
    mul_nonneg (mul_nonneg hγ0.le hγ0.le) hδ0.le,
    mul_nonneg (mul_nonneg (mul_nonneg hγ0.le hγ0.le) hδ0.le) hδ0.le,
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hγ0.le hγ0.le) hγ0.le) hδ0.le) hδ0.le,
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hγ0.le hγ0.le) hγ0.le) hδ0.le)
      (mul_nonneg hδ0.le hδ0.le)]

/-- `0 < δ - γδ/648 - γδ/12` for `γ < 1/2` and `δ > 0`. -/
theorem tiledInputArm_middle_pos {γ δ : ℝ} (hγ1 : γ < 1 / 2) (hδ0 : 0 < δ) :
    0 < δ - γ * δ / 648 - γ * δ / 12 := by
  nlinarith

/-- If `η ≤ generalWindowTilingEta γ δ = γ·δ/2`, `0 < samplingDelta ≤ γδ/2` and
`1 - γ/6 ≤ share`, then `(1 - γ/3)²·δ ≤ share·(δ - samplingDelta/324 - η/6)·(1 - samplingDelta/2)`.

This is the tiled analogue of `baseInputArm_ge_expectedRobustness_half`, with the same share
hypothesis and the additional tiling loss `η/6`. -/
theorem tiledInputArm_ge_expectedRobustness_half {share δ samplingDelta γ η : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hshare : 1 - γ / 6 ≤ share)
    (hsampling0 : 0 < samplingDelta) (hsampling : samplingDelta ≤ γ * δ / 2)
    (hη : η ≤ generalWindowTilingEta γ δ) :
    (1 - γ / 3) ^ 2 * δ ≤
      share * (δ - samplingDelta / 324 - η / 6) * (1 - samplingDelta / 2) := by
  have hshare0 : (0 : ℝ) < 1 - γ / 6 := by linarith
  have hηbound : η / 6 ≤ γ * δ / 12 := by
    unfold generalWindowTilingEta at hη; linarith
  have hsdbound : samplingDelta / 324 ≤ γ * δ / 648 := by linarith
  have hmid : δ - γ * δ / 648 - γ * δ / 12 ≤ δ - samplingDelta / 324 - η / 6 := by linarith
  have hmidpos : 0 < δ - γ * δ / 648 - γ * δ / 12 := tiledInputArm_middle_pos hγ1 hδ0
  have htail : 1 - γ * δ / 4 ≤ 1 - samplingDelta / 2 := by linarith
  have htailpos : (0 : ℝ) < 1 - γ * δ / 4 := by nlinarith
  have hstep : (1 - γ / 6) * (δ - γ * δ / 648 - γ * δ / 12) ≤
      share * (δ - samplingDelta / 324 - η / 6) :=
    mul_le_mul hshare hmid hmidpos.le (by linarith)
  have hfull : (1 - γ / 6) * (δ - γ * δ / 648 - γ * δ / 12) * (1 - γ * δ / 4) ≤
      share * (δ - samplingDelta / 324 - η / 6) * (1 - samplingDelta / 2) :=
    mul_le_mul hstep htail htailpos.le (by nlinarith)
  exact le_trans (tiledInputArm_core hγ0 hγ1 hδ0 hδ1) hfull

end

end
end PCP.BGHSV04
