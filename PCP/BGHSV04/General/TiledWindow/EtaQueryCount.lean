import PCP.BGHSV04.General.TiledWindow.QueryCount
import PCP.BGHSV04.General.TiledWindow.InputBudget

/-!
# The tiled query count at the tiling parameter `η = γδ/2`

`PCP.BGHSV04.General.TiledWindow.QueryCount` bounds the query count of the tiled general-`m`
verifier (Main Construct, Theorem 3.1 of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan, *Robust
PCPs of Proximity, Shorter PCPs and Applications to Coding*) at the §8.3 width
`generalWindowInputWidth C γ`, where the Claim-8.5 tiling loss is `γ/6`.
`PCP.BGHSV04.General.TiledWindow.InputBudget` shows that this loss is too large: the construction
runs at `δ ≤ γ/(4c)`, so an additive loss proportional to `γ` makes the input term `τ ≈ δ`
negative (`tiledInputArm_absoluteLoss_fails`). The width that works is the one at
`η = generalWindowTilingEta γ δ = γ·δ/2`, i.e. `⌈12·C/(γ·δ)⌉`.

That costs a factor `2/δ` more queries. This file shows that the exponent in Theorem 3.1's query
bound is still fixed: `⌈1/η⌉ = ⌈2/(γ·δ)⌉` costs three powers of the base
`m + log₂ n + ⌈1/γ⌉ + ⌈1/δ⌉ + 2` instead of one, so `tiledQueryConstant_le_pow_tilingEta` gives
`base ^ (24 + k)` where `tiledQueryConstant_le_pow` gives `base ^ (22 + k)`, with no `m` in either.
-/

namespace PCP.BGHSV04
section

noncomputable section

/-- `2·base² ≤ base³` at `2 ≤ base`. -/
theorem two_mul_sq_le_cube {base : ℕ} (hbase : 2 ≤ base) : 2 * base ^ 2 ≤ base ^ 3 := by
  have h : base ^ 3 = base * base ^ 2 := by ring
  have := Nat.mul_le_mul_right (base ^ 2) hbase
  omega

/-- `⌈1/η⌉ ≤ base³` for `η = generalWindowTilingEta γ δ`, if `⌈1/γ⌉, ⌈1/δ⌉ ≤ base`. -/
theorem tilingEta_ceil_le {base : ℕ} {γ δ : ℝ} (hbase : 2 ≤ base) (hγ0 : 0 < γ) (hδ0 : 0 < δ)
    (hγ : ⌈1 / γ⌉₊ ≤ base) (hδ : ⌈1 / δ⌉₊ ≤ base) :
    ⌈1 / generalWindowTilingEta γ δ⌉₊ ≤ base ^ 3 := by
  have hγc : 1 / γ ≤ (⌈1 / γ⌉₊ : ℝ) := Nat.le_ceil _
  have hδc : 1 / δ ≤ (⌈1 / δ⌉₊ : ℝ) := Nat.le_ceil _
  have hγb : 1 / γ ≤ (base : ℝ) := le_trans hγc (by exact_mod_cast hγ)
  have hδb : 1 / δ ≤ (base : ℝ) := le_trans hδc (by exact_mod_cast hδ)
  have hsplit : 1 / generalWindowTilingEta γ δ = 2 * ((1 / γ) * (1 / δ)) := by
    unfold generalWindowTilingEta
    field_simp
  have hprod : 1 / generalWindowTilingEta γ δ ≤ ((2 * base ^ 2 : ℕ) : ℝ) := by
    rw [hsplit]
    push_cast
    nlinarith [one_div_pos.mpr hγ0, one_div_pos.mpr hδ0]
  exact le_trans (Nat.ceil_le.mpr hprod) (two_mul_sq_le_cube hbase)

/-- `8 + 48⌈1/η⌉ ≤ base⁴` for `η = generalWindowTilingEta γ δ`,
if `⌈1/γ⌉, ⌈1/δ⌉ ≤ base` and `56 ≤ base`. -/
theorem tilingEta_head_le {base : ℕ} {γ δ : ℝ} (hbase : 56 ≤ base) (hγ0 : 0 < γ) (hδ0 : 0 < δ)
    (hγ : ⌈1 / γ⌉₊ ≤ base) (hδ : ⌈1 / δ⌉₊ ≤ base) :
    8 + 48 * ⌈1 / generalWindowTilingEta γ δ⌉₊ ≤ base ^ 4 := by
  have hcube := tilingEta_ceil_le (base := base) (by omega) hγ0 hδ0 hγ hδ
  have h1 : 48 * ⌈1 / generalWindowTilingEta γ δ⌉₊ ≤ 48 * base ^ 3 :=
    Nat.mul_le_mul_left _ hcube
  have h2 : 56 * base ^ 3 ≤ base * base ^ 3 := Nat.mul_le_mul_right _ hbase
  have h3 : base ^ 4 = base * base ^ 3 := by ring
  have h4 : 1 ≤ base ^ 3 := Nat.one_le_pow _ _ (by omega)
  omega

/-- **The query-count constant at `η = γδ/2` is a fixed power of the base.** If `56 ≤ base`,
`⌈1/γ⌉, ⌈1/δ⌉ ≤ base`, `2^{fieldExp} ≤ base^{20}` and `width ≤ base^k`, then
`(8 + 48⌈1/η⌉)·2^{fieldExp}·width ≤ base^{24 + k}`.

This is `tiledQueryConstant_le_pow` at `η = generalWindowTilingEta γ δ`: the exponent grows from
`22 + k` to `24 + k` and does not involve `m`. In the untiled construction the repetition count
`rep = Θ(2^{fieldExp·m})` contributes `Θ(m)` factors. -/
theorem tiledQueryConstant_le_pow_tilingEta {base fieldExp width k : ℕ} {γ δ : ℝ}
    (hbase : 56 ≤ base) (hγ0 : 0 < γ) (hδ0 : 0 < δ)
    (hγ : ⌈1 / γ⌉₊ ≤ base) (hδ : ⌈1 / δ⌉₊ ≤ base)
    (hfe : 2 ^ fieldExp ≤ base ^ 20) (hwidth : width ≤ base ^ k) :
    (8 + 48 * ⌈1 / generalWindowTilingEta γ δ⌉₊) * 2 ^ fieldExp * width ≤ base ^ (24 + k) := by
  calc (8 + 48 * ⌈1 / generalWindowTilingEta γ δ⌉₊) * 2 ^ fieldExp * width
      ≤ base ^ 4 * base ^ 20 * base ^ k :=
        Nat.mul_le_mul (Nat.mul_le_mul (tilingEta_head_le hbase hγ0 hδ0 hγ hδ) hfe) hwidth
    _ = base ^ (24 + k) := by rw [← pow_add, ← pow_add]

/-- At `η = γδ/2`, if `(8 + 48⌈1/η⌉)·2^{fieldExp}·width ≤ C`, the tiled query count satisfies
`generalWindowTiledPackagedQueryCount m n fieldExp width η ^ m < C^m·2^m·5(3n + 19)`. -/
theorem generalWindowTiledPackagedQueryCount_pow_lt_of_le_tilingEta
    {m n fieldExp width C : ℕ} {γ δ : ℝ}
    (hm : 0 < m) (hw : 0 < width)
    (hC : (8 + 48 * ⌈1 / generalWindowTilingEta γ δ⌉₊) * 2 ^ fieldExp * width ≤ C) :
    generalWindowTiledPackagedQueryCount m n fieldExp width (generalWindowTilingEta γ δ) ^ m <
      C ^ m * (2 ^ m * (5 * (3 * n + 19))) :=
  generalWindowTiledPackagedQueryCount_pow_lt_of_le hm hw hC

end

end
end PCP.BGHSV04
