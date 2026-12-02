import PCP.BGHSV04.General.TiledDummyFree.Density
import PCP.BGHSV04.General.Parameters.EnlargedSize
import PCP.BGHSV04.General.Window.BundleWidth
import PCP.BGHSV04.General.Window.QueryClause

/-!
# The field for the tiled dummy-free verifier

`PCP.BGHSV04.General.TiledDummyFree.Density` shows that the input-density condition of the tiled
dummy-free threshold is a condition on `fieldExp · m`, that it holds once
`fieldExp·m ≥ baseTiledDensityExponent ε γ`, and that it fails at any field exponent independent
of `γ` once `γ` is small enough (`baseTiledDensity_forces_fieldExp`). So the verifier cannot use
`blockWindowMainConstructField m n ε`, the field of the repeated-input verifier.

It uses `blockExpField m n e` instead, for which the numeric lemmas are stated at an arbitrary
exponent `e` (`PCP.BGHSV04.General.Parameters.FieldAtExponent`,
`PCP.BGHSV04.General.Parameters.SamplingCondition`,
`PCP.BGHSV04.General.Parameters.AlphaAtExponent`), at the exponent

`baseTiledFieldExponent m ε γ = blockWindowFieldExponent m ε + (baseTiledDensityExponent ε γ / m + 1)`.

This file proves that this exponent satisfies the density condition
(`baseTiledDensityExponent_le_mul`, since `m · (X/m + 1) > X`), that the field-size hypothesis
`hFsize` holds at every exponent `e ≥ blockWindowFieldExponent m ε` (`blockExpField_hFsize`), and
that `2^{baseTiledFieldExponent m ε γ}` is bounded by a power of the query base
`generalMainConstructQueryBase m n γ δ = m + log₂ n + ⌈1/γ⌉ + ⌈1/δ⌉ + 2` whose exponent does not
depend on `m` or `n` (`pow_baseTiledFieldExponent_le_pow_base`). Dividing by `m` keeps the
`γ`-dependent part of the exponent small; it matters because quantities such as Claim 8.5's size
constant `blockExpSizeConstant m e` contain `2^{e·(m-1)}`.
-/

namespace PCP.BGHSV04
section

open PCP.BGHSV04.TwoIndex.StraightLineBridge

noncomputable section

/-! ### 1. The exponent -/

/-- The extra field exponent required by the density condition, `⌈baseTiledDensityExponent ε γ / m⌉`
up to one, written as `X / m + 1` so that `m · extra > X` needs no ceiling lemma. -/
def baseTiledExtraExponent (m : ℕ) (ε γ : ℝ) : ℕ := baseTiledDensityExponent ε γ / m + 1

/-- **The field exponent of the tiled dummy-free verifier**: `blockWindowFieldExponent m ε`
plus the `γ`-dependent extra exponent `baseTiledExtraExponent m ε γ`. -/
def baseTiledFieldExponent (m : ℕ) (ε γ : ℝ) : ℕ :=
  blockWindowFieldExponent m ε + baseTiledExtraExponent m ε γ

theorem baseTiledExtraExponent_pos (m : ℕ) (ε γ : ℝ) : 0 < baseTiledExtraExponent m ε γ :=
  Nat.succ_pos _

theorem baseTiledFieldExponent_pos (m : ℕ) (ε γ : ℝ) : 0 < baseTiledFieldExponent m ε γ := by
  have := baseTiledExtraExponent_pos m ε γ
  unfold baseTiledFieldExponent
  omega

theorem blockWindowFieldExponent_le_baseTiledFieldExponent (m : ℕ) (ε γ : ℝ) :
    blockWindowFieldExponent m ε ≤ baseTiledFieldExponent m ε γ := by
  unfold baseTiledFieldExponent
  omega

/-- **The field exponent satisfies the density condition**:
`baseTiledDensityExponent ε γ ≤ baseTiledFieldExponent m ε γ · m` for `0 < m`. -/
theorem baseTiledDensityExponent_le_mul {m : ℕ} (hm : 0 < m) (ε γ : ℝ) :
    baseTiledDensityExponent ε γ ≤ baseTiledFieldExponent m ε γ * m := by
  have hdiv : baseTiledDensityExponent ε γ < (baseTiledDensityExponent ε γ / m + 1) * m :=
    (Nat.div_lt_iff_lt_mul hm).1 (Nat.lt_succ_self _)
  have hle : (baseTiledDensityExponent ε γ / m + 1) * m ≤ baseTiledFieldExponent m ε γ * m := by
    refine Nat.mul_le_mul_right m ?_
    unfold baseTiledFieldExponent baseTiledExtraExponent
    omega
  omega

/-! ### 2. `hFsize` at an arbitrary large enough exponent -/

/-- **`hFsize` over `blockExpField m n e` for every `e ≥ blockWindowFieldExponent m ε`.**  The
form of `blockWindowMainConstructField_hFsize` at an arbitrary exponent: enlarging the field only
makes the field-size hypothesis easier. -/
theorem blockExpField_hFsize {m n e : ℕ} (hm : 0 < m) {ε : ℝ} (hε0 : 0 < ε) (he : 0 < e)
    (hle : blockWindowFieldExponent m ε ≤ e) :
    ((generalWindowRootNumerator m (blockHeight m n) : ℕ) : ℝ) ≤
      ε * (Fintype.card (blockExpField m n e) : ℝ) := by
  have hcard : (Fintype.card (blockExpField m n e) : ℝ) =
      ((2 ^ e : ℕ) : ℝ) * (2 : ℝ) ^ blockHeight m n := by
    rw [blockExpField_card he, pow_add]
    push_cast
    ring
  have hnum : ((generalWindowRootNumerator m (blockHeight m n) : ℕ) : ℝ) =
      (118 * (m : ℝ) * ((m : ℝ) + 1) + 1) * (2 : ℝ) ^ blockHeight m n := by
    unfold generalWindowRootNumerator
    push_cast
    ring
  have hmono : ((2 ^ blockWindowFieldExponent m ε : ℕ) : ℝ) ≤ ((2 ^ e : ℕ) : ℝ) := by
    have : (2 : ℕ) ^ blockWindowFieldExponent m ε ≤ 2 ^ e :=
      Nat.pow_le_pow_right (by norm_num) hle
    exact_mod_cast this
  have hcoeff := generalWindowRootNumerator_coeff_le_pow hm hε0
  have hstep : (118 * (m : ℝ) * ((m : ℝ) + 1) + 1) ≤ ε * ((2 ^ e : ℕ) : ℝ) := by
    have := mul_le_mul_of_nonneg_left hmono hε0.le
    linarith
  have hP0 : (0 : ℝ) < (2 : ℝ) ^ blockHeight m n := by positivity
  rw [hnum, hcard]
  calc (118 * (m : ℝ) * ((m : ℝ) + 1) + 1) * (2 : ℝ) ^ blockHeight m n
      ≤ (ε * ((2 ^ e : ℕ) : ℝ)) * (2 : ℝ) ^ blockHeight m n :=
        mul_le_mul_of_nonneg_right hstep hP0.le
    _ = ε * (((2 ^ e : ℕ) : ℝ) * (2 : ℝ) ^ blockHeight m n) := by ring

/-! ### 3. The enlarged exponent is bounded by a fixed power of the query base -/

/-- `2^{⌈log₂ k⌉} ≤ 2·k` for `1 ≤ k`. -/
theorem two_pow_clog_le_two_mul {k : ℕ} (hk : 1 ≤ k) : 2 ^ Nat.clog 2 k ≤ 2 * k := by
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · have hk1 : k = 1 := by omega
    subst hk1
    simp
  · have h := Nat.pow_pred_clog_lt_self 2 (by omega : 1 < k)
    simp only [Nat.pred_eq_sub_one] at h
    have hpos : 0 < Nat.clog 2 k := Nat.clog_pos (by norm_num) hk2
    have hsplit : (2 : ℕ) ^ Nat.clog 2 k = 2 * 2 ^ (Nat.clog 2 k - 1) := by
      conv_lhs => rw [show Nat.clog 2 k = (Nat.clog 2 k - 1) + 1 by omega]
      rw [pow_succ]
      ring
    omega

/-- `2^{baseTiledExtraExponent m ε γ} ≤ 4^{baseTiledDensityBits ε + 1} · base`, where
`base = generalMainConstructQueryBase m n γ δ`: the `γ`-dependent part costs one power of the
base. -/
theorem two_pow_extraExponent_le (m n : ℕ) {ε γ : ℝ} (hγ0 : 0 < γ) (δ : ℝ) :
    2 ^ baseTiledExtraExponent m ε γ ≤
      4 ^ (baseTiledDensityBits ε + 1) * generalMainConstructQueryBase m n γ δ := by
  have hdiv : baseTiledDensityExponent ε γ / m ≤ baseTiledDensityExponent ε γ :=
    Nat.div_le_self _ _
  have hstep : 2 ^ baseTiledExtraExponent m ε γ ≤
      2 ^ (baseTiledDensityExponent ε γ + 1) := by
    refine Nat.pow_le_pow_right (by norm_num) ?_
    unfold baseTiledExtraExponent
    omega
  have hsplit : (2 : ℕ) ^ (baseTiledDensityExponent ε γ + 1) =
      2 ^ (baseTiledDensityBits ε + 1) * 2 ^ Nat.clog 2 ⌈1 / γ⌉₊ := by
    rw [← pow_add]
    congr 1
    unfold baseTiledDensityExponent
    omega
  have hγ1 : 1 ≤ ⌈1 / γ⌉₊ := Nat.one_le_ceil_iff.2 (by positivity)
  have hclog : 2 ^ Nat.clog 2 ⌈1 / γ⌉₊ ≤ 2 * ⌈1 / γ⌉₊ := two_pow_clog_le_two_mul hγ1
  have hbase : 2 * ⌈1 / γ⌉₊ ≤ 2 * generalMainConstructQueryBase m n γ δ :=
    Nat.mul_le_mul_left 2 (ceil_inv_le_generalMainConstructQueryBase m n γ δ)
  have hconst : 2 * 2 ^ (baseTiledDensityBits ε + 1) ≤ 4 ^ (baseTiledDensityBits ε + 1) := by
    have h4 : (2 : ℕ) ^ (baseTiledDensityBits ε + 1) * 2 ^ (baseTiledDensityBits ε + 1) =
        4 ^ (baseTiledDensityBits ε + 1) := by
      rw [← Nat.mul_pow]
    have h2 : (2 : ℕ) ≤ 2 ^ (baseTiledDensityBits ε + 1) := by
      calc (2 : ℕ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (baseTiledDensityBits ε + 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
    calc 2 * 2 ^ (baseTiledDensityBits ε + 1)
        ≤ 2 ^ (baseTiledDensityBits ε + 1) * 2 ^ (baseTiledDensityBits ε + 1) :=
          Nat.mul_le_mul_right _ h2
      _ = 4 ^ (baseTiledDensityBits ε + 1) := h4
  calc 2 ^ baseTiledExtraExponent m ε γ ≤ 2 ^ (baseTiledDensityExponent ε γ + 1) := hstep
    _ = 2 ^ (baseTiledDensityBits ε + 1) * 2 ^ Nat.clog 2 ⌈1 / γ⌉₊ := hsplit
    _ ≤ 2 ^ (baseTiledDensityBits ε + 1) * (2 * generalMainConstructQueryBase m n γ δ) :=
        Nat.mul_le_mul_left _ (le_trans hclog hbase)
    _ = (2 * 2 ^ (baseTiledDensityBits ε + 1)) * generalMainConstructQueryBase m n γ δ := by ring
    _ ≤ 4 ^ (baseTiledDensityBits ε + 1) * generalMainConstructQueryBase m n γ δ :=
        Nat.mul_le_mul_right _ hconst

/-- **`2^{baseTiledFieldExponent m ε γ}` is bounded by a fixed power of the query base.**  For
`m ≥ 2`, `k ≥ 1` with `⌈1/ε⌉ + 2 ≤ 4^k`,
`2^{baseTiledFieldExponent m ε γ} ≤ base^{20·(k+1) + (baseTiledDensityBits ε + 1) + 1}`, where
`base = generalMainConstructQueryBase m n γ δ`. The exponent depends only on `k` and `ε`, not on
`m` or `n`. -/
theorem pow_baseTiledFieldExponent_le_pow_base {m k : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k) (n : ℕ)
    {ε : ℝ} (hε0 : 0 < ε) {γ : ℝ} (hγ0 : 0 < γ) (δ : ℝ) (hA : ⌈1 / ε⌉₊ + 2 ≤ 4 ^ k) :
    2 ^ baseTiledFieldExponent m ε γ ≤
      generalMainConstructQueryBase m n γ δ ^
        (20 * (k + 1) + ((baseTiledDensityBits ε + 1) + 1)) := by
  have hfe := pow_blockWindowFieldExponent_le_pow_base hm hk n hε0 γ δ hA
  have hex := two_pow_extraExponent_le (ε := ε) m n hγ0 δ
  have hconst : (4 : ℕ) ^ (baseTiledDensityBits ε + 1) ≤
      generalMainConstructQueryBase m n γ δ ^ (baseTiledDensityBits ε + 1) :=
    Nat.pow_le_pow_left (four_le_generalMainConstructQueryBase hm n γ δ) _
  have hex2 : 2 ^ baseTiledExtraExponent m ε γ ≤
      generalMainConstructQueryBase m n γ δ ^ ((baseTiledDensityBits ε + 1) + 1) := by
    refine le_trans hex ?_
    have hpow : generalMainConstructQueryBase m n γ δ ^ ((baseTiledDensityBits ε + 1) + 1) =
        generalMainConstructQueryBase m n γ δ ^ (baseTiledDensityBits ε + 1) *
          generalMainConstructQueryBase m n γ δ := by ring
    rw [hpow]
    exact Nat.mul_le_mul_right _ hconst
  have hsplit : (2 : ℕ) ^ baseTiledFieldExponent m ε γ =
      2 ^ blockWindowFieldExponent m ε * 2 ^ baseTiledExtraExponent m ε γ := by
    unfold baseTiledFieldExponent
    rw [← pow_add]
  rw [hsplit, pow_add]
  exact Nat.mul_le_mul hfe hex2

end

end
end PCP.BGHSV04
