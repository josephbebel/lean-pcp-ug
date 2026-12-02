import PCP.BGHSV04.MainConstruct.Selection
import PCP.BGHSV04.General.TiledDummyFree.BalancedUniform
import PCP.BGHSV04.General.TiledDummyFree.Constant

/-!
# The query count of the tiled dummy-free verifier, at a fixed exponent

The query bound displayed in Theorem 3.1 of Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan (*Robust
PCPs of Proximity*) has a fixed polynomial exponent; formally it is stated with the constant
`base ^ c`, where `base = m + log₂ n + ⌈1/γ⌉ + ⌈1/δ⌉ + 2`. The constant
`generalMainConstructQueryConstant c m n γ δ = base ^ (c·m)` used for the repeated-input verifier
has an extra `m` in the exponent, coming from the repetition count
`rep = Θ(2^{fieldExp·m}/γ)` (`PCP.BGHSV04.MainConstruct.General`, §4).

The verifier of `exists_uniformBlockPaddedGeneralBaseTiledBalancedVerifierAlphaUniformL` has no
`rep`: its slot count is the line-independent `(7|F| + h) + w`. This file proves the arithmetic
showing that its packaged query count is at most
`(8·2^{fieldExp}·(1 + 6⌈1/η⌉ + 12⌈1/(ηδ)⌉))·2^{blockHeight m n}·width`
(`generalBaseTiledCarrier_add_width_le`), that the tiling factor `1 + 6⌈1/η⌉ + 12⌈1/(ηδ)⌉` is at
most `base ^ 5` at `η = γ/8` (`tiledHead_le_pow_base`). The factor `2^{fieldExp}` is bounded by a
fixed power of `base` in `PCP.BGHSV04.General.TiledDummyFree.Field`
(`pow_baseTiledFieldExponent_le_pow_base`). The file also defines the constant

`generalMainConstructFixedQueryConstant c m n γ δ = (m + log₂ n + ⌈1/γ⌉ + ⌈1/δ⌉ + 2) ^ c`.

The statements here do not depend on the parameter selection, which uses them.
-/

namespace PCP.BGHSV04
section

open PCP.BGHSV04.TwoIndex.StraightLineBridge

noncomputable section

/-! ### 1. The fixed-exponent packaging factor -/

/-- **The fixed-exponent query constant** of Theorem 3.1,
`generalMainConstructFixedQueryConstant c m n γ δ = (m + log₂ n + ⌈1/γ⌉ + ⌈1/δ⌉ + 2) ^ c`.

Compare `generalMainConstructQueryConstant c m n γ δ = base ^ (c·m)`, whose factor `m` in the
exponent comes from the repetition count `rep` of the repeated-input verifier. -/
def generalMainConstructFixedQueryConstant (c m n : ℕ) (γ δ : ℝ) : ℕ :=
  generalMainConstructQueryBase m n γ δ ^ c

/-- The fixed-exponent constant is monotone in `c`. -/
theorem generalMainConstructFixedQueryConstant_le_of_le {c c' m : ℕ} (hm : 2 ≤ m) (hcc : c ≤ c')
    (n : ℕ) (γ δ : ℝ) :
    generalMainConstructFixedQueryConstant c m n γ δ ≤
      generalMainConstructFixedQueryConstant c' m n γ δ :=
  Nat.pow_le_pow_right (one_le_generalMainConstructQueryBase hm n γ δ) hcc

/-- `base ^ c ≤ base ^ (c·m)` for `2 ≤ m`, so a bound by `generalMainConstructFixedQueryConstant`
implies the bound by `generalMainConstructQueryConstant`. -/
theorem generalMainConstructFixedQueryConstant_le {c m : ℕ} (hm : 2 ≤ m) (n : ℕ) (γ δ : ℝ) :
    generalMainConstructFixedQueryConstant c m n γ δ ≤
      generalMainConstructQueryConstant c m n γ δ :=
  Nat.pow_le_pow_right (one_le_generalMainConstructQueryBase hm n γ δ)
    (Nat.le_mul_of_pos_right c (by omega))

/-! ### 2. The tiled dummy-free packaged query count -/

/-- **The packaged query count of the tiled dummy-free verifier**:
`(generalWindowTiledCarrier m n fieldExp + w) · width`, i.e. `((7|F| + |H|) + w) · width` over the
field with `|F| = 2^{blockHeight m n + fieldExp}`. The analogue of `generalWindowPackagedQueryCount`
with `rep·|F|` replaced by the width `w`. Unlike `generalWindowTiledPackagedQueryCount`, `w` is a
parameter rather than `generalWindowInputWidth`, because the tiled dummy-free threshold is used at
the width `generalWindowTiledWidth C slotUpper η δ`. -/
def generalBaseTiledPackagedQueryCount (m n fieldExp w width : ℕ) : ℕ :=
  (generalWindowTiledCarrier m n fieldExp + w) * width

/-- Over the field with `|F| = 2^{blockHeight m n + fieldExp}` the packaged count is
`bundledPhysicalGeneralFullQueryCountTiled w F (2^{blockHeight m n}) · width`. -/
theorem generalBaseTiledPackagedQueryCount_eq_carrier (m n fieldExp w width : ℕ)
    (F : Type) [Field F] [Fintype F] (hF : Fintype.card F = 2 ^ (blockHeight m n + fieldExp)) :
    generalBaseTiledPackagedQueryCount m n fieldExp w width =
      bundledPhysicalGeneralFullQueryCountTiled w F (2 ^ blockHeight m n) * width := by
  have hcount : bundledPhysicalGeneralQueryCount F (2 ^ blockHeight m n) =
      6 * Fintype.card F + 2 ^ blockHeight m n :=
    bundledPhysicalGeneralQueryCount_eq F _
  simp only [generalBaseTiledPackagedQueryCount, bundledPhysicalGeneralFullQueryCountTiled,
    hcount, hF, generalWindowTiledCarrier]
  ring

/-- **The packaged count is the binary query count of the balanced tiled dummy-free verifier**,
with `width = L · (bundleBits + eccBlockLength bundleBits)`, the balanced arity times the
expansion of the block error-correcting code. No `weightedQueryCount` factor
`inputRepeat + proofRepeat` occurs. -/
theorem generalBaseTiledPackagedQueryCount_eq_balancedBinary
    (m n fieldExp w L bundleBits : ℕ) (F : Type) [Field F] [Fintype F]
    (hF : Fintype.card F = 2 ^ (blockHeight m n + fieldExp)) :
    binaryQueryCount bundleBits
        (balancedQueryCount
          (bundledPhysicalGeneralFullQueryCountTiled w F
            (Fintype.card (Fin (blockHeight m n) → ZMod 2))) L) =
      generalBaseTiledPackagedQueryCount m n fieldExp w
        (L * (bundleBits + eccBlockLength bundleBits)) := by
  rw [card_binaryNameBlock,
    generalBaseTiledPackagedQueryCount_eq_carrier m n fieldExp w _ F hF]
  simp only [binaryQueryCount, balancedQueryCount]
  ring

theorem generalBaseTiledPackagedQueryCount_pos {m n fieldExp w width : ℕ} (hw : 0 < width) :
    0 < generalBaseTiledPackagedQueryCount m n fieldExp w width := by
  have h : 0 < generalWindowTiledCarrier m n fieldExp + w := by
    have := Nat.two_pow_pos (blockHeight m n)
    simp only [generalWindowTiledCarrier]
    omega
  exact Nat.mul_pos h hw

/-- Multiplying the width by `t` multiplies the packaged count by `t`; this absorbs the walk
length of Lemma 2.11. -/
theorem generalBaseTiledPackagedQueryCount_mul (m n fieldExp w width t : ℕ) :
    generalBaseTiledPackagedQueryCount m n fieldExp w (width * t) =
      t * generalBaseTiledPackagedQueryCount m n fieldExp w width := by
  simp only [generalBaseTiledPackagedQueryCount]
  ring

/-! ### 3. The `n^{1/m}` shape -/

/-- **The `n^{1/m}` query bound of Theorem 3.1 for the packaged count.**  If the packaged count
`Q` satisfies `Q ≤ C·2^{blockHeight m n}` with `C > 0` and `m > 0`, then
`Q^m < C^m·2^m·5(3n+19)`. -/
theorem generalBaseTiledPackagedQueryCount_pow_lt_of_le {m n fieldExp w width Cst : ℕ}
    (hm : 0 < m) (hCst : 0 < Cst)
    (hcap : generalBaseTiledPackagedQueryCount m n fieldExp w width ≤
      Cst * 2 ^ blockHeight m n) :
    generalBaseTiledPackagedQueryCount m n fieldExp w width ^ m <
      Cst ^ m * (2 ^ m * (5 * (3 * n + 19))) := by
  have hpos : 0 < Cst ^ m := Nat.pow_pos hCst
  have hblock : (2 ^ blockHeight m n) ^ m < 2 ^ m * (5 * (3 * n + 19)) :=
    pow_blockHeight_pow_lt hm n
  calc generalBaseTiledPackagedQueryCount m n fieldExp w width ^ m
      ≤ (Cst * 2 ^ blockHeight m n) ^ m := Nat.pow_le_pow_left hcap m
    _ = Cst ^ m * (2 ^ blockHeight m n) ^ m := by rw [Nat.mul_pow]
    _ < Cst ^ m * (2 ^ m * (5 * (3 * n + 19))) :=
        Nat.mul_lt_mul_of_le_of_lt le_rfl hblock hpos

/-! ### 4. The slot count at the tiled width -/

/-- If `slotUpper ≤ C`, the tiled slot count at width `generalWindowTiledWidth C slotUpper η δ` is
a fixed multiple of `C`: `C + w ≤ (1 + 6⌈1/η⌉ + 12⌈1/(ηδ)⌉)·C`. -/
theorem tiledCarrier_add_width_le {C slotUpper : ℕ} {η δ : ℝ} (hη0 : 0 < η) (hδ0 : 0 < δ)
    (hslot : slotUpper ≤ C) :
    C + generalWindowTiledWidth C slotUpper η δ ≤
      (1 + 6 * ⌈1 / η⌉₊ + 12 * ⌈1 / (η * δ)⌉₊) * C := by
  have hw := generalWindowTiledWidth_le_mul (C := C) (slotUpper := slotUpper) hη0 hδ0 hslot
  have hshape : (1 + 6 * ⌈1 / η⌉₊ + 12 * ⌈1 / (η * δ)⌉₊) * C =
      C + 6 * C * ⌈1 / η⌉₊ + 12 * C * ⌈1 / (η * δ)⌉₊ := by ring
  omega

/-- **The slot count against the node block.**  If `slotUpper ≤ generalWindowTiledCarrier m n
fieldExp`, then `C + w ≤ (8·2^{fieldExp}·(1 + 6⌈1/η⌉ + 12⌈1/(ηδ)⌉))·2^{blockHeight m n}`. The
factor `2^{blockHeight m n}` gives Theorem 3.1's `n^{1/m}`, and the coefficient does not involve
`m`. -/
theorem generalBaseTiledCarrier_add_width_le {m n fieldExp slotUpper : ℕ} {η δ : ℝ}
    (hη0 : 0 < η) (hδ0 : 0 < δ)
    (hslot : slotUpper ≤ generalWindowTiledCarrier m n fieldExp) :
    generalWindowTiledCarrier m n fieldExp +
        generalWindowTiledWidth (generalWindowTiledCarrier m n fieldExp) slotUpper η δ ≤
      (8 * 2 ^ fieldExp * (1 + 6 * ⌈1 / η⌉₊ + 12 * ⌈1 / (η * δ)⌉₊)) * 2 ^ blockHeight m n := by
  have hbase := tiledCarrier_add_width_le (C := generalWindowTiledCarrier m n fieldExp)
    (slotUpper := slotUpper) hη0 hδ0 hslot
  have hC := generalWindowTiledCarrier_le m n fieldExp
  have hstep : (1 + 6 * ⌈1 / η⌉₊ + 12 * ⌈1 / (η * δ)⌉₊) * generalWindowTiledCarrier m n fieldExp ≤
      (1 + 6 * ⌈1 / η⌉₊ + 12 * ⌈1 / (η * δ)⌉₊) * (8 * 2 ^ fieldExp * 2 ^ blockHeight m n) :=
    Nat.mul_le_mul_left _ hC
  have hrw : (1 + 6 * ⌈1 / η⌉₊ + 12 * ⌈1 / (η * δ)⌉₊) * (8 * 2 ^ fieldExp * 2 ^ blockHeight m n) =
      (8 * 2 ^ fieldExp * (1 + 6 * ⌈1 / η⌉₊ + 12 * ⌈1 / (η * δ)⌉₊)) * 2 ^ blockHeight m n := by
    ring
  omega

/-! ### 5. The head is a fixed power of the base -/

/-- `⌈1/(γ/8)⌉ ≤ 8·⌈1/γ⌉`. -/
theorem ceil_inv_eighth_le {γ : ℝ} (hγ0 : 0 < γ) : ⌈1 / (γ / 2 / 4)⌉₊ ≤ 8 * ⌈1 / γ⌉₊ := by
  refine Nat.ceil_le.2 ?_
  have hceil : 1 / γ ≤ (⌈1 / γ⌉₊ : ℝ) := Nat.le_ceil _
  have hrw : 1 / (γ / 2 / 4) = 8 * (1 / γ) := by field_simp; ring
  push_cast
  rw [hrw]
  linarith

/-- `⌈1/((γ/8)·δ)⌉ ≤ 8·⌈1/γ⌉·⌈1/δ⌉`. -/
theorem ceil_inv_eighth_mul_le {γ δ : ℝ} (hγ0 : 0 < γ) (hδ0 : 0 < δ) :
    ⌈1 / (γ / 2 / 4 * δ)⌉₊ ≤ 8 * (⌈1 / γ⌉₊ * ⌈1 / δ⌉₊) := by
  refine Nat.ceil_le.2 ?_
  have hγc : 1 / γ ≤ (⌈1 / γ⌉₊ : ℝ) := Nat.le_ceil _
  have hδc : 1 / δ ≤ (⌈1 / δ⌉₊ : ℝ) := Nat.le_ceil _
  have hγ0' : (0 : ℝ) < 1 / γ := by positivity
  have hδ0' : (0 : ℝ) < 1 / δ := by positivity
  have hrw : 1 / (γ / 2 / 4 * δ) = 8 * ((1 / γ) * (1 / δ)) := by field_simp; ring
  push_cast
  rw [hrw]
  nlinarith

/-- `1 + 48·B + 96·B² ≤ B^5` at `B ≥ 10`. -/
theorem one_add_fortyEight_add_ninetySix_le_pow_five {B : ℕ} (hB : 10 ≤ B) :
    1 + 48 * B + 96 * B ^ 2 ≤ B ^ 5 := by
  have hsq : (1 : ℕ) ≤ B ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hlin : 48 * B ≤ 48 * B ^ 2 := by nlinarith
  have hcube : (1000 : ℕ) ≤ B ^ 3 := by nlinarith
  have hfive : B ^ 5 = B ^ 3 * B ^ 2 := by ring
  have hstep : (145 : ℕ) * B ^ 2 ≤ B ^ 3 * B ^ 2 := Nat.mul_le_mul_right _ (by omega)
  omega

/-- **The tiling factor is at most the fifth power of the query base.**  For `2 ≤ m`,
`0 < γ < 1/2` and `0 < δ < 1/2`, at `η = γ/8` the factor `1 + 6⌈1/η⌉ + 12⌈1/(ηδ)⌉` is at most
`(generalMainConstructQueryBase m n γ δ)^5`. -/
theorem tiledHead_le_pow_base {m n : ℕ} (hm : 2 ≤ m) {γ δ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    1 + 6 * ⌈1 / (γ / 2 / 4)⌉₊ + 12 * ⌈1 / (γ / 2 / 4 * δ)⌉₊ ≤
      generalMainConstructQueryBase m n γ δ ^ 5 := by
  set B := generalMainConstructQueryBase m n γ δ with hB
  have hB10 : 10 ≤ B := ten_le_generalMainConstructQueryBase hm n hγ0 hγ1 hδ0 hδ1
  have hγB : ⌈1 / γ⌉₊ ≤ B := ceil_inv_le_generalMainConstructQueryBase m n γ δ
  have hδB : ⌈1 / δ⌉₊ ≤ B := ceil_inv_delta_le_generalMainConstructQueryBase m n γ δ
  have h1 : 6 * ⌈1 / (γ / 2 / 4)⌉₊ ≤ 48 * B := by
    have := ceil_inv_eighth_le hγ0
    omega
  have h2 : 12 * ⌈1 / (γ / 2 / 4 * δ)⌉₊ ≤ 96 * B ^ 2 := by
    have hc := ceil_inv_eighth_mul_le hγ0 hδ0
    have hprod : ⌈1 / γ⌉₊ * ⌈1 / δ⌉₊ ≤ B * B := Nat.mul_le_mul hγB hδB
    have hsq : B ^ 2 = B * B := by ring
    omega
  have hfive := one_add_fortyEight_add_ninetySix_le_pow_five hB10
  omega

end

end
end PCP.BGHSV04
