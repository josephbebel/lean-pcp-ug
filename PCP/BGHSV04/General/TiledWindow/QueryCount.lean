import PCP.BGHSV04.General.Tiled.Carrier
import PCP.BGHSV04.Fanout.BlockPadding

/-!
# The query count of the tiled general-`m` verifier

`PCP.BGHSV04.MainConstruct.General` bounds the query count of the untiled general-`m` verifier
(Main Construct, Theorem 3.1 of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan, *Robust PCPs of
Proximity, Shorter PCPs and Applications to Coding*) by

`generalWindowPackagedQueryCount m n rep fieldExp width = ((7 + rep)·|F| + |H|)·width`,

whose constant `(8 + rep)·2^{fieldExp}·width` contains the repetition count
`rep = Θ(2^{fieldExp·m}/γ) = m^{Θ(m)}`. That is why the query bound of
`exists_generalMainConstruct` has the exponent `c·m` rather than the fixed power displayed in
Theorem 3.1.

This file gives the corresponding bound when the input positions are read through the tiling of
fixed width of `PCP.BGHSV04.General.Tiled.Carrier`. The query count before the binary
width is then `(7|F| + |H|) + ⌈6C/γ⌉`, the proof-side count `C = 7|F| + |H|` plus the tiling
width, so the constant becomes `(8 + 48·⌈1/γ⌉)·2^{fieldExp}·width`. It contains no `rep` and is
polynomial in `m`, since `2^{blockWindowFieldExponent m ε} ≤ (m + ⌈1/ε⌉ + 2)^20` involves no `n`
and no `m` in the exponent.
`tiledQueryConstant_le_pow` states this as a fixed power of the base.
-/

namespace PCP.BGHSV04
section

open PCP.BGHSV04.TwoIndex.StraightLineBridge

noncomputable section

/-- The proof-side query count `7|F| + |H|` of the general-`m` verifier, at a field of size
`2^{blockHeight m n + fieldExp}` and a node block `H` of size `2^{blockHeight m n}`. -/
def generalWindowTiledCarrier (m n fieldExp : ℕ) : ℕ :=
  7 * 2 ^ (blockHeight m n + fieldExp) + 2 ^ blockHeight m n

/-- **The query count of the tiled general-`m` verifier:**
`(C + generalWindowInputWidth C γ)·width` with `C = generalWindowTiledCarrier m n fieldExp`, i.e.
the proof-side count plus the tiling width `⌈6C/γ⌉` of `PCP.BGHSV04.General.Tiled.Carrier`, times
the binary width. Compare `generalWindowPackagedQueryCount m n rep fieldExp width`, which reads
`rep·|F|` input positions. -/
def generalWindowTiledPackagedQueryCount (m n fieldExp width : ℕ) (γ : ℝ) : ℕ :=
  (generalWindowTiledCarrier m n fieldExp +
    generalWindowInputWidth (generalWindowTiledCarrier m n fieldExp) γ) * width

/-- At a field of size `2^{blockHeight m n + fieldExp}`, `generalWindowTiledPackagedQueryCount` is
the tiled query count of `PCP.BGHSV04.General.Tiled.Carrier` times `width`; the tiled analogue of
`generalWindowPackagedQueryCount_eq_carrier`. -/
theorem generalWindowTiledPackagedQueryCount_eq_carrier (m n fieldExp width : ℕ) (γ : ℝ)
    (F : Type) [Field F] [Fintype F]
    (hF : Fintype.card F = 2 ^ (blockHeight m n + fieldExp)) :
    generalWindowTiledPackagedQueryCount m n fieldExp width γ =
      bundledPhysicalGeneralFullQueryCountTiled
          (generalWindowInputWidth (generalWindowTiledCarrier m n fieldExp) γ) F
          (2 ^ blockHeight m n) * width := by
  have hcount : bundledPhysicalGeneralQueryCount F (2 ^ blockHeight m n) =
      6 * Fintype.card F + 2 ^ blockHeight m n :=
    bundledPhysicalGeneralQueryCount_eq F _
  have hcarrier : bundledPhysicalGeneralQueryCount F (2 ^ blockHeight m n) + Fintype.card F =
      generalWindowTiledCarrier m n fieldExp := by
    rw [hcount, hF, generalWindowTiledCarrier]; ring
  simp only [generalWindowTiledPackagedQueryCount,
    bundledPhysicalGeneralFullQueryCountTiled, hcarrier]

/-! ### The constant of the query count -/

/-- The §8.3 width in natural numbers: `⌈6C/γ⌉ ≤ 6·C·⌈1/γ⌉`. -/
theorem generalWindowInputWidth_le_mul (C : ℕ) (γ : ℝ) :
    generalWindowInputWidth C γ ≤ 6 * C * ⌈1 / γ⌉₊ := by
  refine Nat.ceil_le.mpr ?_
  have hinv : 1 / γ ≤ (⌈1 / γ⌉₊ : ℝ) := Nat.le_ceil _
  have hC : (0 : ℝ) ≤ 6 * (C : ℝ) := by positivity
  have hsplit : 6 * (C : ℝ) / γ = 6 * (C : ℝ) * (1 / γ) := by ring
  push_cast
  rw [hsplit]
  exact mul_le_mul_of_nonneg_left hinv hC

/-- The proof-side query count is at most `8·2^{fieldExp}·2^{blockHeight m n}`. -/
theorem generalWindowTiledCarrier_le (m n fieldExp : ℕ) :
    generalWindowTiledCarrier m n fieldExp ≤ 8 * 2 ^ fieldExp * 2 ^ blockHeight m n := by
  have hle : (2 : ℕ) ^ blockHeight m n ≤ 2 ^ (blockHeight m n + fieldExp) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have hshape : 8 * 2 ^ fieldExp * 2 ^ blockHeight m n = 8 * 2 ^ (blockHeight m n + fieldExp) := by
    rw [pow_add]; ring
  rw [generalWindowTiledCarrier, hshape]
  omega

/-- The tiled query count is at most `(8 + 48·⌈1/γ⌉)·2^{fieldExp}·width·2^{blockHeight m n}`. This
is the tiled analogue of `generalWindowPackagedQueryCount_le`, with `rep` replaced by the fixed
factor `48·⌈1/γ⌉`. -/
theorem generalWindowTiledPackagedQueryCount_le (m n fieldExp width : ℕ) (γ : ℝ) :
    generalWindowTiledPackagedQueryCount m n fieldExp width γ ≤
      (8 + 48 * ⌈1 / γ⌉₊) * 2 ^ fieldExp * width * 2 ^ blockHeight m n := by
  have hC := generalWindowTiledCarrier_le m n fieldExp
  have hw : generalWindowInputWidth (generalWindowTiledCarrier m n fieldExp) γ ≤
      48 * ⌈1 / γ⌉₊ * 2 ^ fieldExp * 2 ^ blockHeight m n := by
    refine le_trans (generalWindowInputWidth_le_mul _ _) ?_
    calc 6 * generalWindowTiledCarrier m n fieldExp * ⌈1 / γ⌉₊
        ≤ 6 * (8 * 2 ^ fieldExp * 2 ^ blockHeight m n) * ⌈1 / γ⌉₊ := by
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hC)
      _ = 48 * ⌈1 / γ⌉₊ * 2 ^ fieldExp * 2 ^ blockHeight m n := by ring
  have hsum : generalWindowTiledCarrier m n fieldExp +
      generalWindowInputWidth (generalWindowTiledCarrier m n fieldExp) γ ≤
      (8 + 48 * ⌈1 / γ⌉₊) * 2 ^ fieldExp * 2 ^ blockHeight m n := by
    have hexpand : (8 + 48 * ⌈1 / γ⌉₊) * 2 ^ fieldExp * 2 ^ blockHeight m n =
        8 * 2 ^ fieldExp * 2 ^ blockHeight m n +
          48 * ⌈1 / γ⌉₊ * 2 ^ fieldExp * 2 ^ blockHeight m n := by ring
    omega
  calc generalWindowTiledPackagedQueryCount m n fieldExp width γ
      ≤ (8 + 48 * ⌈1 / γ⌉₊) * 2 ^ fieldExp * 2 ^ blockHeight m n * width :=
        Nat.mul_le_mul_right _ hsum
    _ = (8 + 48 * ⌈1 / γ⌉₊) * 2 ^ fieldExp * width * 2 ^ blockHeight m n := by ring

/-! ### The bound `Q = O(C·n^{1/m})` -/

/-- **Theorem 3.1's query bound for the tiled verifier.** The tiled query count `Q` satisfies
`Q^m < C^m·2^m·5(3n+19)`, i.e. `Q = O(C·n^{1/m})`, with the constant
`C = (8 + 48·⌈1/γ⌉)·2^{fieldExp}·width`, which does not involve `rep`. This is the tiled analogue
of `generalWindowPackagedQueryCount_pow_lt` (`PCP.BGHSV04.General.Window.QueryCount`). -/
theorem generalWindowTiledPackagedQueryCount_pow_lt {m n fieldExp width : ℕ} {γ : ℝ}
    (hm : 0 < m) (hw : 0 < width) :
    generalWindowTiledPackagedQueryCount m n fieldExp width γ ^ m <
      ((8 + 48 * ⌈1 / γ⌉₊) * 2 ^ fieldExp * width) ^ m * (2 ^ m * (5 * (3 * n + 19))) := by
  have hpos : 0 < ((8 + 48 * ⌈1 / γ⌉₊) * 2 ^ fieldExp * width) ^ m := Nat.pow_pos (by positivity)
  have hblock : (2 ^ blockHeight m n) ^ m < 2 ^ m * (5 * (3 * n + 19)) :=
    pow_blockHeight_pow_lt hm n
  calc generalWindowTiledPackagedQueryCount m n fieldExp width γ ^ m
      ≤ ((8 + 48 * ⌈1 / γ⌉₊) * 2 ^ fieldExp * width * 2 ^ blockHeight m n) ^ m :=
        Nat.pow_le_pow_left (generalWindowTiledPackagedQueryCount_le m n fieldExp width γ) m
    _ = ((8 + 48 * ⌈1 / γ⌉₊) * 2 ^ fieldExp * width) ^ m * (2 ^ blockHeight m n) ^ m := by
        rw [Nat.mul_pow]
    _ < ((8 + 48 * ⌈1 / γ⌉₊) * 2 ^ fieldExp * width) ^ m * (2 ^ m * (5 * (3 * n + 19))) :=
        Nat.mul_lt_mul_of_le_of_lt le_rfl hblock hpos

/-- The same bound with any `C ≥ (8 + 48·⌈1/γ⌉)·2^{fieldExp}·width` in place of the constant, the
form used in the Main Construct. The tiled analogue of
`generalWindowPackagedQueryCount_pow_lt_of_le`. -/
theorem generalWindowTiledPackagedQueryCount_pow_lt_of_le {m n fieldExp width C : ℕ} {γ : ℝ}
    (hm : 0 < m) (hw : 0 < width)
    (hC : (8 + 48 * ⌈1 / γ⌉₊) * 2 ^ fieldExp * width ≤ C) :
    generalWindowTiledPackagedQueryCount m n fieldExp width γ ^ m <
      C ^ m * (2 ^ m * (5 * (3 * n + 19))) :=
  lt_of_lt_of_le (generalWindowTiledPackagedQueryCount_pow_lt hm hw)
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hC m))

/-- **The constant of the tiled query count is a fixed power of the base.** If `56 ≤ base`,
`⌈1/γ⌉ ≤ base`, `2^{fieldExp} ≤ base^{20}` and `width ≤ base^k`, then
`(8 + 48·⌈1/γ⌉)·2^{fieldExp}·width ≤ base^{22 + k}`.

Here `base` is meant to be the base `m + log₂ n + ⌈1/γ⌉ + ⌈1/δ⌉ + 2` of the Main Construct's query
bound. In the untiled construction the constant `(8 + rep)·2^{fieldExp}·width` contains
`rep = Θ(2^{fieldExp·m}/γ)` and so needs `Θ(m)` factors, which is why
`generalMainConstructQueryConstant` has the exponent `c·m`. -/
theorem tiledQueryConstant_le_pow {base fieldExp width k : ℕ} {γ : ℝ}
    (hbase : 56 ≤ base) (hγ : ⌈1 / γ⌉₊ ≤ base) (hfe : 2 ^ fieldExp ≤ base ^ 20)
    (hwidth : width ≤ base ^ k) :
    (8 + 48 * ⌈1 / γ⌉₊) * 2 ^ fieldExp * width ≤ base ^ (22 + k) := by
  have hhead : 8 + 48 * ⌈1 / γ⌉₊ ≤ base ^ 2 := by
    have h1 : 48 * ⌈1 / γ⌉₊ ≤ 48 * base := Nat.mul_le_mul_left _ hγ
    have h2 : 56 * base ≤ base * base := Nat.mul_le_mul_right _ hbase
    have h3 : base ^ 2 = base * base := by ring
    omega
  calc (8 + 48 * ⌈1 / γ⌉₊) * 2 ^ fieldExp * width
      ≤ base ^ 2 * base ^ 20 * base ^ k :=
        Nat.mul_le_mul (Nat.mul_le_mul hhead hfe) hwidth
    _ = base ^ (22 + k) := by rw [← pow_add, ← pow_add]

end

end
end PCP.BGHSV04
