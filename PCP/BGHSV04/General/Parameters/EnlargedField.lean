import PCP.BGHSV04.General.Parameters.FieldAtExponent
import PCP.BGHSV04.General.Parameters.WindowFieldTooSmall

/-!
# The enlarged general-`m` window field

`blockMainConstructField_generalWindow_rootZero_infeasible`
(`PCP.BGHSV04.General.Parameters.WindowFieldTooSmall`) shows the §6.2 field is too small for the
general-`m` window verifier: over `blockMainConstructField m n` the hypothesis

`hFsize : (118·m·(m+1) + 1)·2^h ≤ ε·|F|`

of `exists_generalWindowVerifier_atDegrees` fails for every `ε ≤ 29m/8192`.  This file defines the
field `blockWindowMainConstructField m n ε` of the larger exponent
`blockWindowFieldExponent m ε = 14 + 2⌈log₂ m⌉ + ⌈log₂⌈1/ε⌉⌉`, and proves that this exponent does
not depend on `n`:

* `pow_blockWindowFieldExponent_le`: `2^{blockWindowFieldExponent m ε} ≤ 131072·m²·⌈1/ε⌉`;
* `pow_blockWindowFieldExponent_le_poly`: `2^{blockWindowFieldExponent m ε} ≤ (m + ⌈1/ε⌉ + 2)^20`.

This is what keeps the query clause of `PCP.BGHSV04.MainConstruct.General` valid: the factor
`(8 + rep)·2^{fieldExp}·width` must stay below
`generalMainConstructQueryConstant c m n γ δ = (m + log₂ n + ⌈1/γ⌉ + ⌈1/δ⌉ + 2)^c`, and an
`n`-dependent field exponent would destroy the `n^{1/m}` query bound.  That the enlarged field does
satisfy `hFsize` is `blockWindowMainConstructField_hFsize`
(`PCP.BGHSV04.General.Parameters.EnlargedSize`).
-/

namespace PCP.BGHSV04
section

open PCP.BGHSV04.TwoIndex.StraightLineBridge

noncomputable section

theorem blockWindowFieldExponent_pos (m : ℕ) (ε : ℝ) : 0 < blockWindowFieldExponent m ε := by
  unfold blockWindowFieldExponent
  omega

/-- **The enlarged general-`m` window field** `GaloisField 2 (blockHeight m n +
blockWindowFieldExponent m ε)`: one §6.2 name block plus the larger degree margin
`blockWindowFieldExponent m ε`, so `|F| = 2^{blockWindowFieldExponent m ε}·|H|`. -/
abbrev blockWindowMainConstructField (m n : ℕ) (ε : ℝ) : Type :=
  blockExpField m n (blockWindowFieldExponent m ε)

theorem blockWindowMainConstructField_card (m n : ℕ) (ε : ℝ) :
    Fintype.card (blockWindowMainConstructField m n ε) =
      2 ^ (blockHeight m n + blockWindowFieldExponent m ε) :=
  blockExpField_card (blockWindowFieldExponent_pos m ε) m n

/-! ### The field is `poly(m, 1/ε)`, with no `n` -/

/-- `2^{⌈log₂ k⌉} ≤ 2k` for `k ≥ 1`: rounding a positive count up to a power of two costs a factor
at most two. -/
theorem pow_clog_le_two_mul {k : ℕ} (hk : 0 < k) : 2 ^ Nat.clog 2 k ≤ 2 * k := by
  rcases Nat.lt_or_ge k 2 with hk1 | hk2
  · have : k = 1 := by omega
    subst this
    simp
  · have hpos : 0 < Nat.clog 2 k := Nat.clog_pos (by norm_num) hk2
    have hlt : 2 ^ (Nat.clog 2 k - 1) < k := Nat.pow_pred_clog_lt_self 2 (by omega)
    have hsplit : (2 : ℕ) ^ Nat.clog 2 k = 2 * 2 ^ (Nat.clog 2 k - 1) := by
      conv_lhs => rw [show Nat.clog 2 k = 1 + (Nat.clog 2 k - 1) by omega]
      rw [pow_add]
      norm_num
    omega

/-- **The enlarged exponent is `poly(m, 1/ε)`, independent of `n`:**
`2^{blockWindowFieldExponent m ε} ≤ 131072·m²·⌈1/ε⌉` for `m > 0` and `ε > 0`.

The query clause of `PCP.BGHSV04.MainConstruct.General` needs this: the factor
`(8 + rep)·2^{fieldExp}·width` has to fit inside `(m + log₂ n + ⌈1/γ⌉ + ⌈1/δ⌉ + 2)^c`, and since
`ε` does not depend on `n` (it is `bsvwEpsilon α`, absorbed into the constant `c`) the whole
factor is `poly(m, 1/γ, 1/δ)`. -/
theorem pow_blockWindowFieldExponent_le {m : ℕ} (hm : 0 < m) {ε : ℝ} (hε0 : 0 < ε) :
    2 ^ blockWindowFieldExponent m ε ≤ 131072 * m ^ 2 * ⌈1 / ε⌉₊ := by
  have hceil : 0 < ⌈1 / ε⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have hm2 : 2 ^ Nat.clog 2 m ≤ 2 * m := pow_clog_le_two_mul hm
  have hε2 : 2 ^ Nat.clog 2 ⌈1 / ε⌉₊ ≤ 2 * ⌈1 / ε⌉₊ := pow_clog_le_two_mul hceil
  have hsplit : (2 : ℕ) ^ blockWindowFieldExponent m ε =
      16384 * ((2 ^ Nat.clog 2 m) ^ 2 * 2 ^ Nat.clog 2 ⌈1 / ε⌉₊) := by
    unfold blockWindowFieldExponent
    rw [pow_add, pow_add, ← pow_mul]
    ring
  have hsq : (2 ^ Nat.clog 2 m) ^ 2 ≤ (2 * m) ^ 2 := Nat.pow_le_pow_left hm2 2
  have hprod : (2 ^ Nat.clog 2 m) ^ 2 * 2 ^ Nat.clog 2 ⌈1 / ε⌉₊ ≤ (2 * m) ^ 2 * (2 * ⌈1 / ε⌉₊) :=
    Nat.mul_le_mul hsq hε2
  have hshape : 16384 * ((2 * m) ^ 2 * (2 * ⌈1 / ε⌉₊)) = 131072 * m ^ 2 * ⌈1 / ε⌉₊ := by ring
  calc (2 : ℕ) ^ blockWindowFieldExponent m ε
      = 16384 * ((2 ^ Nat.clog 2 m) ^ 2 * 2 ^ Nat.clog 2 ⌈1 / ε⌉₊) := hsplit
    _ ≤ 16384 * ((2 * m) ^ 2 * (2 * ⌈1 / ε⌉₊)) := Nat.mul_le_mul_left _ hprod
    _ = 131072 * m ^ 2 * ⌈1 / ε⌉₊ := hshape

/-- **The enlarged exponent, in the shape of Theorem 3.1's `poly` factor:**
`2^{blockWindowFieldExponent m ε} ≤ (m + ⌈1/ε⌉ + 2)^20` for `m > 0` and `ε > 0`.

This is a polynomial in `m` and `1/ε` of the same shape as
`generalMainConstructQueryConstant c m n γ δ = (m + log₂ n + ⌈1/γ⌉ + ⌈1/δ⌉ + 2)^c`, with no `n`,
so the enlarged field increases only the universal constant `c` in the query bound, not its
`n^{1/m}` shape. -/
theorem pow_blockWindowFieldExponent_le_poly {m : ℕ} (hm : 0 < m) {ε : ℝ} (hε0 : 0 < ε) :
    2 ^ blockWindowFieldExponent m ε ≤ (m + ⌈1 / ε⌉₊ + 2) ^ 20 := by
  have hceil : 0 < ⌈1 / ε⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have hA : (2 : ℕ) ^ 17 ≤ (m + ⌈1 / ε⌉₊ + 2) ^ 17 :=
    Nat.pow_le_pow_left (by omega) 17
  have hC : m ^ 2 * ⌈1 / ε⌉₊ ≤ (m + ⌈1 / ε⌉₊ + 2) ^ 3 := by
    calc m ^ 2 * ⌈1 / ε⌉₊ ≤ (m + ⌈1 / ε⌉₊ + 2) ^ 2 * (m + ⌈1 / ε⌉₊ + 2) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) (by omega)
      _ = (m + ⌈1 / ε⌉₊ + 2) ^ 3 := by ring
  calc 2 ^ blockWindowFieldExponent m ε ≤ 131072 * m ^ 2 * ⌈1 / ε⌉₊ :=
        pow_blockWindowFieldExponent_le hm hε0
    _ = 2 ^ 17 * (m ^ 2 * ⌈1 / ε⌉₊) := by norm_num; ring
    _ ≤ (m + ⌈1 / ε⌉₊ + 2) ^ 17 * (m + ⌈1 / ε⌉₊ + 2) ^ 3 := Nat.mul_le_mul hA hC
    _ = (m + ⌈1 / ε⌉₊ + 2) ^ 20 := by ring

end

end
end PCP.BGHSV04
