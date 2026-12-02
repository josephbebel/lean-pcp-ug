import PCP.BGHSV04.General.Parameters.EnlargedField
import PCP.BGHSV04.Bundle.Physical.Proof
import PCP.BGHSV04.Fanout.BlockPadding

/-!
# The bundle width of the general-`m` window verifier and the field side conditions

`exists_uniformBlockPaddedGeneralWindowBalancedVerifierAlphaUniformL` takes a bundle width
`bundleBits` together with

* `hcardEq : |bundledProofAlphabet F (5·B) m| = 2 ^ bundleBits` and its `≤` form `hcard`,
* `hbits : 2 ≤ 2 ^ bundleBits`, `hA : 0 < bundleBits`,

and, about the field, `hh4 : 4 ≤ f`, `hhf : blockHeight m N ≤ f` and
`hGateCard : |ConstantGateType| ≤ |F|`.

Over a field of `𝔽₂`-dimension `fieldBits` the alphabet size is exactly
`|F| ^ (5·B·(2m + 3))`, so the width must be
`generalWindowBundleBits fieldBits B m = fieldBits · (5·B·(2m + 3))`: the field's dimension times
a multiple of the route dimension, hence `poly(m, log n)`. The three field conditions hold at
`F = blockExpField m N e` once `e ≥ 7`, in particular at `e = blockWindowFieldExponent m ε ≥ 14`.
-/

namespace PCP.BGHSV04
section

open PCP.BGHSV04.TwoIndex
open PCP.BGHSV04.TwoIndex.StraightLineBridge
open PCP.BGHSV04.TwoIndex.FanoutCircuit

noncomputable section

/-- The bundle width forced by `hcardEq`: over a field of `𝔽₂`-dimension `fieldBits` the bundled
proof alphabet `bundledProofAlphabet F (5·B) m` has exactly `2 ^ (fieldBits·(5·B·(2m+3)))`
elements. -/
def generalWindowBundleBits (fieldBits B m : ℕ) : ℕ := fieldBits * (5 * B * (2 * m + 3))

/-- **`hcardEq` for the general-`m` window verifier.** The bundled proof alphabet over a field of
`𝔽₂`-dimension `fieldBits` has `2 ^ generalWindowBundleBits fieldBits B m` elements. -/
theorem generalWindow_hcardEq {F : Type*} [Fintype F] {fieldBits : ℕ}
    (hF : Fintype.card F = 2 ^ fieldBits) (B m : ℕ) :
    Fintype.card (bundledProofAlphabet F (5 * B) m) =
      2 ^ generalWindowBundleBits fieldBits B m := by
  rw [bundledProofAlphabet_card_eq, hF, ← pow_mul]
  congr 1
  simp only [generalWindowBundleBits]
  ring

/-- The bundle width is positive as soon as the field has a positive dimension and the route
dimension is positive. -/
theorem generalWindowBundleBits_pos {fieldBits B m : ℕ} (hf : 0 < fieldBits) (hB : 0 < B) :
    0 < generalWindowBundleBits fieldBits B m := by
  simp only [generalWindowBundleBits]
  positivity

/-- **`hbits`.**  A positive width gives `2 ≤ 2 ^ bundleBits`. -/
theorem two_le_two_pow_of_pos {k : ℕ} (hk : 0 < k) : 2 ≤ 2 ^ k := by
  calc (2 : ℕ) = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk

/-! ### At the enlarged §6.2 field -/

/-- The bundle width of the general-`m` window verifier over `blockExpField m N e`, whose
`𝔽₂`-dimension is `blockHeight m N + e`. -/
def blockExpBundleBits (m N e : ℕ) : ℕ :=
  generalWindowBundleBits (blockHeight m N + e) (blockedRouteDimension m N) m

/-- **`hcardEq` over `blockExpField m N e`.** -/
theorem blockExp_generalWindow_hcardEq {e : ℕ} (he : 0 < e) (m N : ℕ) :
    Fintype.card (bundledProofAlphabet (blockExpField m N e)
        (5 * blockedRouteDimension m N) m) = 2 ^ blockExpBundleBits m N e :=
  generalWindow_hcardEq (blockExpField_card he m N) _ _

/-- **`hA` over `blockExpField m N e`.** -/
theorem blockExpBundleBits_pos {m e : ℕ} (hm : 0 < m) (he : 0 < e) (N : ℕ) :
    0 < blockExpBundleBits m N e := by
  refine generalWindowBundleBits_pos (by omega) ?_
  exact Nat.mul_pos hm (blockHeight_pos hm N)

/-- **`hhf`.**  One name block fits inside the field's `𝔽₂`-dimension by construction. -/
theorem blockHeight_le_blockExp_fieldBits (m N e : ℕ) :
    blockHeight m N ≤ blockHeight m N + e := Nat.le_add_right _ _

/-- **`hh4`.**  The enlarged field has `𝔽₂`-dimension at least `4` as soon as `4 ≤ e`; at
`e = blockWindowFieldExponent m ε ≥ 14` this is automatic. -/
theorem four_le_blockExp_fieldBits {e : ℕ} (he : 4 ≤ e) (m N : ℕ) :
    4 ≤ blockHeight m N + e := by omega

/-- **`hGateCard`.**  `|ConstantGateType| = 72 < 128 ≤ |F|` whenever `7 ≤ e`. -/
theorem constantGateType_card_le_blockExpField_card {e : ℕ} (he : 7 ≤ e) (m N : ℕ) :
    Fintype.card ConstantGateType ≤ Fintype.card (blockExpField m N e) := by
  have hcard := blockExpField_card (by omega : 0 < e) m N
  have hmono : (2 : ℕ) ^ 7 ≤ 2 ^ (blockHeight m N + e) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [constantGateType_card_eq, hcard]
  omega

/-! ### At the window field `blockWindowMainConstructField m N ε` -/

/-- `blockWindowFieldExponent m ε ≥ 14`, so the three field conditions `hh4`, `hhf`,
`hGateCard` hold over the window field. -/
theorem fourteen_le_blockWindowFieldExponent (m : ℕ) (ε : ℝ) :
    14 ≤ blockWindowFieldExponent m ε := by
  simp only [blockWindowFieldExponent]
  omega

/-- **`hcardEq` over the window field.** -/
theorem blockWindow_generalWindow_hcardEq (m N : ℕ) (ε : ℝ) :
    Fintype.card (bundledProofAlphabet (blockWindowMainConstructField m N ε)
        (5 * blockedRouteDimension m N) m) =
      2 ^ blockExpBundleBits m N (blockWindowFieldExponent m ε) :=
  blockExp_generalWindow_hcardEq (blockWindowFieldExponent_pos m ε) m N

/-- **`hGateCard` over the window field.** -/
theorem constantGateType_card_le_blockWindowMainConstructField_card (m N : ℕ) (ε : ℝ) :
    Fintype.card ConstantGateType ≤ Fintype.card (blockWindowMainConstructField m N ε) :=
  constantGateType_card_le_blockExpField_card
    (le_trans (by norm_num) (fourteen_le_blockWindowFieldExponent m ε)) m N

end

end
end PCP.BGHSV04
