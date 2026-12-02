import PCP.BGHSV04.General.TiledWindow.EtaQueryCount
import PCP.BGHSV04.General.Tiled.Claim85Arm

/-!
# The tiling width and the proof share

This file defines the tiling width `generalWindowTiledWidth` of the tiled general-`m` verifier
(Main Construct, Theorem 3.1 of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan, *Robust PCPs of
Proximity, Shorter PCPs and Applications to Coding*) and proves the bounds on the input and proof
shares it gives.

`PCP.BGHSV04.General.TiledWindow.InputBudget` shows that the Claim-8.5 tiling loss `|I₀|/w` must be
`Θ(γ·δ)`, not `Θ(γ)`, because the input term's `τ` is `≈ δ` and the construction runs at
`δ ≤ γ/(4c)`. That bounds the width from below, `w ≥ 12·|I₀|/(γ·δ)`, and so bounds the proof share
`C/(C + w)` from above. The resulting condition is the one new parameter condition of the tiled
construction.

**The worst-case width does not work.** Taking the width from the bound `|I₀| ≤ C` valid on every
line, `w = generalWindowInputWidth C (γ·δ/2) = ⌈12·C/(γ·δ)⌉`, puts the proof share in
`[γ·δ/24, γ·δ/12]`. The four algebraic terms are that share times `factor · κ`, and must be at
least `(1 - γ/3)²·δ`; dividing by `δ`, they need `γ · factor · κ ≥ 12·(1 - γ/3)²`, a condition in
which there is no `δ` left to shrink, and which is false for `κ = wP·(ε/2^29)/8` with
`wP ≈ γ/48`. `tiledPhysicalArm_lt_of_share_le` proves this. In the untiled construction the proof
share is the `δ`-free `γ/48`, and the algebraic terms are handled by taking `δ ≤ γ/(4c)`.

**The width that works** takes its second term from the bound on the line's number of input
positions rather than from `C`:

```
generalWindowTiledWidth C slotUpper γ δ = ⌈6·C/γ⌉ + ⌈12·slotUpper/(γ·δ)⌉,
```

where `slotUpper` is the upper end of the Sampling window for `|I₀|` (`generalSamplingSlotUpper`).
The imbalance is then at most `γ·δ/12` (`generalWindowTiledWidth_loss_le`), the input share is
still at least `1 - γ/6` (`generalWindowTiledWidth_inputShare`), and the proof share is
`C/(C + w) ≈ γ·δ·C/(12·slotUpper)`, so `tiledPhysicalArm_ge_of_share` handles the algebraic terms
as soon as

```
12 ≤ (C/(12·slotUpper)) · γ · factor · κ,
```

a condition on the input density `slotUpper/C ≈ μ` relative to `γ` and `ε`, with no `δ` in it.
-/

namespace PCP.BGHSV04
section

noncomputable section

/-! ### The algebraic terms and the proof share -/

/-- **An algebraic term with a proof share proportional to `δ`.** If the proof share is at least
`γ·δ·A` and `12 ≤ A·γ·factor·κ`, then `(1 - γ/3)²·δ ≤ factor·(share·κ)`. The condition on `A` does
not involve `δ`. -/
theorem tiledPhysicalArm_ge_of_share {share δ γ factor κ A : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hδ0 : 0 < δ) (hfactor : 0 < factor) (hκ : 0 < κ)
    (hshare : γ * δ * A ≤ share)
    (hA : 12 ≤ A * γ * factor * κ) :
    (1 - γ / 3) ^ 2 * δ ≤ factor * (share * κ) := by
  have hstep : factor * ((γ * δ * A) * κ) ≤ factor * (share * κ) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hshare hκ.le) hfactor.le
  have hbig : 12 * δ ≤ factor * ((γ * δ * A) * κ) := by nlinarith
  have hsq : (1 - γ / 3) ^ 2 ≤ 1 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hsq hδ0.le]

/-- **The worst-case width is too large.** If the proof share is at most `γ·δ/12` and
`γ·factor·κ < 12·(1 - γ/3)²`, then `factor·(share·κ) < (1 - γ/3)²·δ`, for every `δ > 0`. The
second hypothesis holds in the construction, where `γ·factor·κ = O(γ²·ε)`, and shrinking `δ` does
not help because the share shrinks with it. -/
theorem tiledPhysicalArm_lt_of_share_le {share δ γ factor κ : ℝ}
    (hδ0 : 0 < δ) (hfactor : 0 ≤ factor) (hκ0 : 0 ≤ κ)
    (hshare : share ≤ γ * δ / 12)
    (hsmall : γ * (factor * κ) < 12 * (1 - γ / 3) ^ 2) :
    factor * (share * κ) < (1 - γ / 3) ^ 2 * δ := by
  have hbound : factor * (share * κ) ≤ factor * ((γ * δ / 12) * κ) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hshare hκ0) hfactor
  nlinarith [mul_lt_mul_of_pos_right hsmall hδ0]

/-! ### The tiling width -/

/-- **The tiling width** `⌈6·C/γ⌉ + ⌈12·slotUpper/(γ·δ)⌉`. The first term (the §8.3 width
`generalWindowInputWidth C γ`) keeps the input share at least `1 - γ/6`; the second keeps the
Claim-8.5 imbalance at most `γ·δ/12`, and is taken against the bound `slotUpper` on the line's
number of input positions rather than against the full count `C`, which keeps the proof share from
dropping to order `γ·δ`. -/
def generalWindowTiledWidth (C slotUpper : ℕ) (γ δ : ℝ) : ℕ :=
  generalWindowInputWidth C γ + ⌈12 * (slotUpper : ℝ) / (γ * δ)⌉₊

theorem generalWindowTiledWidth_ge_slot (C slotUpper : ℕ) (γ δ : ℝ) :
    12 * (slotUpper : ℝ) / (γ * δ) ≤ (generalWindowTiledWidth C slotUpper γ δ : ℝ) := by
  have h := Nat.le_ceil (12 * (slotUpper : ℝ) / (γ * δ))
  have hle : (⌈12 * (slotUpper : ℝ) / (γ * δ)⌉₊ : ℝ) ≤
      (generalWindowTiledWidth C slotUpper γ δ : ℝ) := by
    unfold generalWindowTiledWidth
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) (generalWindowInputWidth C γ)]
  linarith

theorem generalWindowInputWidth_le_tiledWidth (C slotUpper : ℕ) (γ δ : ℝ) :
    generalWindowInputWidth C γ ≤ generalWindowTiledWidth C slotUpper γ δ := by
  unfold generalWindowTiledWidth; omega

/-- The tiling imbalance at the tiling width is at most `γ·δ/12`, the loss that
`tiledInputArm_ge_expectedRobustness_half` absorbs. -/
theorem generalWindowTiledWidth_loss_le {C slotUpper : ℕ} {γ δ : ℝ}
    (hγ0 : 0 < γ) (hδ0 : 0 < δ) (hC : 0 < C) :
    (slotUpper : ℝ) / (generalWindowTiledWidth C slotUpper γ δ : ℝ) ≤ γ * δ / 12 := by
  have hW0 : (0 : ℝ) < (generalWindowTiledWidth C slotUpper γ δ : ℝ) := by
    have hpos : 0 < generalWindowInputWidth C γ := generalWindowInputWidth_pos hC hγ0
    have : 0 < generalWindowTiledWidth C slotUpper γ δ := by
      unfold generalWindowTiledWidth; omega
    exact_mod_cast this
  rcases Nat.eq_zero_or_pos slotUpper with hs | hs
  · subst hs; simp; positivity
  have hs0 : (0 : ℝ) < (slotUpper : ℝ) := by exact_mod_cast hs
  have hkey := generalWindowTiledWidth_ge_slot C slotUpper γ δ
  rw [div_le_div_iff₀ hW0 (by norm_num)]
  rw [div_le_iff₀ (by positivity : (0:ℝ) < γ * δ)] at hkey
  nlinarith [hkey, hs0]

/-- The input share is monotone in the width. -/
theorem inputShare_mono {C w₁ w₂ : ℝ} (hC : 0 < C) (h1 : 0 ≤ w₁) (h12 : w₁ ≤ w₂) :
    w₁ / (C + w₁) ≤ w₂ / (C + w₂) := by
  have hd1 : (0 : ℝ) < C + w₁ := by linarith
  have hd2 : (0 : ℝ) < C + w₂ := by linarith
  rw [div_le_div_iff₀ hd1 hd2]
  nlinarith

/-- The input share at the tiling width is at least the §8.3 share `1 - γ/6`. -/
theorem generalWindowTiledWidth_inputShare {C slotUpper : ℕ} {γ δ : ℝ}
    (hC : 0 < C) (hγ0 : 0 < γ) :
    1 - γ / 6 ≤ (generalWindowTiledWidth C slotUpper γ δ : ℝ) /
      ((C : ℝ) + (generalWindowTiledWidth C slotUpper γ δ : ℝ)) := by
  have hbase := generalWindowInputWidth_inputShare (C := C) hC hγ0
  refine le_trans hbase (inputShare_mono (by exact_mod_cast hC) (Nat.cast_nonneg _) ?_)
  exact_mod_cast generalWindowInputWidth_le_tiledWidth C slotUpper γ δ

/-! ### The query cost of the tiled width -/

/-- If `slotUpper ≤ C`, the tiling width is at most `6·C·⌈1/γ⌉ + 12·C·⌈1/(γδ)⌉`. -/
theorem generalWindowTiledWidth_le_mul {C slotUpper : ℕ} {γ δ : ℝ} (hγ0 : 0 < γ) (hδ0 : 0 < δ)
    (hslot : slotUpper ≤ C) :
    generalWindowTiledWidth C slotUpper γ δ ≤ 6 * C * ⌈1 / γ⌉₊ + 12 * C * ⌈1 / (γ * δ)⌉₊ := by
  have h1 := generalWindowInputWidth_le_mul C γ
  have h2 : ⌈12 * (slotUpper : ℝ) / (γ * δ)⌉₊ ≤ 12 * C * ⌈1 / (γ * δ)⌉₊ := by
    refine Nat.ceil_le.mpr ?_
    have hinv : 1 / (γ * δ) ≤ (⌈1 / (γ * δ)⌉₊ : ℝ) := Nat.le_ceil _
    have hsC : (slotUpper : ℝ) ≤ (C : ℝ) := by exact_mod_cast hslot
    have hs0 : (0 : ℝ) ≤ (slotUpper : ℝ) := Nat.cast_nonneg _
    have hinv0 : (0 : ℝ) < 1 / (γ * δ) := by positivity
    have hsplit : 12 * (slotUpper : ℝ) / (γ * δ) = 12 * (slotUpper : ℝ) * (1 / (γ * δ)) := by ring
    push_cast
    rw [hsplit]
    nlinarith [hinv, hsC, hs0, hinv0]
  unfold generalWindowTiledWidth
  omega

/-- `1 + 6·base + 12·base² ≤ base³` for `base ≥ 56`. -/
theorem one_add_six_add_twelve_le_cube {base : ℕ} (hbase : 56 ≤ base) :
    1 + 6 * base + 12 * base ^ 2 ≤ base ^ 3 := by
  have hsq : base ^ 2 = base * base := by ring
  have hcube : base ^ 3 = base * base ^ 2 := by ring
  have h1 : 56 * base ^ 2 ≤ base * base ^ 2 := Nat.mul_le_mul_right _ hbase
  have h2 : 56 * base ≤ base ^ 2 := by rw [hsq]; exact Nat.mul_le_mul_right _ hbase
  have h3 : 1 ≤ base := by omega
  omega

/-- **The tiled local view is a fixed power of the base.** If `C ≤ base^k`, `slotUpper ≤ C`,
`⌈1/γ⌉ ≤ base` and `⌈1/(γδ)⌉ ≤ base²`, then `C + generalWindowTiledWidth C slotUpper γ δ ≤
base^{k + 3}`: three extra powers of the base, and no factor depending on `m`. -/
theorem generalWindowTiledWidth_carrier_le_pow {base C slotUpper k : ℕ} {γ δ : ℝ}
    (hbase : 56 ≤ base) (hγ0 : 0 < γ) (hδ0 : 0 < δ) (hslot : slotUpper ≤ C)
    (hγ : ⌈1 / γ⌉₊ ≤ base) (hγδ : ⌈1 / (γ * δ)⌉₊ ≤ base ^ 2) (hC : C ≤ base ^ k) :
    C + generalWindowTiledWidth C slotUpper γ δ ≤ base ^ (k + 3) := by
  have hw := generalWindowTiledWidth_le_mul (C := C) (slotUpper := slotUpper) hγ0 hδ0 hslot
  have h1 : 6 * C * ⌈1 / γ⌉₊ ≤ 6 * C * base := Nat.mul_le_mul_left _ hγ
  have h2 : 12 * C * ⌈1 / (γ * δ)⌉₊ ≤ 12 * C * base ^ 2 := Nat.mul_le_mul_left _ hγδ
  have hshape : C + 6 * C * base + 12 * C * base ^ 2 = C * (1 + 6 * base + 12 * base ^ 2) := by ring
  have hcube := one_add_six_add_twelve_le_cube hbase
  have hstep : C * (1 + 6 * base + 12 * base ^ 2) ≤ base ^ k * base ^ 3 :=
    Nat.mul_le_mul hC hcube
  have hpow : base ^ k * base ^ 3 = base ^ (k + 3) := (pow_add base k 3).symm
  omega

end

end
end PCP.BGHSV04
