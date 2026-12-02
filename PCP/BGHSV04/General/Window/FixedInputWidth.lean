import PCP.BGHSV04.General.Window.RepetitionWidth

/-!
# A line-independent input width for the general-`m` window verifier

`PCP.BGHSV04.General.Window.RepetitionWidth` shows that the `m^{Θ(m)}` in the general-`m` query
count comes from the substitution `K ↦ |F|` inside `baseGeneralQueryCardDen`, forced by the
`Fin rep × slot` shape of `proximityInputSlotRep`: its cardinality `rep · K` depends on the line,
so the uniform `queryCount` of a `PCPPVerifier` must be taken at the worst case `K = |F|`, while
`rep` is calibrated against the typical `K ≈ inputN/|F|^{m-1}`.

This file proves the numerical facts behind the alternative: replace the multiplicity `rep` by a
fixed total width `generalWindowInputWidth C γ = ⌈6C/γ⌉`, that is, tile the line's input slot by a
line-independent number of query positions instead of repeating each position a fixed number of
times. Then

* the width is at least every possible slot size (`card_le_generalWindowInputWidth`), so a
  surjective tiling onto the slot exists on every line with a nonempty slot;
* both §8.3 shares hold on every line, with no Sampling window and no `K`
  (`generalWindowInputWidth_inputShare`, `generalWindowInputWidth_proofShare`); the hypothesis
  `hslot` of `exists_rep_generalWindowWeighted_ge_expectedRobustness` is then needed only for the
  Claim 8.5 distance bound, not for the shares; and
* the local view has at most `72·|F|/γ` positions (`generalWindowFixedWidth_le_field`), that is,
  `O(n^{1/m} · 2^{fieldExp} / γ)` with `2^{fieldExp} ≤ 131072·m²·⌈1/ε⌉`
  (`pow_blockWindowFieldExponent_le`), polynomial in `m` as in Theorem 3.1.

The tiling itself is `PCP.BGHSV04.General.Tiled.InputTiling`, and the Claim 8.5 input bound for
the tiling's multiplicities, which are uniform up to `|slot| / width ≤ γ/6`, is
`PCP.BGHSV04.General.Tiled.Claim85Arm`.
-/

namespace PCP.BGHSV04
section

noncomputable section

/-- **The line-independent input width** `⌈6C/γ⌉`. Here `C` is the number `7|F| + h` of proof-side
query positions; the input test gets `⌈6C/γ⌉` query positions on every canonical line, tiling that
line's input slot. -/
def generalWindowInputWidth (C : ℕ) (γ : ℝ) : ℕ := ⌈6 * (C : ℝ) / γ⌉₊

theorem generalWindowInputWidth_ge {C : ℕ} {γ : ℝ} :
    6 * (C : ℝ) / γ ≤ (generalWindowInputWidth C γ : ℝ) :=
  Nat.le_ceil _

theorem generalWindowInputWidth_lt {C : ℕ} {γ : ℝ} (hC : 0 < C) (hγ0 : 0 < γ) :
    (generalWindowInputWidth C γ : ℝ) < 6 * (C : ℝ) / γ + 1 := by
  have hCr : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC
  exact Nat.ceil_lt_add_one (by positivity)

/-- If `K ≤ C` then `K ≤ generalWindowInputWidth C γ` (for `0 < γ < 1/2`). Since every input slot
has at most `C` elements, a surjective tiling `Fin width → slot` exists on every line whose slot is
nonempty. -/
theorem card_le_generalWindowInputWidth {C K : ℕ} {γ : ℝ} (hKC : K ≤ C) (hγ0 : 0 < γ)
    (hγ1 : γ < 1 / 2) :
    (K : ℝ) ≤ (generalWindowInputWidth C γ : ℝ) := by
  have hKr : (K : ℝ) ≤ (C : ℝ) := by exact_mod_cast hKC
  have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg _
  refine le_trans ?_ (generalWindowInputWidth_ge (C := C) (γ := γ))
  rw [le_div_iff₀ hγ0]
  nlinarith [hKr, hK0]

/-- **The input share on every line**: `1 - γ/6 ≤ w/(C + w)` at `w = ⌈6C/γ⌉`. No Sampling window
and no slot size enter. -/
theorem generalWindowInputWidth_inputShare {C : ℕ} {γ : ℝ} (hC : 0 < C) (hγ0 : 0 < γ) :
    1 - γ / 6 ≤ (generalWindowInputWidth C γ : ℝ) /
      ((C : ℝ) + (generalWindowInputWidth C γ : ℝ)) := by
  have hCr : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC
  have hW : 6 * (C : ℝ) / γ ≤ (generalWindowInputWidth C γ : ℝ) :=
    generalWindowInputWidth_ge (C := C) (γ := γ)
  have hWr : (0 : ℝ) ≤ (generalWindowInputWidth C γ : ℝ) := Nat.cast_nonneg _
  have hprod : 6 * (C : ℝ) ≤ γ * (generalWindowInputWidth C γ : ℝ) := by
    rw [div_le_iff₀ hγ0] at hW
    linarith [mul_comm γ ((generalWindowInputWidth C γ : ℝ))]
  rw [le_div_iff₀ (by positivity)]
  nlinarith [hprod, hCr]

/-- **The proof share on every line**: `γ/12 ≤ C/(C + w)` at `w = ⌈6C/γ⌉`, for `0 < γ < 1/2`. -/
theorem generalWindowInputWidth_proofShare {C : ℕ} {γ : ℝ} (hC : 0 < C) (hγ0 : 0 < γ)
    (hγ1 : γ < 1 / 2) :
    γ / 12 ≤ (C : ℝ) / ((C : ℝ) + (generalWindowInputWidth C γ : ℝ)) := by
  have hCr : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
  have hW := generalWindowInputWidth_lt hC hγ0
  have hprod : γ * (generalWindowInputWidth C γ : ℝ) ≤ 6 * (C : ℝ) + γ := by
    have h := mul_le_mul_of_nonneg_left hW.le hγ0.le
    rw [mul_add, mul_one, mul_div_assoc', mul_div_cancel_left₀ _ (ne_of_gt hγ0)] at h
    linarith
  have hWr : (0 : ℝ) ≤ (generalWindowInputWidth C γ : ℝ) := Nat.cast_nonneg _
  rw [le_div_iff₀ (by positivity)]
  nlinarith [hprod, hCr, hγ0, hγ1]

/-! ### The resulting query count -/

/-- The local view at the fixed width has at most `(1 + 7/γ)·C` positions. -/
theorem generalWindowFixedWidth_le {C : ℕ} {γ : ℝ} (hC : 0 < C) (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) :
    (C : ℝ) + (generalWindowInputWidth C γ : ℝ) ≤ (1 + 7 / γ) * (C : ℝ) := by
  have hCr : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
  have hW := generalWindowInputWidth_lt hC hγ0
  have hone : (1 : ℝ) ≤ (C : ℝ) / γ := by
    rw [le_div_iff₀ hγ0]
    linarith
  have hsplit : (1 + 7 / γ) * (C : ℝ) = (C : ℝ) + 6 * (C : ℝ) / γ + (C : ℝ) / γ := by
    field_simp
    ring
  linarith [hW, hone, hsplit]

/-- **The query count of the general-`m` local view at the fixed width**: at most `72·|F|/γ`
positions, that is, `O(n^{1/m} · 2^{fieldExp} / γ)`, with no `|F|^m/inputN` factor and hence no
`m^{Θ(m)}`. Compare `packaged_ge_dilution_mul_honest`. -/
theorem generalWindowFixedWidth_le_field (h : ℕ) (F : Type) [Field F] [Fintype F]
    (hh : h ≤ Fintype.card F) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) :
    baseGeneralProofCardDen h F +
        (generalWindowInputWidth (bundledPhysicalGeneralQueryCount F h + Fintype.card F) γ : ℝ) ≤
      72 * (Fintype.card F : ℝ) / γ := by
  have hC := bundledPhysicalGeneralQueryCount_add_card_pos F h
  have h8 := baseGeneralProofCardDen_le_eight h F hh
  have hstep := generalWindowFixedWidth_le
    (C := bundledPhysicalGeneralQueryCount F h + Fintype.card F) hC hγ0 hγ1
  have hFr : (0 : ℝ) ≤ (Fintype.card F : ℝ) := Nat.cast_nonneg _
  refine le_trans hstep ?_
  rw [le_div_iff₀ hγ0]
  have hexp : (1 + 7 / γ) * baseGeneralProofCardDen h F * γ =
      γ * baseGeneralProofCardDen h F + 7 * baseGeneralProofCardDen h F := by
    field_simp
  nlinarith [h8, hFr, hγ0, hγ1, hexp]

end

end
end PCP.BGHSV04
