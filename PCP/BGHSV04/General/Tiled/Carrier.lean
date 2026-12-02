import PCP.BGHSV04.General.Tiled.InputTiling

/-!
# The general-`m` full query carrier at a fixed input width

A *query carrier* is the type of query positions the verifier reads on one random string.  This
file defines the analogue of `bundledPhysicalGeneralFullQuerySlotRep`
(`PCP.BGHSV04.General.FullCarrier.Basic`) in which the input-side repetition
`Fin rep × proximityInputSlot` is replaced by the fixed-width tiling
`proximityInputSlotTiled w = Fin w`, and computes its size and the §8.3 shares against it.

This is what removes the `m^{Θ(m)}` factor from the query count.
`bundledPhysicalGeneralFullQuerySlot_card_leRep` bounds the repeated carrier by `(7 + rep)·|F| + h`,
and the `rep·|F|` there is the worst case `|slot| ≤ |F|`, forced because the size of
`Fin rep × proximityInputSlot` depends on the line (`PCP.BGHSV04.General.Window.RepetitionWidth`).
The tiled carrier does not depend on the random string, so its size is exactly `(7|F| + h) + w`
(`bundledPhysicalGeneralFullQuerySlotTiled_card`), with no worst case and no injectivity hypothesis
`hinj`.  At the §8.3 width it has at most `72·|F|/γ` positions
(`bundledPhysicalGeneralFullQueryCountTiled_le_field`).
-/

namespace PCP.BGHSV04
section

open PCP.MRLowDegree

noncomputable section

/-- **The general-`m` full query carrier at a fixed input width:** the general-`m` algebraic query
slots plus the Proximity Test's line and `w` tiled input positions.  Unlike
`bundledPhysicalGeneralFullQuerySlotRep`, it takes no `direction`/`pivot`/`inputPoint`/`R`: the
carrier is the same on every canonical line. -/
abbrev bundledPhysicalGeneralFullQuerySlotTiled (w : ℕ) (F : Type) [Fintype F] (h : ℕ) : Type :=
  bundledPhysicalGeneralQuerySlot F h ⊕ proximityQuerySlotTiled w F

/-- The size of the tiled full carrier, `(6|F| + h) + |F| + w = (7|F| + h) + w`.  Compare
`bundledPhysicalGeneralFullQueryCountRep rep F h = (7|F| + h) + rep·|F|`. -/
abbrev bundledPhysicalGeneralFullQueryCountTiled (w : ℕ) (F : Type*) [Fintype F] (h : ℕ) : ℕ :=
  bundledPhysicalGeneralQueryCount F h + Fintype.card F + w

/-- **The tiled carrier's size is `bundledPhysicalGeneralFullQueryCountTiled w F h`.**  This is an
equality, with no injectivity hypothesis and no random string;
`bundledPhysicalGeneralFullQuerySlot_card_leRep` is only an inequality, because the repeated
carrier's size depends on the sampled line. -/
theorem bundledPhysicalGeneralFullQuerySlotTiled_card (w : ℕ) (F : Type) [Field F] [Fintype F]
    (h : ℕ) :
    Nat.card (bundledPhysicalGeneralFullQuerySlotTiled w F h) =
      bundledPhysicalGeneralFullQueryCountTiled w F h := by
  classical
  simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin,
    bundledPhysicalGeneralFullQueryCountTiled, bundledPhysicalGeneralQueryCount]
  ring

/-- The tiled carrier is nonempty, so the factorial arity uniformization applies to it. -/
theorem bundledPhysicalGeneralFullQuerySlotTiled_card_pos (w : ℕ) (F : Type) [Field F] [Fintype F]
    (h : ℕ) :
    0 < Nat.card (bundledPhysicalGeneralFullQuerySlotTiled w F h) := by
  rw [bundledPhysicalGeneralFullQuerySlotTiled_card]
  have := bundledPhysicalGeneralQueryCount_add_card_pos F h
  simp only [bundledPhysicalGeneralFullQueryCountTiled]
  omega

/-- The uniform-arity repetition identity at a fixed input width: the analogue of
`bundledPhysicalGeneralFullQuerySlot_repeat_specRep`, without the `hinj` hypothesis. -/
theorem bundledPhysicalGeneralFullQuerySlotTiled_repeat_spec (w : ℕ) (F : Type) [Field F]
    [Fintype F] (h : ℕ) :
    Nat.card (bundledPhysicalGeneralFullQuerySlotTiled w F h) *
        factorialQueryRepeat (bundledPhysicalGeneralFullQueryCountTiled w F h)
          (Nat.card (bundledPhysicalGeneralFullQuerySlotTiled w F h)) =
      factorialQueryCount (bundledPhysicalGeneralFullQueryCountTiled w F h) :=
  factorialQueryRepeat_spec (bundledPhysicalGeneralFullQuerySlotTiled_card_pos w F h)
    (le_of_eq (bundledPhysicalGeneralFullQuerySlotTiled_card w F h))

/-! ### The §8.3 shares at the tiled carrier -/

/-- At the §8.3 width `w = generalWindowInputWidth (7|F| + h) γ`, the tiled carrier's size is
`baseGeneralProofCardDen h F + w`, the denominator against which both shares of
`PCP.BGHSV04.General.Window.FixedInputWidth` are taken. -/
theorem bundledPhysicalGeneralFullQueryCountTiled_cast (F : Type) [Field F] [Fintype F] (h : ℕ)
    (γ : ℝ) :
    ((bundledPhysicalGeneralFullQueryCountTiled
        (generalWindowInputWidth (bundledPhysicalGeneralQueryCount F h + Fintype.card F) γ)
        F h : ℕ) : ℝ) =
      baseGeneralProofCardDen h F +
        (generalWindowInputWidth (bundledPhysicalGeneralQueryCount F h + Fintype.card F) γ : ℝ) := by
  simp only [bundledPhysicalGeneralFullQueryCountTiled, baseGeneralProofCardDen]
  push_cast
  ring

/-- **The §8.3 input share of the tiled carrier, on every canonical line:**
`1 - γ/6 ≤ w / |carrier|` for `γ > 0`.  No Sampling window and no slot size enter; this is
`generalWindowInputWidth_inputShare` rewritten with the carrier's size. -/
theorem bundledPhysicalGeneralFullQueryCountTiled_inputShare (F : Type) [Field F] [Fintype F]
    (h : ℕ) {γ : ℝ} (hγ0 : 0 < γ) :
    1 - γ / 6 ≤
      (generalWindowInputWidth (bundledPhysicalGeneralQueryCount F h + Fintype.card F) γ : ℝ) /
        ((bundledPhysicalGeneralFullQueryCountTiled
          (generalWindowInputWidth (bundledPhysicalGeneralQueryCount F h + Fintype.card F) γ)
          F h : ℕ) : ℝ) := by
  rw [bundledPhysicalGeneralFullQueryCountTiled_cast]
  exact generalWindowInputWidth_inputShare (bundledPhysicalGeneralQueryCount_add_card_pos F h) hγ0

/-- **The complementary §8.3 proof share of the tiled carrier, on every canonical line:**
`γ/12 ≤ (7|F| + h) / |carrier|` for `0 < γ < 1/2`. -/
theorem bundledPhysicalGeneralFullQueryCountTiled_proofShare (F : Type) [Field F] [Fintype F]
    (h : ℕ) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) :
    γ / 12 ≤ baseGeneralProofCardDen h F /
      ((bundledPhysicalGeneralFullQueryCountTiled
        (generalWindowInputWidth (bundledPhysicalGeneralQueryCount F h + Fintype.card F) γ)
        F h : ℕ) : ℝ) := by
  rw [bundledPhysicalGeneralFullQueryCountTiled_cast]
  exact generalWindowInputWidth_proofShare (bundledPhysicalGeneralQueryCount_add_card_pos F h)
    hγ0 hγ1

/-- **The query count of the tiled carrier:** for `h ≤ |F|` and `0 < γ < 1/2`, the tiled local view
has at most `72·|F|/γ` positions, which is `O(n^{1/m}·2^{fieldExp}/γ)`, with no `|F|^m/inputN`
factor and hence no `m^{Θ(m)}`.  Compare `packaged_ge_dilution_mul_honest`. -/
theorem bundledPhysicalGeneralFullQueryCountTiled_le_field (F : Type) [Field F] [Fintype F]
    (h : ℕ) (hh : h ≤ Fintype.card F) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) :
    ((bundledPhysicalGeneralFullQueryCountTiled
        (generalWindowInputWidth (bundledPhysicalGeneralQueryCount F h + Fintype.card F) γ)
        F h : ℕ) : ℝ) ≤ 72 * (Fintype.card F : ℝ) / γ := by
  rw [bundledPhysicalGeneralFullQueryCountTiled_cast]
  exact generalWindowFixedWidth_le_field h F hh hγ0 hγ1

/-- The line's own input slot is never larger than the proof-side count `7|F| + h` (for injective
`inputPoint`), so `card_le_generalWindowInputWidth` applies on every line and the tiling of
`PCP.BGHSV04.General.Tiled.InputTiling` covers the slot throughout. -/
theorem proximityInputSlot_card_le_generalCarrier
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] {K n : ℕ} (h : ℕ)
    {direction : Y → (Fin (n + 1) → F)} {pivot : Y → Fin (n + 1)}
    {line : canonicalLineCarrier (F := F) pivot}
    {inputPoint : Fin K → (Fin (n + 1) → F)}
    (hinj : Function.Injective inputPoint) :
    Nat.card (proximityInputSlot direction pivot line inputPoint) ≤
      bundledPhysicalGeneralQueryCount F h + Fintype.card F := by
  have hslot := proximityInputSlot_card_le (direction := direction) (pivot := pivot)
    (line := line) (assignmentPoint := inputPoint) hinj
  rw [Nat.card_eq_fintype_card (α := F)] at hslot
  omega

/-- The global input or proof position addressed by one query of the tiled full carrier.  The
analogue of `bundledPhysicalGeneralFullQueryPositionRep`; only the input positions differ, reading
the tiling's image instead of the second component of `Fin rep × proximityInputSlot`. -/
def bundledPhysicalGeneralFullQueryPositionTiled (w : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K l n h : ℕ} (hK : 0 < K)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nodes : Fin h → F)
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (R : GeneralTestRandom F Y l n h pivot)
    (q : bundledPhysicalGeneralFullQuerySlotTiled w F h) :
    Fin (K + bundledProofLength F (n + 1)) :=
  match q with
  | Sum.inl q =>
      Fin.natAdd K (bundledPhysicalGeneralQueryPosition direction pivot nodes R.1 R.2 q)
  | Sum.inr (Sum.inl t) =>
      Fin.natAdd K (bundledProofPosition
        (canonicalLinePoint direction pivot R.1.lowLine t))
  | Sum.inr (Sum.inr i) =>
      Fin.castAdd (bundledProofLength F (n + 1))
        (proximityInputTileIndex w hK direction pivot R.1.lowLine inputPoint i)

end

end
end PCP.BGHSV04
