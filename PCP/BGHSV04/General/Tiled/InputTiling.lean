import PCP.BGHSV04.General.Tiled.ResidueTiling
import PCP.BGHSV04.General.Window.FixedInputWidth

/-!
# Fixed-width input queries for the proximity test

In the verifier of Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan (*Robust PCPs of Proximity*, §8) the
input oracle is read at the input locations on the sampled line. The repeated query slot
`proximityInputSlotRep rep … = Fin rep × proximityInputSlot …` reads each location `rep` times, so
its cardinality `rep · |slot|` depends on the line, and a uniform `PCPPVerifier` query count must
charge the worst case `|slot| ≤ |F|`. `PCP.BGHSV04.General.Window.RepetitionWidth` analyses the
cost of that substitution.

This file fixes the number of input queries instead: `proximityInputSlotTiled w = Fin w` query
positions, mapped onto the line's input slot by the residue tiling `finResidueTile`. The number of
input queries is then `w` on every line.

The tiling is not exactly balanced, and `relativeDistance_proximityInputWidth_ge` bounds the
effect: at the §8.3 width `w = generalWindowInputWidth C γ = ⌈6C/γ⌉` the Claim-8.5 input-repair
distance decreases by at most `γ/6`.
-/

namespace PCP.BGHSV04
section

open PCP.MRLowDegree

noncomputable section

/-- The tiled input slot: a line-independent number `w` of input query positions. Compare
`proximityInputSlotRep rep … = Fin rep × proximityInputSlot …`, whose size depends on the line. -/
abbrev proximityInputSlotTiled (w : ℕ) : Type := Fin w

/-- The Proximity query slot at a fixed input width: the canonical line plus `w` input positions.
Compare `proximityQuerySlotRep`. -/
abbrev proximityQuerySlotTiled (w : ℕ) (F : Type) : Type := F ⊕ proximityInputSlotTiled w

/-- The tiled input slot has `w` elements on every line, so the query count does not involve
`Nat.card (proximityInputSlot …)` or its worst case `|F|`. -/
theorem proximityInputSlotTiled_card (w : ℕ) : Nat.card (proximityInputSlotTiled w) = w := by
  simp

/-- The tiling of the sampled line's input slot by `w` query positions: position `i` reads the
slot element of index `i mod |slot|` (`finResidueTile`). -/
def proximityInputTiling (w : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] {K n : ℕ}
    {direction : Y → (Fin (n + 1) → F)} {pivot : Y → Fin (n + 1)}
    {line : canonicalLineCarrier (F := F) pivot}
    {assignmentPoint : Fin K → (Fin (n + 1) → F)}
    [Fintype (proximityInputSlot direction pivot line assignmentPoint)]
    [Nonempty (proximityInputSlot direction pivot line assignmentPoint)] :
    proximityInputSlotTiled w → proximityInputSlot direction pivot line assignmentPoint :=
  finResidueTile _ w

/-- Every input location on the line is addressed, as soon as there are at least as many positions
as locations.  `card_le_generalWindowInputWidth` supplies the hypothesis at the §8.3 width. -/
theorem proximityInputTiling_surjective (w : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] {K n : ℕ}
    {direction : Y → (Fin (n + 1) → F)} {pivot : Y → Fin (n + 1)}
    {line : canonicalLineCarrier (F := F) pivot}
    {assignmentPoint : Fin K → (Fin (n + 1) → F)}
    [Fintype (proximityInputSlot direction pivot line assignmentPoint)]
    [Nonempty (proximityInputSlot direction pivot line assignmentPoint)]
    (hw : Fintype.card (proximityInputSlot direction pivot line assignmentPoint) ≤ w) :
    Function.Surjective (proximityInputTiling (w := w)
      (direction := direction) (pivot := pivot) (line := line)
      (assignmentPoint := assignmentPoint)) :=
  finResidueTile_surjective hw

/-- The global input coordinate that tiled position `i` reads on `line`: the input coordinate of
the slot element `proximityInputTiling` assigns to `i`, or coordinate `0` if the line's input slot
is empty. Lines with empty input slot are excluded by the good-line event, so they carry no
Claim-8.5 obligation. -/
def proximityInputTileIndex (w : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] {K n : ℕ}
    (hK : 0 < K)
    (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
    (line : canonicalLineCarrier (F := F) pivot)
    (assignmentPoint : Fin K → (Fin (n + 1) → F))
    (i : proximityInputSlotTiled w) : Fin K :=
  letI : Fintype (proximityInputSlot direction pivot line assignmentPoint) := Fintype.ofFinite _
  letI : Decidable (Nonempty (proximityInputSlot direction pivot line assignmentPoint)) :=
    Classical.propDecidable _
  if hne : Nonempty (proximityInputSlot direction pivot line assignmentPoint) then
    letI := hne
    (finResidueTile (proximityInputSlot direction pivot line assignmentPoint) w i).1
  else ⟨0, hK⟩

/-! ### The Claim-8.5 input-repair distance at a fixed width -/

/-- The tiling's imbalance at the §8.3 width is at most `γ/6`: the width `⌈6C/γ⌉` exceeds `6/γ`
times the largest possible slot. -/
theorem generalWindowInputWidth_slot_ratio_le {C K : ℕ} {γ : ℝ} (hγ0 : 0 < γ) (hC : 0 < C)
    (hKC : K ≤ C) :
    (K : ℝ) / (generalWindowInputWidth C γ : ℝ) ≤ γ / 6 := by
  have hCr : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC
  have hKr : (K : ℝ) ≤ (C : ℝ) := by exact_mod_cast hKC
  have hW : 6 * (C : ℝ) / γ ≤ (generalWindowInputWidth C γ : ℝ) :=
    generalWindowInputWidth_ge (C := C) (γ := γ)
  have hW0 : (0 : ℝ) < (generalWindowInputWidth C γ : ℝ) :=
    lt_of_lt_of_le (by positivity) hW
  rw [div_le_div_iff₀ hW0 (by norm_num)]
  rw [div_le_iff₀ hγ0] at hW
  nlinarith [hW, hKr, hγ0.le]

/-- **The Claim-8.5 input-repair distance with fixed-width input queries.**  If the line's input
slot is nonempty with at most `C` elements and `0 < γ < 1/2`, then tiling it by
`generalWindowInputWidth C γ = ⌈6C/γ⌉` positions decreases the relative distance between two words
`x`, `y` on the slot by at most `γ/6`. This is the slack of the §8.3 input share `1 - γ/6`
(`generalWindowInputWidth_inputShare`).

Compare `relativeDistance_repeat_eq`, an equality, because the repetition `Fin rep × slot` is
exactly balanced; a fixed width cannot be exactly balanced on every line. -/
theorem relativeDistance_proximityInputWidth_ge {A : Type*} [Fintype A] [DecidableEq A]
    {C : ℕ} {γ : ℝ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] {K n : ℕ}
    {direction : Y → (Fin (n + 1) → F)} {pivot : Y → Fin (n + 1)}
    {line : canonicalLineCarrier (F := F) pivot}
    {assignmentPoint : Fin K → (Fin (n + 1) → F)}
    [Fintype (proximityInputSlot direction pivot line assignmentPoint)]
    [DecidableEq (proximityInputSlot direction pivot line assignmentPoint)]
    [Nonempty (proximityInputSlot direction pivot line assignmentPoint)]
    (hγ0 : 0 < γ) (hC : 0 < C) (hγ1 : γ < 1 / 2)
    (hslotC : Fintype.card (proximityInputSlot direction pivot line assignmentPoint) ≤ C)
    (x y : proximityInputSlot direction pivot line assignmentPoint → A) :
    PCP.RobustLTC.relativeDistance x y - γ / 6 ≤
      PCP.RobustLTC.relativeDistance
        (fun i : proximityInputSlotTiled (generalWindowInputWidth C γ) =>
          x (proximityInputTiling _ i))
        (fun i : proximityInputSlotTiled (generalWindowInputWidth C γ) =>
          y (proximityInputTiling _ i)) := by
  have hwidth : Fintype.card (proximityInputSlot direction pivot line assignmentPoint) ≤
      generalWindowInputWidth C γ := by
    have := card_le_generalWindowInputWidth (C := C)
      (K := Fintype.card (proximityInputSlot direction pivot line assignmentPoint))
      hslotC hγ0 hγ1
    exact_mod_cast this
  have hratio := generalWindowInputWidth_slot_ratio_le (C := C)
    (K := Fintype.card (proximityInputSlot direction pivot line assignmentPoint)) hγ0 hC hslotC
  have htile := relativeDistance_finResidueTile_ge
    (S := proximityInputSlot direction pivot line assignmentPoint) (A := A) hwidth x y
  exact le_trans (by linarith) htile

end

end
end PCP.BGHSV04
