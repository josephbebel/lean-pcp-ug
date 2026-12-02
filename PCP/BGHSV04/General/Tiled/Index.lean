import PCP.BGHSV04.General.Tiled.Verifier

/-!
# The tiled address map agrees with the tiling

`proximityInputTileIndex` is the address function used by the tiled verifier's query map. It is
defined on every line, sending every position to input coordinate `0` on lines whose input slot is
empty. `proximityInputTiling` is the tiling used in the proof of Claim 8.5, defined only when the
slot is nonempty. This file proves that the two agree on every line whose input slot is nonempty
(`proximityInputTileIndex_eq`).

The two differ only in the `Fintype` instance on the slot: `proximityInputTileIndex` uses
`Fintype.ofFinite`, `proximityInputTiling` takes the instance as a parameter. Since `Fintype` is a
subsingleton, the proof is `congr` on that argument.
-/

namespace PCP.BGHSV04
section

open PCP.MRLowDegree

noncomputable section

/-- On a line whose input slot is nonempty the total address map agrees with the tiling. -/
theorem proximityInputTileIndex_eq (w : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] {K n : ℕ}
    (hK : 0 < K)
    {direction : Y → (Fin (n + 1) → F)} {pivot : Y → Fin (n + 1)}
    {line : canonicalLineCarrier (F := F) pivot}
    {inputPoint : Fin K → (Fin (n + 1) → F)}
    [Fintype (proximityInputSlot direction pivot line inputPoint)]
    [Nonempty (proximityInputSlot direction pivot line inputPoint)]
    (i : proximityInputSlotTiled w) :
    proximityInputTileIndex w hK direction pivot line inputPoint i =
      (proximityInputTiling w (direction := direction) (pivot := pivot) (line := line)
        (assignmentPoint := inputPoint) i).1 := by
  classical
  have hne : Nonempty (proximityInputSlot direction pivot line inputPoint) := inferInstance
  simp only [proximityInputTileIndex, proximityInputTiling, dite_eq_left hne]
  congr
  exact Subsingleton.elim _ _

end

end
end PCP.BGHSV04
