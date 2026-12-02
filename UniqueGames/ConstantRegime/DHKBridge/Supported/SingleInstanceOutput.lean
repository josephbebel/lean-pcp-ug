import UniqueGames.ConstantRegime.MixedGrassmann.Concrete.GapOutputF2
import UniqueGames.ConstantRegime.DHKBridge.Supported.NoCaseConcreteGame

/-!
# Single-instance gap output for the supported route (note §12–§13)

`supportedGapOutput_of_constantGapBounds` assembles **any** finite Unique-Games game into a
`LongCodeCompressedUGGapOutput` whose base soundness is the **supported** constant gap
`s0 = 1 − (3/4)·wP` (rather than the singleton route's `1 − (3/16)·wP`), from the two endpoint
hypotheses that are literally the structure's two proof fields:

* `hcomplete` — YES completeness (`p → ∃ ℓ, 1 − ε < game.val ℓ`), and
* `hno`       — NO soundness (`¬p → ∀ ℓ, game.val ℓ ≤ s0`).

Keeping the game abstract (with its `Fintype` instances as hypotheses) avoids re-synthesizing the
`Fintype` of the concrete nested-sum edge type at definition time; the concrete instantiation in the
family layer supplies the concrete game and its instances.  `hno` is produced per labeling by
`SupportedNoCaseConcreteGame.supported_concreteGame_val_le_constantGap` once the supported-DHK
decoding seam is discharged; `hcomplete` by the honest-prover completeness.

No `axiom`, no `sorry`.
-/

namespace UniqueGames.ConstantRegime
namespace SupportedSingleInstanceOutput

noncomputable section

/--
**Single-instance supported gap output (note §12).** Package a finite UG game with the supported
constant gap `s0 = 1 − (3/4)·wP` from YES completeness and NO soundness. -/
def supportedGapOutput_of_constantGapBounds
    {p : Prop}
    {V Label E : Type} [Fintype V] [Fintype Label] [Fintype E]
    (game : Games.Unique.UG V Label E)
    {K ε : ℝ}
    (hcomplete : p → ∃ ℓ : V → Label, 1 - ε < game.val ℓ)
    (hno :
      ¬ p →
        ∀ ℓ : V → Label,
          game.val ℓ ≤ 1 - 3 * mixedGrassmannChosenProjectionWeight K / 4) :
    LongCodeCompressedUGGapOutput p ε
      (1 - 3 * mixedGrassmannChosenProjectionWeight K / 4) where
  V := V
  Label := Label
  E := E
  fintypeV := by infer_instance
  fintypeLabel := by infer_instance
  fintypeE := by infer_instance
  game := game
  completeness := hcomplete
  soundness := hno

end

end SupportedSingleInstanceOutput
end UniqueGames.ConstantRegime
