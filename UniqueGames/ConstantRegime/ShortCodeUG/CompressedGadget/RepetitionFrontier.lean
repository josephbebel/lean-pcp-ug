import UniqueGames.ConstantRegime.ShortCodeUG.CompressedGadget.OuterUG

/-!
# UniqueGames.ConstantRegime.ShortCodeUG.CompressedGadget.RepetitionFrontier

Abstract parallel-repetition frontier for compressed Unique-Games outputs.

The mixed-slice compressed gadget now gives a real constant gap, but only above the intrinsic
two-thirds agreement baseline.  This file isolates the additional theorem needed to turn that
constant-gap output into arbitrary small soundness: a parallel-repetition operator on native
finite Unique-Games gap outputs, together with its size bound.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

/--
Abstract Unique-Games parallel repetition for the generic compressed output interface.

`repeatedSize s δ B` is the resulting size budget after amplifying a game of soundness `s < 1`
and size budget `B` down to target soundness `δ > 0`.  The structure deliberately does not expose
the concrete tensor-product construction; it records exactly the transformation needed by the
compressed mixed-slice route.
-/
structure UniqueGamesParallelRepetitionTheorem where
  repeatedSize : ℝ → ℝ → ℕ → ℕ
  amplify :
    ∀ {p : Prop} {ε s δ : ℝ},
      0 < δ →
      s < 1 →
      LongCodeCompressedUGGapOutput p ε s →
      LongCodeCompressedUGGapOutput p ε δ
  amplify_size :
    ∀ {p : Prop} {ε s δ : ℝ}
      (hδ : 0 < δ) (hs : s < 1)
      (out : LongCodeCompressedUGGapOutput p ε s) {B : ℕ},
        LongCodeCompressedUGGapOutputSizeBounds out B →
        LongCodeCompressedUGGapOutputSizeBounds
          (amplify hδ hs out) (repeatedSize s δ B)

namespace UniqueGamesParallelRepetitionTheorem

/-- Apply abstract parallel repetition pointwise to a compressed output family. -/
def amplifyFamily
    (hPR : UniqueGamesParallelRepetitionTheorem)
    {Source : Type*} {IsYes : Source → Prop}
    {ordinarySize : Source → ℕ} {ε s δ : ℝ}
    (family : LongCodeCompressedUGGapOutputFamily IsYes ordinarySize ε s)
    (hδ : 0 < δ) (hs : s < 1) :
    LongCodeCompressedUGGapOutputFamily IsYes
      (fun φ => hPR.repeatedSize s δ (ordinarySize φ)) ε δ where
  output φ := hPR.amplify hδ hs (family.output φ)
  sizeBounds φ := hPR.amplify_size hδ hs (family.output φ) (family.sizeBounds φ)

end UniqueGamesParallelRepetitionTheorem

/--
Conditional small-soundness bridge from the constant-gap mixed-slice route.

The base mixed-slice soundness is fixed here at `3 / 4`, safely above the two-thirds barrier and
below `1`.  Parallel repetition then reduces soundness to any target `δ > 0`; the output size
budget is whatever the abstract repetition theorem assigns to that base gap and target.
-/
def compressed_mixedSlice_smallDelta_of_constantGap_and_parallelRepetition
    {Source : Type*} {IsYes : Source → Prop}
    {ordinarySize : Source → ℕ}
    (family :
      LongCodeCompressedMixedSliceOuterUGGapReductionFamily IsYes ordinarySize)
    (hPR : UniqueGamesParallelRepetitionTheorem)
    {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) :
    LongCodeCompressedUGGapOutputFamily IsYes
      (fun φ => hPR.repeatedSize (3 / 4 : ℝ) δ (ordinarySize φ)) ε δ := by
  have hs23 : (2 : ℝ) / 3 < 3 / 4 := by
    norm_num
  have hs1 : (3 / 4 : ℝ) < 1 := by
    norm_num
  exact
    hPR.amplifyFamily
      (compressed_mixedSlice_constantGapOutputFamily_of_outerUGGapReduction
        (ordinarySize := ordinarySize) family hε hs23)
      hδ hs1

end

end UniqueGames.ConstantRegime
