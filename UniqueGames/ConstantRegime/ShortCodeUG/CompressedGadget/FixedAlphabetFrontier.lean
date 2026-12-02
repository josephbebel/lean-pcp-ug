import UniqueGames.ConstantRegime.ShortCodeUG.CompressedGadget.RepetitionFrontier

/-!
# UniqueGames.ConstantRegime.ShortCodeUG.CompressedGadget.FixedAlphabetFrontier

Fixed-alphabet bookkeeping for compressed Unique-Games frontiers.

The generic compressed gap interface bounds vertex, label, and edge counts by the ordinary source
size.  For the standard Unique Games conjecture route, the label alphabet must instead be bounded
independently of the source instance, with dependence only on verifier parameters.  This file
records that extra obligation and shows that the mixed-slice constant-gap bridge preserves a
fixed outer label alphabet.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

/-- A compressed UG gap-output family with a source-independent label bound. -/
structure LongCodeCompressedUGGapOutputFamilyFixedAlphabet
    {Source : Type*} (IsYes : Source → Prop)
    (ordinarySize : Source → ℕ) (ε δ : ℝ) where
  family : LongCodeCompressedUGGapOutputFamily IsYes ordinarySize ε δ
  labelBound : ℕ
  labelCardBound :
    ∀ φ,
      let out := family.output φ
      letI : Fintype out.Label := out.fintypeLabel
      Fintype.card out.Label ≤ labelBound

/-- A mixed-slice gap-family model with a source-independent label bound. -/
structure LongCodeCompressedMixedSliceGapFamilyModelFixedAlphabet
    {Source : Type*} (IsYes : Source → Prop)
    (ordinarySize : Source → ℕ) (ε δ : ℝ) where
  model : LongCodeCompressedMixedSliceGapFamilyModel IsYes ordinarySize ε δ
  labelBound : ℕ
  labelCardBound :
    ∀ φ,
      let inst := model.instData φ
      letI : Fintype inst.Label := inst.fintypeLabel
      Fintype.card inst.Label ≤ labelBound

namespace LongCodeCompressedMixedSliceGapFamilyModelFixedAlphabet

/-- Forget the mixed-slice shape while preserving the fixed-alphabet bound. -/
def toCompressedFixedAlphabetFamily
    {Source : Type*} {IsYes : Source → Prop}
    {ordinarySize : Source → ℕ} {ε δ : ℝ}
    (fixed :
      LongCodeCompressedMixedSliceGapFamilyModelFixedAlphabet IsYes ordinarySize ε δ) :
    LongCodeCompressedUGGapOutputFamilyFixedAlphabet IsYes ordinarySize ε δ where
  family := fixed.model.toCompressedFamily
  labelBound := fixed.labelBound
  labelCardBound := by
    intro φ
    dsimp [LongCodeCompressedMixedSliceGapFamilyModel.toCompressedFamily,
      LongCodeCompressedMixedSliceGapInstance.toCompressedOutput]
    exact fixed.labelCardBound φ

end LongCodeCompressedMixedSliceGapFamilyModelFixedAlphabet

/--
Outer-UG mixed-slice reduction family with a fixed output alphabet.  The mixed-slice gadget labels
query vertices by the same label type as the outer UG instance, so this is the exact extra
assumption needed for the current compressed agreement route to have source-independent labels.
-/
structure LongCodeCompressedMixedSliceOuterUGGapReductionFamilyFixedAlphabet
    {Source : Type*} (IsYes : Source → Prop)
    (ordinarySize : Source → ℕ) where
  family : LongCodeCompressedMixedSliceOuterUGGapReductionFamily IsYes ordinarySize
  labelBound : ℕ
  labelCardBound :
    ∀ φ,
      let I := family.reduce φ
      letI : Fintype I.Label := I.fintypeLabel
      Fintype.card I.Label ≤ labelBound

/-- Constant-gap mixed-slice bridge with fixed-alphabet bookkeeping preserved. -/
def compressed_mixedSlice_constantGapFixedAlphabetFamilyModel_of_outerUGGapReduction
    {Source : Type*} {IsYes : Source → Prop}
    {ordinarySize : Source → ℕ}
    (fixed :
      LongCodeCompressedMixedSliceOuterUGGapReductionFamilyFixedAlphabet IsYes ordinarySize)
    {ε δ : ℝ}
    (hε : 0 < ε)
    (hδ : (2 : ℝ) / 3 < δ) :
    LongCodeCompressedMixedSliceGapFamilyModelFixedAlphabet IsYes ordinarySize ε δ where
  model :=
    compressed_mixedSlice_constantGapFamilyModel_of_outerUGGapReduction
      fixed.family hε hδ
  labelBound := fixed.labelBound
  labelCardBound := by
    intro φ
    dsimp [compressed_mixedSlice_constantGapFamilyModel_of_outerUGGapReduction]
    exact fixed.labelCardBound φ

/-- Generic compressed constant-gap output with fixed-alphabet bookkeeping. -/
def compressed_mixedSlice_constantGapFixedAlphabetOutputFamily_of_outerUGGapReduction
    {Source : Type*} {IsYes : Source → Prop}
    {ordinarySize : Source → ℕ}
    (fixed :
      LongCodeCompressedMixedSliceOuterUGGapReductionFamilyFixedAlphabet IsYes ordinarySize)
    {ε δ : ℝ}
    (hε : 0 < ε)
    (hδ : (2 : ℝ) / 3 < δ) :
    LongCodeCompressedUGGapOutputFamilyFixedAlphabet IsYes ordinarySize ε δ :=
  (compressed_mixedSlice_constantGapFixedAlphabetFamilyModel_of_outerUGGapReduction
    fixed hε hδ).toCompressedFixedAlphabetFamily

/--
Parallel repetition theorem with fixed-alphabet accounting.  This extends the ordinary compressed
UG repetition interface by bounding the repeated label alphabet from a source-independent base
label bound.
-/
structure UniqueGamesParallelRepetitionFixedAlphabetTheorem extends
    UniqueGamesParallelRepetitionTheorem where
  repeatedLabelBound : ℝ → ℝ → ℕ → ℕ
  amplify_label_size :
    ∀ {p : Prop} {ε s δ : ℝ}
      (hδ : 0 < δ) (hs : s < 1)
      (out : LongCodeCompressedUGGapOutput p ε s) {L : ℕ},
        (letI : Fintype out.Label := out.fintypeLabel;
          Fintype.card out.Label ≤ L) →
        let out' := amplify hδ hs out
        letI : Fintype out'.Label := out'.fintypeLabel
        Fintype.card out'.Label ≤ repeatedLabelBound s δ L

namespace UniqueGamesParallelRepetitionFixedAlphabetTheorem

/-- Apply fixed-alphabet parallel repetition pointwise to a fixed-alphabet output family. -/
def amplifyFixedAlphabetFamily
    (hPR : UniqueGamesParallelRepetitionFixedAlphabetTheorem)
    {Source : Type*} {IsYes : Source → Prop}
    {ordinarySize : Source → ℕ} {ε s δ : ℝ}
    (family : LongCodeCompressedUGGapOutputFamilyFixedAlphabet IsYes ordinarySize ε s)
    (hδ : 0 < δ) (hs : s < 1) :
    LongCodeCompressedUGGapOutputFamilyFixedAlphabet IsYes
      (fun φ => hPR.repeatedSize s δ (ordinarySize φ)) ε δ where
  family := hPR.toUniqueGamesParallelRepetitionTheorem.amplifyFamily family.family hδ hs
  labelBound := hPR.repeatedLabelBound s δ family.labelBound
  labelCardBound := by
    intro φ
    exact hPR.amplify_label_size hδ hs (family.family.output φ) (family.labelCardBound φ)

end UniqueGamesParallelRepetitionFixedAlphabetTheorem

/--
Fixed-alphabet small-soundness bridge from the constant-gap mixed-slice route, conditional on a
parallel-repetition theorem that also tracks label alphabets.
-/
def compressed_mixedSlice_smallDeltaFixedAlphabet_of_constantGap_and_parallelRepetition
    {Source : Type*} {IsYes : Source → Prop}
    {ordinarySize : Source → ℕ}
    (fixed :
      LongCodeCompressedMixedSliceOuterUGGapReductionFamilyFixedAlphabet IsYes ordinarySize)
    (hPR : UniqueGamesParallelRepetitionFixedAlphabetTheorem)
    {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) :
    LongCodeCompressedUGGapOutputFamilyFixedAlphabet IsYes
      (fun φ => hPR.repeatedSize (3 / 4 : ℝ) δ (ordinarySize φ)) ε δ := by
  have hs23 : (2 : ℝ) / 3 < 3 / 4 := by
    norm_num
  have hs1 : (3 / 4 : ℝ) < 1 := by
    norm_num
  exact
    hPR.amplifyFixedAlphabetFamily
      (compressed_mixedSlice_constantGapFixedAlphabetOutputFamily_of_outerUGGapReduction
        fixed hε hs23)
      hδ hs1

end

end UniqueGames.ConstantRegime
