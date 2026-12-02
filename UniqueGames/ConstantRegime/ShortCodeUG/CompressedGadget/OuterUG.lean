import UniqueGames.ConstantRegime.ShortCodeUG.CompressedGadget.Soundness

/-!
# UniqueGames.ConstantRegime.ShortCodeUG.CompressedGadget.OuterUG

Outer-UG interface for the one-third mixed-slice compressed gadget.

`LongCodeOuterGapReductionFamily` is the outer interface for the expanded shortcode verifier.  The
mixed-slice compressed gadget in `Slice.UniqueTester.mixUG` consumes a weighted Unique-Games instance directly.
This file isolates that direct outer-UG input and packages it into the mixed-slice compressed gap
model.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

/-- A weighted outer Unique-Games instance with the slice parameters used by `Slice.UniqueTester.mixUG`. -/
structure LongCodeCompressedMixedSliceOuterUGInstance where
  n : ℕ
  r : ℕ
  hr : 0 < r
  hrn : r ≤ n
  V : Type
  Label : Type
  E : Type
  fintypeV : Fintype V
  decidableEqV : DecidableEq V
  fintypeLabel : Fintype Label
  decidableEqLabel : DecidableEq Label
  nonemptyLabel : Nonempty Label
  fintypeE : Fintype E
  constr : E → Games.Unique.Constraint V Label
  w : E → NNReal
  hposW :
    letI : Fintype E := fintypeE
    (0 : ℝ) < (Slice.UniqueTester.totalWeight (E := E) w : ℝ)

namespace LongCodeCompressedMixedSliceOuterUGInstance

/-- The weighted outer `Games.Unique.UG` attached to a compressed mixed-slice input instance. -/
def outerUG (I : LongCodeCompressedMixedSliceOuterUGInstance) :
    Games.Unique.UG I.V I.Label I.E := by
  letI : Fintype I.E := I.fintypeE
  exact Slice.UniqueTester.outerUG (constr := I.constr) (w := I.w)

/-- The mixed-slice cardinality bound attached to this outer-UG input. -/
def cardinalityBound (I : LongCodeCompressedMixedSliceOuterUGInstance) : ℕ :=
  letI : Fintype I.V := I.fintypeV
  letI : Fintype I.Label := I.fintypeLabel
  letI : Fintype I.E := I.fintypeE
  longCodeCompressedMixedSliceCardinalityBound
    I.n I.r (Fintype.card I.V) (Fintype.card I.Label) (Fintype.card I.E)

end LongCodeCompressedMixedSliceOuterUGInstance

/--
An abstract outer-UG reduction family in the exact shape consumed by the mixed-slice compressed
gadget.  YES instances have value `1`; NO instances have value below every positive threshold.
-/
structure LongCodeCompressedMixedSliceOuterUGGapReductionFamily
    {Source : Type*} (IsYes : Source → Prop)
    (ordinarySize : Source → ℕ) where
  reduce : Source → LongCodeCompressedMixedSliceOuterUGInstance
  completeness :
    ∀ φ, IsYes φ →
      let I := reduce φ
      letI : Fintype I.E := I.fintypeE
      ∃ lab : I.V → I.Label,
        (Slice.UniqueTester.outerUG (constr := I.constr) (w := I.w)).val lab = 1
  soundness :
    ∀ ν : ℝ, 0 < ν →
      ∀ φ, ¬ IsYes φ →
        let I := reduce φ
        letI : Fintype I.E := I.fintypeE
        ∀ lab : I.V → I.Label,
          (Slice.UniqueTester.outerUG (constr := I.constr) (w := I.w)).val lab < ν
  sizeBound :
    ∀ φ, (reduce φ).cardinalityBound ≤ ordinarySize φ

/--
Turn a direct outer-UG reduction family into mixed-slice compressed gap instances for the
one-third tester.  This is the honest range of the current decoder theorem: to prove compressed
soundness `≤ δ`, we use the exclusion of compressed value `≥ 1 - epsSound`, so the supplied
relation is `1 - epsSound ≤ δ`.
-/
def compressed_mixedSlice_gapFamilyModel_of_outerUGGapReduction
    {Source : Type*} {IsYes : Source → Prop}
    {ordinarySize : Source → ℕ}
    (family :
      LongCodeCompressedMixedSliceOuterUGGapReductionFamily IsYes ordinarySize)
    {ε δ epsSound : ℝ}
    (hε : 0 < ε)
    (hδ : 1 - epsSound ≤ δ)
    (houterThreshold : 0 < 1 - 9 * epsSound) :
    LongCodeCompressedMixedSliceGapFamilyModel IsYes ordinarySize ε δ where
  instData φ := by
    let I := family.reduce φ
    letI : Fintype I.V := I.fintypeV
    letI : DecidableEq I.V := I.decidableEqV
    letI : Fintype I.Label := I.fintypeLabel
    letI : DecidableEq I.Label := I.decidableEqLabel
    letI : Nonempty I.Label := I.nonemptyLabel
    letI : Fintype I.E := I.fintypeE
    exact
      longCodeCompressedMixedSliceOneThirdGapInstance_of_outerUG_value_one_and_soundness
        (p := IsYes φ) (ε := ε) (δ := δ) (epsSound := epsSound)
        (n := I.n) (r := I.r) (V := I.V) (Label := I.Label) (E := I.E)
        hε I.hr I.hrn I.constr I.w I.hposW hδ
        (by
          intro hyes
          exact family.completeness φ hyes)
        (by
          intro hno lab
          exact family.soundness (1 - 9 * epsSound) houterThreshold φ hno lab)
  sizeBound φ := by
    change (family.reduce φ).cardinalityBound ≤ ordinarySize φ
    exact family.sizeBound φ

/--
The same direct outer-UG bridge, converted all the way to the generic compressed-output family
interface used by `LongCodeCompressedGadgetFixedParameterBridge`.
-/
def compressed_mixedSlice_outputFamily_of_outerUGGapReduction
    {Source : Type*} {IsYes : Source → Prop}
    {ordinarySize : Source → ℕ}
    (family :
      LongCodeCompressedMixedSliceOuterUGGapReductionFamily IsYes ordinarySize)
    {ε δ epsSound : ℝ}
    (hε : 0 < ε)
    (hδ : 1 - epsSound ≤ δ)
    (houterThreshold : 0 < 1 - 9 * epsSound) :
    LongCodeCompressedUGGapOutputFamily IsYes ordinarySize ε δ :=
  (compressed_mixedSlice_gapFamilyModel_of_outerUGGapReduction
    family hε hδ houterThreshold).toCompressedFamily

/--
Constant-gap mixed-slice bridge.  The all-values soundness theorem improves the direct
mixed-slice route from a near-`1` exclusion to soundness for every `δ > 2 / 3`.
-/
def compressed_mixedSlice_constantGapFamilyModel_of_outerUGGapReduction
    {Source : Type*} {IsYes : Source → Prop}
    {ordinarySize : Source → ℕ}
    (family :
      LongCodeCompressedMixedSliceOuterUGGapReductionFamily IsYes ordinarySize)
    {ε δ : ℝ}
    (hε : 0 < ε)
    (hδ : (2 : ℝ) / 3 < δ) :
    LongCodeCompressedMixedSliceGapFamilyModel IsYes ordinarySize ε δ where
  instData φ := by
    let I := family.reduce φ
    letI : Fintype I.V := I.fintypeV
    letI : DecidableEq I.V := I.decidableEqV
    letI : Fintype I.Label := I.fintypeLabel
    letI : DecidableEq I.Label := I.decidableEqLabel
    letI : Nonempty I.Label := I.nonemptyLabel
    letI : Fintype I.E := I.fintypeE
    let oneThird : NNReal := ⟨(1 / 3 : ℝ), by positivity⟩
    have hsum : oneThird + oneThird + oneThird = 1 := by
      apply Subtype.ext
      change (1 / 3 : ℝ) + (1 / 3 : ℝ) + (1 / 3 : ℝ) = (1 : ℝ)
      norm_num
    refine
      longCodeCompressedMixedSliceGapInstance_of_outerUG_value_one
        (p := IsYes φ) (ε := ε) (δ := δ) (n := I.n) (r := I.r)
        (V := I.V) (Label := I.Label) (E := I.E)
        hε I.hr I.hrn (pEdge := oneThird) (pU := oneThird) (pV := oneThird)
        hsum I.constr I.w I.hposW ?_ ?_
    · intro hyes
      exact family.completeness φ hyes
    · intro hno ℓ
      let ν : ℝ := 3 * δ - 2
      have hν_pos : 0 < ν := by
        dsimp [ν]
        linarith
      have houterLe :
          ∀ lab : I.V → I.Label,
            (Slice.UniqueTester.outerUG (constr := I.constr) (w := I.w)).val lab ≤ ν := by
        intro lab
        exact le_of_lt (family.soundness ν hν_pos φ hno lab)
      have hmix :=
        compressed_gadget_mixed_slice_soundness_two_thirds_of_outer_soundness
          (n := I.n) (r := I.r) (V := I.V) (Label := I.Label) (E := I.E)
          (ν := ν) I.hr I.hrn I.constr I.w I.hposW houterLe ℓ
      have htarget : (2 + ν) / 3 = δ := by
        dsimp [ν]
        ring
      exact hmix.trans_eq htarget
  sizeBound φ := by
    change (family.reduce φ).cardinalityBound ≤ ordinarySize φ
    exact family.sizeBound φ

/-- Constant-gap mixed-slice bridge, converted to the generic compressed-output family. -/
def compressed_mixedSlice_constantGapOutputFamily_of_outerUGGapReduction
    {Source : Type*} {IsYes : Source → Prop}
    {ordinarySize : Source → ℕ}
    (family :
      LongCodeCompressedMixedSliceOuterUGGapReductionFamily IsYes ordinarySize)
    {ε δ : ℝ}
    (hε : 0 < ε)
    (hδ : (2 : ℝ) / 3 < δ) :
    LongCodeCompressedUGGapOutputFamily IsYes ordinarySize ε δ :=
  (compressed_mixedSlice_constantGapFamilyModel_of_outerUGGapReduction
    family hε hδ).toCompressedFamily

end

end UniqueGames.ConstantRegime
