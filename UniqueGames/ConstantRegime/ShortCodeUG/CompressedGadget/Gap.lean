import UniqueGames.ConstantRegime.ShortCodeUG.CompressedGadget.Size

/-!
# UniqueGames.ConstantRegime.ShortCodeUG.CompressedGadget.Gap

Gap-model interface for the mixed-slice compressed gadget.

`UniqueGames.ConstantRegime.ShortCodeUG.CompressedGadget.Size` fixes the finite types and cardinality
bound for the mixed-slice candidate.  This file uses the corresponding `Slice.UniqueTester.mixUG` game.
The completeness and soundness estimates are explicit assumptions, which it packages with
the size bounds into the compressed-gadget construction interface.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

/-- A concrete mixed-slice compressed gap instance, using the actual `Slice.UniqueTester.mixUG` game. -/
structure LongCodeCompressedMixedSliceGapInstance
    (p : Prop) (ε δ : ℝ) where
  n : ℕ
  r : ℕ
  V : Type
  Label : Type
  E : Type
  fintypeV : Fintype V
  decidableEqV : DecidableEq V
  fintypeLabel : Fintype Label
  decidableEqLabel : DecidableEq Label
  nonemptyLabel : Nonempty Label
  fintypeE : Fintype E
  edgeProb : NNReal
  leftConsistencyProb : NNReal
  rightConsistencyProb : NNReal
  constr : E → Games.Unique.Constraint V Label
  w : E → NNReal
  completeness :
    letI : Fintype V := fintypeV
    letI : DecidableEq V := decidableEqV
    letI : Fintype Label := fintypeLabel
    letI : DecidableEq Label := decidableEqLabel
    letI : Nonempty Label := nonemptyLabel
    letI : Fintype E := fintypeE
    p →
      ∃ A : Slice.UniqueTester.Oracle n r V Label,
        1 - ε <
          (Slice.UniqueTester.mixUG (n := n) (r := r) (V := V) (Label := Label) (E := E)
              edgeProb leftConsistencyProb rightConsistencyProb constr w).val
            (Slice.UniqueTester.labelingOfOracle (n := n) (r := r) (V := V) (Label := Label) A)
  soundness :
    letI : Fintype V := fintypeV
    letI : DecidableEq V := decidableEqV
    letI : Fintype Label := fintypeLabel
    letI : DecidableEq Label := decidableEqLabel
    letI : Nonempty Label := nonemptyLabel
    letI : Fintype E := fintypeE
    ¬ p →
      ∀ ℓ : Slice.UniqueTester.QVertex n r V → Label,
        (Slice.UniqueTester.mixUG (n := n) (r := r) (V := V) (Label := Label) (E := E)
            edgeProb leftConsistencyProb rightConsistencyProb constr w).val ℓ ≤ δ

/-- The native `Slice.UniqueTester.mixUG` game carried by a mixed-slice compressed gap instance. -/
def LongCodeCompressedMixedSliceGapInstance.mixedUG
    {p : Prop} {ε δ : ℝ}
    (inst : LongCodeCompressedMixedSliceGapInstance p ε δ) :
    Games.Unique.UG (Slice.UniqueTester.QVertex inst.n inst.r inst.V) inst.Label (Slice.UniqueTester.MixEdge inst.n inst.r inst.E) := by
  letI : Fintype inst.V := inst.fintypeV
  letI : DecidableEq inst.V := inst.decidableEqV
  letI : Fintype inst.Label := inst.fintypeLabel
  letI : DecidableEq inst.Label := inst.decidableEqLabel
  letI : Nonempty inst.Label := inst.nonemptyLabel
  letI : Fintype inst.E := inst.fintypeE
  exact
    Slice.UniqueTester.mixUG (n := inst.n) (r := inst.r) (V := inst.V) (Label := inst.Label)
      (E := inst.E) inst.edgeProb inst.leftConsistencyProb inst.rightConsistencyProb
      inst.constr inst.w

/-- Forget the concrete `Slice.UniqueTester.mixUG` instance into the generic compressed-output interface. -/
def LongCodeCompressedMixedSliceGapInstance.toCompressedOutput
    {p : Prop} {ε δ : ℝ}
    (inst : LongCodeCompressedMixedSliceGapInstance p ε δ) :
    LongCodeCompressedUGGapOutput p ε δ where
  V := Slice.UniqueTester.QVertex inst.n inst.r inst.V
  Label := inst.Label
  E := Slice.UniqueTester.MixEdge inst.n inst.r inst.E
  fintypeV := by
    let : Fintype inst.V := inst.fintypeV
    infer_instance
  fintypeLabel := inst.fintypeLabel
  fintypeE := by
    letI : Fintype inst.E := inst.fintypeE
    infer_instance
  game := inst.mixedUG
  completeness := by
    intro hp
    let : Fintype inst.V := inst.fintypeV
    let : DecidableEq inst.V := inst.decidableEqV
    let : Fintype inst.Label := inst.fintypeLabel
    let : DecidableEq inst.Label := inst.decidableEqLabel
    let : Nonempty inst.Label := inst.nonemptyLabel
    let : Fintype inst.E := inst.fintypeE
    rcases inst.completeness hp with ⟨A, hA⟩
    exact ⟨Slice.UniqueTester.labelingOfOracle (n := inst.n) (r := inst.r) (V := inst.V)
      (Label := inst.Label) A, hA⟩
  soundness := by
    intro hno ℓ
    let : Fintype inst.V := inst.fintypeV
    let : DecidableEq inst.V := inst.decidableEqV
    let : Fintype inst.Label := inst.fintypeLabel
    let : DecidableEq inst.Label := inst.decidableEqLabel
    let : Nonempty inst.Label := inst.nonemptyLabel
    let : Fintype inst.E := inst.fintypeE
    exact inst.soundness hno ℓ

/-- Cardinality bound naturally attached to a mixed-slice gap instance. -/
def LongCodeCompressedMixedSliceGapInstance.cardinalityBound
    {p : Prop} {ε δ : ℝ}
    (inst : LongCodeCompressedMixedSliceGapInstance p ε δ) : ℕ :=
  let : Fintype inst.V := inst.fintypeV
  let : Fintype inst.Label := inst.fintypeLabel
  let : Fintype inst.E := inst.fintypeE
  longCodeCompressedMixedSliceCardinalityBound
    inst.n inst.r (Fintype.card inst.V) (Fintype.card inst.Label) (Fintype.card inst.E)

/-- The concrete `Slice.UniqueTester.mixUG` compressed output satisfies the generic size interface. -/
theorem LongCodeCompressedMixedSliceGapInstance.toCompressedOutput_sizeBounds
    {p : Prop} {ε δ : ℝ}
    (inst : LongCodeCompressedMixedSliceGapInstance p ε δ) :
    LongCodeCompressedUGGapOutputSizeBounds inst.toCompressedOutput inst.cardinalityBound := by
  let : Fintype inst.V := inst.fintypeV
  let : Fintype inst.Label := inst.fintypeLabel
  let : Fintype inst.E := inst.fintypeE
  constructor
  · dsimp [LongCodeCompressedMixedSliceGapInstance.toCompressedOutput,
      LongCodeCompressedMixedSliceGapInstance.cardinalityBound,
      longCodeCompressedMixedSliceCardinalityBound]
    have hvertex :
        Fintype.card (Slice.UniqueTester.QVertex inst.n inst.r inst.V) =
          Fintype.card inst.V * inst.n * Nat.choose inst.n inst.r :=
      fintype_card_longCodeCompressedMixedSliceVertex inst.n inst.r inst.V
    exact (le_of_eq hvertex).trans (le_max_left _ _)
  · dsimp [LongCodeCompressedMixedSliceGapInstance.toCompressedOutput,
      LongCodeCompressedMixedSliceGapInstance.cardinalityBound,
      longCodeCompressedMixedSliceCardinalityBound]
    exact (le_max_left _ _).trans (le_max_right _ _)
  · dsimp [LongCodeCompressedMixedSliceGapInstance.toCompressedOutput,
      LongCodeCompressedMixedSliceGapInstance.cardinalityBound,
      longCodeCompressedMixedSliceCardinalityBound]
    exact
      (fintype_card_longCodeCompressedMixedSliceEdge_le inst.n inst.r inst.E).trans
        ((le_max_right _ _).trans (le_max_right _ _))

/-- A source-indexed family of mixed-slice compressed gap instances with ordinary-size bounds. -/
structure LongCodeCompressedMixedSliceGapFamilyModel
    {Source : Type*} (IsYes : Source → Prop)
    (ordinarySize : Source → ℕ) (ε δ : ℝ) where
  instData : ∀ φ : Source, LongCodeCompressedMixedSliceGapInstance (IsYes φ) ε δ
  sizeBound :
    ∀ φ : Source, (instData φ).cardinalityBound ≤ ordinarySize φ

/-- Convert a mixed-slice gap-family model into the generic compressed output family. -/
def LongCodeCompressedMixedSliceGapFamilyModel.toCompressedFamily
    {Source : Type*} {IsYes : Source → Prop}
    {ordinarySize : Source → ℕ} {ε δ : ℝ}
    (model : LongCodeCompressedMixedSliceGapFamilyModel IsYes ordinarySize ε δ) :
    LongCodeCompressedUGGapOutputFamily IsYes ordinarySize ε δ where
  output φ := (model.instData φ).toCompressedOutput
  sizeBounds := by
    intro φ
    refine ?_
    have hsize := (model.instData φ).toCompressedOutput_sizeBounds
    constructor
    · exact hsize.vertexCardBound.trans (model.sizeBound φ)
    · exact hsize.labelCardBound.trans (model.sizeBound φ)
    · exact hsize.edgeCardBound.trans (model.sizeBound φ)

/-- Fixed-parameter mixed-slice gap data sufficient to implement the generic compressed bridge. -/
structure LongCodeCompressedMixedSliceFixedParameterGapModel
    {Source : Type*} (IsYes : Source → Prop)
    (houter : LongCodeOuterGapReductionFamily Source IsYes)
    (ordinarySize : Source → ℕ) (ε δ : ℝ) where
  build :
    ∀ params : LongCodeRealChainUGInnerParameters ε δ,
      letI : NeZero (params.q : ℕ) := ⟨params.q.ne_zero⟩
      SmoothedInvarianceClipWitnessQary (params.q : ℕ) (params.ρ : ℝ) →
        LongCodeCompressedMixedSliceGapFamilyModel IsYes ordinarySize ε δ

/-- Package the mixed-slice gap model as the generic compressed-gadget bridge. -/
def compressed_gadget_fixed_parameter_bridge_gap_model
    {Source : Type*} {IsYes : Source → Prop}
    {houter : LongCodeOuterGapReductionFamily Source IsYes}
    {ordinarySize : Source → ℕ} {ε δ : ℝ}
    (model :
      LongCodeCompressedMixedSliceFixedParameterGapModel IsYes houter ordinarySize ε δ) :
    LongCodeCompressedGadgetFixedParameterBridge IsYes houter ordinarySize ε δ where
  build params hclip := (model.build params hclip).toCompressedFamily

end

end UniqueGames.ConstantRegime
