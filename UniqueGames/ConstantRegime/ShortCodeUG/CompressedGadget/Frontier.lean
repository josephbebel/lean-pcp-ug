import UniqueGames.ConstantRegime.ShortCodeUG.Composition.FinalRoute

/-!
# UniqueGames.ConstantRegime.ShortCodeUG.CompressedGadget.Frontier

Conditional construction of a compressed/slice/Grassmann Unique-Games gadget.

`UniqueGames.ConstantRegime.ShortCodeUG.Composition.FinalRoute` measures the finite UG output against the
expanded shortcode universe.  This file instead requires a supplied compressed construction with
vertex, label, and edge counts bounded by the chosen ordinary source-size model.  Its theorem
supplies the real-chain Wolff smoothed-clipping witness and applies that construction; the
compressed output family and its size bounds remain requirements on the construction.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

/-- A native finite Unique-Games output with a YES/NO gap for predicate `p`. -/
structure LongCodeCompressedUGGapOutput
    (p : Prop) (ε δ : ℝ) where
  V : Type
  Label : Type
  E : Type
  fintypeV : Fintype V
  fintypeLabel : Fintype Label
  fintypeE : Fintype E
  game : Games.Unique.UG V Label E
  completeness :
    p →
      ∃ ℓ : V → Label, 1 - ε < game.val ℓ
  soundness :
    ¬ p →
      ∀ ℓ : V → Label, game.val ℓ ≤ δ

/-- The ordinary polynomial-route size obligations for a compressed native UG output. -/
structure LongCodeCompressedUGGapOutputSizeBounds
    {p : Prop} {ε δ : ℝ}
    (out : LongCodeCompressedUGGapOutput p ε δ) (B : ℕ) : Prop where
  vertexCardBound :
    letI : Fintype out.V := out.fintypeV
    Fintype.card out.V ≤ B
  labelCardBound :
    letI : Fintype out.Label := out.fintypeLabel
    Fintype.card out.Label ≤ B
  edgeCardBound :
    letI : Fintype out.E := out.fintypeE
    Fintype.card out.E ≤ B

/-- A compressed output family indexed by source instances, with all finite UG size bounds measured
against the ordinary source-size model. -/
structure LongCodeCompressedUGGapOutputFamily
    {Source : Type*} (IsYes : Source → Prop)
    (ordinarySize : Source → ℕ) (ε δ : ℝ) where
  output : ∀ φ : Source, LongCodeCompressedUGGapOutput (IsYes φ) ε δ
  sizeBounds :
    ∀ φ : Source,
      LongCodeCompressedUGGapOutputSizeBounds (output φ) (ordinarySize φ)

/-- Conditional compressed-gadget construction at fixed inner parameters.

The supplied construction takes finite real-chain inner parameters and a smoothed-clipping
analytic witness to a compressed native UG family satisfying the ordinary-size bounds above.
-/
structure LongCodeCompressedGadgetFixedParameterBridge
    {Source : Type*} (IsYes : Source → Prop)
    (houter : LongCodeOuterGapReductionFamily Source IsYes)
    (ordinarySize : Source → ℕ) (ε δ : ℝ) where
  build :
    ∀ params : LongCodeRealChainUGInnerParameters ε δ,
      letI : NeZero (params.q : ℕ) := ⟨params.q.ne_zero⟩
      SmoothedInvarianceClipWitnessQary (params.q : ℕ) (params.ρ : ℝ) →
        LongCodeCompressedUGGapOutputFamily IsYes ordinarySize ε δ

/-- Instantiate a supplied compressed-gadget construction using the real-chain Wolff witness.

The conclusion is conditional on `LongCodeCompressedGadgetFixedParameterBridge`, whose `build`
field must provide the output family and ordinary-size bounds. The proof supplies the selected
inner parameters and smoothed-clipping witness used by that field.
-/
theorem compressed_gadget_polynomial_route_frontier
    {Source : Type*} {IsYes : Source → Prop}
    (houter : LongCodeOuterGapReductionFamily Source IsYes)
    (ordinarySize : Source → ℕ)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (bridge :
      LongCodeCompressedGadgetFixedParameterBridge IsYes houter ordinarySize ε δ) :
    Nonempty (LongCodeCompressedUGGapOutputFamily IsYes ordinarySize ε δ) := by
  rcases exists_longCodeRealChainUGInnerParameters hε hδ with ⟨params⟩
  let : NeZero (params.q : ℕ) := ⟨params.q.ne_zero⟩
  have hclip :
      SmoothedInvarianceClipWitnessQary (params.q : ℕ) (params.ρ : ℝ) :=
    smoothedInvarianceClipWitnessQary_of_realChainWolff
      (q := (params.q : ℕ)) (params.ρ : ℝ)
      params.q_ge_two params.ρ_pos params.ρ_lt_one
  exact ⟨bridge.build params hclip⟩

end

end UniqueGames.ConstantRegime
