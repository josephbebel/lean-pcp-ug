import UniqueGames.ConstantRegime.ShortCodeUG.Composition.Family

/-!
# UniqueGames.ConstantRegime.ShortCodeUG.Composition.GrowthDiagnosis

Growth bounds for the real-chain shortcode UG outer-composition interface.

The scalar size bound is not an ordinary polynomial-size bound in the exposed outer dimension
`N`: even with fixed inner parameters, it contains the
long-code universe term `q ^ N`, and the denominator-cleared integer verifier contains a much larger
explicit common-denominator bound.

This file records that exact obstruction and formalizes the assumption needed to use a larger
source-size measure that already accounts for the shortcode expansion.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

/-- The scalar bound contains the vertex-expansion component `N * q^N`. -/
theorem longCodeRealChainUGConstantParameterOuterSizeBound_ge_vertexExpansion
    (N q ρden : ℕ) :
    N * q ^ N ≤ longCodeRealChainUGConstantParameterOuterSizeBound N q ρden := by
  unfold longCodeRealChainUGConstantParameterOuterSizeBound
    longCodeRealChainUGVertexOuterSizeBound
  exact le_max_left _ _

/-- The scalar bound contains the edge/sample-expansion component. -/
theorem longCodeRealChainUGConstantParameterOuterSizeBound_ge_edgeExpansion
    (N q ρden : ℕ) :
    N * q ^ (N + 1) * q ^ (N + 1) * N ^ 2
      ≤ longCodeRealChainUGConstantParameterOuterSizeBound N q ρden := by
  unfold longCodeRealChainUGConstantParameterOuterSizeBound
    longCodeRealChainUGEdgeOuterSizeBound
  exact (le_max_left _ _).trans (le_max_right _ _)

/-- The scalar bound contains the explicit denominator-clearing component. -/
theorem longCodeRealChainUGConstantParameterOuterSizeBound_ge_commonDenExpansion
    (N q ρden : ℕ) :
    longCodeRealChainUGCommonDenOuterSizeBound N q ρden
      ≤ longCodeRealChainUGConstantParameterOuterSizeBound N q ρden := by
  unfold longCodeRealChainUGConstantParameterOuterSizeBound
  exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

/-- In particular, for a nonzero outer dimension and alphabet at least two, the scalar bound
dominates `2^N`.  This is the formal warning against calling the current exposed-`N` bound
polynomial. -/
theorem two_pow_le_longCodeRealChainUGConstantParameterOuterSizeBound
    {N q ρden : ℕ} (hN : 0 < N) (hq : 2 ≤ q) :
    2 ^ N ≤ longCodeRealChainUGConstantParameterOuterSizeBound N q ρden := by
  have hpow : 2 ^ N ≤ q ^ N := Nat.pow_le_pow_left hq N
  have hvertexFactor : q ^ N ≤ N * q ^ N := by
    calc
      q ^ N = 1 * q ^ N := by simp
      _ ≤ N * q ^ N := Nat.mul_le_mul_right (q ^ N) (Nat.succ_le_of_lt hN)
  exact
    (hpow.trans hvertexFactor).trans
      (longCodeRealChainUGConstantParameterOuterSizeBound_ge_vertexExpansion N q ρden)

/-- Source-size assumption needed if a downstream theorem wants to replace the explicit shortcode
bound by a larger, externally meaningful expanded-size measure. -/
structure LongCodeRealChainUGExpandedSizeAssumptions
    {Source : Type*}
    (size expandedSize : Source → ℕ)
    (constants : LongCodeRealChainUGFixedGapSizeConstants) : Prop where
  bound_le :
    ∀ φ : Source,
      longCodeRealChainUGConstantParameterOuterSizeBound
          (size φ) constants.q constants.ρden
        ≤ expandedSize φ

theorem longCodeRealChainUGGapOutputScalarSizeBounds_mono
    {p : Prop} {ε δ : ℝ} {out : LongCodeRealChainUGGapOutput p ε δ}
    {B B' : ℕ}
    (hB : B ≤ B')
    (hbounds : LongCodeRealChainUGGapOutputScalarSizeBounds out B) :
    LongCodeRealChainUGGapOutputScalarSizeBounds out B' :=
  { sizeAndWeight := hbounds.sizeAndWeight
    vertexCardBound := hbounds.vertexCardBound.trans hB
    edgeCardBound := hbounds.edgeCardBound.trans hB
    labelCardBound := hbounds.labelCardBound.trans hB
    commonDenBound := hbounds.commonDenBound.trans hB }

/-- If an expanded-size measure dominates the explicit shortcode bound, the family-level output
inherits scalar bounds by that expanded-size measure. -/
theorem longCodeRealChainUGFixedGapOutputFamily_scalarSize_of_expandedSizeAssumptions
    {Source : Type*} {IsYes : Source → Prop}
    {size expandedSize : Source → ℕ} {ε δ : ℝ}
    (family : LongCodeRealChainUGFixedGapOutputFamily IsYes size ε δ)
    (hexpanded :
      LongCodeRealChainUGExpandedSizeAssumptions size expandedSize family.constants) :
    ∀ φ : Source,
      LongCodeRealChainUGGapOutputScalarSizeBounds (family.output φ) (expandedSize φ) := by
  intro φ
  exact
    longCodeRealChainUGGapOutputScalarSizeBounds_mono
      (hexpanded.bound_le φ) (family.scalarSize φ)

/-- Shortcode size conclusion under an explicit expanded-size assumption.

To obtain the stated bound, the supplied `expandedSize` must dominate the explicit shortcode
bound. This premise does not assert polynomial growth in the original source-size parameter. -/
theorem outer_hardness_composition_interface_for_realChainWolff_expandedSizeInterface
    {Source : Type*} {IsYes : Source → Prop}
    (houter : LongCodeOuterGapReductionFamily Source IsYes)
    (size expandedSize : Source → ℕ)
    (hsize : LongCodeOuterReductionSizeAssumptions houter size)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    Nonempty
      { family : LongCodeRealChainUGFixedGapOutputFamily IsYes size ε δ //
        LongCodeRealChainUGExpandedSizeAssumptions size expandedSize family.constants →
          ∀ φ : Source,
            LongCodeRealChainUGGapOutputScalarSizeBounds
              (family.output φ) (expandedSize φ) } := by
  rcases outer_hardness_composition_interface_for_realChainWolff_fixedGapOutputFamily
      houter size hsize hε hδ with
    ⟨family⟩
  exact
    ⟨⟨family,
      fun hexpanded =>
        longCodeRealChainUGFixedGapOutputFamily_scalarSize_of_expandedSizeAssumptions
          family hexpanded⟩⟩

end

end UniqueGames.ConstantRegime
