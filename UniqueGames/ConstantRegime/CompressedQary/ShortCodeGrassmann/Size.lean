import UniqueGames.ConstantRegime.CompressedQary.ShortCodeGrassmann.Atlas
import UniqueGames.ConstantRegime.ShortCodeUG.Size

/-!
# UniqueGames.ConstantRegime.CompressedQary.ShortCodeGrassmann.Size

Size identities for the shortcode/Grassmann local-view adapter.

These are the basic cardinality facts needed by the final compressed finite-UG packaging:
compressed views are outer vertices times atlas patches, and local-table labels have cardinality
`|Σ|^K`, specializing to `q^K` for `LongCodeValue q`.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

namespace ShortCodeGrassmannAtlas

variable {X Outer : Type} [Fintype X] [Fintype Outer] {K : ℕ}

@[simp]
theorem fintype_card_view
    (A : ShortCodeGrassmannAtlas X K) :
    Fintype.card (A.View Outer) = Fintype.card Outer * Fintype.card A.Patch := by
  change Fintype.card (Outer × A.Patch) = Fintype.card Outer * Fintype.card A.Patch
  rw [Fintype.card_prod]

end ShortCodeGrassmannAtlas

namespace ShortCodeGrassmannPayloadSampler

variable {Outer X Label E : Type}
variable [Fintype Outer] [Fintype X] [Fintype Label] [Fintype E] [DecidableEq Label]
variable {H : Games.Unique.UG (Outer × X) Label E} {K : ℕ}

@[simp]
theorem viewCard
    (S : ShortCodeGrassmannPayloadSampler H K) :
    Fintype.card S.View = Fintype.card Outer * Fintype.card S.atlas.Patch := by
  change Fintype.card (S.atlas.View Outer) =
    Fintype.card Outer * Fintype.card S.atlas.Patch
  exact ShortCodeGrassmannAtlas.fintype_card_view (Outer := Outer) S.atlas

omit [DecidableEq Label] in
@[simp]
theorem localTableLabelCard :
    Fintype.card (TableLabel Label K) = Fintype.card Label ^ K := by
  simp

omit [DecidableEq Label] in
@[simp]
theorem localTableLongCodeValueLabelCard
    (q : ℕ) [NeZero q] :
    Fintype.card (TableLabel (LongCodeValue q) K) = q ^ K := by
  simp

@[simp]
theorem toLocalViewPayloadBundleData_viewCard
    (S : ShortCodeGrassmannPayloadSampler H K) :
    letI : Fintype S.toLocalViewPayloadBundleData.View :=
      S.toLocalViewPayloadBundleData.fintypeView
    Fintype.card S.toLocalViewPayloadBundleData.View =
      Fintype.card Outer * Fintype.card S.atlas.Patch := by
  change Fintype.card (S.atlas.View Outer) =
    Fintype.card Outer * Fintype.card S.atlas.Patch
  exact ShortCodeGrassmannAtlas.fintype_card_view (Outer := Outer) S.atlas

@[simp]
theorem toLocalViewPayloadBundleData_edgeCard
    (S : ShortCodeGrassmannPayloadSampler H K) :
    letI : Fintype S.toLocalViewPayloadBundleData.EdgeC :=
      S.toLocalViewPayloadBundleData.fintypeEdgeC
    Fintype.card S.toLocalViewPayloadBundleData.EdgeC = Fintype.card S.EdgeC := by
  rfl

end ShortCodeGrassmannPayloadSampler

end

end UniqueGames.ConstantRegime
