import UniqueGames.KMS.BiasedLongCode.Reduction
import PCP.BGHSV05.Spec.QueryCircuitComposition

/-!
# UniqueGames.KMS: finite binary representations for the BLC target carrier

The UniqueGames.KMS reduction already gives the BLC target as a finite product and bounds its cardinality.
This leaf makes the first representation step explicit: promised nonempty BLC endpoints and
ordered endpoint pairs receive canonical finite bit encodings with proved round-trip laws.

The construction deliberately stops at finite representation.  The dependent UniqueGames.KMS map, the
conflict test, and the real-valued weight still need a separate algorithmic/runtime theorem.
-/

noncomputable section

namespace UniqueGames.KMS
namespace BiasedLongCodeReduction

open PCP.BGHSV05

/-! ## Upper-logarithmic widths -/

/-- The least binary width supplied by the finite carrier cardinality. -/
def blcVertexBitWidth (H : BLCGraph) : ℕ :=
  Nat.clog 2 (max 1 (Fintype.card (BLCVertex H)))

theorem blcVertex_card_le_two_pow_bitWidth (H : BLCGraph) :
    Fintype.card (BLCVertex H) ≤ 2 ^ blcVertexBitWidth H := by
  dsimp [blcVertexBitWidth]
  exact (Nat.le_max_right _ _).trans (Nat.le_pow_clog (by norm_num) _)

/-- The ordered-pair width keeps both endpoint coordinates in the finite representation budget. -/
def blcOrderedPairBitWidth (H : BLCGraph) : ℕ :=
  2 * blcVertexBitWidth H

theorem blcOrderedPair_card_le_two_pow_bitWidth (H : BLCGraph) :
    Fintype.card (BLCVertex H × BLCVertex H) ≤ 2 ^ blcOrderedPairBitWidth H := by
  rw [Fintype.card_prod]
  have hvertex := blcVertex_card_le_two_pow_bitWidth H
  calc
    Fintype.card (BLCVertex H) * Fintype.card (BLCVertex H) ≤
        (2 ^ blcVertexBitWidth H) * (2 ^ blcVertexBitWidth H) :=
      Nat.mul_le_mul hvertex hvertex
    _ = 2 ^ (blcVertexBitWidth H + blcVertexBitWidth H) := by
      rw [← Nat.pow_add]
    _ = 2 ^ blcOrderedPairBitWidth H := by
      congr 1
      dsimp [blcOrderedPairBitWidth]
      omega

/-! ## Canonical endpoint encodings -/

/-- A concrete default endpoint used only to totalize decoding of invalid bit patterns. -/
def blcVertexDefault (H : BLCGraph) (hvertex : 0 < H.game.vertexCard) : BLCVertex H :=
  ⟨⟨0, hvertex⟩, fun _ => false⟩

/-- The canonical finite binary encoding of a promised nonempty BLC endpoint. -/
def canonicalBLCVertexEncoding (H : BLCGraph) (hvertex : 0 < H.game.vertexCard) :
    CanonicalBitEncoding (BLCVertex H) where
  bits := blcVertexBitWidth H
  fits := blcVertex_card_le_two_pow_bitWidth H
  default := blcVertexDefault H hvertex

@[simp] theorem canonicalBLCVertexEncoding_decode_encode
    (H : BLCGraph) (hvertex : 0 < H.game.vertexCard) (z : BLCVertex H) :
    (canonicalBLCVertexEncoding H hvertex).decode
        ((canonicalBLCVertexEncoding H hvertex).encode z) = z :=
  CanonicalBitEncoding.decode_encode _ _

/-! ## Canonical ordered-pair encodings -/

/-- The canonical finite binary encoding of an ordered BLC endpoint pair. -/
def canonicalBLCOrderedPairEncoding (H : BLCGraph) (hvertex : 0 < H.game.vertexCard) :
    CanonicalBitEncoding (BLCVertex H × BLCVertex H) where
  bits := blcOrderedPairBitWidth H
  fits := blcOrderedPair_card_le_two_pow_bitWidth H
  default := (blcVertexDefault H hvertex, blcVertexDefault H hvertex)

@[simp] theorem canonicalBLCOrderedPairEncoding_decode_encode
    (H : BLCGraph) (hvertex : 0 < H.game.vertexCard)
    (z : BLCVertex H × BLCVertex H) :
    (canonicalBLCOrderedPairEncoding H hvertex).decode
        ((canonicalBLCOrderedPairEncoding H hvertex).encode z) = z :=
  CanonicalBitEncoding.decode_encode _ _

/-! ## Bit-level relation table -/

/-- The conflict table represented by the canonical bit strings of its ordered endpoint pairs. -/
def encodedBLCRelationTable (H : BLCGraph) (hvertex : 0 < H.game.vertexCard) :
    Finset (Fin (blcOrderedPairBitWidth H) → Bool) :=
  (relationTable H).image
    (canonicalBLCOrderedPairEncoding H hvertex).encode

theorem encodedBLCRelationTable_card
    (H : BLCGraph) (hvertex : 0 < H.game.vertexCard) :
    (encodedBLCRelationTable H hvertex).card = (relationTable H).card := by
  apply Finset.card_image_of_injective
  intro z₁ z₂ hencode
  have hdecode := congrArg (canonicalBLCOrderedPairEncoding H hvertex).decode hencode
  simpa using hdecode

end BiasedLongCodeReduction
end UniqueGames.KMS
