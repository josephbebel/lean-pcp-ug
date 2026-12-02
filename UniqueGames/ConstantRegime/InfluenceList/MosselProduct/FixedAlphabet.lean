import UniqueGames.ConstantRegime.InfluenceList.MosselProduct.NativeUGSource

/-!
# Fixed-alphabet size bookkeeping for the Mossel product route

This file records the concrete cardinality facts for the canonical folded-query
native Unique Game used by the Mossel/product-overlap route.  The source-level
PCP input only has to bound the outer game size and alphabet parameter; these
lemmas turn those bounds into the generic compressed-output size fields.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

/-- The q-ary long-code alphabet has exactly `q` labels. -/
theorem card_LongCodeValue (q : ℕ) [NeZero q] :
    Fintype.card (LongCodeValue q) = q := by
  simp [LongCodeValue, ZMod.card]

/-- The full q-ary long-code query cube has cardinality `q ^ R`. -/
theorem card_LongCodePoint (q R : ℕ) [NeZero q] :
    Fintype.card (LongCodePoint q R) = q ^ R := by
  rw [Fintype.card_fun]
  simp [ZMod.card]

/-- The canonical slice is no larger than the full long-code cube. -/
theorem card_LongCodeCanonicalSlice_le (q R : ℕ) [NeZero q] [NeZero R] :
    Fintype.card (LongCodeCanonicalSlice q R) ≤ q ^ R := by
  calc
    Fintype.card (LongCodeCanonicalSlice q R)
        ≤ Fintype.card (LongCodePoint q R) := by
          exact Fintype.card_subtype_le _
    _ = q ^ R := card_LongCodePoint q R

section
open UniqueGames.PermutationOuter

variable {R : ℕ} [NeZero R] (G : PermutationOuter R)

/-- Exact product cardinality for canonical folded-query vertices. -/
theorem _root_.UniqueGames.PermutationOuter.card_nativeCanonicalFoldedVertex_eq
    (q : ℕ) [NeZero q] :
    Fintype.card (G.NativeCanonicalFoldedVertex q)
      =
    Fintype.card G.V * Fintype.card (LongCodeCanonicalSlice q R) := by
  simp [NativeCanonicalFoldedVertex, Fintype.card_prod]

/-- Canonical folded-query vertices are bounded by the outer vertices times `q ^ R`. -/
theorem _root_.UniqueGames.PermutationOuter.card_nativeCanonicalFoldedVertex_le
    (q : ℕ) [NeZero q] :
    Fintype.card (G.NativeCanonicalFoldedVertex q)
      ≤
    Fintype.card G.V * q ^ R := by
  rw [G.card_nativeCanonicalFoldedVertex_eq q]
  exact Nat.mul_le_mul_left _ (card_LongCodeCanonicalSlice_le q R)

/-- Exact cardinality for the sampled native folded-query edge type. -/
theorem _root_.UniqueGames.PermutationOuter.card_nativeFoldedEdge_eq
    (q : ℕ) [NeZero q] :
    Fintype.card (G.NativeFoldedEdge q)
      =
    Fintype.card G.E * q ^ R * q ^ R := by
  rw [show
      Fintype.card (G.NativeFoldedEdge q)
        =
      Fintype.card G.E * Fintype.card (LongCodePoint q R) *
        Fintype.card (LongCodePoint q R) by
        simp [NativeFoldedEdge, Fintype.card_prod, mul_assoc]]
  rw [card_LongCodePoint q R]

end

end

end UniqueGames.ConstantRegime
