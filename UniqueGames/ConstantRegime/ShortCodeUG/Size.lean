import UniqueGames.ConstantRegime.ShortCodeUG.Composition.Basic

/-!
# UniqueGames.ConstantRegime.ShortCodeUG.Size

Exact size identities for the finite shortcode Unique-Games instance produced by the real-chain
Wolff inner verifier.

These are the first efficiency facts needed before stating polynomial-time reduction bounds:
vertex count, edge/sample count, and alphabet size are all explicit in the outer instance and the
chosen inner alphabet `q`.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

@[simp]
theorem fintype_card_longCodeValue
    (q : ℕ) [NeZero q] :
    Fintype.card (LongCodeValue q) = q := by
  simp [LongCodeValue, ZMod.card]

@[simp]
theorem fintype_card_longCodePoint
    (q R : ℕ) [NeZero q] :
    Fintype.card (LongCodePoint q R) = q ^ R := by
  simp [LongCodePoint, ZMod.card]

@[simp]
theorem fintype_card_longCodeShortCode
    (q n : ℕ) [NeZero q] :
    Fintype.card (LongCodeShortCode q n) = q ^ n := by
  simp [LongCodeShortCode, LongCodePoint, ZMod.card]

@[simp]
theorem fintype_card_longCodeShortCodeVertex
    {q n D : ℕ} [NeZero q] (G : LongCodeOuter (n + 1) D) :
    Fintype.card (LongCodeShortCodeVertex (q := q) (n := n) G) =
      Fintype.card G.V * q ^ n := by
  simp [LongCodeShortCodeVertex, LongCodeShortCode, LongCodePoint, ZMod.card]

@[simp]
theorem fintype_card_longCodeVerifierSample
    {q n D : ℕ} [NeZero q] (G : LongCodeOuter (n + 1) D) :
    Fintype.card (LongCodeVerifierSample (q := q) G) =
      Fintype.card G.U * q ^ (n + 1) * q ^ (n + 1) * D ^ 2 := by
  simp [LongCodeVerifierSample, LongCodePoint, ZMod.card, pow_two]
  ring

@[simp]
theorem longCodeShortCodeUG_vertexCard
    {q n D : ℕ} [NeZero q] (G : LongCodeOuter (n + 1) D) :
    Fintype.card (LongCodeShortCodeVertex (q := q) (n := n) G) =
      Fintype.card G.V * q ^ n := by
  simp

@[simp]
theorem longCodeShortCodeUG_edgeCard
    {q n D : ℕ} [NeZero q] (G : LongCodeOuter (n + 1) D) :
    Fintype.card (LongCodeVerifierSample (q := q) G) =
      Fintype.card G.U * q ^ (n + 1) * q ^ (n + 1) * D ^ 2 := by
  simpa using fintype_card_longCodeVerifierSample (q := q) G

@[simp]
theorem longCodeShortCodeUG_labelCard
    (q : ℕ) [NeZero q] :
    Fintype.card (LongCodeValue q) = q := by
  simp

theorem longCodeRealChainUGGapOutput_vertexCard
    {p : Prop} {ε δ : ℝ}
    (out : LongCodeRealChainUGGapOutput p ε δ) :
    letI : NeZero (out.q : ℕ) := ⟨out.q.ne_zero⟩
    Fintype.card
        (LongCodeShortCodeVertex (q := (out.q : ℕ)) (n := out.outer.n) out.outer.G)
      =
    Fintype.card out.outer.G.V * (out.q : ℕ) ^ out.outer.n := by
  simp

theorem longCodeRealChainUGGapOutput_edgeCard
    {p : Prop} {ε δ : ℝ}
    (out : LongCodeRealChainUGGapOutput p ε δ) :
    letI : NeZero (out.q : ℕ) := ⟨out.q.ne_zero⟩
    Fintype.card (LongCodeVerifierSample (q := (out.q : ℕ)) out.outer.G)
      =
    Fintype.card out.outer.G.U *
      (out.q : ℕ) ^ (out.outer.n + 1) *
      (out.q : ℕ) ^ (out.outer.n + 1) *
      out.outer.D ^ 2 := by
  simpa using
    fintype_card_longCodeVerifierSample (q := (out.q : ℕ)) out.outer.G

theorem longCodeRealChainUGGapOutput_labelCard
    {p : Prop} {ε δ : ℝ}
    (out : LongCodeRealChainUGGapOutput p ε δ) :
    letI : NeZero (out.q : ℕ) := ⟨out.q.ne_zero⟩
    Fintype.card (LongCodeValue (out.q : ℕ)) = (out.q : ℕ) := by
  simp

end

end UniqueGames.ConstantRegime
