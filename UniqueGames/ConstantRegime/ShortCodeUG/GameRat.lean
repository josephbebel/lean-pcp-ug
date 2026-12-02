import UniqueGames.ConstantRegime.ShortCodeUG.Game
import UniqueGames.LongCode.Quotient.VerifierGameRat

/-!
# UniqueGames.ConstantRegime.ShortCodeUG.GameRat

Rational-weight packaging for the shortcode-level long-code verifier game.

This file transports the rational quotient-game formula from
`LongCodeVerifierQuotientGameRat` across the shortcode/quotient equivalence.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

theorem longCodeShortCodeGameValue_eq_ratWeightedTripleSum
    {q n D : ℕ} [NeZero q] [NeZero (n + 1)] [NeZero D]
    (G : LongCodeOuter (n + 1) D) [Nonempty G.U]
    (ρ : ℚ) (L : LongCodeShortCodeLabelFamily (q := q) (n := n) G) :
    longCodeShortCodeGameValue (q := q) (n := n) G (ρ : ℝ) L
      =
    ∑ u : G.U,
      ∑ x : LongCodePoint q (n + 1),
        ∑ y : LongCodePoint q (n + 1),
          ((longCodeVerifierTripleWeightRat (q := q) (R := n + 1) G ρ x y *
            longCodeVerifierConstraintCount (q := q) (R := n + 1) G
              (longCodeShortCodeLabelFamilyToQuotientLabelFamily (q := q) (n := n) G L)
              u x y : ℚ) : ℝ) := by
  exact longCodeQuotientGameValue_eq_ratWeightedTripleSum
    (q := q) (R := n + 1) (D := D) G ρ
    (longCodeShortCodeLabelFamilyToQuotientLabelFamily (q := q) (n := n) G L)

theorem longCodeVerifierAcceptance_eq_ratWeightedShortCodeGameValue_of_folded
    {q n D : ℕ} [NeZero q] [NeZero (n + 1)] [NeZero D]
    (G : LongCodeOuter (n + 1) D) [Nonempty G.U]
    (ρ : ℚ) (F : LongCodeProofFamily (q := q) G)
    (hF : ∀ v, LongCodeFolded (q := q) (R := n + 1) (F v)) :
    longCodeVerifierAcceptance (q := q) G (ρ : ℝ) F
      =
    ∑ u : G.U,
      ∑ x : LongCodePoint q (n + 1),
        ∑ y : LongCodePoint q (n + 1),
          ((longCodeVerifierTripleWeightRat (q := q) (R := n + 1) G ρ x y *
            longCodeVerifierConstraintCount (q := q) (R := n + 1) G
              (longCodeFoldedProofFamilyToQuotientLabelFamily
                (q := q) (R := n + 1) G F hF)
              u x y : ℚ) : ℝ) := by
  calc
    longCodeVerifierAcceptance (q := q) G (ρ : ℝ) F
      =
        longCodeShortCodeGameValue (q := q) (n := n) G (ρ : ℝ)
          (longCodeQuotientLabelFamilyToShortCodeLabelFamily (q := q) (n := n) G
            (longCodeFoldedProofFamilyToQuotientLabelFamily
              (q := q) (R := n + 1) G F hF)) := by
          exact longCodeVerifierAcceptance_eq_shortCodeGameValue_of_folded
            (q := q) (n := n) G (ρ : ℝ) F hF
    _ =
        ∑ u : G.U,
          ∑ x : LongCodePoint q (n + 1),
            ∑ y : LongCodePoint q (n + 1),
              ((longCodeVerifierTripleWeightRat (q := q) (R := n + 1) G ρ x y *
                longCodeVerifierConstraintCount (q := q) (R := n + 1) G
                  (longCodeFoldedProofFamilyToQuotientLabelFamily
                    (q := q) (R := n + 1) G F hF)
                  u x y : ℚ) : ℝ) := by
          simpa [longCodeShortCodeLabelFamilyToQuotientLabelFamily] using
            (longCodeShortCodeGameValue_eq_ratWeightedTripleSum
              (q := q) (n := n) (D := D) G ρ
              (longCodeQuotientLabelFamilyToShortCodeLabelFamily
                (q := q) (n := n) G
                (longCodeFoldedProofFamilyToQuotientLabelFamily
                  (q := q) (R := n + 1) G F hF)))

end

end UniqueGames.ConstantRegime
