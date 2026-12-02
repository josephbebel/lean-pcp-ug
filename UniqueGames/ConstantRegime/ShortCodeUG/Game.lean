import UniqueGames.LongCode.Quotient.ShortCode
import UniqueGames.LongCode.Quotient.VerifierGame

/-!
# UniqueGames.ConstantRegime.ShortCodeUG.Game

Shortcode-level packaging of the folded long-code verifier.

This file does not change the weighted game itself; it transports the quotient-game formulation
from `LongCodeVerifierQuotientGame` across the canonical-slice/shortcode equivalence.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

/-- Vertex-wise shortcode labels for the verifier in arity `n + 1`. -/
abbrev LongCodeShortCodeLabelFamily
    {q n D : ℕ} [NeZero q] (G : LongCodeOuter (n + 1) D) :=
  G.V → LongCodeShortCodeLabel q n

/-- Convert shortcode labels to quotient labels vertexwise. -/
def longCodeShortCodeLabelFamilyToQuotientLabelFamily
    {q n D : ℕ} [NeZero q] (G : LongCodeOuter (n + 1) D)
    (L : LongCodeShortCodeLabelFamily (q := q) (n := n) G) :
    LongCodeQuotientLabelFamily (q := q) G :=
  fun v => (longCodeQuotientLabelEquivShortCodeLabel (q := q) (n := n)).symm (L v)

/-- Convert quotient labels to shortcode labels vertexwise. -/
def longCodeQuotientLabelFamilyToShortCodeLabelFamily
    {q n D : ℕ} [NeZero q] (G : LongCodeOuter (n + 1) D)
    (L : LongCodeQuotientLabelFamily (q := q) G) :
    LongCodeShortCodeLabelFamily (q := q) (n := n) G :=
  fun v => longCodeQuotientLabelEquivShortCodeLabel (q := q) (n := n) (L v)

@[simp]
theorem longCodeQuotientLabelFamilyToShortCodeLabelFamily_toQuotientLabelFamily
    {q n D : ℕ} [NeZero q] (G : LongCodeOuter (n + 1) D)
    (L : LongCodeShortCodeLabelFamily (q := q) (n := n) G) :
    longCodeQuotientLabelFamilyToShortCodeLabelFamily (q := q) (n := n) G
        (longCodeShortCodeLabelFamilyToQuotientLabelFamily (q := q) (n := n) G L)
      =
    L := by
  funext v
  simp [longCodeQuotientLabelFamilyToShortCodeLabelFamily,
    longCodeShortCodeLabelFamilyToQuotientLabelFamily,
    longCodeQuotientLabelEquivShortCodeLabel]

@[simp]
theorem longCodeShortCodeLabelFamilyToQuotientLabelFamily_toShortCodeLabelFamily
    {q n D : ℕ} [NeZero q] (G : LongCodeOuter (n + 1) D)
    (L : LongCodeQuotientLabelFamily (q := q) G) :
    longCodeShortCodeLabelFamilyToQuotientLabelFamily (q := q) (n := n) G
        (longCodeQuotientLabelFamilyToShortCodeLabelFamily (q := q) (n := n) G L)
      =
    L := by
  funext v
  simp [longCodeQuotientLabelFamilyToShortCodeLabelFamily,
    longCodeShortCodeLabelFamilyToQuotientLabelFamily,
    longCodeQuotientLabelEquivShortCodeLabel]

/-- Shortcode labels determine the corresponding folded proof family. -/
def longCodeShortCodeLabelFamilyToProofFamily
    {q n D : ℕ} [NeZero q] (G : LongCodeOuter (n + 1) D)
    (L : LongCodeShortCodeLabelFamily (q := q) (n := n) G) :
    LongCodeProofFamily (q := q) G :=
  longCodeQuotientLabelFamilyToProofFamily (q := q) (R := n + 1) G
    (longCodeShortCodeLabelFamilyToQuotientLabelFamily (q := q) (n := n) G L)

theorem longCodeShortCodeLabelFamilyToProofFamily_folded
    {q n D : ℕ} [NeZero q] (G : LongCodeOuter (n + 1) D)
    (L : LongCodeShortCodeLabelFamily (q := q) (n := n) G) :
    ∀ v, LongCodeFolded (q := q) (R := n + 1)
      (longCodeShortCodeLabelFamilyToProofFamily (q := q) (n := n) G L v) := by
  intro v
  exact longCodeQuotientLabelFamilyToProofFamily_folded (q := q) (R := n + 1) G
    (longCodeShortCodeLabelFamilyToQuotientLabelFamily (q := q) (n := n) G L) v

/-- The verifier viewed as a weighted unique-constraint system on shortcode labels. -/
def longCodeShortCodeGameValue
    {q n D : ℕ} [NeZero q] (G : LongCodeOuter (n + 1) D)
    (ρ : ℝ) (L : LongCodeShortCodeLabelFamily (q := q) (n := n) G) : ℝ :=
  longCodeQuotientGameValue (q := q) (R := n + 1) G ρ
    (longCodeShortCodeLabelFamilyToQuotientLabelFamily (q := q) (n := n) G L)

theorem longCodeVerifierAcceptance_eq_shortCodeGameValue
    {q n D : ℕ} [NeZero q] (G : LongCodeOuter (n + 1) D)
    (ρ : ℝ) (L : LongCodeShortCodeLabelFamily (q := q) (n := n) G) :
    longCodeVerifierAcceptance (q := q) G ρ
        (longCodeShortCodeLabelFamilyToProofFamily (q := q) (n := n) G L)
      =
    longCodeShortCodeGameValue (q := q) (n := n) G ρ L := by
  exact longCodeVerifierAcceptance_eq_quotientGameValue (q := q) (R := n + 1) G ρ _

theorem longCodeVerifierAcceptance_eq_shortCodeGameValue_of_folded
    {q n D : ℕ} [NeZero q] (G : LongCodeOuter (n + 1) D)
    (ρ : ℝ) (F : LongCodeProofFamily (q := q) G)
    (hF : ∀ v, LongCodeFolded (q := q) (R := n + 1) (F v)) :
    longCodeVerifierAcceptance (q := q) G ρ F
      =
    longCodeShortCodeGameValue (q := q) (n := n) G ρ
      (longCodeQuotientLabelFamilyToShortCodeLabelFamily (q := q) (n := n) G
        (longCodeFoldedProofFamilyToQuotientLabelFamily (q := q) (R := n + 1) G F hF)) := by
  simpa [longCodeShortCodeGameValue, longCodeQuotientLabelFamilyToShortCodeLabelFamily] using
    (longCodeVerifierAcceptance_eq_quotientGameValue_of_folded
      (q := q) (R := n + 1) G ρ F hF)

end

end UniqueGames.ConstantRegime
