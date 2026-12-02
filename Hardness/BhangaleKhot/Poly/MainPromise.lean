import UniqueGames.DKKMS.Weighted.Encoding
import Hardness.BhangaleKhot.StrongValue

namespace Hardness.BhangaleKhot.Poly

open UniqueGames.DKKMS

/-- Target YES of Theorem 1.2: a unique game with `sval ≥ ½ - δ`. -/
def MainYes (δ : ℝ) (Q : MultWeightedGame) : Prop :=
  Q.toWeighted.IsUniqueGame ∧ ∃ c, 1 / 2 - δ ≤ WeightedGame.strongValue Q.toWeighted.game c

/-- Target NO of Theorem 1.2: a unique game with `val ≤ δ`. -/
def MainNo (δ : ℝ) (Q : MultWeightedGame) : Prop :=
  Q.toWeighted.IsUniqueGame ∧ ∀ c, Q.toWeighted.game.value c ≤ δ

namespace Apps

/-! ## Alphabet-pinned targets -/

/-- Target YES of Theorem 1.2 at alphabet `L`: both alphabets are `Fin L`, and the game is a
unique game with `sval ≥ ½ - δ`. -/
def MainYesK (L : ℕ) (δ : ℝ) (Q : MultWeightedGame) : Prop :=
  Q.sA = L ∧ Q.sB = L ∧ MainYes δ Q

/-- Target NO of Theorem 1.2 at alphabet `L`: both alphabets are `Fin L`, and the game is a
unique game with `val ≤ δ`. -/
def MainNoK (L : ℕ) (δ : ℝ) (Q : MultWeightedGame) : Prop :=
  Q.sA = L ∧ Q.sB = L ∧ MainNo δ Q

end Apps
end Hardness.BhangaleKhot.Poly
