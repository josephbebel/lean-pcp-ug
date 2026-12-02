import PCP.Dinur.GameMembership.Finite
import UniqueGames.DKKMS.GameEncoding

/-!
# One-hot certificates for bundled-game labelings

A labeling of a bundled game is written as two dense one-hot tables, one for each side; the
certificate length is quadratic in the encoded input length.
-/

namespace PCP.Dinur
section

/-- The left one-hot table of an assignment: the bit at row-major position `(a, α)` is `true`
exactly when `c.labelA a = α`. -/
def bundledGameLeftWitness (G : UniqueGames.DKKMS.BundledGame)
    (c : Games.LabelCover.Assignment G.game) : List Bool :=
  List.ofFn fun i : Fin (G.nA * G.sA) =>
    decide ((finProdFinEquiv.symm i).2 = c.labelA (finProdFinEquiv.symm i).1)

/-- The right one-hot table of an assignment: the bit at row-major position `(b, β)` is `true`
exactly when `c.labelB b = β`. -/
def bundledGameRightWitness (G : UniqueGames.DKKMS.BundledGame)
    (c : Games.LabelCover.Assignment G.game) : List Bool :=
  List.ofFn fun i : Fin (G.nB * G.sB) =>
    decide ((finProdFinEquiv.symm i).2 = c.labelB (finProdFinEquiv.symm i).1)

/-- The certificate of an assignment: its left one-hot table followed by its right one. -/
def bundledGameWitness (G : UniqueGames.DKKMS.BundledGame)
    (c : Games.LabelCover.Assignment G.game) : List Bool :=
  bundledGameLeftWitness G c ++ bundledGameRightWitness G c

theorem bundledGameWitness_length (G : UniqueGames.DKKMS.BundledGame)
    (c : Games.LabelCover.Assignment G.game) :
    (bundledGameWitness G c).length = G.nA * G.sA + G.nB * G.sB := by
  simp [bundledGameWitness, bundledGameLeftWitness, bundledGameRightWitness]

/-- Every declared unary size is bounded by the full encoded input. -/
theorem bundledGame_fields_le_encode_length (G : UniqueGames.DKKMS.BundledGame) :
    G.nA ≤ G.encode.length ∧ G.nB ≤ G.encode.length ∧
      G.sA ≤ G.encode.length ∧ G.sB ≤ G.encode.length := by
  simp only [UniqueGames.DKKMS.BundledGame.encode, UniqueGames.DKKMS.wirePair_length,
    UniqueGames.DKKMS.length_unary]
  omega

/-- The certificate of an assignment has length at most `2 · |G.encode|²`. -/
theorem bundledGameWitness_length_le (G : UniqueGames.DKKMS.BundledGame)
    (c : Games.LabelCover.Assignment G.game) :
    (bundledGameWitness G c).length ≤ 2 * G.encode.length ^ 2 := by
  rw [bundledGameWitness_length]
  obtain ⟨hA, hB, hsA, hsB⟩ := bundledGame_fields_le_encode_length G
  have hleft : G.nA * G.sA ≤ G.encode.length ^ 2 := by
    calc
      G.nA * G.sA ≤ G.encode.length * G.encode.length :=
        Nat.mul_le_mul hA hsA
      _ = G.encode.length ^ 2 := by ring
  have hright : G.nB * G.sB ≤ G.encode.length ^ 2 := by
    calc
      G.nB * G.sB ≤ G.encode.length * G.encode.length :=
        Nat.mul_le_mul hB hsB
      _ = G.encode.length ^ 2 := by ring
  omega

end
end PCP.Dinur
