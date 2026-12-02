import UniqueGames.DKKMS.Weighted.Encoding
import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime

namespace UniqueGames.DKKMS

open Turing.MultiTapeTM

/-- The polynomial-time weighted Unique Games Conjecture for finitely presented weighted games. -/
def WeightedUniqueGamesConjecturePoly {S : Type*} (enc : S ↪ List Bool)
    (srcYes srcNo : S → Prop) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ sA : ℕ, ∃ f : S → MultWeightedGame,
    ComputableInPolyTime f enc multWeightedGameEncoding.embedding ∧
    (∀ x, srcYes x → (f x).toWeighted.sA = sA ∧
      (f x).toWeighted.IsUniqueGame ∧ (f x).toWeighted.Yes (1 - δ)) ∧
    (∀ x, srcNo x → (f x).toWeighted.sA = sA ∧
      (f x).toWeighted.IsUniqueGame ∧ (f x).toWeighted.No δ)

/-- The polynomial-time weighted `d`-to-`1` Conjecture for finitely presented weighted games. -/
def WeightedDTo1ConjecturePoly {S : Type*} (enc : S ↪ List Bool)
    (srcYes srcNo : S → Prop) (d : ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ sA : ℕ, ∃ f : S → MultWeightedGame,
    ComputableInPolyTime f enc multWeightedGameEncoding.embedding ∧
    (∀ x, srcYes x → (f x).toWeighted.sA = sA ∧
      (f x).toWeighted.IsDTo1 d ∧ (f x).toWeighted.Yes 1) ∧
    (∀ x, srcNo x → (f x).toWeighted.sA = sA ∧
      (f x).toWeighted.IsDTo1 d ∧ (f x).toWeighted.No δ)

/-- Forget the polynomial-time certificate and interpret the finitely presented weighted games. -/
theorem weightedUniqueGamesConjecture_of_poly {S : Type*} {enc : S ↪ List Bool}
    {srcYes srcNo : S → Prop} (h : WeightedUniqueGamesConjecturePoly enc srcYes srcNo) :
    WeightedUniqueGamesConjecture srcYes srcNo := by
  intro δ hδ
  obtain ⟨sA, f, _, hy, hn⟩ := h δ hδ
  exact ⟨sA, fun x => (f x).toWeighted, hy, hn⟩

/-- Forget the polynomial-time certificate and interpret the finitely presented weighted games. -/
theorem weightedDTo1Conjecture_of_poly {S : Type*} {enc : S ↪ List Bool}
    {srcYes srcNo : S → Prop} {d : ℕ} (h : WeightedDTo1ConjecturePoly enc srcYes srcNo d) :
    WeightedDTo1Conjecture srcYes srcNo d := by
  intro δ hδ
  obtain ⟨sA, f, _, hy, hn⟩ := h δ hδ
  exact ⟨sA, fun x => (f x).toWeighted, hy, hn⟩

end UniqueGames.DKKMS
