import UniqueGames.DKKMS.GameEncoding
import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime

namespace UniqueGames.DKKMS

open Turing.MultiTapeTM

/-- The Unique Games Conjecture with a polynomial-time reduction into encoded games. -/
def UniqueGamesConjecturePoly {S : Type*} (enc : S ↪ List Bool) (srcYes srcNo : S → Prop) :
    Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ sA : ℕ, ∃ f : S → BundledGame,
    ComputableInPolyTime f enc bundledGameEncoding.embedding ∧
    (∀ x, srcYes x → (f x).sA = sA ∧ (f x).IsUniqueGame ∧ (f x).Yes (1 - δ)) ∧
    (∀ x, srcNo x → (f x).sA = sA ∧ (f x).IsUniqueGame ∧ (f x).No δ)

/-- The `d`-to-`1` Games Conjecture with a polynomial-time reduction and perfect completeness. -/
def DTo1ConjecturePoly {S : Type*} (enc : S ↪ List Bool) (srcYes srcNo : S → Prop)
    (d : ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ sA : ℕ, ∃ f : S → BundledGame,
    ComputableInPolyTime f enc bundledGameEncoding.embedding ∧
    (∀ x, srcYes x → (f x).sA = sA ∧ (f x).IsDTo1 d ∧ (f x).Yes 1) ∧
    (∀ x, srcNo x → (f x).sA = sA ∧ (f x).IsDTo1 d ∧ (f x).No δ)

/-- Forget the polynomial-time certificate. -/
theorem uniqueGamesConjecture_of_poly {S : Type*} {enc : S ↪ List Bool}
    {srcYes srcNo : S → Prop} (h : UniqueGamesConjecturePoly enc srcYes srcNo) :
    UniqueGamesConjecture srcYes srcNo := by
  intro δ hδ
  obtain ⟨sA, f, _, hy, hn⟩ := h δ hδ
  exact ⟨sA, f, hy, hn⟩

/-- Forget the polynomial-time certificate. -/
theorem dTo1Conjecture_of_poly {S : Type*} {enc : S ↪ List Bool}
    {srcYes srcNo : S → Prop} {d : ℕ} (h : DTo1ConjecturePoly enc srcYes srcNo d) :
    DTo1Conjecture srcYes srcNo d := by
  intro δ hδ
  obtain ⟨sA, f, _, hy, hn⟩ := h δ hδ
  exact ⟨sA, f, hy, hn⟩

end UniqueGames.DKKMS
