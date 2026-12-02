import PCP.RobustLTC.Basic
import Mathlib.Data.Finset.Card

/-!
# Projection of a code with large distance

This file proves the one-code case of the projection argument in Proposition 3.1 of
Ben-Sasson–Sudan, *Robust Locally Testable Codes and Products of Codes*. If distinct codewords
have Hamming distance at least `d`, restricting codewords to a set of more than `n - d`
coordinates is injective, so the restriction map is a bijection onto the projected code.
-/

namespace PCP.RobustLTC
section
namespace Projection

noncomputable section

/-- Restrict a word to the coordinates in a finite set. -/
def restrictWord {Index Alphabet : Type*} (I : Finset Index)
    (x : Word Index Alphabet) : I → Alphabet :=
  fun i => x i.1

/-- The code obtained by projecting every word in `C` to `I`. -/
def projectedCode {Index Alphabet : Type*}
    (C : Set (Word Index Alphabet)) (I : Finset Index) :
    Set (I → Alphabet) :=
  {v | ∃ x, x ∈ C ∧ restrictWord I x = v}

/-- The restriction map, with its codomain restricted to the projected code. -/
def restrictCodeMap {Index Alphabet : Type*}
    (C : Set (Word Index Alphabet)) (I : Finset Index) :
    {x // x ∈ C} → {v // v ∈ projectedCode C I} :=
  fun x => ⟨restrictWord I x.1, ⟨x.1, x.2, rfl⟩⟩

/-- Agreement on `I` forces all disagreements into the omitted coordinates. -/
theorem hammingDistance_le_compl_card_of_restrictWord_eq
    {Index Alphabet : Type*} [Fintype Index] [DecidableEq Index]
    [DecidableEq Alphabet]
    (I : Finset Index) {x y : Word Index Alphabet}
    (hxy : restrictWord I x = restrictWord I y) :
    hammingDistance x y ≤ Iᶜ.card := by
  classical
  change ((Finset.univ : Finset Index).filter (fun i => x i ≠ y i)).card ≤ Iᶜ.card
  apply Finset.card_le_card
  intro i hi
  rw [Finset.mem_compl]
  intro hiI
  have heq : x i = y i := congrFun hxy ⟨i, hiI⟩
  exact (Finset.mem_filter.mp hi).2 heq

/-- Restriction is injective on a code whose pairwise distance is at least `d`.

The hypothesis `|Index| - d < |I|` is the finite form of the paper's
`|I| ≥ n - d + 1` condition.
-/
theorem restrictWord_injectiveOn_of_hammingDistance
    {Index Alphabet : Type*} [Fintype Index] [DecidableEq Index]
    [DecidableEq Alphabet]
    (C : Set (Word Index Alphabet)) (d : ℕ)
    (hd : d ≤ Fintype.card Index)
    (hsep : ∀ ⦃x y⦄, x ∈ C → y ∈ C → x ≠ y →
      d ≤ hammingDistance x y)
    (I : Finset Index)
    (hI : Fintype.card Index - d < I.card) :
    Set.InjOn (restrictWord I) C := by
  intro x hx y hy hxy
  by_contra hne
  have hlower := hsep hx hy hne
  have hupper := hammingDistance_le_compl_card_of_restrictWord_eq I hxy
  have hI_le : I.card ≤ Fintype.card Index := by
    simpa [Finset.card_univ] using Finset.card_le_card (Finset.subset_univ I)
  rw [Finset.card_compl] at hupper
  omega

/-- If distinct codewords of `C` have Hamming distance at least `d` and `|Index| - d < |I|`, the
restriction map from `C` to its projection on `I` is a bijection. -/
theorem restrictCodeMap_bijective_of_hammingDistance
    {Index Alphabet : Type*} [Fintype Index] [DecidableEq Index]
    [DecidableEq Alphabet]
    (C : Set (Word Index Alphabet)) (d : ℕ)
    (hd : d ≤ Fintype.card Index)
    (hsep : ∀ ⦃x y⦄, x ∈ C → y ∈ C → x ≠ y →
      d ≤ hammingDistance x y)
    (I : Finset Index)
    (hI : Fintype.card Index - d < I.card) :
    Function.Bijective (restrictCodeMap C I) := by
  have hinj := restrictWord_injectiveOn_of_hammingDistance C d hd hsep I hI
  constructor
  · intro x y hxy
    apply Subtype.ext
    apply hinj x.2 y.2
    exact congrArg Subtype.val hxy
  · intro v
    rcases v.2 with ⟨x, hx, hv⟩
    refine ⟨⟨x, hx⟩, ?_⟩
    apply Subtype.ext
    change restrictWord I x = v
    exact hv

end
end Projection
end
end PCP.RobustLTC
