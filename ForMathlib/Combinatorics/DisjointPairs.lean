import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Push

namespace ForMathlib

/-- If unequal pairs of values cannot be disjoint, at most one index is exceptional. -/
theorem exists_constant_off_singleton_of_no_disjoint_pairs {α β : Type*} [Fintype α]
    (hcard : 4 ≤ Fintype.card α) (a : α → β)
    (h : ∀ {i j p q}, i ≠ p → i ≠ q → j ≠ p → j ≠ q → a i ≠ a j → a p = a q) :
    ∃ i v, ∀ j, j ≠ i → a j = v := by
  classical
  have hnonempty : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  by_cases hc : ∀ i j, a i = a j
  · let i : α := Classical.choice hnonempty
    exact ⟨i, a i, fun j _ => hc j i⟩
  push Not at hc
  obtain ⟨i, j, hij⟩ := hc
  have hij' : i ≠ j := fun he => hij (congrArg a he)
  let s : Finset α := Finset.univ \ {i, j}
  have hs : 1 < s.card := by
    have hcount := Finset.card_sdiff_add_card_eq_card
      (Finset.subset_univ ({i, j} : Finset α))
    simp [hij'] at hcount
    change 1 < (Finset.univ \ {i, j}).card
    omega
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hs
  have hmem {r : α} : r ∈ s ↔ r ≠ i ∧ r ≠ j := by simp [s]
  obtain ⟨hpi, hpj⟩ := hmem.mp hp
  obtain ⟨hqi, hqj⟩ := hmem.mp hq
  have common {r : α} (hri : r ≠ i) (hrj : r ≠ j) : a r = a p :=
    h hri.symm hpi.symm hrj.symm hpj.symm hij
  have hside : a i = a p ∨ a j = a p := by
    by_contra! he
    have hpj' : a j = a q :=
      h hij' hqi.symm hpj hpq he.1
    exact he.2 (hpj'.trans (common hqi hqj))
  rcases hside with hi | hj
  · refine ⟨j, a p, fun r hrj => ?_⟩
    by_cases hri : r = i
    · exact hri ▸ hi
    · exact common hri hrj
  · refine ⟨i, a p, fun r hri => ?_⟩
    by_cases hrj : r = j
    · exact hrj ▸ hj
    · exact common hri hrj

end ForMathlib
