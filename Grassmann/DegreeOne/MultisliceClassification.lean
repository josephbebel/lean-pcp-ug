import Grassmann.DegreeOne.Multislice
import Grassmann.DegreeOne.SymmetricGroup

/-!
# Boolean degree-one functions on the multislice

The general permutation classification descends to a fixed-multiplicity
colouring by making the row and column alternatives invariant under
permutations within the base colour blocks.
-/

namespace Grassmann.DegreeOne.MultisliceTheory

noncomputable section

variable {m : ℕ}

/-- **Lemma 8.1 of Filmus–Ihringer.**

Let `k_1,...,k_m ≥ 1` and `D = {c : k_c = 1}`. Every Boolean degree-1 function on `M(k)` either
depends only on the color of some fixed coordinate `i` (in the sense that agreeing at coordinate
`i` forces agreement of `f`), or depends only on which coordinate receives some color `c ∈ D`
(agreeing on *whether each coordinate has color `c`* forces agreement of `f`). -/
theorem eq_coordColor_or_colorPosition_of_isBooleanDegreeOne {k : Fin m → ℕ}
    (hm : 0 < m) (hk : ∀ c, 1 ≤ k c) (f : Multislice k → ℝ)
    (hf : IsBooleanDegreeOne (colorIndicator (k := k)) f) :
    (∃ i : Fin (∑ c, k c), ∀ x y : Multislice k, x.val i = y.val i → f x = f y) ∨
    (∃ c : Fin m, k c = 1 ∧
        ∀ x y : Multislice k, (∀ i, x.val i = c ↔ y.val i = c) → f x = f y) := by
  have hN : 0 < ∑ c, k c := by
    let c0 : Fin m := ⟨0, hm⟩
    have hle : k c0 ≤ ∑ c, k c := by
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ c0)
    exact lt_of_lt_of_le (hk c0) hle
  have hlift := liftF_isBooleanDegreeOne (k := k) f hf
  rcases SymmGroup.eq_rowIndicator_or_colIndicator_of_isBooleanDegreeOne
      hN (liftF (k := k) f) hlift with hrow | hcol
  · rcases hrow with ⟨i, J, hJ⟩
    exact Or.inl ⟨i, row_descends (k := k) f hJ⟩
  · rcases hcol with ⟨j, I, hI⟩
    let c := baseColor k j
    by_cases hc : k c = 1
    · exact Or.inr ⟨c, hc, column_descends_singleton (k := k) f hI hc⟩
    · have hcpos : 1 ≤ k c := hk c
      have hc2 : 2 ≤ k c := by omega
      have hconst := column_membership_constant (k := k) f hI hc2
      have hfx := column_descends_constant (k := k) f hI hconst
      let i0 : Fin (∑ c, k c) := ⟨0, hN⟩
      exact Or.inl ⟨i0, by intro x y _; exact hfx x y⟩

end

end Grassmann.DegreeOne.MultisliceTheory
