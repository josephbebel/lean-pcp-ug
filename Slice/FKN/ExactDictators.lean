import Grassmann.DegreeOne.MultisliceCoordinates
import Slice.FKN.TranspositionAction

/-! Exact Boolean degree-one classification in the multislice used by FKN. -/

namespace Slice.FKN

open scoped BigOperators

/-- A Boolean degree-one function with at least two copies of every color is
the indicator of a set of colors at one position. -/
theorem boolean_degree_one_fkn_dictator {n c : ℕ} {κ : Fin c → ℕ}
    (hm : 0 < c) (hsum : ∑ i : Fin c, κ i = n) (hκ : ∀ i, 2 ≤ κ i)
    (f : Multislice n c κ → ℝ) (hf : IsDegreeOne f) (hbool : IsBooleanFun f) :
    ∃ (j : Fin n) (S : Finset (Fin c)),
      ∀ u, f u = if u.val j ∈ S then (1 : ℝ) else 0 := by
  classical
  obtain ⟨i, colors, hi⟩ :=
    Grassmann.DegreeOne.MultisliceTheory.exists_eq_colorSetIndicator_of_isBooleanDegreeOne
      hm hκ (fun x : BDMultislice c κ => f (bdToFkn hsum x))
      (transfer_isBooleanDegreeOne hsum f hf hbool)
  refine ⟨Fin.cast hsum i, colors, fun u => ?_⟩
  have hu := hi (fknToBd hsum u)
  rw [bdToFkn_fknToBd] at hu
  exact hu

end Slice.FKN
