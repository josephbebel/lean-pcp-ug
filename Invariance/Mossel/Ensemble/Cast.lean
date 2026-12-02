import Invariance.Mossel.Ensemble.Orthonormal

/-!
# Casting finite orthonormal ensembles across equal probability masses

In the hybrid argument for the invariance principle the same one-coordinate law appears under
several expressions (after a permutation, or as a hybrid law at a given time). This file defines
`FiniteOrthonormalEnsemble.cast`, which transports an orthonormal ensemble across an equality of
probability masses without changing its basis functions, and its `simp` lemmas.
-/

namespace Invariance.Mossel

open Probability

noncomputable section

namespace FiniteOrthonormalEnsemble

variable {Ω : Type*} [Fintype Ω] {m : ℕ}

/-- Transport an orthonormal ensemble across an equality of probability masses. -/
def cast {P Q : FiniteProbabilityMass Ω} (h : P = Q)
    (E : FiniteOrthonormalEnsemble P m) :
    FiniteOrthonormalEnsemble Q m := by
  cases h
  exact E

@[simp] theorem cast_basis {P Q : FiniteProbabilityMass Ω} (h : P = Q)
    (E : FiniteOrthonormalEnsemble P m) :
    (cast h E).basis = E.basis := by
  cases h
  rfl

@[simp] theorem cast_basis_apply {P Q : FiniteProbabilityMass Ω} (h : P = Q)
    (E : FiniteOrthonormalEnsemble P m) (a : Fin (m + 1)) (x : Ω) :
    (cast h E).basis a x = E.basis a x := by
  cases h
  rfl

/--
Changing the index of a dependent ensemble family by an explicit equality does
not change the projected basis function.
-/
theorem family_basis_congr_index {P : ℕ → FiniteProbabilityMass Ω}
    (E : ∀ i : ℕ, FiniteOrthonormalEnsemble (P i) m)
    {i j : ℕ} (hij : i = j) (a : Fin (m + 1)) (x : Ω) :
    (E i).basis a x = (E j).basis a x := by
  cases hij
  rfl

end FiniteOrthonormalEnsemble

end

end Invariance.Mossel
