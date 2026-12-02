import Invariance.Mossel.Relaxed.HeadCoefficients
import Invariance.Mossel.TensorPrefix.Permutation

/-!
# Complete ensembles under coordinate permutations

This file transports complete finite orthonormal ensembles along an equality of laws (`cast`) and
along a permutation `π` of the first `n + 1` coordinates of a sequence of laws
(`tensorPrefixPermuteCompleteEnsemble`), so that a permuted product space again carries complete
bases.
-/

namespace Invariance.Mossel


open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace CompleteFiniteOrthonormalEnsemble

variable {Ω : Type*} [Fintype Ω] {m n : ℕ}

/-- Transport a complete finite orthonormal ensemble across an equality of laws. -/
def cast {p q : FiniteProbabilityMass Ω} (h : p = q)
    (E : CompleteFiniteOrthonormalEnsemble p m) :
    CompleteFiniteOrthonormalEnsemble q m := by
  cases h
  exact E

@[simp] theorem cast_ensemble_basis {p q : FiniteProbabilityMass Ω}
    (h : p = q) (E : CompleteFiniteOrthonormalEnsemble p m)
    (a : Fin (m + 1)) (x : Ω) :
    (cast h E).ensemble.basis a x = E.ensemble.basis a x := by
  cases h
  rfl

/--
The complete ensembles for the permuted sequence of laws `tensorPrefixPermuteProb π Pseq`:
coordinate `t < n + 1` gets the ensemble `Eseq (π.symm t)`, and coordinates `t ≥ n + 1` keep
`Eseq t`.
-/
def tensorPrefixPermuteCompleteEnsemble
    (π : Equiv.Perm (Fin (n + 1)))
    (Pseq : ℕ → FiniteProbabilityMass Ω)
    (Eseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m) :
    ∀ t : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (tensorPrefixPermuteProb (X := Ω) π Pseq t) m :=
  fun t : ℕ =>
    if ht : t < n + 1 then
      cast
        (by
          rw [tensorPrefixPermuteProb_apply_fin
            (X := Ω) π Pseq ⟨t, ht⟩])
        (Eseq (π.symm ⟨t, ht⟩))
    else by
      unfold tensorPrefixPermuteProb
      simp [ht]
      exact Eseq t

/--
For `i < n + 1`, the basis of the permuted ensemble at coordinate `i` is the basis of `Eseq` at
`π.symm i`.
-/
theorem tensorPrefixPermuteCompleteEnsemble_basis_fin
    (π : Equiv.Perm (Fin (n + 1)))
    (Pseq : ℕ → FiniteProbabilityMass Ω)
    (Eseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m)
    (i : Fin (n + 1)) (a : Fin (m + 1)) (x : Ω) :
    (tensorPrefixPermuteCompleteEnsemble π Pseq Eseq i).ensemble.basis a x =
      (Eseq (π.symm i)).ensemble.basis a x := by
  unfold tensorPrefixPermuteCompleteEnsemble
  rw [dite_eq_left i.isLt]
  simp

end CompleteFiniteOrthonormalEnsemble

end

end Invariance.Mossel
