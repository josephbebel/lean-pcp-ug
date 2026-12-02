import Grassmann.Affine.FiniteDifference.Degree
import Grassmann.Affine.Plurality.Existence

/-!
# Degree-zero robust finite-difference base case

The `d = 0` base case of the robust finite-difference theorem. If the first finite-difference
test rejects with probability at most `ε`, then the tested function is `ε`-close to a constant.
The proof is the plurality/collision argument: first finite-difference rejection is pair
disagreement, and small pair disagreement implies closeness to a plurality value.
-/

namespace Grassmann.Affine

open scoped BigOperators

noncomputable section

namespace FiniteDifference

variable {V K : Type*}

/-- Pair-disagreement probability is invariant under swapping the two samples. -/
theorem pairDisagreement_eventProb_swap_eq
    [Fintype V] [DecidableEq K] (f : V → K) :
    Probability.eventProb (fun pair : V × V => f pair.1 ≠ f pair.2) =
      Probability.eventProb (fun pair : V × V => f pair.2 ≠ f pair.1) := by
  classical
  unfold Probability.eventProb
  apply congrArg Probability.avg
  funext pair
  simp [ne_comm]

/--
Degree-zero robust finite-difference theorem: if the first derivative test
rejects with probability at most `ε`, then the function is `ε`-close to a
constant.
-/
theorem exists_constant_close_of_firstDerivativeReject_le
    [Fintype V] [Nonempty V] [AddCommGroup V]
    [Ring K] [Fintype K] [Nonempty K] [DecidableEq K]
    (f : V → K) {ε : ℝ}
    (hderiv :
      Probability.eventProb (SampleDerivativeReject f pairBase pairDirection) ≤ ε) :
    ∃ c : K, Probability.eventProb (fun x : V => f x ≠ c) ≤ ε := by
  have hpair_reversed :
      Probability.eventProb (fun pair : V × V => f pair.2 ≠ f pair.1) ≤ ε := by
    rw [← derivativeReject_pair_eventProb_eq_pairDisagreement]
    exact hderiv
  have hpair :
      Probability.eventProb (fun pair : V × V => f pair.1 ≠ f pair.2) ≤ ε := by
    rw [pairDisagreement_eventProb_swap_eq f]
    exact hpair_reversed
  exact PluralityPointDecoder.exists_constant_close_of_pair_disagreement_le f hpair

/--
Degree-zero robust Reed-Muller base case in finite-difference form: if the
first derivative test rejects with probability at most `ε`, then `f` is
`ε`-close to a degree-zero finite-difference function.
-/
theorem exists_degreeLE_zero_close_of_firstDerivativeReject_le
    [Fintype V] [Nonempty V] [AddCommGroup V]
    [Ring K] [Fintype K] [Nonempty K] [DecidableEq K]
    (f : V → K) {ε : ℝ}
    (hderiv :
      Probability.eventProb (SampleDerivativeReject f pairBase pairDirection) ≤ ε) :
    ∃ g : V → K,
      DegreeLE 0 g ∧ Probability.eventProb (fun x : V => f x ≠ g x) ≤ ε := by
  rcases exists_constant_close_of_firstDerivativeReject_le f hderiv with ⟨c, hc⟩
  refine ⟨fun _ : V => c, ?_, ?_⟩
  · exact degreeLE_zero_const c
  · exact hc

end FiniteDifference

end

end Grassmann.Affine
