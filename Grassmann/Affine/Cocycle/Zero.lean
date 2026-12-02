import Grassmann.Affine.Cocycle.Completion
import Probability.Events.Zero

/-!
# Zero-error finite-difference cocycles

The zero-error case of the finite-difference Reed–Muller induction. If the sampled cocycle-failure
event has probability zero, the cocycle law holds at every triple, and the completion theorem
`exists_degreeLE_succ_close_of_exactCocycle_derivativeApprox` applies directly.
-/

namespace Grassmann.Affine

noncomputable section

namespace FiniteDifference

variable {V K : Type*} {d : ℕ}

/-- Zero sampled cocycle failure forces the exact additive cocycle identity. -/
theorem derivativeCocycleExact_of_failure_eventProb_eq_zero
    [Fintype V] [Nonempty V] [Add V] [Add K]
    (Q : V → V → K)
    (hzero : Probability.eventProb (derivativeCocycleSampleFailure Q) = 0) :
    DerivativeCocycleExact Q := by
  intro h k x
  have hnot :
      ¬ derivativeCocycleSampleFailure Q (h, (k, x)) :=
    (Probability.eventProb_eq_zero_iff_forall_not
      (derivativeCocycleSampleFailure Q)).1 hzero (h, (k, x))
  simpa [derivativeCocycleSampleFailure, derivativeCocycleFailure,
    derivativeCocycleSampleH, derivativeCocycleSampleK, derivativeCocycleSampleX]
    using hnot

/--
Zero-error cocycle completion. If the cocycle law for `Q` fails with probability zero, every `Q h`
has degree `≤ d`, and `Q` differs from the derivatives of `f` with probability at most `ε`, then
`f` is `ε`-close to a function of degree `≤ d + 1`.
-/
theorem exists_degreeLE_succ_close_of_zeroCocycleFailure_derivativeApprox
    [Fintype V] [Nonempty V] [AddCommGroup V]
    [Ring K] [Fintype K] [Nonempty K] [DecidableEq K]
    (f : V → K) {Q : V → V → K} {ε : ℝ}
    (hzero : Probability.eventProb (derivativeCocycleSampleFailure Q) = 0)
    (hdeg : ∀ h : V, DegreeLE d (Q h))
    (happrox : Probability.eventProb (derivativeApproxSampleError f Q) ≤ ε) :
    ∃ g : V → K,
      DegreeLE (d + 1) g ∧ Probability.eventProb (fun x : V => f x ≠ g x) ≤ ε :=
  exists_degreeLE_succ_close_of_exactCocycle_derivativeApprox f
    (derivativeCocycleExact_of_failure_eventProb_eq_zero Q hzero) hdeg happrox

end FiniteDifference

end

end Grassmann.Affine
