import Invariance.Mossel.MIST.Hybrid.ScalarCertificate

/-!
# Low-degree ordered mixed scalar certificates for MIST

In the proof of Mossel's Theorem 6.3 (Majority Is Stablest, MIST), the scalar replacement
certificate `ScalarSmoothZetaHybridCertificate` is indexed by the original coefficient model `Q`,
because its step budget is expressed through the low-degree influences `Inf_i^{≤ d}(Q)`. The
ordered finite-to-Gaussian chain, however, runs on the low-degree truncation `Q^{≤ d}`. This file
builds the certificate for `Q` from the chain for `Q^{≤ d}`, with the same endpoints and budgets.
-/

namespace Invariance.Mossel


open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace MultilinearCoefficientModel

variable {Ω : Type*} [Fintype Ω]
variable {m n : ℕ}

/--
The hybrid certificate for `Q` built from the ordered mixed scalar chain for `Q^{≤ d}`.

Its chain is the ordered mixed smooth `ζ_λ` mean of `Q^{≤ d}` at each hybrid time; the source and
target endpoints are the low-degree finite source and the low-degree Gaussian target. The step
hypothesis `hstep` charges every one-coordinate step against the low-degree influence budget of
the original model `Q`.
-/
def scalarSmoothZetaHybridCertificate_orderedMixed_lowDegreePart
    (Q : MultilinearCoefficientModel (n + 1) m)
    (probSeq : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ t : ℕ, FiniteOrthonormalEnsemble (probSeq t) m)
    (α lam : ℝ) (d : ℕ)
    (hstep : ∀ i : Fin (n + 1),
      |(Q.lowDegreePart d).orderedMixedScalarSmoothZetaMean probSeq E
          ((i : ℕ) + 1) lam -
        (Q.lowDegreePart d).orderedMixedScalarSmoothZetaMean probSeq E
          (i : ℕ) lam|
        ≤ Q.gaussianScalarZetaStepInfluenceBudget α lam d i) :
    ScalarSmoothZetaHybridCertificate Q
      (Q.scalarLowDegreeFiniteSmoothZetaMean probSeq E d lam)
      ((Q.lowDegreePart d).gaussianSmoothZetaMean lam)
      α lam d where
  E := fun t => (Q.lowDegreePart d).orderedMixedScalarSmoothZetaMean probSeq E t lam
  sourceLow_eq := by
    simpa [scalarLowDegreeFiniteSmoothZetaMean] using
      (Q.lowDegreePart d).orderedMixedScalarSmoothZetaMean_zero_time probSeq E lam
  target_eq := by
    exact (Q.lowDegreePart d).orderedMixedScalarSmoothZetaMean_all_gaussian probSeq E lam
  step := hstep

end MultilinearCoefficientModel

end

end Invariance.Mossel
