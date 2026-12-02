import Invariance.Mossel.MIST.SmoothZeta.ScalarHybrid

/-!
# Theorem 6.3 from scalar hybrid certificates for the low-degree source

This file deduces Theorem 6.3 of Mossel, *Gaussian bounds for noise correlation of functions*
(the "Majority is Stablest" type bound, MIST) from
`MistPaperMarginalScalarLowSourceHybridAvailability`: finite-to-Gaussian hybrid certificates for
the smoothed truncation `ζ_λ`, one for each of the left and right marginals in the SVD-changed
bases, starting from the low-degree part of the finite source. The remaining steps (source
smoothing, the Bonami bound on the high-degree tail, Borell's Gaussian bound and the choice of
the smoothing parameters) are carried out in the lemmas this theorem combines. The certificates
themselves are constructed by `mistPaperMarginalScalarLowSourceHybridAvailability_orderedMixed`
in `Invariance.Mossel.MIST.OrderedHybridAvailability`.
-/

namespace Invariance.Mossel


open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace CompleteFiniteOrthonormalEnsemble

variable {X Y : Type*} [Fintype X] [Fintype Y]
variable {m N : ℕ}

/--
Theorem 6.3 of Mossel's paper, assuming the scalar hybrid certificates
`MistPaperMarginalScalarLowSourceHybridAvailability`: for `0 < α ≤ 1/2`, `ρ ∈ (0,1)` bounding the
maximal correlation of every coordinate and `ε > 0`, there is `τ ∈ (0, 1/2)` such that every pair
of `[0,1]`-valued `f, g` satisfying `MistPaperLowDegreeInfluence` at `τ` satisfies
`MistPaperTwoFunctionConclusion`. The error between the low-degree finite source and the full
source is controlled by the Bonami high-degree tail estimate.
-/
theorem mossel_thm_MIST_paper_from_scalarLowSourceHybridAvailability
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    {α ρ ε : ℝ}
    (hα0 : 0 < α)
    (hαhalf : α ≤ 1 / 2)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hε : 0 < ε)
    (hmax : ∀ i : ℕ, FiniteProbabilityMass.maxCorrelationAtMost (PXY i) ρ)
    (hhybrid :
      MistPaperMarginalScalarLowSourceHybridAvailability PXY EX EY N α) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 / 2 ∧
      ∀ (f : NonemptyTensorPowerType X N → ℝ)
        (g : NonemptyTensorPowerType Y N → ℝ),
        PairFunctionsMemIccLeftRight f g →
        MistPaperLowDegreeInfluence PXY EX EY N α τ f g →
        MistPaperTwoFunctionConclusion PXY N ρ ε f g := by
  exact
    mossel_thm_MIST_paper_from_lowDegreeVectorGaussianZetaPowerTransfer
      PXY EX EY hα0 hαhalf hρ hε hmax
      (mistPaperDiagonalGaussianLowDegreeVectorZetaPowerTransfer_of_scalarLowSourceHybridAvailability
        PXY EX EY hα0 hαhalf hhybrid)

end CompleteFiniteOrthonormalEnsemble

end

end Invariance.Mossel
