import Invariance.Mossel.ARIT.RoleEvaluation
import Invariance.Mossel.SmoothedTheorem.Final

/-!
# Smoothed invariance from a pairwise-independent role law

This file combines the covariance step of the proof of Theorem 6.6 of Mossel, "Gaussian bounds
for noise correlation of functions" (`Invariance.Mossel.ARIT.CovarianceBridge`), with the
ordered-hybrid smoothed invariance theorem. The replacement coordinate law is the independent
product of the marginals of the pairwise-independent law.
-/

namespace Invariance.Mossel


open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace VectorMultilinearCoefficientModel

variable {I Omega : Type*}

/--
The ordered-hybrid smoothed theorem specialized to a sequence of
pairwise-independent role laws and the independent products of their
marginals.
-/
theorem smoothedTheorem_pairwiseIndependent_to_piProduct_exists_constants
    [Fintype I] [DecidableEq I] [Fintype Omega] [DecidableEq Omega]
    {m M n k : Nat}
    (Q : VectorMultilinearCoefficientModel ((n + 1) + 1) M k)
    (Pseq : Nat -> FiniteProbabilityMass (I -> Omega))
    (E : forall t : Nat, forall i : I,
      FiniteOrthonormalEnsemble (coordinateMarginal (Pseq t) i) m)
    (hpair : forall t : Nat, forall i j : I, i ≠ j ->
      pairwiseIndependent (coordinatePairMass (Pseq t) i j))
    (decode : Fin (M + 1) ≃ Option (I × Fin m))
    (hzero : decode 0 = none)
    {alpha : Real}
    (hatomSource : forall t : Nat,
      Invariance.MOO.nonzeroAtomMassAtLeast (Pseq t) alpha)
    (hatomTarget : forall t : Nat,
      Invariance.MOO.nonzeroAtomMassAtLeast
        (piProductMass (fun i : I => coordinateMarginal (Pseq t) i)) alpha)
    (halpha : 0 < alpha) :
    let targetMass : Nat -> FiniteProbabilityMass (I -> Omega) := fun t =>
      piProductMass (fun i : I => coordinateMarginal (Pseq t) i)
    let sourceEnsemble : forall t : Nat, FiniteOrthonormalEnsemble (Pseq t) M :=
      fun t => pairwiseIndependentRoleEnsemble (Pseq t) (E t) (hpair t) decode hzero
    let targetEnsemble : forall t : Nat,
        FiniteOrthonormalEnsemble (targetMass t) M := fun t =>
      piProductRoleEnsemble (fun i : I => coordinateMarginal (Pseq t) i)
        (E t) decode hzero
    ∃ K0 : Real, forall K : Real, K0 ≤ K ->
      (∃ cZeta CZeta : Real,
        OrderedHybridTruncSmoothedEndpoint
          Q Pseq targetMass sourceEnsemble targetEnsemble K cZeta CZeta) ∧
      (∃ cChi CChi : Real,
        OrderedHybridProductSmoothedEndpoint
          Q Pseq targetMass sourceEnsemble targetEnsemble K cChi CChi) := by
  dsimp only
  apply smoothedTheorem_orderedHybrid_exists_constants
  · exact hatomSource
  · exact hatomTarget
  · intro t
    exact degreeTwoMomentMatch_pairwiseIndependent_to_piProduct
      (Pseq t) (E t) (hpair t) decode hzero
  · exact halpha

/--
The ordered-hybrid smoothed invariance bound of Mossel's Theorem 6.6 for role functions expanded
in their complete marginal tensor bases, comparing the pairwise-independent laws with the
products of their marginals.
-/
theorem smoothedTheorem_roleFunctions_pairwiseIndependent_to_piProduct
    [Fintype I] [DecidableEq I] [Fintype Omega] [DecidableEq Omega]
    {m M n k : Nat}
    (Pseq : Nat -> FiniteProbabilityMass (I -> Omega))
    (E : forall t : Nat, forall i : I,
      CompleteFiniteOrthonormalEnsemble (coordinateMarginal (Pseq t) i) m)
    (hpair : forall t : Nat, forall i j : I, i ≠ j ->
      pairwiseIndependent (coordinatePairMass (Pseq t) i j))
    (role : Fin k ≃ I)
    (f : I -> NonemptyTensorPowerType Omega (n + 1) -> Real)
    (decode : Fin (M + 1) ≃ Option (I × Fin m))
    (hzero : decode 0 = none)
    {alpha : Real}
    (hatomSource : forall t : Nat,
      Invariance.MOO.nonzeroAtomMassAtLeast (Pseq t) alpha)
    (hatomTarget : forall t : Nat,
      Invariance.MOO.nonzeroAtomMassAtLeast
        (piProductMass (fun i : I => coordinateMarginal (Pseq t) i)) alpha)
    (halpha : 0 < alpha) :
    let Q : VectorMultilinearCoefficientModel ((n + 1) + 1) M k :=
      roleCoefficientModel E role f decode
    let targetMass : Nat -> FiniteProbabilityMass (I -> Omega) := fun t =>
      piProductMass (fun i : I => coordinateMarginal (Pseq t) i)
    let sourceEnsemble : forall t : Nat, FiniteOrthonormalEnsemble (Pseq t) M :=
      fun t => pairwiseIndependentRoleEnsemble (Pseq t)
        (fun i => (E t i).ensemble) (hpair t) decode hzero
    let targetEnsemble : forall t : Nat,
        FiniteOrthonormalEnsemble (targetMass t) M := fun t =>
      piProductRoleEnsemble (fun i : I => coordinateMarginal (Pseq t) i)
        (fun i => (E t i).ensemble) decode hzero
    ∃ K0 : Real, forall K : Real, K0 ≤ K ->
      (∃ cZeta CZeta : Real,
        OrderedHybridTruncSmoothedEndpoint
          Q Pseq targetMass sourceEnsemble targetEnsemble K cZeta CZeta) ∧
      (∃ cChi CChi : Real,
        OrderedHybridProductSmoothedEndpoint
          Q Pseq targetMass sourceEnsemble targetEnsemble K cChi CChi) := by
  dsimp only
  exact smoothedTheorem_pairwiseIndependent_to_piProduct_exists_constants
    (roleCoefficientModel E role f decode) Pseq
    (fun t i => (E t i).ensemble) hpair decode hzero
    hatomSource hatomTarget halpha

end VectorMultilinearCoefficientModel

end

end Invariance.Mossel
