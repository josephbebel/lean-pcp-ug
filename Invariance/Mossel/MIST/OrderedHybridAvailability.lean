import Invariance.Mossel.MIST.Hybrid.StepBudget
import Invariance.Mossel.MIST.SmoothZeta.LowSourceFinal
import Invariance.Mossel.CorrelatedSpaces.MarginalAtomMass

/-!
# Mossel's MIST theorem through the ordered scalar hybrid

This file proves the hypothesis `MistPaperMarginalScalarLowSourceHybridAvailability` of the
smooth-`ζ_λ` argument for Theorem 6.3 (Majority Is Stablest, MIST) of Mossel, *Gaussian bounds for
noise correlation of functions*. The required hybrid certificates are the ordered mixed
finite-to-Gaussian chains on the left and right SVD-changed Bonami-smoothed scalar models. With
it, the file proves Theorem 6.3 for finite prefixes without further analytic hypotheses.
-/

namespace Invariance.Mossel


open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace CompleteFiniteOrthonormalEnsemble

variable {X Y : Type*} [Fintype X] [Fintype Y]
variable {m N : ℕ}

/--
The ordered mixed finite-to-Gaussian replacement certificates give
`MistPaperMarginalScalarLowSourceHybridAvailability`, the scalar hybrid hypothesis of the
smooth-`ζ_λ` proof of Mossel's Theorem 6.3, when all atoms of both marginals have mass at least
`α > 0`.
-/
theorem mistPaperMarginalScalarLowSourceHybridAvailability_orderedMixed
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    {α : ℝ} (hα0 : 0 < α)
    (hatomLeft : ∀ i : ℕ,
      Invariance.MOO.nonzeroAtomMassAtLeast
        (paperLeftMarginalSeq PXY i) α)
    (hatomRight : ∀ i : ℕ,
      Invariance.MOO.nonzeroAtomMassAtLeast
        (paperRightMarginalSeq PXY i) α) :
    MistPaperMarginalScalarLowSourceHybridAvailability
      PXY EX EY N α := by
  intro γ hγ0 hγ1 B hB1 τ hτ0 hτhalf
  dsimp
  intro f g _hfg _hInf lam hlam
  let d := smoothedTruncationPowerDegree
    (1 / 6) (B * Real.log (1 / α)) τ
  let EXsvd := pairSVDLeftChangedEnsembleSeq PXY EX EY
  let EYsvd := pairSVDRightChangedEnsembleSeq PXY EX EY
  let QL :=
    pairLeftSourceModel EXsvd N
      (pairBonamiSmoothedLeft (paperLeftMarginalSeq PXY) N γ f)
  let QR :=
    pairRightSourceModel EYsvd N
      (pairBonamiSmoothedRight (paperRightMarginalSeq PXY) N γ g)
  have Hleft :
      MultilinearCoefficientModel.ScalarSmoothZetaHybridCertificate QL
        (QL.scalarLowDegreeFiniteSmoothZetaMean
          (paperLeftMarginalSeq PXY) (sequenceEnsemble EXsvd) d lam)
        ((QL.lowDegreePart d).gaussianSmoothZetaMean lam)
        α lam d :=
    QL.scalarSmoothZetaHybridCertificate_orderedMixed_lowDegreePart_hypercontractive
      (paperLeftMarginalSeq PXY) (sequenceEnsemble EXsvd)
      hα0 hatomLeft d hlam
  have Hright :
      MultilinearCoefficientModel.ScalarSmoothZetaHybridCertificate QR
        (QR.scalarLowDegreeFiniteSmoothZetaMean
          (paperRightMarginalSeq PXY) (sequenceEnsemble EYsvd) d lam)
        ((QR.lowDegreePart d).gaussianSmoothZetaMean lam)
        α lam d :=
    QR.scalarSmoothZetaHybridCertificate_orderedMixed_lowDegreePart_hypercontractive
      (paperRightMarginalSeq PXY) (sequenceEnsemble EYsvd)
      hα0 hatomRight d hlam
  exact ⟨by
    constructor
    · simpa [mistPaperLeftLowDegreeSourceScalarSmoothZetaMean,
        mistPaperLeftLowDegreeGaussianSmoothZetaMean, QL, EXsvd, d] using Hleft
    · simpa [mistPaperRightLowDegreeSourceScalarSmoothZetaMean,
        mistPaperRightLowDegreeGaussianSmoothZetaMean, QR, EYsvd, d] using Hright⟩

/--
Mossel's Theorem 6.3 for `0 < α ≤ 1/2`, `0 < ρ < 1` and `ε > 0`, through the ordered scalar
smooth-`ζ_λ` hybrid.

If all atoms of each `PXY i` have mass at least `α` and maximal correlation at most `ρ`, there is
`0 < τ < 1/2` such that every pair `f, g` with values in `[0, 1]` and low-degree influences below
`τ` satisfies the two-sided conclusion `MistPaperTwoFunctionConclusion PXY N ρ ε f g`.
-/
theorem mossel_thm_MIST_paper_orderedHybrid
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
    (hatom : ∀ i : ℕ,
      Invariance.MOO.nonzeroAtomMassAtLeast (PXY i) α)
    (hmax : ∀ i : ℕ, FiniteProbabilityMass.maxCorrelationAtMost (PXY i) ρ) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 / 2 ∧
      ∀ (f : NonemptyTensorPowerType X N → ℝ)
        (g : NonemptyTensorPowerType Y N → ℝ),
        PairFunctionsMemIccLeftRight f g →
        MistPaperLowDegreeInfluence PXY EX EY N α τ f g →
        MistPaperTwoFunctionConclusion PXY N ρ ε f g := by
  have hatomLeft : ∀ i : ℕ,
      Invariance.MOO.nonzeroAtomMassAtLeast
        (paperLeftMarginalSeq PXY i) α := by
    intro i
    simpa [paperLeftMarginalSeq] using
      FiniteProbabilityMass.marginalLeft_hypercontractivity_nonzeroAtomMassAtLeast
        (PXY i) (hatom i)
  have hatomRight : ∀ i : ℕ,
      Invariance.MOO.nonzeroAtomMassAtLeast
        (paperRightMarginalSeq PXY i) α := by
    intro i
    simpa [paperRightMarginalSeq] using
      FiniteProbabilityMass.marginalRight_hypercontractivity_nonzeroAtomMassAtLeast
        (PXY i) (hatom i)
  exact
    mossel_thm_MIST_paper_from_scalarLowSourceHybridAvailability
      PXY EX EY hα0 hαhalf hρ hε hmax
      (mistPaperMarginalScalarLowSourceHybridAvailability_orderedMixed
        PXY EX EY hα0 hatomLeft hatomRight)

/--
`mossel_thm_MIST_paper_orderedHybrid` with the atom hypothesis stated as
`FiniteProbabilityMass.nonzeroAtomMassAtLeast`, the form used in the public statement.
-/
theorem mossel_thm_MIST_paper_orderedHybrid_finiteAtom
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
    (hatom : ∀ i : ℕ,
      FiniteProbabilityMass.nonzeroAtomMassAtLeast (PXY i) α)
    (hmax : ∀ i : ℕ, FiniteProbabilityMass.maxCorrelationAtMost (PXY i) ρ) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 / 2 ∧
      ∀ (f : NonemptyTensorPowerType X N → ℝ)
        (g : NonemptyTensorPowerType Y N → ℝ),
        PairFunctionsMemIccLeftRight f g →
        MistPaperLowDegreeInfluence PXY EX EY N α τ f g →
        MistPaperTwoFunctionConclusion PXY N ρ ε f g := by
  have hatomH : ∀ i : ℕ,
      Invariance.MOO.nonzeroAtomMassAtLeast (PXY i) α := by
    intro i ω hω
    exact hatom i ω hω
  exact
    mossel_thm_MIST_paper_orderedHybrid
      PXY EX EY hα0 hαhalf hρ hε hatomH hmax

/--
Mossel's Theorem 6.3 for finite prefixes with the paper's hypothesis `0 ≤ ρ < 1`. For `ρ > 0`
this is `mossel_thm_MIST_paper_orderedHybrid_finiteAtom`; the case `ρ = 0` uses the finite-prefix
theorem `mossel_thm_MIST_paper`.
-/
theorem mossel_thm_MIST_paper_orderedHybrid_finiteAtom_nonneg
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
    (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1)
    (hε : 0 < ε)
    (hatom : ∀ i : ℕ,
      FiniteProbabilityMass.nonzeroAtomMassAtLeast (PXY i) α)
    (hmax : ∀ i : ℕ, FiniteProbabilityMass.maxCorrelationAtMost (PXY i) ρ) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 / 2 ∧
      ∀ (f : NonemptyTensorPowerType X N → ℝ)
        (g : NonemptyTensorPowerType Y N → ℝ),
        PairFunctionsMemIccLeftRight f g →
        MistPaperLowDegreeInfluence PXY EX EY N α τ f g →
        MistPaperTwoFunctionConclusion PXY N ρ ε f g := by
  by_cases hρpos : 0 < ρ
  · exact
      mossel_thm_MIST_paper_orderedHybrid_finiteAtom
        PXY EX EY hα0 hαhalf ⟨hρpos, hρ1⟩ hε hatom hmax
  · have hρeq : ρ = 0 := le_antisymm (le_of_not_gt hρpos) hρ0
    subst ρ
    exact
      mossel_thm_MIST_paper
        PXY EX EY hα0 hαhalf (by norm_num) (by norm_num) hε hatom hmax

end CompleteFiniteOrthonormalEnsemble

end

end Invariance.Mossel
