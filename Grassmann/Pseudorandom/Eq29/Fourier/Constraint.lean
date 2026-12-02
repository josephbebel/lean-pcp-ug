import Grassmann.Pseudorandom.Eq29.Fourier.FirstThreeSection
import Grassmann.Pseudorandom.Eq29.Fourier.SourceKernel

/-!
# Equation (29) frequency constraint

The zero-frequency constraint of the four equation-(29) sources (Khot–Minzer–Safra, ECCC
TR18-006) may carry an extra linear map `residual` in the fourth row, beyond the cleaned map
`eq29ClearedK4Map`. Translating the first three sources by `Eq29.residualTranslation` turns
this constraint into the one with residual `0` (`constraintIndicator_translation`), and hence
reindexes any weighted sum over sources (`residualConstraint_reindex`).
-/

noncomputable section

namespace Grassmann.Pseudorandom
namespace Fourier.NormalForm
namespace Eq29


open scoped BigOperators
open Boolean

/-- With residual `0`, the four-source frequency is the sum of the dual frequency actions of
the four cleaned equation-(29) maps. -/
theorem fourSourceFrequency_zeroResidual
    {V : Type*} [AddCommGroup V] [Module F2 V]
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (source :
      ClearedSourceFour V sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1) :
    fourSourceFrequency sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1
        0 source =
      dualFrequencyAction
            (eq29ClearedK1Map sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1)
            source.1 +
        dualFrequencyAction
            (eq29ClearedK2Map sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1)
            source.2.1 +
      dualFrequencyAction
          (eq29ClearedK3Map sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1)
          source.2.2.1 +
      dualFrequencyAction
          (eq29ClearedK4Map sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1)
          source.2.2.2 := by
  have hzero :
      dualFrequencyAction
          (0 :
            (ClearedK4Index sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a delta1 → F2) →ₗ[F2]
              (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
                delta1 → F2))
          source.2.2.2 = 0 := by
    funext i
    simp [dualFrequencyAction]
  unfold fourSourceFrequency
  rw [hzero, add_zero]

/-- The indicator (`1` or `0`) that the four-source frequency `fourSourceFrequency`, with the
extra fourth-row map `residual`, vanishes at every coordinate. -/
def constraintIndicator
    {V : Type*} [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (residual :
      (ClearedK4Index sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a delta1 → F2) →ₗ[F2]
        (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 → F2))
    (source :
      ClearedSourceFour V sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1) : ℝ :=
  if ∀ i,
      fourSourceFrequency sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1
        residual source i = 0 then 1 else 0

/-- The constraint indicator with `residual` at the translated source `residualTranslation …
source` equals the constraint indicator with residual `0` at `source`. -/
theorem constraintIndicator_translation
    {V : Type*} [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (residual :
      (ClearedK4Index sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a delta1 → F2) →ₗ[F2]
        (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 → F2))
    (source :
      ClearedSourceFour V sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1) :
    constraintIndicator residual
        (residualTranslation sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1
          residual source) =
      constraintIndicator 0 source := by
  unfold constraintIndicator
  rw [fourSourceFrequency_residualTranslation]

/-- Reindexing a weighted sum of constraint indicators: summing `weight · constraintIndicator
residual` over all sources equals summing `weight ∘ residualTranslation` times the indicator
with residual `0`. -/
theorem residualConstraint_reindex
    {V : Type*} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (residual :
      (ClearedK4Index sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a delta1 → F2) →ₗ[F2]
        (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 → F2))
    (weight :
      ClearedSourceFour V sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 → ℝ) :
    (∑ source, weight source * constraintIndicator residual source) =
      ∑ source,
        weight
            (residualTranslation sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1
              residual source) *
          constraintIndicator 0 source := by
  classical
  let translate :
      ClearedSourceFour V sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 ≃
        ClearedSourceFour V sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 :=
    residualTranslation sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 residual
  let summand :
      ClearedSourceFour V sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 → ℝ :=
    fun source => weight source * constraintIndicator residual source
  calc
    (∑ source, weight source * constraintIndicator residual source) =
        ∑ source, summand source := rfl
    _ = ∑ source, summand (translate source) :=
      (Equiv.sum_comp translate summand).symm
    _ = ∑ source, weight (translate source) * constraintIndicator 0 source := by
      apply Finset.sum_congr rfl
      intro source _
      unfold summand
      rw [constraintIndicator_translation]

end Eq29
end Fourier.NormalForm
end Grassmann.Pseudorandom
