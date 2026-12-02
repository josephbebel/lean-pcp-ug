import Grassmann.Pseudorandom.Eq29.Fourier.Constraint
import Grassmann.Pseudorandom.Eq29.Fourier.KernelInverse

/-!
# Equation (29) finite-sum reindex

In the four-source Fourier sum of equation (29) (Khot–Minzer–Safra, ECCC TR18-006, Section 7),
the zero-frequency indicator is removed by restricting to its support, the zero-sum source
kernel, and reindexing that kernel by the eleven free blocks of equation (29)
(`cleanConstraint_reindex`). With an extra fourth-row residual, the residual translation is
applied first (`residualToPaper_reindex`).
-/

noncomputable section

namespace Grassmann.Pseudorandom
namespace Fourier.NormalForm
namespace Eq29


open scoped BigOperators
open Boolean

/-- Summing `weight` times the zero-frequency indicator (residual `0`) over all source tuples
equals the unconstrained sum of `weight ∘ kSourceFourOfProduct` over the eleven blocks of
equation (29). -/
theorem cleanConstraint_reindex
    {V : Type*} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (weight :
      ClearedSourceFour V sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1 → ℝ) :
    (∑ source :
        ClearedSourceFour V sigma1 sigma2 sigma3 sigma4 phi5 phi6
          psi7a d0Right delta1,
        weight source * constraintIndicator 0 source) =
      ∑ freq :
        PaperFrequency.Product V sigma1 sigma2 sigma3 sigma4 phi5
          phi6 psi7a d0Right delta1,
        weight (PaperFrequency.kSourceFourOfProduct freq) := by
  classical
  let P :
      ClearedSourceFour V sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1 → Prop :=
    fun source => ∀ i,
      dualFrequencyAction
            (eq29ClearedK1Map sigma1 sigma2 sigma3 sigma4 phi5 phi6
              psi7a d0Right delta1) source.1 i +
          dualFrequencyAction
              (eq29ClearedK2Map sigma1 sigma2 sigma3 sigma4 phi5 phi6
                psi7a d0Right delta1) source.2.1 i +
        dualFrequencyAction
              (eq29ClearedK3Map sigma1 sigma2 sigma3 sigma4 phi5 phi6
                psi7a d0Right delta1) source.2.2.1 i +
          dualFrequencyAction
              (eq29ClearedK4Map sigma1 sigma2 sigma3 sigma4 phi5 phi6
                psi7a d0Right delta1) source.2.2.2 i = 0
  calc
    (∑ source, weight source * constraintIndicator 0 source) =
        (∑ source : { source // P source },
            weight source.1 * constraintIndicator 0 source.1) +
          ∑ source : { source // ¬ P source },
            weight source.1 * constraintIndicator 0 source.1 :=
      (Fintype.sum_subtype_add_sum_subtype P
        (fun source =>
          weight source * constraintIndicator 0 source)).symm
    _ = ∑ source : PaperSourceKernel V sigma1 sigma2 sigma3 sigma4
          phi5 phi6 psi7a d0Right delta1, weight source.1 := by
      have hneg :
          (∑ source : { source // ¬ P source },
            weight source.1 * constraintIndicator 0 source.1) =
            0 := by
        apply Finset.sum_eq_zero
        intro source _
        unfold constraintIndicator
        rw [ite_eq_right, mul_zero]
        intro hzero
        apply source.property
        intro i
        rw [fourSourceFrequency_zeroResidual] at hzero
        exact hzero i
      rw [hneg, add_zero]
      apply Finset.sum_congr rfl
      intro source _
      unfold constraintIndicator
      rw [ite_eq_left, mul_one]
      intro i
      rw [fourSourceFrequency_zeroResidual]
      exact source.property i
    _ = _ := sum_eq29PaperKSourceKernel_eq_sum_product B hB
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 weight

/-- With an extra fourth-row map `residual`, the constrained sum of `weight` over source
tuples equals the sum over the eleven equation-(29) blocks of `weight` evaluated at the
`residualTranslation` of the corresponding source tuple. -/
theorem residualToPaper_reindex
    {V : Type*} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (residual :
      (ClearedK4Index sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a delta1 → F2) →ₗ[F2]
        (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 → F2))
    (weight :
      ClearedSourceFour V sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 → ℝ) :
    (∑ source, weight source * constraintIndicator residual source) =
      ∑ freq :
        PaperFrequency.Product V sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1,
        weight
          (residualTranslation sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1
            residual (PaperFrequency.kSourceFourOfProduct freq)) := by
  rw [residualConstraint_reindex]
  exact cleanConstraint_reindex B hB sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
    d0Right delta1
    (fun source =>
      weight
        (residualTranslation sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1
          residual source))

end Eq29
end Fourier.NormalForm
end Grassmann.Pseudorandom
