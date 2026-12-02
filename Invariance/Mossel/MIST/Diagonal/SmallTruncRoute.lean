import Invariance.Mossel.MIST.Diagonal.RawRoute

/-!
# Theorem 6.3 via a diagonal Gaussian joint, with a small truncation error

This file restates
`exists_gamma_pairTwoFunctionTwoSided_of_finiteSVD_and_diagonalGaussianCoefficientTrunc`
(the two-sided bound behind Theorem 6.3 of Mossel, *Gaussian bounds for noise correlation of
functions*, obtained with the diagonal Gaussian coefficient joint) with an explicit condition on
the truncation error: it suffices that the Gaussian truncation mean `ζ` of the coefficient
targets satisfies `ζ ≤ ε / 4` and `ζ ≤ (ε / 16)²`.
-/

namespace Invariance.Mossel

open MeasureTheory ProbabilityTheory

open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace CompleteFiniteOrthonormalEnsemble

variable {X Y : Type*} [Fintype X] [Fintype Y]
variable {m N : ℕ}

/--
If `0 ≤ ε`, `ζ ≤ ε / 4` and `ζ ≤ (ε / 16)²`, then
`truncReplacementTransferError (ζ + 2 √ζ) 0 0 ζ = ζ + 4 √ζ ≤ ε / 2`.
-/
theorem truncReplacementTransferError_le_of_diagonalRawSmallZeta
    {ε ζ : ℝ}
    (hε : 0 ≤ ε)
    (hζlin : ζ ≤ ε / 4)
    (hζquad : ζ ≤ (ε / 16) ^ (2 : ℕ)) :
    truncReplacementTransferError (ζ + 2 * Real.sqrt ζ) 0 0 ζ ≤ ε / 2 := by
  have hε16_nonneg : 0 ≤ ε / 16 := by positivity
  have hsqrt_le : Real.sqrt ζ ≤ ε / 16 := by
    have h := Real.sqrt_le_sqrt hζquad
    have hsqrt_sq : Real.sqrt ((ε / 16) ^ (2 : ℕ)) = ε / 16 := by
      rw [Real.sqrt_sq_eq_abs]
      exact abs_of_nonneg hε16_nonneg
    simpa [hsqrt_sq] using h
  unfold truncReplacementTransferError
  nlinarith

/--
Two-sided bound of Theorem 6.3 for a correlated pair of product spaces with maximal correlation
at most `ρ ∈ (0,1)` in each coordinate. For `[0,1]`-valued `f` and `g` and `ε > 0` there is
`γ ∈ (0,1)` such that, whenever `ζ ≤ ε / 4`, `ζ ≤ (ε / 16)²` and the Gaussian truncation mean of
the coefficient targets of the `γ`-Bonami-smoothed functions in the SVD-changed bases is at most
`ζ`, we have `StabThrMin₂ ρ (E f) (E g) - ε ≤ E[f g] ≤ StabThrMax₂ ρ (E f) (E g) + ε`.
-/
theorem exists_gamma_pairTwoFunctionTwoSided_of_finiteSVD_and_diagonalGaussianCoefficientSmallTrunc
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble (marginalLeft (PXY i)) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble (marginalRight (PXY i)) m)
    {ρ ε : ℝ}
    (hρ : 0 < ρ ∧ ρ < 1)
    (hmax : ∀ i : ℕ, FiniteProbabilityMass.maxCorrelationAtMost (PXY i) ρ)
    (hε : 0 < ε)
    (f : NonemptyTensorPowerType X N → ℝ)
    (g : NonemptyTensorPowerType Y N → ℝ)
    (hfg : PairFunctionsMemIccLeftRight f g) :
    ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧
      ∀ ζ : ℝ,
        ζ ≤ ε / 4 →
        ζ ≤ (ε / 16) ^ (2 : ℕ) →
        rectangularGaussianPairTargetTruncMean
            (gaussianCoefficientScalarTarget
              (pairSVDLeftChangedEnsembleSeq PXY EX EY) N
              (pairBonamiSmoothedLeft
                (fun i : ℕ => marginalLeft (PXY i)) N γ f))
            (gaussianCoefficientScalarTarget
              (pairSVDRightChangedEnsembleSeq PXY EX EY) N
              (pairBonamiSmoothedRight
                (fun i : ℕ => marginalRight (PXY i)) N γ g))
          ≤ ζ →
        stabThrMin₂ ρ
            ((marginalLeft (pairTensorPrefixMass PXY N)).avg f)
            ((marginalRight (pairTensorPrefixMass PXY N)).avg g) - ε
          ≤ pairAvg (pairTensorPrefixMass PXY N) f g ∧
        pairAvg (pairTensorPrefixMass PXY N) f g
          ≤
            stabThrMax₂ ρ
              ((marginalLeft (pairTensorPrefixMass PXY N)).avg f)
              ((marginalRight (pairTensorPrefixMass PXY N)).avg g) + ε := by
  rcases
      exists_gamma_pairTwoFunctionTwoSided_of_finiteSVD_and_diagonalGaussianCoefficientTrunc
        PXY EX EY hρ hmax hε f g hfg with
    ⟨γ, hγ0, hγ1, hcore⟩
  refine ⟨γ, hγ0, hγ1, ?_⟩
  intro ζ hζlin hζquad htrunc
  exact
    hcore ζ
      (truncReplacementTransferError_le_of_diagonalRawSmallZeta
        (ε := ε) (ζ := ζ) hε.le hζlin hζquad)
      htrunc

end CompleteFiniteOrthonormalEnsemble

end

end Invariance.Mossel
