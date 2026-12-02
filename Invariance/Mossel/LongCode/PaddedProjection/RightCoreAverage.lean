import Invariance.Mossel.LongCode.PaddedProjection.ProductOverlap
import Invariance.Mossel.LongCode.PaddedProjection.TensorCoordinates

/-!
# Padding averages of common-padded right basis vectors

In the comparison between block influences and individual influences for padded projection blocks,
a right block basis vector is paired with a function that ignores the padding, so what matters is
the average of the basis vector over the padding coordinates, a function of the true right
coordinate alone. This file shows that for every nonconstant basis vector (index `a ≠ 0`) of the
common-padded right basis this average has mean zero under the uniform distribution on the true
coordinate (`projectionFiberCommonPaddedRightBasis_coreAverage_avg_eq_zero_of_ne`).
-/

namespace Invariance.Mossel

open UniqueGames
open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace ProjectionPaddedProductOverlap

/--
The average of a common-padded right block function `φ(y, pad)` over uniformly distributed padding
`pad ∈ [q]^D`, as a function of the true right coordinate `y`.
-/
def commonPaddedRightCoreAverage
    {q D : ℕ} [NeZero q]
    (φ : FiniteProbabilityMass.ProjectionCommonPaddedBlockRight q D → ℝ) :
    LongCodeValue q → ℝ :=
  fun y =>
    (FiniteProbabilityMass.uniformMass (LongCodePoint q D)).avg
      (fun pad : LongCodePoint q D => φ (y, pad))

/--
The uniform mean of `commonPaddedRightCoreAverage φ` equals the mean of `φ` under the right marginal
of the common-padded projection block.
-/
theorem commonPaddedRightCoreAverage_uniform_avg_eq_rightMarginal_avg
    {q m D : ℕ} [NeZero q] {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hmD : m ≤ D)
    (φ : FiniteProbabilityMass.ProjectionCommonPaddedBlockRight q D → ℝ) :
    (FiniteProbabilityMass.uniformMass (LongCodeValue q)).avg
        (commonPaddedRightCoreAverage φ)
      =
    (FiniteProbabilityMass.marginalRight
      (FiniteProbabilityMass.projectionBlockCommonSquarePadJointMass
        q m D ρ ⟨hρ0, le_of_lt hρ1⟩ hmD)).avg φ := by
  rw [FiniteProbabilityMass.marginalRight_avg]
  exact
    (FiniteProbabilityMass.projectionBlockCommonSquarePadJointMass_rightMarginal_avg_eq_uniformProduct
      (q := q) (m := m) (D := D) ⟨hρ0, le_of_lt hρ1⟩ hmD φ).symm

/--
In a complete finite orthonormal ensemble, every basis vector other than the constant one
(index `a ≠ 0`) has mean zero.
-/
theorem completeFiniteOrthonormalEnsemble_avg_basis_eq_zero_of_ne
    {Ω : Type*} [Fintype Ω] {μ : FiniteProbabilityMass Ω} {M : ℕ}
    (E : CompleteFiniteOrthonormalEnsemble μ M)
    {a : Fin (M + 1)} (ha : a ≠ 0) :
    μ.avg (fun ω : Ω => E.ensemble.basis a ω) = 0 := by
  have horth := E.ensemble.orthonormal a 0
  have hbasis0 := E.ensemble.basis_zero
  rw [ite_eq_right ha] at horth
  calc
    μ.avg (fun ω : Ω => E.ensemble.basis a ω)
        =
      μ.avg (fun ω : Ω => E.ensemble.basis a ω * E.ensemble.basis 0 ω) := by
        refine congrArg μ.avg ?_
        funext ω
        rw [congrFun hbasis0 ω]
        ring
    _ = 0 := horth

/--
For `a ≠ 0`, the padding average of the `a`-th vector of the common-padded right basis of block `j`
has mean zero under the uniform distribution on the true right coordinate.
-/
theorem projectionFiberCommonPaddedRightBasis_coreAverage_avg_eq_zero_of_ne
    {q RL N D : ℕ} [NeZero q] {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (π : Fin RL → Fin (N + 1))
    (hmult : ∀ j : Fin (N + 1), Fintype.card (ProjectionFiber π j) ≤ D)
    (j : Fin (N + 1))
    {a : Fin (CompleteFiniteOrthonormalEnsemble.projectionBlockCommonSquarePadBasisDim q D + 1)}
    (ha : a ≠ 0) :
    (FiniteProbabilityMass.uniformMass (LongCodeValue q)).avg
        (commonPaddedRightCoreAverage
          (fun y : FiniteProbabilityMass.ProjectionCommonPaddedBlockRight q D =>
            (projectionFiberCommonPaddedRightBasisSeq hρ0 hρ1 π hmult j).ensemble.basis a y))
      =
    0 := by
  let PXY :=
    projectionFiberCommonPaddedPXY q RL N D ρ ⟨hρ0, le_of_lt hρ1⟩ π hmult
  let E := projectionFiberCommonPaddedRightBasisSeq
    (q := q) (RL := RL) (N := N) (D := D) (ρ := ρ) hρ0 hρ1 π hmult j
  have hmean :
      (CompleteFiniteOrthonormalEnsemble.paperRightMarginalSeq PXY j).avg
          (fun y : FiniteProbabilityMass.ProjectionCommonPaddedBlockRight q D =>
            E.ensemble.basis a y)
        =
      0 :=
    completeFiniteOrthonormalEnsemble_avg_basis_eq_zero_of_ne E ha
  have hfactor :
      (FiniteProbabilityMass.uniformMass (LongCodeValue q)).avg
          (commonPaddedRightCoreAverage
            (fun y : FiniteProbabilityMass.ProjectionCommonPaddedBlockRight q D =>
              E.ensemble.basis a y))
        =
      (CompleteFiniteOrthonormalEnsemble.paperRightMarginalSeq PXY j).avg
        (fun y : FiniteProbabilityMass.ProjectionCommonPaddedBlockRight q D =>
          E.ensemble.basis a y) := by
    rw [commonPaddedRightCoreAverage_uniform_avg_eq_rightMarginal_avg
      (q := q) (m := Fintype.card (ProjectionFiber π j)) (D := D)
      (ρ := ρ) hρ0 hρ1 (hmult j)]
    simp [PXY, CompleteFiniteOrthonormalEnsemble.paperRightMarginalSeq,
      projectionFiberCommonPaddedPXY_apply_fin]
  rw [hfactor, hmean]

end ProjectionPaddedProductOverlap

end

end Invariance.Mossel
