import Grassmann.BilinearForms.Fano.Affine.Localization
import Grassmann.BilinearForms.Cross.DistanceAttainment

/-!
# Selecting affine-local generalized crosses on the Fano planes

This file turns the average distance bound `fanoAverageAffineGeneralizedCrossDistance_le` into a
family of local approximants: for each Fano plane `n` and base point `T₀`, a `Cross 2 q` closest
to the affine restriction of `g`. The minimum is attained separately on every affine
restriction, so the family `localCross` exists with average error at most
`300 · (42 · highRankTail g)^{1/4}` (`exists_fanoAffineLocalCrosses`).
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- Average, over base points `T₀`, of the Hamming distance from the affine restriction of `g`
along the Fano plane `n` to the local cross `localCross n T₀`. -/
def fanoAffineLocalCrossError {q : ℕ}
    (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (n : NonzeroVector 3) : ℝ :=
  Probability.avg (fun T₀ : MatrixSpace 3 q ↦
    hammingDistance
      (rowAffineRestriction g T₀ (fanoPlaneFrame n).1)
      (fun X ↦ localCross n T₀ X))

/-- Average over the seven Fano planes of `fanoAffineLocalCrossError`. -/
def fanoAffineLocalCrossAverageError {q : ℕ}
    (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) : ℝ :=
  Probability.avg (fanoAffineLocalCrossError g localCross)

/-- There is a family of two-row generalized crosses, one for each Fano plane and base point,
whose average Hamming distance to the corresponding affine restrictions of `g` is at most
`300 · (42 · highRankTail g)^{1/4}`. -/
theorem exists_fanoAffineLocalCrosses {q : ℕ}
    (g : MatrixSpace 3 q → Sign) :
    ∃ localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q,
      fanoAffineLocalCrossAverageError g localCross ≤
        300 * Real.sqrt (Real.sqrt
          (42 * highRankTail (fun T ↦ (g T : ℝ)))) := by
  let localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q :=
    fun n T₀ ↦ Classical.choose
      (exists_cross_realizing_generalizedCrossDistance
        (rowAffineRestriction g T₀ (fanoPlaneFrame n).1))
  have hlocal : ∀ n T₀,
      hammingDistance
          (rowAffineRestriction g T₀ (fanoPlaneFrame n).1)
          (fun X ↦ localCross n T₀ X) =
        generalizedCrossDistance
          (rowAffineRestriction g T₀ (fanoPlaneFrame n).1) := by
    intro n T₀
    exact Classical.choose_spec
      (exists_cross_realizing_generalizedCrossDistance
        (rowAffineRestriction g T₀ (fanoPlaneFrame n).1))
  refine ⟨localCross, ?_⟩
  unfold fanoAffineLocalCrossAverageError
  calc
    Probability.avg (fun n : NonzeroVector 3 ↦
        Probability.avg (fun T₀ : MatrixSpace 3 q ↦
          hammingDistance
            (rowAffineRestriction g T₀ (fanoPlaneFrame n).1)
            (fun X ↦ localCross n T₀ X))) =
        fanoAverageAffineGeneralizedCrossDistance g := by
      unfold fanoAverageAffineGeneralizedCrossDistance
      congr 1
      funext n
      congr 1
      funext T₀
      exact hlocal n T₀
    _ ≤ 300 * Real.sqrt (Real.sqrt
        (42 * highRankTail (fun T ↦ (g T : ℝ)))) :=
      fanoAverageAffineGeneralizedCrossDistance_le g

end
end Grassmann.BilinearForms
