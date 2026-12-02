import Grassmann.Affine.RobustSoundness.FullBaseCase
import Grassmann.Affine.RobustSoundness.InductionStep

/-!
# Constructors for robust finite-difference soundness

The degree-zero case and the induction step of the robust finite-difference theorem, as
`RobustSoundness` structures (`robustSoundnessZero`, `robustSoundnessSucc`).
-/

namespace Grassmann.Affine

noncomputable section

namespace FiniteDifference

variable {V K : Type*} {d : ℕ}

/-- The error bound of `robustSoundnessSucc`: `ε' + D.cocycleErrorBound (3ε')`, where
`ε' = R.errorBound τ + δ / τ`. -/
def robustSoundnessSuccError
    [Fintype V] [AddCommGroup V] [Ring K]
    (R : RobustSoundness V K d) (D : DegreeLECodeDistance V K d)
    (τ δ : ℝ) : ℝ :=
  (R.errorBound τ + δ / τ) +
    DegreeLECodeDistance.cocycleErrorBound D (3 * (R.errorBound τ + δ / τ))

/-- Degree-zero robust finite-difference soundness as a `RobustSoundness` structure, with error
bound `δ ↦ δ`. -/
def robustSoundnessZero
    [Fintype V] [Nonempty V] [AddCommGroup V]
    [Ring K] [Fintype K] [Nonempty K] [DecidableEq K] :
    RobustSoundness V K 0 where
  errorBound δ := δ
  close_of_reject_le := by
    intro f δ hreject
    exact exists_degreeLE_zero_close_of_fullDerivativeReject_zero_le f hreject

/--
The induction step of robust finite-difference soundness: robust soundness `R` at degree `d` and
the code-distance data `D` give robust soundness at degree `d + 1`, with error bound
`robustSoundnessSuccError R D τ`. The threshold `τ > 0` selects the good derivative directions.
-/
def robustSoundnessSucc
    [Fintype V] [Nonempty V] [AddCommGroup V]
    [Ring K] [Fintype K] [Nonempty K] [DecidableEq K]
    (R : RobustSoundness V K d) (D : DegreeLECodeDistance V K d)
    (τ : ℝ) (hτ : 0 < τ) (hRτ : 0 ≤ R.errorBound τ) :
    RobustSoundness V K (d + 1) where
  errorBound δ := robustSoundnessSuccError R D τ δ
  close_of_reject_le := by
    intro f δ hreject
    exact exists_degreeLE_succ_close_of_fullDerivativeReject_succ_le
      R D f hτ hRτ hreject

end FiniteDifference

end

end Grassmann.Affine
