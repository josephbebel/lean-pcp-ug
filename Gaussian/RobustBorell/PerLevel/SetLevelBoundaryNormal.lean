import Gaussian.Perimeter.Coarea.LayerCake
import Gaussian.Perimeter.GaussGreen

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

variable {n : ℕ}

/-!
# Boundary-normal form of the Section 6 set-level hypothesis

The Section 6 set-level hypothesis of Mossel–Neeman, *Robust optimality of Gaussian noise
stability*, in the boundary-normal form of the paper: the per-level bound is written with the
boundary integral of the outward normal against the Gaussian perimeter measure.
-/

namespace Section6

/-- The fixed target halfspace `{x | ∑ a_i x_i ≥ b}` of the single-target Section 6 argument. -/
abbrev section6TargetHalfspace (a : Fin n → ℝ) (b : ℝ) : Set (Fin n → ℝ) :=
  {x | ∑ i : Fin n, a i * x i ≥ b}

/--
Boundary-normal version of `SetLevelPoincareGMTBoundaryFunctionalExistsFieldOnSuperlevelsAtIoo`:
there is one test field `F` such that for every `u ∈ (0,1)`,
`γ({f > u} △ B) ≤ (1/(1-ρ)) |∫ ⟨ν_A, F⟩ dμ_A|`, where `A = {f > u}`, `μ_A` is the Gaussian
perimeter measure of `A`, `ν_A` its outward normal and `B = {x | ∑ a_i x_i ≥ b}`. The hypotheses
`hMeas` and `hPer` (measurability and finite Gaussian perimeter of each `A`) are needed to form
the boundary integral.
-/
def SetLevelPoincareGMTBoundaryNormalExistsFieldOnSuperlevelsAtIoo
    (f : (Fin n → ℝ) → ℝ)
    (ρ : ℝ)
    (a : Fin n → ℝ)
    (b : ℝ)
    (hMeas :
      ∀ u : ℝ, u ∈ Set.Ioo (0 : ℝ) 1 → MeasurableSet (Gaussian.superlevelSet (n := n) f u))
    (hPer :
      ∀ u : ℝ, u ∈ Set.Ioo (0 : ℝ) 1 → HasFiniteGaussianPerimeter (n := n) (Gaussian.superlevelSet (n := n) f u)) : Prop :=
  ∃ F : GaussianTestField n,
    ∀ u : ℝ, ∀ hu : u ∈ Set.Ioo (0 : ℝ) 1,
      gaussianMeasure' n
        (symmDiff (Gaussian.superlevelSet (n := n) f u)
          (section6TargetHalfspace (n := n) a b)) ≤
        (1 / (1 - ρ)) *
          |Gaussian.BV.boundaryNormalIntegral (n := n)
              (A := Gaussian.superlevelSet (n := n) f u)
              (hA_meas := hMeas u hu)
              (hA := hPer u hu)
              F|

end Section6

end Gaussian.RobustBorell
