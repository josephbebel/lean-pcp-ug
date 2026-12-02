import Gaussian.RobustBorell.PerLevel.Approximation.BoundaryLimit
import Gaussian.RobustBorell.PerLevel.Approximation.Concrete

/-!
# Boundary inequalities for strict superlevels

The boundary limit theorem transfers inequalities for the approximants
`BV.superlevelApproxSet` to the strict superlevel set `{u > t}`.
-/

namespace Gaussian

open scoped BigOperators
open Filter Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

local notation3 "Rn(" n ")" => (Fin n → ℝ)

namespace BV

theorem setLevelPoincareGMT_limit_step_superlevelApproxSet
    (ρ : ℝ) (hρ : ρ < 1)
    (u : Rn(n) → ℝ) (t : ℝ)
    (hu_smooth : ContDiff ℝ 1 u)
    (B : Set (Rn(n))) (hB : MeasurableSet B)
    (F : GaussianTestField n)
    (ε : ℕ → ℝ) (hε : Tendsto ε atTop (nhds (0 : ℝ)))
    (happrox :
      ∀ k : ℕ,
        gaussianMeasure' n (symmDiff (superlevelApproxSet (n := n) u t k) B) ≤
          (1 / (1 - ρ)) *
              |gaussianBoundaryFunctional (n := n) (A := superlevelApproxSet (n := n) u t k)
                  (F := (F : Rn(n) → Rn(n)))| + ε k) :
    gaussianMeasure' n (symmDiff (superlevelSet (n := n) u t) B) ≤
      (1 / (1 - ρ)) *
          |gaussianBoundaryFunctional (n := n) (A := superlevelSet (n := n) u t)
              (F := (F : Rn(n) → Rn(n)))| := by
  have hu_meas : Measurable u := hu_smooth.continuous.measurable
  have hA_meas : MeasurableSet (superlevelSet (n := n) u t) :=
    measurableSet_superlevelSet (n := n) hu_meas t
  have hAseq_meas : ∀ k : ℕ, MeasurableSet (superlevelApproxSet (n := n) u t k) := by
    intro k
    exact measurableSet_superlevelApproxSet (n := n) (u := u) (t := t) (k := k) hu_smooth
  have htendAA :
      Tendsto
          (fun k : ℕ =>
            gaussianMeasure' n
              (symmDiff (superlevelApproxSet (n := n) u t k) (superlevelSet (n := n) u t)))
          atTop (nhds (0 : ℝ)) :=
    tendsto_gaussianMeasure'_symmDiff_superlevelApproxSet_superlevelSet
      (n := n) (u := u) (t := t) hu_smooth
  exact
    setLevelPoincareGMT_limit_step (n := n) (ρ := ρ) (hρ := hρ)
      (A := superlevelSet (n := n) u t) (B := B) (hA := hA_meas) (_hB := hB) (F := F)
      (Aseq := fun k : ℕ => superlevelApproxSet (n := n) u t k) (hAseq := hAseq_meas)
      (htendAA := htendAA) (ε := ε) (hε := hε) (happrox := happrox)

end BV

end

end Gaussian
