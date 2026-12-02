import Gaussian.Anticoncentration.CarberyWright.Basic
import Gaussian.Anticoncentration.SmallBall.Prelude
open Finset

/-!
# Interval-mass bound from Carbery–Wright

This file turns the Carbery–Wright small-ball bound into the interval-mass form used by the
CDF-distance corollaries of Filmus–Kindler–Mossel–Wimmer (*Invariance principle on the slice*,
CCC 2016): a half-open interval of length `η` is contained in the closed interval of radius `η/2`
about its midpoint.
-/

namespace Gaussian

open scoped BigOperators
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

section

namespace CarberyWright
open Boolean

/-- Carbery–Wright interval-mass bound: for a multilinear polynomial `q` of degree at most `d ≥ 1`
with Gaussian variance `1`, and `η > 0`,
`γ{z | σ < q z ≤ σ + η} ≤ cwConst · d · (η/2)^(1/d)`. -/
theorem gaussianPi_real_interval_eval_le
    {n : ℕ} (q : MultilinearPoly n) (d : ℕ) (hd : 0 < d)
    (hqdeg : q.hasDegreeAtMost d)
    (hvar :
      gaussianMean n (fun z => (q.eval z) ^ 2) - (gaussianMean n (fun z => q.eval z)) ^ 2 = 1)
    (σ η : ℝ) (hη_pos : 0 < η) :
    (gaussianPi n).real {z : Fin n → ℝ | σ < q.eval z ∧ q.eval z ≤ σ + η}
      ≤ cwConst * (d : ℝ) * ((η / 2) ^ (1 / (d : ℝ))) := by
  have hsub :
      {z : Fin n → ℝ | σ < q.eval z ∧ q.eval z ≤ σ + η} ⊆
        {z : Fin n → ℝ | |q.eval z - (σ + η / 2)| ≤ η / 2} :=
    Gaussian.SmallBall.interval_preimage_subset_abs_sublevel_midpoint (u := fun z : Fin n → ℝ => q.eval z)
      (σ := σ) (η := η)
  have hmono :
      (gaussianPi n).real {z : Fin n → ℝ | σ < q.eval z ∧ q.eval z ≤ σ + η}
        ≤ (gaussianPi n).real {z : Fin n → ℝ | |q.eval z - (σ + η / 2)| ≤ η / 2} :=
    MeasureTheory.measureReal_mono hsub
  have hcw :=
    gaussianPi_real_abs_sub_eval_le (q := q) (d := d) hd hqdeg hvar (x := (σ + η / 2)) (ε := (η / 2))
      (by linarith)
  calc
    (gaussianPi n).real {z : Fin n → ℝ | σ < q.eval z ∧ q.eval z ≤ σ + η}
        ≤ (gaussianPi n).real {z : Fin n → ℝ | |q.eval z - (σ + η / 2)| ≤ η / 2} := hmono
    _ ≤ cwConst * (d : ℝ) * ((η / 2) ^ (1 / (d : ℝ))) := by
          simpa using hcw

end CarberyWright

end

end

end Gaussian
