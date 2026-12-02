import Gaussian.Anticoncentration.CarberyWright.Const
import Gaussian.Anticoncentration.Univariate
import Gaussian.Anticoncentration.SmallBall.Prelude
import Gaussian.Anticoncentration.SmallBall.Recursion
import Gaussian.Anticoncentration.AffineIntervalMass
import Boolean.Polynomial.Permute
import Slice.Harmonic.Gaussian.Parseval
open Finset

/-!
# Carbery–Wright small-ball bound from the moment/sublevel inequality

This module derives the Gaussian small-ball bound `γ{|q - x| ≤ ε} ≤ cwConst · d · ε^(1/d)` for
multilinear polynomials `q` of degree at most `d ≥ 2` with Gaussian variance `1`. Variance `1`
gives `E (q - x)² ≥ 1`, so the moment factor in the moment/sublevel product inequality
`exists_gaussian_secondMoment_smallBall_constant`
(`Gaussian.Anticoncentration.CarberyWright.Moment`) is at least `1` and can be dropped.

That inequality is proved from the univariate Proposition 2 of Carbery–Wright (modules
`Gaussian.Anticoncentration.Needle.*`) and the Kannan–Lovász–Simonovits localization theorem
(modules `Gaussian.Anticoncentration.KLS.*`).
-/

namespace Gaussian

open scoped BigOperators Polynomial
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

section

namespace CarberyWright
open Boolean

open Slice.HarmonicDecomp Gaussian.SmallBall

/-- Carbery–Wright small-ball bound in degree `d ≥ 2` from the moment/sublevel inequality: for a
multilinear polynomial `q` of degree at most `d` with Gaussian variance `1`,
`γ{z | |q z - x| ≤ ε} ≤ cwConst · d · ε^(1/d)`. The proof uses that the second moment of `q - x`
is at least `1`. It does not assume `q` non-affine; it supplies the non-affine case of
`gaussianPi_real_abs_sub_eval_le_of_degree_ge_two`. -/
theorem gaussianPi_real_abs_sub_eval_le_of_degree_ge_two_nonaffine
    {n : ℕ} (q : MultilinearPoly n) (d : ℕ) (hd : 2 ≤ d)
    (hqdeg : q.hasDegreeAtMost d)
    (hvar :
      gaussianMean n (fun z => (q.eval z) ^ 2) - (gaussianMean n (fun z => q.eval z)) ^ 2 = 1)
    (x ε : ℝ) (hε : 0 < ε) :
    (gaussianPi n).real {z : Fin n → ℝ | |q.eval z - x| ≤ ε}
      ≤ cwConst * (d : ℝ) * (ε ^ (1 / (d : ℝ))) := by
  have hdpos : 0 < d := by omega
  have hmoment : 1 ≤ gaussianMean n (fun z => (q.eval z - x) ^ 2) := by
    have h := one_le_gaussianMean_eval_sq_sub_const_of_variance_one q x hvar
    simp [MultilinearPoly.const, MultilinearPoly.eval, sub_mul,
      Finset.sum_sub_distrib] at h
    exact h
  have hpower :
      1 ≤ (gaussianMean n (fun z => (q.eval z - x) ^ 2)) ^ (1 / (2 * (d : ℝ))) :=
    Real.one_le_rpow hmoment (by positivity)
  have hbound :=
    (Classical.choose_spec exists_gaussian_secondMoment_smallBall_constant).2
      q d hdpos hqdeg x ε hε
  calc
    (gaussianPi n).real {z : Fin n → ℝ | |q.eval z - x| ≤ ε}
        ≤ (gaussianMean n (fun z => (q.eval z - x) ^ 2)) ^ (1 / (2 * (d : ℝ))) *
            (gaussianPi n).real {z : Fin n → ℝ | |q.eval z - x| ≤ ε} := by
      exact le_mul_of_one_le_left (measureReal_nonneg) hpower
    _ ≤ Classical.choose exists_gaussian_secondMoment_smallBall_constant *
        (d : ℝ) * ε ^ (1 / (d : ℝ)) := hbound
    _ ≤ cwConst * (d : ℝ) * ε ^ (1 / (d : ℝ)) := by
      apply mul_le_mul_of_nonneg_right
      · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)
      · exact Real.rpow_nonneg hε.le _

end CarberyWright

end

end
