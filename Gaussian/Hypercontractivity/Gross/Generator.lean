import Gaussian.Hypercontractivity.Gross.Derivative
import Gaussian.BakryLedoux.ChainRule
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Generator of a power

The chain rule for the Ornstein–Uhlenbeck generator applied to a real power: for `q ≥ 2` and
`u` of class `C²`, `L(u^q) = q u^(q-1) Lu + q(q-1) u^(q-2) |∇u|²`, in particular for
`q = q(t) = 1 + e^{2t}` with `t ≥ 0`.
-/

namespace Gaussian

open _root_.MeasureTheory Gaussian

noncomputable section

lemma gaussianGrossQ_two_le_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    2 ≤ gaussianGrossQ t := by
  rw [gaussianGrossQ]
  have hexp_ge_one : 1 ≤ Real.exp (2 * t) := by
    rw [show (1 : ℝ) = Real.exp 0 by simp]
    exact Real.exp_le_exp.2 (by nlinarith)
  linarith

lemma iteratedDeriv_two_rpow_const (q x : ℝ) :
    iteratedDeriv 2 (fun y : ℝ => y ^ q) x = q * (q - 1) * x ^ (q - 2) := by
  rw [iteratedDeriv_eq_iterate, Real.iter_deriv_rpow_const q x 2]
  norm_num [descPochhammer]

/-- The Ornstein–Uhlenbeck generator of a power: for `q ≥ 2` and `u` of class `C²`,
`L(u^q) = q u^(q-1) Lu + q(q-1) u^(q-2) Γ(u)`. -/
lemma ouGeneratorEuc_rpow_const_of_two_le
    {n : ℕ} {q : ℝ} (hq : 2 ≤ q)
    (u : Gaussian.GaussianSpaceEuc n → ℝ)
    (hu : ContDiff ℝ 2 u)
    (x : Gaussian.GaussianSpaceEuc n) :
    Gaussian.ouGeneratorEuc (fun y => u y ^ q) x =
      q * u x ^ (q - 1) * Gaussian.ouGeneratorEuc u x +
        q * (q - 1) * u x ^ (q - 2) * Gaussian.carreduChampSelfEuc u x := by
  have hpow : ContDiff ℝ 2 (fun y : ℝ => y ^ q) := by
    simpa using Real.contDiff_rpow_const_of_le hq
  change Gaussian.ouGeneratorEuc ((fun y : ℝ => y ^ q) ∘ u) x =
    q * u x ^ (q - 1) * Gaussian.ouGeneratorEuc u x +
      q * (q - 1) * u x ^ (q - 2) * Gaussian.carreduChampSelfEuc u x
  rw [Gaussian.ouGeneratorEuc_comp (Φ := fun y : ℝ => y ^ q) (v := u) hpow hu x]
  rw [Real.deriv_rpow_const, iteratedDeriv_two_rpow_const]

/-- The chain rule `ouGeneratorEuc_rpow_const_of_two_le` at the exponent `q(t)`, `t ≥ 0`. -/
lemma ouGeneratorEuc_rpow_gaussianGrossQ
    {n : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (u : Gaussian.GaussianSpaceEuc n → ℝ)
    (hu : ContDiff ℝ 2 u)
    (x : Gaussian.GaussianSpaceEuc n) :
    Gaussian.ouGeneratorEuc (fun y => u y ^ gaussianGrossQ t) x =
      gaussianGrossQ t * u x ^ (gaussianGrossQ t - 1) * Gaussian.ouGeneratorEuc u x +
        gaussianGrossQ t * (gaussianGrossQ t - 1) *
          u x ^ (gaussianGrossQ t - 2) * Gaussian.carreduChampSelfEuc u x := by
  exact ouGeneratorEuc_rpow_const_of_two_le (q := gaussianGrossQ t)
    (gaussianGrossQ_two_le_of_nonneg ht) u hu x

end

end Gaussian
