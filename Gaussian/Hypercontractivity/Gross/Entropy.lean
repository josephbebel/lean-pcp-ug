import Gaussian.Hypercontractivity.Gross.Exponent
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Entropy of a power of a Gross–Nelson profile

The moment-log `E[u^q log u]` and the entropy `Ent(u^q) = E[u^q log u^q] - E[u^q] log E[u^q]`
under the standard Gaussian measure, and the identity
`Ent(u^q) = q E[u^q log u] - E[u^q] log E[u^q]` for positive `u`.
-/

namespace Gaussian

open _root_.MeasureTheory Gaussian

noncomputable section

/-- The moment-log `E[u^q log u]` under the standard Gaussian measure on `ℝⁿ`. -/
def gaussianGrossMomentLog
    (n : ℕ) (u : (Fin n → ℝ) → ℝ) (q : ℝ) : ℝ :=
  Gaussian.gaussianMean n (fun x => u x ^ q * Real.log (u x))

/-- The entropy `Ent(u^q) = E[u^q log u^q] - E[u^q] log E[u^q]` of `u^q` under the standard
Gaussian measure on `ℝⁿ`. -/
def gaussianGrossEntropy
    (n : ℕ) (u : (Fin n → ℝ) → ℝ) (q : ℝ) : ℝ :=
  Gaussian.gaussianMean n (fun x => u x ^ q * Real.log (u x ^ q)) -
    Gaussian.gaussianMean n (fun x => u x ^ q) *
      Real.log (Gaussian.gaussianMean n (fun x => u x ^ q))

/-- For positive `u`, `Ent(u^q) = q E[u^q log u] - E[u^q] log E[u^q]`. -/
lemma gaussianGrossEntropy_eq
    {n : ℕ} {u : (Fin n → ℝ) → ℝ} {q : ℝ}
    (hu_pos : ∀ x, 0 < u x) :
    gaussianGrossEntropy n u q =
      q * gaussianGrossMomentLog n u q -
        Gaussian.gaussianMean n (fun x => u x ^ q) *
          Real.log (Gaussian.gaussianMean n (fun x => u x ^ q)) := by
  unfold gaussianGrossEntropy gaussianGrossMomentLog
  calc
    Gaussian.gaussianMean n (fun x => u x ^ q * Real.log (u x ^ q)) -
        Gaussian.gaussianMean n (fun x => u x ^ q) * Real.log (Gaussian.gaussianMean n (fun x => u x ^ q))
      =
        Gaussian.gaussianMean n (fun x => q * (u x ^ q * Real.log (u x))) -
          Gaussian.gaussianMean n (fun x => u x ^ q) * Real.log (Gaussian.gaussianMean n (fun x => u x ^ q)) := by
            congr 1
            refine MeasureTheory.integral_congr_ae ?_
            filter_upwards with x
            rw [Real.log_rpow (hu_pos x)]
            ring
    _ =
        q * Gaussian.gaussianMean n (fun x => u x ^ q * Real.log (u x)) -
          Gaussian.gaussianMean n (fun x => u x ^ q) * Real.log (Gaussian.gaussianMean n (fun x => u x ^ q)) := by
            simp [Gaussian.gaussianMean, _root_.gaussianMean, MeasureTheory.integral_const_mul]

end

end Gaussian
