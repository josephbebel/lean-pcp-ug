import Gaussian.Hypercontractivity.Gross.Exponent
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Derivatives of the Gross exponent and profile

Calculus identities for Gross's argument: the derivative `q'(t) = 2 e^{2t} = 2 (q(t) - 1)` of the
exponent `q(t) = 1 + e^{2t}`, and the derivative of the profile `Φ_ε = log A_ε / q` in terms of the
derivative of `A_ε`.
-/

namespace Gaussian

noncomputable section

lemma hasDerivAt_gaussianGrossQ (t : ℝ) :
    HasDerivAt gaussianGrossQ (2 * Real.exp (2 * t)) t := by
  unfold gaussianGrossQ
  simpa [two_mul, mul_comm, mul_left_comm, mul_assoc, add_comm, add_left_comm, add_assoc] using
    (((hasDerivAt_id t).const_mul 2).exp.const_add 1)

lemma deriv_gaussianGrossQ (t : ℝ) :
    deriv gaussianGrossQ t = 2 * Real.exp (2 * t) := by
  exact (hasDerivAt_gaussianGrossQ t).deriv

lemma deriv_gaussianGrossQ_eq_two_mul_sub_one (t : ℝ) :
    deriv gaussianGrossQ t = 2 * (gaussianGrossQ t - 1) := by
  rw [deriv_gaussianGrossQ, gaussianGrossQ]
  ring

lemma hasDerivAt_log_div
    {A q : ℝ → ℝ} {t A' q' : ℝ}
    (hA : HasDerivAt A A' t)
    (hq : HasDerivAt q q' t)
    (hA_ne : A t ≠ 0)
    (hq_ne : q t ≠ 0) :
    HasDerivAt (fun s => Real.log (A s) / q s)
      (((A' / A t) * q t - Real.log (A t) * q') / (q t)^2) t := by
  have hlog : HasDerivAt (fun s => Real.log (A s)) (A' / A t) t := by
    exact hA.log hA_ne
  have hdiv := hlog.div hq hq_ne
  exact hdiv

lemma hasDerivAt_gaussianΦε_of_hasDerivAt_gaussianAε
    {n : ℕ} {f : (Fin n → ℝ) → ℝ} {ε t A' : ℝ}
    (hApos : 0 < gaussianAε n f ε t)
    (hA : HasDerivAt (gaussianAε n f ε) A' t) :
    HasDerivAt (gaussianΦε n f ε)
      (((A' / gaussianAε n f ε t) * gaussianGrossQ t -
          Real.log (gaussianAε n f ε t) * deriv gaussianGrossQ t) /
        (gaussianGrossQ t)^2) t := by
  refine hasDerivAt_log_div ?_ ?_ hApos.ne' (gaussianGrossQ_ne_zero t)
  · simpa [gaussianΦε] using hA
  · simpa [deriv_gaussianGrossQ t] using hasDerivAt_gaussianGrossQ t

lemma deriv_gaussianΦε_eq_of_hasDerivAt_gaussianAε
    {n : ℕ} {f : (Fin n → ℝ) → ℝ} {ε t A' : ℝ}
    (hApos : 0 < gaussianAε n f ε t)
    (hA : HasDerivAt (gaussianAε n f ε) A' t) :
    deriv (gaussianΦε n f ε) t =
      (((A' / gaussianAε n f ε t) * gaussianGrossQ t -
          Real.log (gaussianAε n f ε t) * deriv gaussianGrossQ t) /
        (gaussianGrossQ t)^2) := by
  exact (hasDerivAt_gaussianΦε_of_hasDerivAt_gaussianAε
    (n := n) (f := f) (ε := ε) (t := t) (A' := A') hApos hA).deriv

end

end Gaussian
