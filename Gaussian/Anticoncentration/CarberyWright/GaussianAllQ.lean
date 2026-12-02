import Gaussian.Anticoncentration.CarberyWright.AllQ
import Gaussian.Anticoncentration.CarberyWright.Gaussian

/-!
# Gaussian Carbery–Wright for any polynomial and every `q > 0`

The Gaussian measure has a log-concave density, so `logconcave_prob_moment_smallBall_all` applies:
for `f` with `LinePolyDeg f d` (multilinear polynomials, `MvPolynomial`s of total degree at most
`d`, powers such as `x₁ ^ d`) and every `q > 0`,
`(E |f - x|^(q/d))^(1/q) · γ{|f - x| ≤ ε} ≤ C max(q, 1) ε^(1/d)`.
-/

namespace Gaussian
section
namespace CarberyWright

open _root_.MeasureTheory ProbabilityTheory

noncomputable section

/-- The standard Gaussian density on `ℝⁿ` is log-concave. -/
theorem isLogConcaveFun_gaussDens (n : ℕ) : IsLogConcaveFun (gaussDens n) :=
  ⟨gaussDens_nonneg n, fun x y s t hs ht hst => gaussDens_logconcave n x y s t hs ht hst⟩

/-- **Gaussian Carbery–Wright for every `q > 0`**: for any `f` with `LinePolyDeg f d`,
`(E |f - x|^(q/d))^(1/q) · γ{|f - x| ≤ ε} ≤ C max(q, 1) ε^(1/d)`, `C = cwNeedleConst`. -/
theorem gaussian_moment_smallBall_all {n : ℕ} (f : (Fin n → ℝ) → ℝ) (d : ℕ) (hd : 0 < d)
    (hf : LinePolyDeg f d) (x ε : ℝ) (hε : 0 < ε) {q : ℝ} (hq : 0 < q) :
    (∫ z, |f z - x| ^ (q / d) ∂(gaussianPi n)) ^ (1 / q) *
        (gaussianPi n).real {z : Fin n → ℝ | |f z - x| ≤ ε} ≤
      cwNeedleConst * max q 1 * ε ^ (1 / (d : ℝ)) :=
  logconcave_prob_moment_smallBall_all (gaussianPi n) (gaussDens n) (isLogConcaveFun_gaussDens n)
    (measurable_gaussDens n) (gaussianPi_eq_withDensity n) f d hd hf x ε hε hq

/-- The same for an `MvPolynomial` of total degree at most `d`. -/
theorem gaussian_mvPolynomial_moment_smallBall {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (d : ℕ)
    (hd : 0 < d) (hp : p.totalDegree ≤ d) (x ε : ℝ) (hε : 0 < ε) {q : ℝ} (hq : 0 < q) :
    (∫ z, |MvPolynomial.eval z p - x| ^ (q / d) ∂(gaussianPi n)) ^ (1 / q) *
        (gaussianPi n).real {z : Fin n → ℝ | |MvPolynomial.eval z p - x| ≤ ε} ≤
      cwNeedleConst * max q 1 * ε ^ (1 / (d : ℝ)) :=
  gaussian_moment_smallBall_all _ d hd (linePolyDeg_mvPolynomial p d hp) x ε hε hq

end

end CarberyWright
end
end Gaussian
