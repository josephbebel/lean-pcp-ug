import Gaussian.Anticoncentration.SmallBall.Prelude
import Gaussian.Anticoncentration.CarberyWright.Gaussian

/-!
# Carbery–Wright second-moment small-ball inequality

Theorem 8 (Section 6) of Carbery–Wright, *Distributional and `L^q` norm inequalities for
polynomials over convex bodies in `ℝⁿ`*, specialized to Gaussian measure and norm parameter
`2d`, stated with an existential universal constant as in the paper. The proof supplies the
constant `cwNeedleConst` (via `gaussian_secondMoment_smallBall_of_logconcave`).
-/

namespace Gaussian
section
namespace CarberyWright
open Boolean

open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

/-- Gaussian Carbery–Wright at `s = 2d`: there is a constant `K ≥ 0` such that for every `n`,
every multilinear polynomial `q` of degree at most `d ≥ 1`, every `x` and every `ε > 0`,
`(E (q - x)²)^(1/2d) · γ{|q - x| ≤ ε} ≤ K d ε^(1/d)`. -/
theorem exists_gaussian_secondMoment_smallBall_constant :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {n : ℕ} (q : MultilinearPoly n) (d : ℕ),
      0 < d → q.hasDegreeAtMost d → ∀ (x ε : ℝ), 0 < ε →
      (gaussianMean n (fun z => (q.eval z - x) ^ 2)) ^ (1 / (2 * (d : ℝ))) *
          (gaussianPi n).real {z : Fin n → ℝ | |q.eval z - x| ≤ ε} ≤
        K * (d : ℝ) * ε ^ (1 / (d : ℝ)) := by
  refine ⟨cwNeedleConst, cwNeedleConst_nonneg, ?_⟩
  intro n q d hd hq x ε hε
  exact gaussian_secondMoment_smallBall_of_logconcave q d hd hq x ε hε

end

end CarberyWright
end
end Gaussian
