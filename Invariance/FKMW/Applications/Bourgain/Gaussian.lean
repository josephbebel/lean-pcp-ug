import Gaussian.Hermite.Multi.Coeff
import Gaussian.Hermite.LowDegree.Projection
import Invariance.FKMW.Applications.Bourgain.GaussianTail
import Gaussian.KindlerODonnell.HermiteTail

/-!
# Bourgain's tail bound in Gaussian space

Theorem 7.1 of Filmus–Kindler–Mossel–Wimmer (Bourgain's theorem, which the paper quotes as
"[KKO, Theorem 2.11]"): for measurable `g : ℝⁿ → {±1}` under the standard Gaussian measure, the
Hermite mass above degree `k` is at least `c · Var[g]/√k` for a universal `c > 0`. Here
`hermiteCoeff g α` are the orthonormal Hermite coefficients; since `‖g‖² = 1`, Parseval
identifies the tail with `1 - ∑_{|α| ≤ k} ĝ(α)²` (`one_sub_low_sum_eq_highDegreeCoeffMass`).

`gaussian_bourgain` restates `Gaussian.KindlerODonnell.gaussian_bourgain_form`, Theorem 2.9 of
Kindler–O'Donnell, *Gaussian noise sensitivity and Fourier tails*.
-/

namespace Invariance.FKMW

section

namespace Applications
open Gaussian

noncomputable section

/-- **Bourgain's theorem (Gaussian).** There is `c > 0` such that for every `k ≥ 1` and every
measurable `g : ℝⁿ → {±1}`, the Hermite tail `1 - ∑_{|α| ≤ k} ĝ(α)²` is at least
`c · (1 - ĝ(0)²)/√k`, where `1 - ĝ(0)² = Var[g]`. -/
theorem gaussian_bourgain :
    ∃ c : ℝ, 0 < c ∧ ∀ (n k : ℕ), 1 ≤ k → ∀ g : (Fin n → ℝ) → ℝ, Measurable g →
      (∀ x, g x = 1 ∨ g x = -1) →
      c * ((1 - hermiteCoeff g 0 ^ 2) / Real.sqrt k) ≤
        1 - ∑ α ∈ Hermite.lowDegreeMultiIndexFinset n k, hermiteCoeff g α ^ 2 := by
  -- Kindler–O'Donnell, Theorem 2.9.
  exact Gaussian.KindlerODonnell.gaussian_bourgain_form

end

end Applications

end

end Invariance.FKMW
