import Gaussian.Isoperimetry.Euclidean.OU
import Gaussian.Isoperimetry.Euclidean.OUContinuity
import Gaussian.Isoperimetry.Bobkov.FunctionalInequality

/-!
# Gaussian entropy and the log-Sobolev inequality on Euclidean space

The entropy `Ent_γ(g) = ∫ g log g - (∫ g) log (∫ g)` with respect to the standard Gaussian
measure on `EuclideanSpace ℝ (Fin n)`, and two propositions stating the Gaussian
log-Sobolev inequality: `Ent_γ(g) ≤ ½ ∫ |∇g|²/g` and `Ent_γ(v²) ≤ 2 ∫ |∇v|²`.
-/

namespace Gaussian

open _root_.MeasureTheory Gaussian

noncomputable section

/-- The entropy `∫ g log g - (∫ g) log (∫ g)` of `g` with respect to the standard Gaussian
measure on `EuclideanSpace ℝ (Fin n)`. -/
def gaussianEntropyEuc
    (n : ℕ) (g : Gaussian.GaussianSpaceEuc n → ℝ) : ℝ :=
  ∫ x, g x * Real.log (g x) ∂Gaussian.gaussianMeasureEuc n -
    (∫ x, g x ∂Gaussian.gaussianMeasureEuc n) *
      Real.log (∫ x, g x ∂Gaussian.gaussianMeasureEuc n)

/-- The Gaussian log-Sobolev inequality in entropy form: for every `n` and every positive `C¹`
function `g` on `EuclideanSpace ℝ (Fin n)`, `Ent_γ(g) ≤ ½ ∫ Γ(g)/g dγ`, where
`Γ(g) = |∇g|²`.

The integrals are Bochner integrals, which take the value `0` on non-integrable functions, and
no integrability is assumed. For a bounded positive `g` with infinite Fisher information the
right side is then `0` while the entropy is positive, so this universal claim is false as stated;
it is used only as a hypothesis. -/
def GaussianEuclideanLogSobolevEntropyForm : Prop :=
  ∀ {n : ℕ} (g : Gaussian.GaussianSpaceEuc n → ℝ),
    (∀ x, 0 < g x) →
    ContDiff ℝ 1 g →
    gaussianEntropyEuc n g ≤
      ∫ x, (1 / 2 : ℝ) * (Gaussian.carreduChampSelfEuc g x / g x) ∂Gaussian.gaussianMeasureEuc n

/-- The Gaussian log-Sobolev inequality in squared form: for every `n` and every positive `C¹`
function `v` on `EuclideanSpace ℝ (Fin n)`, `Ent_γ(v²) ≤ 2 ∫ Γ(v) dγ`, where `Γ(v) = |∇v|²`.
No integrability is assumed and the integrals are Bochner integrals (`0` on non-integrable
functions). For a bounded positive `v`, bounded away from `0`, with `∫ Γ(v) dγ = ∞` the right
side is then `0` while the entropy is positive, so this universal claim is false as stated; it is
used only as a hypothesis. -/
def GaussianEuclideanLogSobolevSq : Prop :=
  ∀ {n : ℕ} (v : Gaussian.GaussianSpaceEuc n → ℝ),
    (∀ x, 0 < v x) →
    ContDiff ℝ 1 v →
    gaussianEntropyEuc n (fun x => v x ^ (2 : ℝ)) ≤
      2 * ∫ x, Gaussian.carreduChampSelfEuc v x ∂Gaussian.gaussianMeasureEuc n

end

end Gaussian
