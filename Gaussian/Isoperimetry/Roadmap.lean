import Gaussian.Measure.Mean
import Gaussian.OU.Basic
import Gaussian.Isoperimetry.HelperLemmas
import Gaussian.NoiseOp.Limits
import Gaussian.Isoperimetry.Euclidean.Space
import Gaussian.Isoperimetry.Euclidean.OUContinuity
open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

variable {n r : ℕ}

open Classical


/-! # Gaussian isoperimetry via the Ornstein–Uhlenbeck semigroup (Euclidean metric)

The Gaussian isoperimetric inequality is proved by the semigroup method of Bobkov, in the form

`γₙ((A)_s) ≥ Φ(Φ⁻¹(γₙ(A)) + s)` for all measurable `A ⊆ ℝⁿ` and all `s > 0`,

where `(A)_s = Metric.thickening s A` is the Euclidean (L2) enlargement and `γₙ` is standard
Gaussian measure. This module only collects the imports the proof starts from.

The semigroup method uses the Ornstein–Uhlenbeck semigroup calculus developed for functional
inequalities, rather than Ehrhard symmetrization, which would need fiberwise quantile
measurability, compactness and rigidity arguments.

## Implementation notes

The geometric statements (Lipschitz constants, `Metric.thickening`, distances) refer to the L2
metric. In Lean this is the type `EuclideanSpace ℝ (Fin n)` (that is, `PiLp 2`), not the plain
function type `Fin n → ℝ`, whose default metric is the sup metric. Euclidean isoperimetry is
therefore stated on `GaussianSpaceEuc n`; a thickening on `Fin n → ℝ` would not express the
Euclidean enlargement.
-/

end Gaussian
