import Gaussian.Bivariate.Coupling.Alternative
open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

variable {n r : ℕ}

set_option maxHeartbeats 1900000

/-! # Continuity of `borellJ`

This module declares nothing; it imports `Gaussian.Bivariate.Coupling.Alternative` for use in
`Gaussian.Borell.J.ContinuousAtBoundary`. Continuity in the interior of the unit square is
`borellJ_continuousOn` (`Gaussian.Borell.J.ContinuousOn`); `Gaussian.Borell.J.ContinuousAtBoundary`
treats the edges and corners for `0 < ρ < 1`, squeezing `borellJ` between `x y` and `min(x, y)`.
-/

end Gaussian
