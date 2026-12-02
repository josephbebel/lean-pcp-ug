import Boolean.Friedgut.Basics
import Boolean.Friedgut.Bound
import Boolean.Friedgut.Defs
import Boolean.Friedgut.Endpoint
import Boolean.Friedgut.Interpolation
import Boolean.Friedgut.KindlerSafraCube
import Boolean.Friedgut.Light
import Boolean.Friedgut.PolyRing
import Boolean.Friedgut.Stability
import Boolean.Friedgut.StabilityUniform
import Boolean.Friedgut.Umvirate
import Boolean.Friedgut.UniformFamilies
import Boolean.Friedgut.Uniqueness

/-!
# Friedgut, On the measure of intersecting families, uniqueness and stability

Imports every module of the formalization of Friedgut's paper on `t`-intersecting families under
the `p`-biased measure `μ_p`: for `0 < p < 1/(t+1)` a `t`-intersecting family has
`μ_p(F) ≤ p^t` (Theorem 1.6), with equality only for `t`-umvirates and with stability near
equality; the endpoint `p = 1/(t+1)`; and Corollary 1.7, stability for `k`-uniform
`t`-intersecting families.
-/
