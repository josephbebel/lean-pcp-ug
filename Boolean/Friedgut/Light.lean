import Boolean.Friedgut.Defs
import Boolean.Friedgut.Basics
import Boolean.Friedgut.Interpolation
import Boolean.Friedgut.PolyRing
import Boolean.Friedgut.Bound
import Boolean.Friedgut.KindlerSafraCube
import Boolean.Friedgut.Umvirate
import Boolean.Friedgut.Uniqueness
import Boolean.Friedgut.Endpoint

/-!
# Friedgut: the modules that depend only on Mathlib

Imports the modules of the formalization of Friedgut, *On the measure of intersecting families,
uniqueness and stability* (Combinatorica 2008), that depend only on Mathlib: the definitions,
Theorem 1.6 items 1 and 2, the endpoint case `p = 1/(t+1)`, and the definitions used to state the
Kindler–Safra theorem. The stability theorems, which use the Kindler–Safra theorem of
`Boolean.KindlerSafra.Main`, are imported by `Boolean.Friedgut.All`.
-/
