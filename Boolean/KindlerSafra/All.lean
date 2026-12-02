import Boolean.KindlerSafra.AValued.Basic
import Boolean.KindlerSafra.AValued.Degree
import Boolean.KindlerSafra.AValued.Dichotomy
import Boolean.KindlerSafra.AValued.Main
import Boolean.KindlerSafra.Degree
import Boolean.KindlerSafra.Derivative
import Boolean.KindlerSafra.Dichotomy
import Boolean.KindlerSafra.FKN
import Boolean.KindlerSafra.FourthMoment
import Boolean.KindlerSafra.InvLindeberg
import Boolean.KindlerSafra.InvMollify
import Boolean.KindlerSafra.InvarianceCube
import Boolean.KindlerSafra.Junta
import Boolean.KindlerSafra.Main
import Boolean.KindlerSafra.Restriction
import Boolean.KindlerSafra.Transfer

/-!
# Kindler–Safra junta theorem on the p-biased cube

Imports every module of the Kindler–Safra component, which follows Yuval Filmus's note *A simple
proof of the Kindler–Safra theorem* (2022): a `{0,1}`-valued function on the p-biased cube whose
Fourier weight above level `t` is `ε` is `O(ε)`-close to a junta of bounded size
(`kindler_safra_cube_uniform`), with constants uniform for `p` in a compact subinterval of `(0, 1)`.
The component also proves the low-degree-junta version, the version for functions with values in a
finite set `A ⊂ ℝ`, and the p-biased Friedgut–Kalai–Naor theorem.
-/
