/-!
# Low-degree consistency from pointwise agreement (proof sketch)

This file contains prose only; it proves no Lean theorem. The argument follows Lemmas 13 and
23 of Eldan–Moshkovitz, "Reduction from Non-Unique Games to Boolean Unique Games" (ITCS 2022):
https://drops.dagstuhl.de/storage/00lipics/lipics-vol215-itcs2022/LIPIcs.ITCS.2022.64/LIPIcs.ITCS.2022.64.pdf
Related Lean statements are in `Boolean.Fourier.LowDegreeConsistency`.

## Setup

Let `f, g : ℝᵏ → {-1, 1}` be measurable anti-symmetric functions with `Pr[f = g] = 1 - δ` under
the standard Gaussian measure. Assume an integer `d > 0` and `δ > 0` small enough that
`d ≤ 2 ln(2/δ)`, as the level-`d` estimate below requires. Write `h = f - g` and `h^{≤d}` for its
orthogonal projection onto polynomials of degree at most `d`. Then `h` takes values in
`{0, -2, 2}` and `Pr[h ≠ 0] = δ`. The goal is a bound linear in `δ` up to a degree-dependent
logarithmic factor.

## Duality and anti-symmetry

Orthogonal projection gives
  `‖h^{≤d}‖₂ = sup { |⟨h, p⟩| : deg p ≤ d, ‖p‖₂ ≤ 1 }`,
so it suffices to bound every such inner product. Replacing `p` by its odd part
`p_odd(x) = (p(x) - p(-x))/2` preserves `⟨h, p⟩`, keeps the degree at most `d`, and does not
increase the `L²` norm. Thus it suffices to consider anti-symmetric `p` with `‖p‖₂ ≤ 1`.

Set `A = {x : f(x) > g(x)}`. Anti-symmetry exchanges `A` and `-A`, so each has Gaussian measure
`δ/2`. Since `h = 2` on `A` and `h = -2` on `-A`,
  `⟨h, p⟩ = 2 𝔼[p 1_A] - 2 𝔼[p 1_{-A}] = 4 𝔼[p 1_A]`.
The consistency estimate reduces to the correlation of a polynomial with a small set.

## Level-`d` estimate and conclusion

Lemma 13 bounds the low-degree projection of an indicator: by Cauchy–Schwarz, if `A` has
Gaussian measure `0 < α < 1`, `deg p ≤ d`, `‖p‖₂ ≤ 1` and `0 < d ≤ 2 ln(1/α)`, then
  `|𝔼[p 1_A]| ≤ α ((2e/d) ln(1/α))^{d/2}`.
With `α = δ/2`, every polynomial in the duality supremum satisfies
  `|⟨h, p⟩| ≤ 4 (δ/2) ((2e/d) ln(2/δ))^{d/2} = 2δ ((2e/d) ln(2/δ))^{d/2}`.
Taking the supremum and using linearity of orthogonal projection gives
  `‖f^{≤d} - g^{≤d}‖₂ = ‖h^{≤d}‖₂ ≤ 2δ ((2e/d) ln(2/δ))^{d/2}`.
This bound is not formalized in this module.
-/
