# Source notes: Mossel, Gaussian bounds for noise correlation of functions

Elchanan Mossel, *Gaussian bounds for noise correlation of functions*, Geometric and Functional
Analysis 19 (2010). The numbering below follows arXiv:math/0703683v6.

[Mossel, arXiv:math/0703683v6](https://arxiv.org/pdf/math/0703683v6)

See the [notes index](../../ERRATA.md) for the classifications. Each entry is scoped to the cited version.

## E137 — Erratum — false display

Take two uniform signs with correlation `1/2` and joint probabilities
`3/8` on each equal-sign pair and `1/8` on each unequal pair. The
maximal correlation is `1/2`, since each marginal has just one
mean-zero direction. Set both functions equal to `1/2`. Every upper or
lower envelope, for every set of coordinates, remains constant at
`1/2`. The expected product is `1/4`. At these means the upper
Gaussian halfspace benchmark is `1/4+arcsin(1/2)/(2π)=1/3`, and the
lower is `1/4−arcsin(1/2)/(2π)=1/6`. With `0<ε<1/12`, both of the
first printed inequalities in the correlated case fail.

The envelope consequence of Theorem 1.14 bounds the expectation of
the upper envelopes **above** by the upper Gaussian benchmark on their
means plus `ε`, and the expectation of the lower envelopes **below** by
the lower benchmark on their means minus `ε`. Pointwise sandwiching
then transfers these bounds to the original product.
[Proposition 1.16 and Theorem 1.14](https://arxiv.org/pdf/math/0703683v6#page=8)

## E138 — Clarification

The displayed threshold has the form
`τ=ε^{C log(1/α) log(1/ε)/(ε(1−ρ))}`. At `ε=1` it gives `1`,
while the existential statement requires `τ<1/2`. The prescription is
used at small error. For larger requested error, a threshold that
works at a fixed smaller error still works by monotonicity of the
conclusion. The snapshot makes this distinction in the threshold
choice.
[Theorem 6.3](https://arxiv.org/pdf/math/0703683v6) · [Lean threshold theorem](MIST/Final.lean#L40)
