# Source notes: Filmus, Kindler, Mossel, Wimmer, Invariance principle on the slice

Yuval Filmus, Guy Kindler, Elchanan Mossel, Karl Wimmer, *Invariance principle on the slice*,
Computational Complexity Conference (CCC 2016); full version in ACM Transactions on Computation
Theory (2018). The numbering below follows arXiv:1504.01689v3.

[Filmus–Kindler–Mossel–Wimmer, arXiv v3](https://arxiv.org/pdf/1504.01689v3) · [Filmus–Mossel, arXiv v5](https://arxiv.org/pdf/1507.02713v5) · [Frankl–Tokushige](https://www.renyi.hu/~pfrankl/j66.pdf)

See the [notes index](../../ERRATA.md) for the classifications. Each entry is scoped to the cited version.

## E125 — Erratum — false statement and attribution

Take even `n` and `f(x)=c(x₁−∑ᵢxᵢ/n)`, which is harmonic
since its coefficients add to zero. On the balanced slice
the values are `±c/2` with equal probability, so
`Pr[f<c/2]=1/2` for every `c>0`. On the unbiased cube the
same event holds whenever `x₁=0`, and when `x₁=1` it holds
precisely when more than half of the remaining `n−1`
bits are one. The cube probability is `3/4`. Taking
`c` small makes the variance and influences as small as
required without changing this CDF difference. The choice
`c=2` also gives a variance-one example if the influence
hypothesis is dropped. Filmus–Mossel's influence-free
comparison concerns Lipschitz tests, whose approximation
to a threshold can lose accuracy near an atom.
[Theorem 1.1 and following paragraph](https://arxiv.org/pdf/1504.01689v3) · [Filmus–Mossel §4](https://arxiv.org/pdf/1507.02713v5#page=14)

## E126 — Erratum — false constant

Take `n=1000`, `pn=3`, `J=3` and the event that three
specified coordinates are all one. Its slice probability is
`6/[n(n−1)(n−2)]` and its product probability is `(3/n)^3`.
The ratio is `(2/9)·n²/[(n−1)(n−2)]`, and the relative
discrepancy exceeds `9/[12(1−3/n)]`, the asserted bound.
Here `J²≤n` holds. The polynomial-degree applications only
need a constant times `J²/[p(1−p)n]`.
[Lemma 3.4](https://arxiv.org/pdf/1504.01689v3)

## E127 — Erratum — false item and proof identity

Item (2) assumes `‖f‖_π≤1` and concludes
`‖f̃‖_ν=1±O_p(d2^{d/2}/√n)`. For `f=0` and fixed
`d=1,p=1/2` the left side stays zero as the error tends
to zero. The norm comparison uses `‖f‖_π` in place of `1`.

For item (5) take the degree-two cube character
`(2x₁−1)(2x₂−1)`. Put `zᵢ=2xᵢ−1`. On the balanced
slice `∑ᵢzᵢ=0`, and squaring and averaging gives
`E[z₁z₂]=−1/(n−1)`. The harmonic extension of that
character therefore has a constant component. The proof's
identity equating the full extension of the cube level with
its extension projected to slice level two loses that
constant. This addresses the intermediate identity in the proof.
[Corollary 4.4(2) and (5)](https://arxiv.org/pdf/1504.01689v3#page=16)

## E128 — Erratum — proof parameter

Corollary 5.9 requires `τ≤X_p^{−d}η^X`. With the choice
`η=c_p(ε/d)^d` in the proof of Corollary 5.11, the
right side is `X_p^{−d} c_p^X ε^{Xd} d^{−Xd}`.
The fixed factors can be absorbed into a parameter
`Y_p`, but an extra `d^{−(X−1)d}` cannot be absorbed
when `X>1`. Thus this substitution yields the threshold
`(Y_p d^Y)^{−d} ε^{Yd}` with the reciprocal lower bound on
`n`, for a suitable `Y≥X`.
[Corollaries 5.9 and 5.11](https://arxiv.org/pdf/1504.01689v3#page=23)

## E129 — Erratum — false statement

Use the uniform slice of `m` ones among `10m` coordinates,
`p=1/10`, and `ψ(t)=|t|`. For the Gaussian endpoint
use `P=∏_{i=1}^m (x_{2i−1}−x_{2i})`. This is harmonic
and homogeneous of degree `m`. Its slice mean is zero and
`E_ν[P²]=2^m/binom(10m,m)` by counting strings with
exactly one one in each pair. Scale `P` by
`√(min(1,τ/4)/E_ν[P²])`. The result has slice variance
at most one. Each slice influence is at most four times
this variance by `‖f−f^{(ij)}‖₂≤2‖f‖₂` and averaging.

For independent Gaussian coordinates of mean `p` and
variance `p(1−p)`, the absolute mean of a single
difference is `0.6/√π`. Syntactic smoothing by
`U_{0.9}` multiplies the degree-`m` polynomial by
`0.9^m`. Stirling's formula gives
`binom(10m,m)^{1/m} → 10^{10}/9^9`, so the resulting
Gaussian absolute mean diverges, with limiting exponential
base `(0.54/√π)·√(10^{10}/(2·9^9))>1`.

For the cube endpoint divide all `10m` coordinates into
`m` blocks of ten. In each block use
`L=3∑_{i=1}^4 xᵢ−2∑_{i=5}^{10}xᵢ`, and take the
product of the block forms. Each form has coefficients
summing to zero, so the product is harmonic and has slice
mean zero. For nonzero square each block contains exactly
one of the `m` ones. The squared weight sum in that block
is `4·9+6·4=60`, so the slice second moment is
`60^m/binom(10m,m)`. Use the same scaling rule. On the
Bernoulli cube the absolute mean of a block form is
`∑_{a=0}^4 ∑_{b=0}^6 |3a−2b| binom(4,a) binom(6,b) p^{a+b}(1−p)^{10−a−b}`
`=519241131/312500000`. Smoothing by `U_{0.99}` gives
limiting exponential base
`0.99·(519241131/312500000)·√(10^{10}/(60·9^9))>1`.

The slice absolute means stay at most one by Cauchy–Schwarz.
For each fixed positive permitted `ε,δ,τ`, the dimension
hypothesis holds for large enough `m`. Thus each endpoint fails
for the untruncated product evaluation in the printed statement.
The slice estimate on its smoothed tail follows from orthogonality
and smoothing. A product estimate for the full high-degree tail
requires a further norm comparison.
[Corollary 5.12 and its proof](https://arxiv.org/pdf/1504.01689v3#page=23)

## E130 — Erratum — false statement

On the balanced slice take the dictator `f(x)=x₁`.
Its constant part is `1/2` and its degree-one part has
squared norm `1/4`, so stability at correlation
`ρ=1/2` equals `1/4+ρ/4=3/8`. The Gaussian
halfspace at mean `1/2` has stability
`1/4+arcsin(ρ)/(2π)=1/3`. The influence bound can
be fixed as `n` grows. With `α=min(τ,1/n)` the two
error terms still vanish, contradicting the fixed gap.
The proof sets a common upper bound on `τ` and
`1/n`, which requires their maximum.
[Theorem 6.3 and its proof](https://arxiv.org/pdf/1504.01689v3#page=24)

## E131 — Erratum — normalization in proof

Write `I=‖f−f^{(ij)}‖₂²` and `g=(f−f^{(ij)})/2`.
Then `‖g‖₂²=I/4`, whereas the displayed proof substitutes
`4I`. If `ε=‖f^{>k}‖₂²`, transposition commutes with
degree projection and `‖(I_d−swap)/2‖≤1`, where
`I_d` denotes the identity operator. Consequently
`‖g^{≤k}‖₂²≥I/4−ε≥I/8` when `I≥8ε`.
Since `f` is sign-valued, `g∈{−1,0,1}`, giving
`‖g‖_{4/3}= (I/4)^{3/4}`. The hypercontractive bound
`‖g^{≤k}‖₂≤C_{p,k}‖g‖_{4/3}` then implies
`I/8≤C_{p,k}²(I/4)^{3/2}`, a positive lower bound on
`I` when `I>0`. In Theorem 8.5 the tail's contribution
to `‖f−f^{(ij)}‖₂²` is at most `4ε` by the norm of
`I_d−swap` and orthogonality.
[Lemma 8.2 and proof of Theorem 8.5](https://arxiv.org/pdf/1504.01689v3)

## E132 — Clarification

Theorem 8.5 uses Theorem 7.2 for restrictions to a bounded
set of coordinates. Fixing `j` coordinates with `s` ones
changes the density from `k/n` to `(k−s)/(n−j)`,
which differs by at most `j/(n−j)`. For density bounded
away from the endpoints and large `n`, all these
densities lie in a common compact subinterval of `(0,1)`.
Theorem 9.3 likewise applies Theorem 8.5 at a density
`k/n` varying in a compact interval. A pointwise
constant `C_p` can diverge on such a family. In each use
the quantitative estimate is needed uniformly on the
compact interval.
[Theorems 7.2, 8.5 and 9.3](https://arxiv.org/pdf/1504.01689v3)

## E133 — Clarification

Friedgut states the bound for unrestricted positive relative
deficit `ε_rel`. If the deficit is normalized by all
`k`-sets instead, then
`ε_abs=ε_rel·binom(n−t,k−t)/binom(n,k)`.
This ratio is bounded below in the fixed positive-density
range with fixed `t`. For a full `t`-star `B`,
`|A△B|=2|A∖B|+|B|−|A|`, so the one-sided error
gives the symmetric bound. At zero deficit, exact EKR with
uniqueness gives an exact star. The remaining issue in the
cited proof is its large-`k` assumption in terms of the
deficit, described in Friedgut entry E100.
[FKMW Theorem 9.2](https://arxiv.org/pdf/1504.01689v3) · [Friedgut Corollary 1.7 and §3](../../Boolean/Friedgut/ERRATA.md#e100--erratum--proof-scope-and-displays-in-the-author-manuscript)

## E134 — Erratum — proof gap

The final paragraph bounds `Ω(τ)` by
`O((ε/τ)^(1/C)+n^{−1/C})`, with
`τ=min(r/k,1)`. Raising to the power `C` gives
`τ^C=O(ε/τ+1/n)`. For the allowed `r=1` and
`k` proportional to `n`, the term `1/n` can
cover `τ^C` even at `ε=0`. The claimed contradiction
from `τ^{C+1}=O(ε)` needs a separate argument to
exclude the Frankl alternative in this regime.
[Theorem 9.3, final paragraph](https://arxiv.org/pdf/1504.01689v3)

## E135 — Erratum — index range

The spectrum is indexed by `0≤e≤k`. Thus at
`k=t+1` the bound on `λ_{t+2}` and its comparison
with `λ_{t+1}` refer to an index outside the
spectrum. Those claims and the asymptotics in
Lemma 9.6 need `k≥t+2`. In Lemma 9.7 the second
term of the Frankl count has lower binomial
index `k−t−2`. At the boundary this counts
an impossible selection and contributes zero.
[Theorem 9.5(c)–(d) and Lemmas 9.6–9.7](https://arxiv.org/pdf/1504.01689v3)

## E136 — Erratum — missing source hypothesis

Take `n=5`, `a=b=2`, `F=∅` and all ten
two-subsets in `G`. The requirement that every
pair from `F×G` intersects is vacuous. The printed
sharp upper bound is
`binom(5,2)−binom(3,2)+1=8`. The original
Frankl–Tokushige theorem requires both families
nonempty. The weaker `binom(n,b)` bound still covers
the empty cases because `binom(n,a)≤binom(n,b)` when
`a≤b≤n−a`.
[FKMW Theorem 9.9](https://arxiv.org/pdf/1504.01689v3) · [Frankl–Tokushige Theorem 1](https://www.renyi.hu/~pfrankl/j66.pdf#page=2)
