# Source notes: Friedgut, On the measure of intersecting families, uniqueness and stability

Ehud Friedgut, *On the measure of intersecting families, uniqueness and stability*, Combinatorica 28
(2008). The Friedgut entries refer to the July 2007 author manuscript. The corresponding
displays in the journal edition remain unverified.

[Archived Friedgut manuscript](https://web.archive.org/web/20210125194319id_/https://www.ma.huji.ac.il/~ehudf/docs/X%5E2%3D0.pdf) · [Combinatorica 28 (2008)](https://link.springer.com/article/10.1007/s00493-008-2318-9) · [Filmus's Kindler–Safra note](https://yuvalfilmus.cs.technion.ac.il/Manuscripts/KindlerSafra.pdf)

See the [notes index](../../ERRATA.md) for the classifications. Each entry is scoped to the cited version.

## E96 — Erratum — statement

The empty family is `t`-intersecting and has deficit `p^t` when
`n<t`, but a `t`-umvirate requires `t` distinct coordinates.
Even when `n≥t`, the printed equality `μ_p(A△B)=cε` with
`c=c(p)` fails. At `t=1`, the empty family forces `c=1` since
each dictator has measure `p`. On three coordinates take the
intersecting family of subsets of size at least two. Its measure
is `3p²−2p³<p` for `0<p<1/2`. Every dictator `B` omits a set
of size two in this family, so
`μ_p(A△B)=p−μ_p(A)+2μ_p(A∖B)>ε`. The Lean stability result uses
`t≤n` and an upper bound.
[Theorem 1.6(3), July 2007 manuscript](https://web.archive.org/web/20210125194319id_/https://www.ma.huji.ac.il/~ehudf/docs/X%5E2%3D0.pdf) · [Lean stability theorem](StabilityUniform.lean#L244)

## E97 — Erratum — coefficient in the author manuscript

The restriction formula has coefficient `+√(p/q)`. Setting `f₀ ≡ 0` therefore gives
`f̂(S) = −√(p/q) f̂(S ∪ {n})`. The subsequent display in the manuscript gives
`−p/q`.

[Lemma 2.8(1), manuscript p. 21](https://web.archive.org/web/20210125194319id_/https://www.ma.huji.ac.il/~ehudf/docs/X%5E2%3D0.pdf#page=21) · [Lean degree argument](Umvirate.lean#L193)

## E98 — Erratum — zero-tail endpoint in the author manuscript

Friedgut's restatement of Kindler–Safra allows zero Fourier tail and concludes
`‖f − g‖₂² < cε`. For constant `f`, the tail is `ε = 0`, so the conclusion
would require a negative squared distance. A non-strict bound permits the exact
case.

[Theorem 2.9, manuscript p. 22](https://web.archive.org/web/20210125194319id_/https://www.ma.huji.ac.il/~ehudf/docs/X%5E2%3D0.pdf#page=22) · [Lean non-strict bound](../KindlerSafra/Main.lean#L458)

## E99 — Erratum — statement and proof

Item (2) assumes a small high-degree tail and `E[f]≤p^t`.
The zero function meets both conditions for arbitrarily small
`ε>0`, while its squared distance to every `t`-umvirate is
`p^t`. The stability application has a near-optimal lower mass
bound that excludes this witness.

In the junta argument, the positive high-tail minimum is
dimension-independent because every `K`-junta has a truth table
on at most `K` coordinates, and irrelevant coordinates contribute
no Fourier coefficients. Applying item (1) also requires
monotonicity. If a candidate junta has a decreasing comparable
pair, then on each assignment to the other coordinates it must
disagree with the monotone target at one member of that pair.
Each member has probability at least `min(p,1−p)^K` on the junta
coordinates, so a sufficiently close junta is monotone.
[Lemma 2.8(2), July 2007 manuscript](https://web.archive.org/web/20210125194319id_/https://www.ma.huji.ac.il/~ehudf/docs/X%5E2%3D0.pdf) · [Lean junta comparison](Stability.lean#L312)

## E100 — Erratum — proof scope and displays in the author manuscript

The proof requires large `k` in terms of the deficit and uses
`ℓ=k+√(4 log(ε/k))`, whose square root is undefined for
`k≥1` and `0<ε<1`. The comparison of the densities also runs
in the opposite direction, since
`binom(n−t,k−t)/binom(n,k)=∏_{i<t}(k−i)/(n−i)≤(k/n)^t`.
Each factor divided by `k/n` is at least `1−i/k`, giving
the useful lower bound `(1−t²/k)(k/n)^t`. The Lean version
with a large-`k` hypothesis uses `p=(1+ε)k/n` and a stability
constant uniform on the resulting compact bias range.
At zero deficit the manuscript's strict conclusion
`|A∖B|<cε binom(n,k)` also fails, even for a full `t`-star.
A non-strict bound admits that case.
[Corollary 1.7 and §3, manuscript p. 24](https://web.archive.org/web/20210125194319id_/https://www.ma.huji.ac.il/~ehudf/docs/X%5E2%3D0.pdf#page=24) · [Lean binomial estimate](UniformFamilies.lean#L324) · [Lean large-`k` corollary](UniformFamilies.lean#L847)

## E101 — Erratum — proof

Filmus's Lemma 3.4 applies a degree-`d` invariance comparison
to the normalized restricted function `f_z`. Lemma 3.3 bounds
the squared tail above degree `d` by `O(ε)`, which still
allows higher-degree terms. If the variance is bounded below,
the degree-`d` truncation `h` also has variance bounded below
for small `ε`, and its coordinate influences can only decrease.
Choose a value `v` taken by `f_z` with probability at least
`1/|A|`. Then
`Pr[|h−v|≤w] ≥ 1/|A|−E[(f_z−h)²]/w²`.
Apply invariance and Gaussian anticoncentration to the centered,
normalized `h` on this interval. Taking `w=ε^{1/4}` makes the
Chebyshev error and the interval bound tend to zero, a
contradiction for sufficiently small `ε`. The Lean proof uses
this truncation argument.
[Filmus's note, Lemmas 3.2–3.4](https://yuvalfilmus.cs.technion.ac.il/Manuscripts/KindlerSafra.pdf#page=4) · [Lean large-variance contradiction](../KindlerSafra/Main.lean#L212)
