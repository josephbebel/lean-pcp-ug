# Source notes: Ben-Sasson, Sudan, Vadhan, Wigderson, Randomness-efficient Low Degree Tests and Short PCPs via Epsilon-Biased Sets

Eli Ben-Sasson, Madhu Sudan, Salil Vadhan, Avi Wigderson, *Randomness-efficient Low Degree Tests
and Short PCPs via Epsilon-Biased Sets*, Proceedings of the 35th ACM Symposium on Theory of
Computing (STOC 2003). We read the conference version.

[BSVW, STOC 2003](https://people.csail.mit.edu/madhu/papers/2003/bssvw-conf.pdf)

See the [notes index](../../ERRATA.md) for the classifications. Each entry is scoped to the cited version.

## E25 — Erratum — proof gap

Write `a=|f̂_α|²` and `b=ε+√(2γ)`. When the proof splits off the
distinguished term, Parseval bounds the sum of the other weights by
1, and Cauchy–Schwarz bounds the distinguished inner product by 1.
This gives `1−γ ≤ a+b`. The displayed `1−γ ≤ (1−γ)a+b` inserts a
smaller coefficient without an upper bound of `1−γ` on that inner
product. Even this displayed inequality would give
`a ≥ 1−b/(1−γ)`, with the denominator.

Part 1 gives a possibly different coefficient with
`|f̂_β|² ≥ (1−γ)²−ε`. For `0 ≤ γ ≤ 1/2`,
`√(2γ) ≥ 2γ ≥ 2γ−γ²`. For `γ≥1/2`,
`1−√(2γ) ≤ 0`. Hence the part 2 existence bound follows from
part 1, while identification of the distinguished coefficient
requires its own estimate.

Source location — Theorem 3.5 part 2 and §3.3 last displayed estimate

## E26 — Erratum — notation

The preceding coefficient estimate uses
`r=√(1−√(2γ)−ε)` in the nonnegative-radicand range. The printed
agreement sentence instead uses `√(1−√(2δ))`. For a scalar-preserving
table and a real coefficient `a=f̂_α`, agreement with the character
is `1/p+(1−1/p)a`, and agreement with each nontrivial affine shift
is `(1−a)/p`. If `|a|≥r`, the first formula for positive `a` and
the second for negative `a` both give agreement at least
`(1+r)/p`. This uses `γ` and the bias term `ε`.

Source location — Theorem 3.5 part 2 and §3.1 agreement conversion

## E27 — Erratum — proof gap

At a point where the plurality over `T′` differs from the supplied
table, at least half of `T′` disagree with that table. Averaging
over points bounds the correction distance by twice the rejection
probability over `T′`. Since the rejection count over `T′` is at
most the count over `T`, the argument gives
`2δ · |T|/|T′| ≤ 2δ/(1−γ)`. The choice `γ≤1/2` gives the
`4δ` estimate used downstream, as in
[`exists_oneRoundCorrection_four_mul`](LowDegree/Lemma44.lean#L274).
Whether some choice of correction meets the exact `2δ` bound is
a separate question.

Source location — Lemma 4.4 item 2 and its proof sketch; compare [TR24-075 revision 1, Lemma A.8](https://eccc.weizmann.ac.il/report/2024/075/revision/1/)

## E48 — Erratum — proof gap

The copy hosted by Wigderson uses the false inequality
`binom(m+d,m) ≥ d^m`. At `m=3,d=27` the two sides are `4060` and `19683`.
The copy hosted by Sudan uses a valid coefficient lower bound, but its
last block-length estimate claims polylogarithmic overhead at
`d=m^m` and `q=Θ(md)`. At that schedule, even the `q^(m−1)` lines in
one direction outnumber the message bits
`log₂(q)·binom(m+d,m)` by `exp(Θ(m log m))`. In both copies the stated
schedule therefore misses the claimed bound: `binom(m+d,m)` is
asymptotic to `d^m/m!` and the ratio for one direction grows like
`m! · (q/(md))^(m−1)/(m log₂ q)`. Increasing the degree to
`d=(C m²)^m` for fixed `C` at least the constant in `q≤Cmd`
absorbs this overhead. In that schedule
`q^(m−1)/binom(m+d,m) ≤ (Cm)^(m−1)m!/d ≤ 1`
using `m! ≤ m^m`. A polynomial factor in `m, log q` then contributes
polylogarithmic overhead in the message length. The alphabet bit length
`(d+1)log₂ q` still has the form `2^Õ(√(log₂ k))`.

Source location — [Lemma 5.1, Wigderson's copy](https://www.math.ias.edu/~avi/PUBLICATIONS/MYPAPERS/BSVW03/BSVW03.pdf#page=8) and [Lemma 5.1, Sudan's copy](https://people.csail.mit.edu/madhu/papers/2003/bssvw-conf.pdf#page=8)
