# Source notes: Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan, Robust PCPs of Proximity, Shorter PCPs and Applications to Coding

Eli Ben-Sasson, Oded Goldreich, Prahladh Harsha, Madhu Sudan and Salil Vadhan, *Robust PCPs of
Proximity, Shorter PCPs and Applications to Coding*. Conference version in STOC 2004; journal
version in SIAM Journal on Computing 36(4), 2006. The version read is the full version dated
January 14, 2005.

[BGHSV, full version, January 14, 2005](https://people.seas.harvard.edu/~salil/research/shortPCP.pdf)

See the [notes index](../../ERRATA.md) for the classifications. Each entry is scoped to the cited version.

## E141 — Unresolved — exact constant in Lemma 2.12

Given expected robustness strictly greater than `ρ` and `ρ · 2^r ≥ 2`,
the lemma claims a verifier with robust-soundness error strictly below
`1/2` at distance threshold `ρ/2`, using at most `2r` random bits,
`2q/ρ` queries, and `2d/ρ` decision gates. The affine pairwise-independent
sampler below misses the error target with this repetition budget. The
existence of a verifier meeting all four bounds in the full parameter
range remains unresolved in this review.

### What the Lean proof establishes

[`PCPPVerifier.affineHitterRepeat_robustSoundnessProb_of_expected_robustness`](Transform/ErrorReduction.lean#L1451)
uses `t ≥ 8/ρ` affine repetitions at distinct evaluation points. It
also assumes nonempty local accepting sets, since the Lean distance
function returns zero for the empty set. With mean at least `ρ`, the
finite-model theorem bounds the probability of distance at most `ρ/2`
by `1/2`. The proof uses a second-moment bound and a pair of field
elements as its seed. Uniform running time and the full asymptotic
resource bounds are outside this finite theorem's statement.

### Where the affine repetition fails

Take `r = 8`, `ρ = 1/8`, and `K = GF(256)`. Sample `A + tB` for all
`t ∈ GF(16) ⊂ K`, with `A,B` independent and uniform in `K`. The 16
outputs are pairwise independent, since two distinct values of `t` determine
`A,B` from their outputs. Identify `K` with the affine plane over `GF(16)`.
Write each point as `x + 16y` using integer encodings of the coefficients of
`x,y ∈ GF(16)` in the polynomial basis modulo `z⁴ + z + 1`. Let the
robustness score be 1 on the following points and 0 elsewhere.

```text
4, 19, 23, 28, 33, 37, 39, 43, 55, 59, 60, 61, 62, 74, 75, 79, 81,
105, 106, 107, 129, 136, 138, 140, 154, 160, 178, 199, 217, 236, 246, 247, 252
```

The mean is `33/256 > ρ`. Enumerating the lines `y = mx + b` and
`x = b` gives intersection counts `(8, 128, 32, 60, 31, 13)` for sizes
0 through 5. Each line occurs for `16 · 15 = 240` choices of `(A,B)` with
`B ≠ 0`. With `B = 0`, there are 223 choices outside the set. The
probability that the sample average is at most `ρ/2 = 1/16` is therefore
`(136 · 240 + 223) / 65536 = 32863/65536 > 1/2`.

The score table can be realized by a one-query verifier whose bad lines have
distinct query positions. For each point of the displayed set, choose a
different partner outside the set on a line containing at least two points
of the set. Such partners can be chosen greedily. The other 32 points of the
set determine at least eight lines through the point, since each line
contains at most five points of the set. Each of these lines supplies at
least 11 distinct outside points, so there are at least 88 choices and at
most 32 used partners.

On a no-instance, assign each pair a separate proof bit, required to be 1
at the in-set seed and 0 at its partner. Each remaining seed checks a
separate bit for 0. On yes-instances the verifier accepts. Each matched
pair contributes exactly one unit of distance for every proof, so the
expected distance is at least `33/256`. The all-zero proof realizes the
stated score table. A bad line cannot contain a whole matched pair, so
the 16 queries on it have distinct addresses when `B ≠ 0`. For bad seeds
with `B = 0`, the single queried bit already passes the local test. Thus
deduplicating repeated addresses preserves this lower bound. This
example concerns the sampler with evaluation points in `GF(16)`. In the
ordinary PCP setting, a verifier can also decide this fixed-size example
directly by enumerating the possible answers at all queried positions.

### Cases with the printed budgets

For Boolean-valued local distances, take `t = ⌊1/ρ⌋` pairwise-independent
samples. The bad event is zero hits because `tρ/2 ≤ 1/2`. For mean
`μ > ρ`, Cantelli's bound on its probability is
`(1−μ)/(1−μ+tμ) < 1/2`, using `(t+1)μ > 1`. There are enough evaluation
points since `ρ · 2^r ≥ 2`. Conjoining the decisions costs at most
`td + t−1 ≤ 2d/ρ` gates for `d ≥ 1`, and the query and seed budgets also
fit. The repetition must be computable within the uniform verifier's
polynomial time bound.

For arbitrary scores in `[0,1]`, two independent samples work when
`(√2−1)/(√2−1/2) ≤ ρ ≤ 2/3`. Meester's two-variable extremal bound for
`μ > ρ` gives
`Pr[X₁+X₂ ≤ ρ] ≤ ((1−μ)/(1−ρ/2))² < 1/2` in this range.
The decision circuit costs at most `2d+1 ≤ 2d/ρ` gates for `d ≥ 1`.
For `ρ ≥ 2/3`, even one sample suffices by the bound
`Pr[X ≤ ρ/2] ≤ (1−μ)/(1−ρ/2) < 1/2`.
[Meester, §3.3, table of extremal distributions](https://arxiv.org/pdf/0808.1669#page=13)

If the original verifier has a fixed ordinary soundness bound `s < 1`,
let `k = max(1, ⌈s/(1−s)⌉)`. For `q ≥ 2` and `kqρ < 2`, take `k`
pairwise-independent repetitions, or enumerate all seeds if there are
fewer than `k`. Each repetition rejects with probability `p > 1−s` on
a bad input and proof. The probability of zero rejections is at most
`(1−p)/(1−p+kp) < 1/2` by Cantelli. One rejecting block forces relative
distance at least `1/(kq) > ρ/2` from every jointly accepting view.
Here `kρ < 1`, so both `kq` queries and `kd+k−1` decision gates fit the
printed budgets for `d ≥ 1`.

For arbitrary local distances, an explicit uniform sampler also works
when `0 < ρ ≤ 1/8`, `d ≥ 15`, and the original seed is long enough.
Use `t = ⌊15/(8ρ)⌋` blocks and concatenate their query sequences.
Conjoining the decisions costs at most `t(d+1)−1 ≤ 2d/ρ` gates, and
`tq ≤ 2q/ρ`. The bad event requires a sum of local distances at most
`tρ/2 ≤ 15/16`. The following argument gives probability below `0.496`
for that event.

1. Choose a uniform `r`-bit root and add a small-bias shift to get each
   sample seed. Take bias at most `ε = √ρ/1000`. If `f` is the local
   distance function with mean `μ > ρ`, the conditional mean `g` after
   fixing the root is a convolution. Parseval gives
   `Var(g) ≤ ε² Var(f) ≤ ε²μ`. Chebyshev then gives `g ≥ 0.99μ` for
   at least `99%` of roots. At each such root the sum of conditional means
   exceeds `L = 693/400`, since `tρ > 15/8−ρ ≥ 7/4`.
2. With independent shifts, [Dance's Theorem 1](https://arxiv.org/html/1210.6484v1)
   bounds the probability of a sum at most `1` at mean `L` by
   `(1+L)e^(−L) < 0.484`. A constant degree of independence suffices here.
   For the estimate, scale the scores down by one common factor so their
   means sum to `L`. Choose a continuous cutoff `h` equal to `1` up to
   `15/16` and `0` from `1` onward, with values in `[0,1]`. Approximate
   `h(S)` by a polynomial in `e^(−S)` within `0.0004` on `S ≥ 0`. For
   each power `j`, write `e^(−jS) = ∏ᵢ(1−uᵢ)` with
   `uᵢ = 1−e^(−jXᵢ)` for the rescaled scores `Xᵢ`. Under `K`-wise
   independence both expectations of this product lie between the same
   consecutive Bonferroni truncations of orders `K−1` and `K`. Their
   difference is at most `(jL)^K/K!`, since `∑ᵢ E[uᵢ] ≤ jL`. An
   absolute `K` therefore bounds the total change in cutoff expectation
   by `0.0018`. Including the exceptional roots gives the claimed error.
3. A shift uses two uniform elements `a,b` of `GF(2^v)`, with coordinate
   `i` given by `Tr(b a^i)` for `0 ≤ i < r`. Taking
   `v = ⌈log₂(r/ε)⌉` gives bias at most `ε`: each nonzero parity averages
   to zero over `b` except at the roots of a nonzero polynomial of degree
   at most `r−1`. Use degree-`(K−1)` polynomial evaluations to generate
   the `K`-wise independent shift seeds, projecting to `2v` bits. For
   `w = max(2v, ⌈log₂ t⌉)`, the total number of random bits is `r+Kw`.
   This fits `2r` when `Kw ≤ r`, including sufficiently large `r` with
   `log(1/ρ) = o(r)`. The construction is uniform when its parameters are
   computable in polynomial time and `1/ρ` is polynomially bounded. The
   fields can be built by searching for irreducible binary polynomials
   in time polynomial in `2^w`, which is polynomial in `r` and `1/ρ`.

These arguments establish restricted cases on paper. A uniform
construction with the exact bounds for the remaining parameters is
still missing from this review.

### A sampler near the minimum seed-space size

Write `N = 2^r`. For `2 ≤ ρN ≤ 4`, use a uniformly random cyclic
interval of `N/2` consecutive seeds. Complementary intervals pair off,
with at most one bad interval per pair since the total score `W`
exceeds `Nρ`. As the interval shifts one step, its sum changes by at
most 1. It crosses `W/2` on the way to its complement, so some interval
has sum within `1/2` of `W/2`. Both members of that pair have sum at
least `(W−1)/2 > Nρ/4`. The bad probability is strictly below `1/2`.
This meets the sampler and query budgets. A verifier using this route
also needs time for `N/2` simulations and room for their conjunction
in the decision-circuit budget.

### Constant-factor repair for general scores

A larger repetition count gives the same asymptotic parameters when the
repetitions run in polynomial time. For scores in `[0,1]` with mean
`μ > ρ`, the variance of the mean of `m`
pairwise-independent samples is at most `μ(1−μ)/m`. Cantelli's inequality
gives a lower-tail probability below `1/2` for `m ≥ 4/ρ`, since
`m(μ−ρ/2)² ≥ μ > μ(1−μ)`. When there are fewer random strings than this,
querying all of them gives the exact mean.

### Role in the paper

The published proof of Theorem 3.1 uses the expander-neighborhood
amplification of Lemma 2.11. The proof of Theorem 3.2 uses Proposition
8.9 and Lemma 8.12.
[Published proofs of Theorems 3.1 and 3.2](https://www.tcs.tifr.res.in/~prahladh/papers/BGHSV1/BGHSV2006.pdf#page=76)

Source location — [Definitions 2.6 and 2.9 and Lemma 2.12, SIAM journal version](https://www.tcs.tifr.res.in/~prahladh/papers/BGHSV1/BGHSV2006.pdf#page=17)

## E24 — Erratum — proof gap

The published proofs discharge a size premise of the form
`n ≥ 8000 |F|^(m−1)/δ³` using the lower bound involving `m^(cm)`. At `m=1`,
`m^(cm)=1` for every `c`, and the required premise reduces to
`n ≥ 8000/δ³`. Theorem 7.1's own hypothesis only requires `n ≥ 1/δ³`.
For Theorem 3.1, fix any `c ≥ 1`, take `γ=0.49`, `δ=γ/c` and
`n=⌈1/(γδ)^3⌉`. This meets `δ≤γ/c` and the size hypothesis, but
`nδ³ ≤ 1/γ³+δ³ < 9`. A separate argument would be needed at `m=1`.
The main application in Theorem 3.3 uses the large-dimension regime.

Source location — [Theorem 7.1 proof, §7.1](https://www.tcs.tifr.res.in/~prahladh/papers/BGHSV1/BGHSV2006.pdf#page=59)
and [Theorem 3.1 proof, §8.3](https://www.tcs.tifr.res.in/~prahladh/papers/BGHSV1/BGHSV2006.pdf#page=76)

## E142 — Erratum — citation and numerical bound

The printed bound is `b/λ²`, where `b=log₂ |F^m|`. In the cited
construction a seed is a pair `(x,y)` of elements of a binary field `K`.
For any nonempty parity, the parity character averages to zero over `y`
unless the corresponding nonzero polynomial in `x` vanishes. That
polynomial has degree at most `b−1`. Taking `|K| ≥ (b−1)/λ` therefore
certifies the bias bound with `|K|² = O((b/λ)²)` seed pairs. This gives
the squared size bound used in §§6.3 and 8.2. It leaves the smaller
bound unverified by the cited construction. In Lean, the
[`finiteFieldSmallBias_polynomialEvaluation`](Claim85/AGHP.lean#L277)
lemma proves the bias estimate.

Source location — [Appendix B, Lemma B.1](https://www.tcs.tifr.res.in/~prahladh/papers/BGHSV1/BGHSV2006.pdf#page=82),
compared with §§6.3, 8.2 and [AGHP Construction 3 and Proposition 3](https://johanhastad.se/almostindep.pdf#page=10)
