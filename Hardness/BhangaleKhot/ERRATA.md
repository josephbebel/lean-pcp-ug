# Source notes: Bhangale and Khot, UG-hardness to NP-hardness by Losing Half

Amey Bhangale and Subhash Khot, *UG-hardness to NP-hardness by Losing Half*, Theory of Computing
18 (2022), Article 5 (an earlier version is ECCC TR19-004). We read the published Theory of
Computing version.

[Bhangale–Khot, ToC 18(5), published version](https://theoryofcomputing.org/articles/v018a005/) · [Austrin–Khot–Safra, ToC 7(3)](https://theoryofcomputing.org/articles/v007a003/)

See the [notes index](../../ERRATA.md) for the classifications. Each entry is scoped to the cited version.

## E117 — Erratum — sign typo

The distribution in §4.1 repeats the second marginal. Each coordinate
has mean `p`, with `Pr[a=b=1]=0`. Thus the covariance is `−p²`, each
variance is `p(1−p)`, and the correlation for `0<p<1/2` is
`−p/(1−p)`. The threshold in Theorem 4.2(2) and Lemma 4.4 prints
`−p/(p−1)`, which is positive. The negative sign agrees with the
cited Austrin–Khot–Safra threshold and with
[`aksGamma`](AKS/IndependentSet.lean#L126) in Lean.

[Source, Theorem 4.2(2) and §4.1](https://theoryofcomputing.org/articles/v018a005/v018a005.pdf#page=19) · [Lemma 4.4](https://theoryofcomputing.org/articles/v018a005/v018a005.pdf#page=20)

## E118 — Erratum — proof gap in cited construction

The cited Step 1 replaces each vertex by a group of copies and spreads
each edge weight across all pairs of endpoint copies. It compares an
arbitrary set of copies with the random set of original vertices that
includes each vertex with probability equal to its included fraction
of copies. For a loop of weight `w` at a vertex with included fraction
`δ`, the expected internal weight is `wδ` in the rounded set, while the
copied set contains only weight `wδ²`. Thus the asserted equality of
expected internal weights fails if a loop has `0<δ<1`. The Bhangale–Khot
sampler can draw the same neighbor twice and the all-zero gadget pair
has positive probability for `0<p<1/2`, so loops can occur there.

The [Lean repair](Sparsify/Frac.lean#L334) applies soundness to a uniform
blow-up of the underlying Unique Games instance. Averaging a clone
labeling is equivalent to using a randomized labeling of the original
instance, so its optimum cannot increase. The reduction on the blown-up
instance gives the copied edge law, including its diagonal terms. A set
of copies approximates each fractional membership by a multiple of the
inverse number of copies.

[Source, Bhangale–Khot §4](https://theoryofcomputing.org/articles/v018a005/v018a005.pdf#page=20) · [Cited postprocessing, Step 1](https://theoryofcomputing.org/articles/v007a003/v007a003.pdf#page=12)

## E119 — Erratum — unsupported proof comparison

Equation (5.1) first compares the maximum acyclic-subgraph value with
the dictator's ordering score. A loop contributes half its weight to the
ordering score and zero to any acyclic subgraph. The failure occurs in
the source sampler itself. Take the Unique Games instance with one edge
and one label, and use the directed path `1→2→…→m` as the gadget for
`t=1`. Use all cyclic shifts of the vertex indices as the distribution
on orderings. Each vertex has uniform marginal rank, each edge is
forward with probability `1−1/m`, and every one-rank ordering has
score `1/2`, so this satisfies Lemma 5.2 for `m>1/η`.

Write `p=(1−ε)²` for the probability neither endpoint is replaced by
noise. The sampled edge is uniform on a directed cycle with weight `p`
and consists of two independent uniform endpoints with weight `1−p`.
Any total order can retain at most `m−1` cycle edges and exactly half
the nonloop edges of the independent part. The numeric order attains
both, so the maximum acyclic-subgraph value is
`p(m−1)/m+(1−p)(m−1)/(2m)`. The dictator ordering has this same strict
forward mass and adds the positive loop contribution `(1−p)/(2m)`.

The completeness proof needs only the [strict forward mass](GMR/MaxAcyclic.lean#L690),
since strict forward edges of any ordering form an acyclic subgraph.

[Source, Definition 5.1, Lemmas 5.2–5.3 and Figure 4](https://theoryofcomputing.org/articles/v018a005/v018a005.pdf#page=21)
