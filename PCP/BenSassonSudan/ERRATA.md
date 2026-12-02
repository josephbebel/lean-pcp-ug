# Source notes: Ben-Sasson and Sudan, Simple PCPs with Poly-log Rate and Query Complexity

Eli Ben-Sasson and Madhu Sudan, *Simple PCPs with poly-log rate and query complexity*, Proc. 37th
ACM STOC, 2005 (the conference version), and its full version, *Short PCPs with polylog query
complexity*, SIAM J. Comput. 38(2), 2008 (preliminary version ECCC TR04-060).

[STOC 2005](https://people.seas.harvard.edu/~madhusudan/papers/2005/rspcpp-conf.pdf) · [SIAM 2008](https://people.csail.mit.edu/madhu/papers/2005/rspcpp-full.pdf)

See the [notes index](../../ERRATA.md) for the classifications. Each entry is scoped to the cited version.

## E143 — Erratum — notation

The conference version defines `RS(F,S,d)` using degree strictly
less than `d`. Its completeness proof uses bounds
`deg P_A ≤ |H|` and `deg P_B ≤ |H|+3deg P_A ≤ 4|H|`, then invokes
completeness for `RS(F,F,|H|)` and the corresponding vanishing code
at `4|H|`. These bounds admit polynomials at the two endpoints.
The code parameters can be increased by one, or the reduction
can separately establish strict degree bounds. The journal
construction interpolates an honest assignment on the vertex domain
with degree at most `|V|−1`.

Source location — STOC §2 strict degree convention for RS; Definition 3 and §5 completeness paragraph

## E144 — Clarification

To bound the error at a query `Aff_i(β)` for uniformly random `β`,
the proof uses uniformity of `Aff_i(β)`. For `Aff_i(X)=a_iX+b_i`
with `a_i≠0`, every field value has exactly one preimage. A zero
slope could instead put all mass on a bad point. The proof uses the
maps from the reduction. The journal construction gives those
maps explicitly with nonzero slopes, so its concrete verifier has
the needed uniformity. The snapshot proves the corresponding
measure identity as [`eventProb_affine_mismatch_eq`](FinalAssembly.lean#L71).

Source location — STOC Definition 3 and §5 soundness; SIAM §5.2, equations (5.4) and (5.5)

## E145 — Clarification

The conference sketch describes the approach as essentially the same
as Polishchuk–Spielman's. Their network can switch packets or duplicate
one incoming packet at an internal vertex. Recording both wire values
allows a pair of packets to visit a vertex through separate wires.
This is sufficient for their local routing representation. The Lean
construction uses one packet path per used vertex and obtains
vertex-disjoint wrapped routes from the three-pass de Bruijn routing
bound. See [`exists_wrappedRouting`](Theorem9/CnfEmbedding.lean#L107).

Source location — STOC Theorem 9 sketch, compared with [Polishchuk–Spielman STOC 1994, §6](https://pages.uoregon.edu/apolish/holographic.pdf)

## E146 — Erratum — false proof estimate

The proof claims at most `(2d)^m` coincidences between distinct
polynomials of individual degree at most `2d` on `S^m`. Take
`m=2,d=1,H={1},Q=X₀`, and zero auxiliary polynomials. On a grid
whose side contains 0 and 1, the comparison polynomial is
`X₀`, which is nonzero on `H²` and vanishes on the entire
slice `X₀=0`. This gives `|S|>4` coincidences when the grid
side exceeds four. For a comparison polynomial of individual degree
at most `d+|H|`, the total degree is at most `m(d+|H|)`.
Schwartz–Zippel gives a coincidence fraction at most
`m(d+|H|)/|S|`, which is at most `2md/|S|` under `|H|≤d`.

Source location — STOC §6.2, soundness proof of Lemma 13

## E147 — Erratum — false statement

The proposed layer tags are `ξ_i=X^i mod S`, where `S` is
primitive of degree `s` over `GF(2)`. The class of `X` has
multiplicative order `2^s−1`, so
`ξ_(2^s−1)=1=ξ_0`. With `m=2^s`, the last layer and the first
have the same tag, and multiplication by the root sends the last
tag to the tag of layer one. Using `m=2^s−1>5k` fits the
routing threshold of Remark 5.6. See
[`remainder_transition_wrapped`](DeBruijn/Embedding.lean#L400).

Source location — SIAM Definition 5.5, Remark 5.6, Propositions 5.10–5.11

## E148 — Erratum — proof gap and citation correction

At a degree-dropping slice, divisibility alone does not give the
bounded quotient needed for the rank count in Polishchuk–Spielman
Lemma 8. For instance, let `E=XY+1` and `P=Y²`. At `X=0`
the locator becomes 1, so the unique quotient is `Y²` of degree 2,
exceeding the ambient degree difference `deg_Y(P)−deg_Y(E)=1`.
This example isolates the degree inference. In the actual testing
application, Lemma 4 supplies the bounded quotient witnesses for
the selected nonzero locator. The snapshot's
[`ps_global_resultant_divisibility`](Bivariate/Testing.lean#L2055)
takes those witnesses explicitly. The SIAM paper quotes the bivariate
testing theorem in §6.6.

Source location — [Polishchuk–Spielman STOC 1994, Lemmas 4 and 8](https://pages.uoregon.edu/apolish/holographic.pdf); SIAM §6.6, Theorem 6.15
