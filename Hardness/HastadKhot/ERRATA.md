# Source notes: Håstad and Khot, Query Efficient PCPs with Perfect Completeness

Johan Håstad and Subhash Khot, *Query Efficient PCPs with Perfect Completeness*, Theory of
Computing 1 (2005), Article 7, pp. 119–148. We read the published Theory of Computing version.

[Håstad–Khot, ToC 1(7), published version](https://theoryofcomputing.org/articles/v001a007/v001a007.pdf)

See the [notes index](../../ERRATA.md) for the classifications. Each entry is scoped to the cited version.

## E18 — Erratum — proof constant

The Boolean expansion of (3.10) gives four expressions of form (3.11),
with coefficients of absolute value `1/2`. Let `M` denote the common
bound on the squared conditional expectation of one expression.
The conditional triangle inequality bounds the full expression by
`(4/2)√M`. Cauchy–Schwarz over the remaining questions then gives
`T_S² ≤ 4 E[M]`. The printed substitution omits the factor 4.

The [Lean four-term estimate](AlmostDisjoint/Test.lean#L435) carries the
factor through the Fourier bound. The resulting
[strategy bound](AlmostDisjoint/Test.lean#L487) uses a fixed rescaling
of `|T_S|` inside an absolute power, which suffices for the soundness estimate.

[Source, §3.2.1, proof of Theorem 3.3, equations (3.10)–(3.11)](https://theoryofcomputing.org/articles/v001a007/v001a007.pdf#page=12)

## E123 — Erratum — proof constant

With `x = A(f'_1)A(f'_2)` and `y = ∏_l B_l(g'_l)`, the source expands
`x ∧ y = (1+x+y−xy)/2`. Equation (3.22) treats one of the four
resulting terms, indexed by `a,b ∈ {0,1}`. Each is bounded in absolute
value by `2^(−|α'|/2)`. Therefore the triangle inequality for the whole
expression gives `2·2^(−|α'|/2)`, and the same factor carries into the
even and odd sums (3.26)–(3.27). The [Lean estimate](Graph/Test.lean#L228)
uses the looser constant 4, and the
[strategy bound](Graph/Test.lean#L288) carries the rescaling into its
absolute power.

[Source, §3.2.2, proof of Theorem 3.4, equations (3.22) and (3.26)–(3.27)](https://theoryofcomputing.org/articles/v001a007/v001a007.pdf#page=16)

## E124 — Clarification

The proof compares the success bounds (3.28)–(3.29), which contain
`1/Σ_l |β_l|`, with the Fourier sums (3.26)–(3.27). Bounding all the
sets by a common truncation cutoff would still leave a factor `d`.
The coefficient of `d` matters because the soundness estimate uses a
power quantified independently of `d`.

On every contributing decoding sample, the second prover's target is
`π₂(β₁)`. For even `d`, the vanishing symmetric difference makes this
equal to the symmetric difference of the other projections. For odd
`d`, the extra sampled Fourier index completes the same identity. The
first prover answers uniformly in `β₁`. Every element of `π₂(β₁)` has
at least one preimage there, so conditioning on any answer of the
second prover in that set gives probability at least `1/|β₁|` of a
match. Folding makes the supported sets odd, so `π₂(β₁)` is nonempty.
This is the bound in the [Lean decoding lemma](Graph/Decoding.lean#L456).

With this bound the truncation needs to control `β₁` alone. The
[quantitative strategy lemma](Graph/Soundness.lean#L95) makes this
explicit. For a Fourier sum at least `η`, the large-set part is at most
`η/2`, and the small-set part is bounded by `2S_η` times decoded success,
where `S_η` depends only on `η` and grows polynomially in `1/η`. The
[power bound](Graph/Soundness.lean#L165) follows.

[Source, §3.2.2, decoding comparison following (3.26)–(3.29)](https://theoryofcomputing.org/articles/v001a007/v001a007.pdf#page=17)
