# Source notes: Dinur, The PCP Theorem by Gap Amplification

Irit Dinur, *The PCP theorem by gap amplification*, J. ACM 54(3), 2007 (preliminary version
ECCC TR05-046 and STOC 2006). We read the version dated February 13, 2007.

[Dinur, February 13, 2007](https://www.wisdom.weizmann.ac.il/~dinuri/mypapers/combpcp.pdf) · [Robust Locally Testable Codes](https://arxiv.org/abs/cs/0408066) · [Simple PCPs](https://eccc.weizmann.ac.il/report/2004/060/)

See the [notes index](../../ERRATA.md) for the classifications. Each entry is scoped to the cited version.

## E5 — Erratum — citation

Theorem 8.2 gives an inclusion of `NTIME(t(n))` in the PCP class with perfect completeness,
soundness `1/2`, randomness `log(t(n) polylog t(n))` and `polylog t(n)` queries. Theorem 2.2
in bibliography item [8] instead gives parameters of locally testable codes from tensor products.
The cited inclusion is Theorem 2.2 of the separate *Simple PCPs* paper. In the snapshot,
[`benSassonSudan_main`](BenSassonSudan/Citation.lean#L98) derives the exact-size 3SAT
consequence from that construction.

Source location — Theorem 8.2, bibliography [8], Simple PCPs theorem

## E149 — Erratum — proof dependency

The composition paragraph needs each circuit given to the assignment tester to have size
`polylog n`, since the tester's output size is polynomial in the circuit size. The
`polylog n` query bound limits each predicate's arity. A counting argument shows why that
bound is insufficient on its own: there are `2^(2^q)` Boolean functions on `q` inputs, and
bounded-fan-in circuits of size `S` describe at most `2^O(S log(q+S))` functions. Counting
descriptions uses a gate type and up to two predecessor indices per gate. In particular, even
at `q = ⌈log₂ n⌉`, polylogarithmic arity permits predicates whose circuit size is much larger
than any fixed power of `log n`. The efficient predicates of the concrete Ben-Sasson–Sudan
verifier supply the extra bound. The snapshot uses that bound in
[`benSassonSudan_main`](BenSassonSudan/Citation.lean#L98) and accounts for it during
[`shortPCPComposition_main`](ShortPCP/Composition.lean#L187).

Source location — Definition 2.2 and Lemma 8.3, Composition paragraph
