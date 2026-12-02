# Hypercontractivity on the symmetric group

These source-paper notes concern Filmus, Kindler, Lifshitz, and Minzer,
[*Hypercontractivity on the symmetric group*, arXiv:2009.05503v2](https://arxiv.org/pdf/2009.05503v2)
and its [journal version](https://www.cambridge.org/core/journals/forum-of-mathematics-sigma/article/hypercontractivity-on-the-symmetric-group/8F6A52B273FCF1C7495414DDE6C06B3D).
The last entry concerns an equation in the cited biased-cube paper.

Write `[n]ₜ` for ordered injective `t`-tuples and `1_{I→J}` for the indicator
that a permutation maps each entry of `I` to the corresponding entry of `J`.
The span of these indicators is `Vₜ`. Normalization of coefficients `a(I,J)`
requires every sum over a single variable slot of `I` or `J` to vanish
when all other slots are fixed, and invariance under simultaneous permutations
of the slots of `I,J`.
[Preprint Section 6.1](https://arxiv.org/pdf/2009.05503v2#page=22).

## E223 — Erratum — Successive normalization in Lemma 6.2 can undo an earlier relation

**Proof correction.** Claim 6.3(2), used in the proof of Lemma 6.2 in both
versions, asserts that subtracting the mean in one slot preserves the
zero-sum relation in an earlier slot on the same side. The allowed values
in the new average depend on the earlier slot through injectivity.
[Preprint Claim 6.3](https://arxiv.org/pdf/2009.05503v2#page=23).

For `n=4,t=2` take `a(I,J)=u(I)v(J)` where `u(i,j)` is the indicator of
`{i,j}={1,2}`. Let `v` have symmetric values `+1` on unordered pairs
`12,34`, `−1` on `13,24`, and `0` on the other two pairs. Each row and
column sum of `v` is zero. Subtracting each column mean of `u` and then
each row mean leaves row sums zero and column sums
`(2,2,−2,−2)/9`. Averaging with simultaneous slot reversal leaves
both sets of sums `(1,1,−1,−1)v(J)/9`. Thus the displayed procedure
fails even for a symmetric starting array.

To obtain the intended decomposition, let `Φ` send a coefficient array to
the permutation function it represents and put `R=Φ⁻¹(Vₜ₋₁)`. Split
the array orthogonally as `r+b∈R⊕R⊥`. The indicator array of each slot
fiber lies in `R` since the sum of its permutation indicators is the
indicator for the other `t−1` assignments. Orthogonality of `b`
therefore gives the slot-zero sums. Simultaneous slot permutations preserve
`R⊥` and the represented function, so averaging `b` gives symmetry.
The preprint’s displayed symmetrization sum also omits the factor
`1/t!` needed for averaging, which the journal version supplies.

## E224 — Erratum — Notation for indices and functions in Section 6

**Notation corrections.** In Lemma 6.2 the printed range `0≤t≤t`
does not specify the ambient bound. The reduction applies for
`1≤t≤n`, with constants as the terminal case. In Definition 6.5
of arXiv v2, concatenating
`S` of length `s` with `I` of length `r` gives a tuple in `[n]ᵣ₊ₛ`.
In the last line of Claim 6.11, the labels of the analytic influence
refer to `f`, the function whose normalized permutation coefficients
appear in the sum. This claim compares the Fourier influence mass as
defined there. E225 discusses the scaling for the cube derivative.
[Lemma 6.2](https://arxiv.org/pdf/2009.05503v2#page=22),
[Definition 6.5](https://arxiv.org/pdf/2009.05503v2#page=26),
[Claim 6.11](https://arxiv.org/pdf/2009.05503v2#page=27).

## E225 — Erratum — Analytic influence normalization and a degree-one counterexample

**Statement erratum.** For `s=|S|=|T|`, Definition 6.5 uses the weight
`n^{−(r+s)}` on `(r+s)!²a(S∘I,T∘J)²`. This matches the
`n⁻ᵈ` scaling used for a degree-`d` Fourier influence mass in Claim 6.11.
For comparison with the cube derivative, taking the
unnormalized derivative on `s` fixed coordinates leaves monomials of
degree `r`. Their squared norms are `[p(1−p)]ʳ`, bounded by `n⁻ʳ`
at `p=1/n`. Thus this derivative comparison uses weights `n⁻ʳ`,
or a factor `nˢ` times the printed influence. The same printed
normalization appears in the journal.
[Preprint Definition 6.5 and Theorem 6.8](https://arxiv.org/pdf/2009.05503v2#page=26).

For `n=4,d=1`, take `f(π)=1[π(1)=1]−1/4`. The normalized array is
`aᵢⱼ=(1[i=1]−1/4)(1[j=1]−1/4)`. The printed empty influence is
`9/64` and each printed singleton influence is `aᵢⱼ²/4`.
The right side of Theorem 6.8 is
`(9/64)²+∑ᵢⱼaᵢⱼ⁴/16=1737/65536`, whereas the fourth moment is
`21/256`. The lower bound on `n` is satisfied at degree one.

## E226 — Erratum — Correcting the influence normalization alone does not fix Theorem 6.8

**Statement erratum.** Use the derivative-compatible normalization from E225
and keep the coefficient `(4/n)ˢ` from Theorem 6.8. At `n=4,d=1`
take `z=(1,1,−1,−1)` and `aᵢⱼ=zᵢzⱼ`, whose row and column sums are
zero. The function `f(π)=∑ᵢzᵢz_{π(i)}` equals `4` on four permutations,
`−4` on four and `0` on the other sixteen, so its fourth moment is
`256/3`. The normalized empty influence is `4` and all sixteen singleton
influences are `1`. At `4/n=1` the right side is `4²+16=32`. The
literal coefficient therefore needs a further change or a different
statement. [Preprint Theorem 6.8](https://arxiv.org/pdf/2009.05503v2#page=26).

## E227 — Erratum — The biased-cube fourth-moment bound needs noise or a changed bound

**Statement erratum.** Theorem 6.9 as printed in both versions bounds
the unnoised fourth moment with weights `(3p)^{|T|}` on squared
Fourier influence masses. For one coordinate `g(x)=x₁−p` and `p=1/10`,
the empty and singleton Fourier influence masses both equal `p(1−p)`.
The fourth moment is `p(1−p)⁴+(1−p)p⁴=0.0657`, while the printed
right side is `(1+3p)[p(1−p)]²=0.01053`.
[Preprint Theorem 6.9](https://arxiv.org/pdf/2009.05503v2#page=26).

The cited biased-cube theorem uses the noise operator and its own
generalized influence normalization. For a homogeneous cube polynomial
of degree `d`, removing a noise parameter `ρ` from the fourth moment
costs a factor `ρ⁻⁴ᵈ` because `Tρg=ρᵈg`. The cited estimate therefore
cannot be inserted with the printed constants and normalization.
[Keevash–Lifshitz–Long–Minzer, Theorem 3.4](https://arxiv.org/pdf/1906.05568v1#page=9).

## E228 — Erratum — The proof of Claim 6.10 discards potentially negative terms

**Proof obstruction.** In Section 6.4.1, both versions start with a signed
cube lift and invoke nonnegativity when passing to the absolute-coefficient
sum in (13). In the centered independent cube model, even if every site
occurs exactly twice and hence has a positive second moment, the product
of four signed coefficients can be negative.
[Preprint proof of Claim 6.10](https://arxiv.org/pdf/2009.05503v2#page=29).

For a normalized example with `n=5,d=2`, take `a(I,J)=u(I)u(J)` with
`u` symmetric, equal to `+1` on the five-cycle pairs `12,23,34,45,15`
and `−1` on the other unordered pairs. Each slot sum is zero. Let
`A=(1,1), B=(2,2), C=(1,3), D=(3,4)` be sites of the cube. The four
supports `AB,BC,CD,DA` are individually matchings. Every site occurs
twice, giving positive expectation `[p(1−p)]⁴`. The source coefficient
factors multiply to `u₁₂²u₁₃²=1` and the target factors multiply to
`u₁₂u₂₃u₃₄u₁₄=−1`. The term is outside the permutation-consistent
collection because the first source coordinate has two different targets.
Replacing coefficients by their absolute values in the lift gives
the nonnegativity required for this comparison step.

## E229 — Erratum — Singleton elimination in Claim 6.10 can break permutation consistency

**Proof obstruction.** The singleton elimination in Section 6.4.1 uses the
normalizing relations separately on the source and target tuples. The
resulting replacement pairs need a compatibility check before they
can be counted among permutation-consistent configurations.
[Preprint proof of Claim 6.10](https://arxiv.org/pdf/2009.05503v2#page=28).

Already at degree one, start with the four factors supported at
`(2,2),(3,3),(2,2),(1,1)`. They are consistent and `(1,1)` is a
singleton. Replacing its source `1` by `2` and then its target `1` by
`3` is an independent reuse of existing indices. The new site `(2,3)`
conflicts with both `(2,2)` and `(3,3)`. This refutes the inference
that independent singleton substitutions preserve consistency. A proof
would need to control the resulting inconsistent contributions or use a
different elimination argument.

## E230 — Erratum — A fourth power in the cited biased-cube calculation

**Formula correction.** In the cited Keevash–Lifshitz–Long–Minzer
preprint, the fourth-moment expansion in the proof of Lemma 3.1 ends
with `e³` where it needs `e⁴`. Setting the other summand to zero gives
`E[(e+0)⁴]=e⁴` directly.
[KLLM, arXiv:1906.05568v1, Lemma 3.1](https://arxiv.org/pdf/1906.05568v1#page=8).
