# Source notes: Dinur, Khot, Kindler, Minzer, Safra, On Non-Optimally Expanding Sets in Grassmann Graphs

Irit Dinur, Subhash Khot, Guy Kindler, Dor Minzer, Muli Safra, *On Non-Optimally Expanding Sets
in Grassmann Graphs*, Electronic Colloquium on Computational Complexity, ECCC TR17-094 (2017);
conference version in STOC 2018, journal version in Israel J. Math. The version read is the ECCC
report.

[ECCC TR17-094](https://eccc.weizmann.ac.il/report/2017/094/download/)

See the [notes index](../../ERRATA.md) for the classifications. Each entry is scoped to the cited version.

The paper works in `V=F₂^k` on the Grassmann graph of
`ℓ`-spaces, adjacent when their intersection has dimension
`ℓ−1`. Write `[a b]` for the Gaussian binomial coefficient
over `F₂`. The density of an indicator `F` is `δ`, and
`W^{=r}[F]` is the squared norm of its level-`r` projection.

## E58 — Clarification

The informal statements use sufficiently small `δ,η`. The spectral
estimates in §3.1 give
`Φ(S)≥3/4−(3/4)δ−W^{=1}[F]/(4δ)` at level one and
`Φ(S)≥7/8−(7/8)δ−3W^{=1}[F]/(8δ)−W^{=2}[F]/(8δ)`
at level two. Low-level pseudorandomness estimates control the
weight ratios, while the constant-level density term is independent
of the pseudorandomness tolerance. The proof therefore chooses
the allowed density in terms of the target loss `η`.
[§1.4, Theorems 1.8–1.9 and §3.1](https://eccc.weizmann.ac.il/report/2017/094/download/) · [Lean Theorem 1.8](MainStatements.lean#L372) · [Lean Theorem 1.9](MainStatements.lean#L454)

## E50 — Erratum — counting typo

An intermediate `(i+1)`-space over a fixed `i`-space
`L_i⊆L` corresponds to a line in `L/L_i`. Over
`F₂` each line has one nonzero vector, so there are
`2^{ℓ−i}−1` choices. At `i=ℓ−1` the only choice is
`L`, while the printed `2^{ℓ−i+1}−1` gives three.
Dividing by the corrected multiplicity in the double
count gives the inclusion in Fact 2.3.
[Proof of Fact 2.3](https://eccc.weizmann.ac.il/report/2017/094/download/) · [Lean double count](Levels.lean#L536)

## E51 — Clarification

The body states the result for `k≥13ℓ²+1`; Appendix A.1
only requires `k≥5ℓ²+1`. The appendix's broader domain
contains the range stated in the body. Its supporting
Lemma A.4 uses the same smaller dimension threshold.
[Theorem 2.25 and Appendix A.1](https://eccc.weizmann.ac.il/report/2017/094/download/) · [Lean projection approximation](ApproxProjections.lean#L1850)

## E53 — Clarification

The §6 restatement of Theorem 3.5 permits `ε=1`.
At this endpoint the hypothesis `η≥δ^{2−ε}` becomes
`η≥δ`. The level-one weight of a Boolean function is
at most its variance `δ(1−δ)<δ` for `δ>0`.
Thus the restatement's extra endpoint has no instances.
[Theorem 3.5 in §3 and its restatement in §6](https://eccc.weizmann.ac.il/report/2017/094/download/)

## E71 — Erratum — proof gap

Lemma 6.4 requires `k≥27ℓ⁴+2 log₂(1/η)` at its §6.3
application. For a singleton indicator, `δ=1/N` where
`N=[k ℓ]`. Transitivity makes the diagonal of the
level-one projection constant. Its trace is the level
dimension `2^k−2`, so its diagonal is `(2^k−2)/N`
and the projected squared norm is `η=(2^k−2)δ²`.
Fix large `ℓ` and `ε=1/(2ℓ)`. Since
`N=Θ_ℓ(2^{ℓ(k−ℓ)})`, the ratio
`η/δ^{2−ε}=(2^k−2)/N^ε` diverges. The theorem's
dimension and small-`δ` lower bounds are eventually
met, but `log₂(1/η)=(2ℓ−1)k+O_ℓ(1)` violates the
prerequisite. The Lean theorem states a sufficient
dimension condition including `4 log₂(1/δ)`.
[Theorem 3.5 and Lemma 6.4 at equation (11)](https://eccc.weizmann.ac.il/report/2017/094/download/#page=35) · [Lean dimension hypothesis](MainStatements.lean#L111)

## E78 — Erratum — statement

The fixed constants `c₁,c₂>0` precede unrestricted `δ>0`.
Take `δ>max(1/c₁,1/√c₂)`. Both the asserted
`μ(S)=c₁δ` and the asserted `W^{=1}[S]≥c₂δ²` then
exceed one, while density and level weight are bounded by
one. Appendix C instead chooses a binomial threshold whose
tail lies between `δ` and `2δ`, possible in the small
density regime when the largest atom is at most `δ`.
This yields a two-sided density bound. The snapshot's
theorem uses `0<δ≤1/4`.
[Theorem 3.6 and Appendix C](https://eccc.weizmann.ac.il/report/2017/094/download/) · [Lean small-density construction](MainStatements.lean#L610)

## E52 — Erratum — omitted notation

Theorem 3.7 uses `F` for a set indicator and `η` for
its weight without binding either. It also quantifies
`ε` without using it. In the contrapositive, Theorem
7.17 bounds `W^{=2}[F]` for a pseudorandom indicator
of density `δ`. Appendix E.2 uses that bound to derive
Theorem 3.7, identifying `η=W^{=2}[F]` and
`δ=μ(F)`.
[Theorems 3.7 and 7.17 and Appendix E.2](https://eccc.weizmann.ac.il/report/2017/094/download/) · [Lean Theorem 3.7](MainStatements.lean#L251)

## E56 — Erratum — proof gap

The published `η/[ℓ 1]+O(2^{4ℓ−k})` estimate requires
an error small relative to `η/[ℓ 1]` to get the factor
`1.5` in (5). The standalone hypothesis on `k` in
Lemma 5.7 uses `log(1/δ)`; `η` can be much smaller.

For an exact calculation write `F_{=1}(L)=∑_{x⊆L} f₁(x)`
over lines, with `∑_x f₁(x)=0`. Every diagonal term
of its squared norm is counted in `s=[k−1,ℓ−1]`
spaces and every distinct pair in `t=[k−2,ℓ−2]`
spaces. The sum of the off-diagonal products is
`−∑_x f₁(x)²`. Double counting all incidences gives
`η=[ℓ 1](1−t/s)E[f₁²]`. For `k≥ℓ+3` the
ratio `t/s=(2^{ℓ−1}−1)/(2^{k−1}−1)` is at most
`1/4`, which gives the required relative estimate.
[Claim 5.5 and Lemma 5.7, equation (5)](https://eccc.weizmann.ac.il/report/2017/094/download/) · [Lean exact identity](Level1/Moments.lean#L5168) · [Lean relative estimate](Level1/Moments.lean#L5338)

## E54 — Erratum — proof gap

The multiplicities discussed under
[E66](#e66--erratum--incorrect-expansion) change the
two class bounds in the final chain from `2η²` to
`9η²`. The absorption `9η²≤η⁵/(1024δ⁴)`
is equivalent to `η³≥9216δ⁴`. Lemma 5.6's
`15δ^{4/3}` does not supply this, because
`15³=3375`. Theorem 3.3 uses `30δ^{4/3}`, which
covers the calculation. The obstruction is to this
argument at the stated lemma threshold.
[Lemma 5.6 and the end of §5.2](https://eccc.weizmann.ac.il/report/2017/094/download/) · [Lean lemma with Theorem 3.3's threshold](Level1/Main.lean#L254)

## E65 — Erratum — incorrect expansion

The fourth power of the sum over the nonzero vectors
in `L` contains every ordered quadruple. If `x,y,z`
are independent, `(x,x,y,z)` has three distinct entries
and rank three. The printed three-entry class has rank
two and the two printed rank-three and rank-four
classes have four distinct entries. The missing class
therefore needs its own term. With `x,y,z` indexed as
an ordered independent triple and `x` the repeated
entry, the multiplicity is six: there are twelve
orderings for an unordered singleton pair, and the
indexing counts that pair twice. Under independent
uniform averaging without the rank condition, its
contribution factors as `E[f₁²] E[f₁]²=0`. The
rank-deficient triples have probability `O(2^{-k})`,
so replacing the independent-triple law incurs an
additive error bounded by this probability times the
sup norm of the integrand, up to a constant.
[§5.2, equation (4)](https://eccc.weizmann.ac.il/report/2017/094/download/) · [Lean missing-pattern witness](Level1/Moments.lean#L4464)

## E66 — Erratum — incorrect expansion

For `A₂`, a pair of repeated values has six orderings,
while the ordered pair in the index counts the multiset
twice. For `A₃` the repeated value in the coplanar triple
is fixed by the other two, giving twelve orderings and
two indexings. For `A₆` the triple occurrence can be
ordered in four ways and the index determines which
value is repeated. The factors are consequently
`3,6,4`. The `A₄` indexing counts a four-point set
six times per independent three-subset. Independent
`a,b,c` give four such subsets of `{a,b,c,a+b+c}`
and three of `{a,b,a+b,c}`. The actual expansion
counts each set twenty-four times, so a single
coefficient cannot correct both patterns.
[§5.2, equation (4)](https://eccc.weizmann.ac.il/report/2017/094/download/) · [Lean moment estimate](Level1/Main.lean#L75)

## E55 — Clarification

Claim 2.26 bounds the sup norm of
`g=f_{≈1}−f_{=1}`. Every Fourier character `χ`
has `|χ|=1`, so
`|E[gχ]|≤E[|g|]≤‖g‖_∞` under the uniform
probability measure. This supplies the normalized
`L¹` step in Lemma 5.7.
[Claim 2.26 and §5.3](https://eccc.weizmann.ac.il/report/2017/094/download/)

## E62 — Clarification

The fourth-moment branch gives a point with
`|f_{=1}(x)|≥η²/(91δ²)`. The target after transfer
is `η²/(100δ²)`, leaving margin
`9η²/(9100δ²)`. Claim 2.26 costs at most
`2^{ℓ+2−k}`, bounded by `η²/1024` when
`k≥ℓ+2 log₂(1/η)+12`. Theorem 3.3's dimension
hypothesis supplies this with an absolute constant.
Since the zoom-in density is nonnegative and
`η²/(100δ²)>δ` under `η≥30δ^{4/3}`, the
resulting deviation must be positive.
[Theorem 3.3 and §5.4](https://eccc.weizmann.ac.il/report/2017/094/download/) · [Lean transfer estimate](Level1/Main.lean#L730)

## E63 — Erratum — normalization

Lemma 5.1 relates the two squared norms by
`E[F_{≈r}²]=[ℓ r]E[f_{≈r}²]+o(1)` as `k→∞` with
`ℓ,r` fixed. Claim 6.1 replaces the left side by
`η+o(1)`. To see that the printed denominator
`[ℓ 1]` genuinely differs, fix sufficiently large
`ℓ≥4` and take `r=2`. Use the indicator of
`ℓ`-spaces contained in a codimension-two subspace
`W`. Its density tends to `D=2^{-2ℓ}`, and conditioning
on containing a fixed `i`-space inside `W` gives
limiting density `2^{2i}D`. For a 2-space in `W`,
Definition 2.23 subtracts its three line-conditioned
densities and adds `2D`, giving
`(16−3·4+2)D=6D>0`. Such 2-spaces have limiting
proportion `1/16`, so `E[f_{≈2}²]` and hence
`η` stay bounded below. The printed and corrected
denominators then give a discrepancy bounded away
from zero. At the application `r=1` they coincide.
[Claim 6.2, Lemma 5.1 and Definition 2.23](https://eccc.weizmann.ac.il/report/2017/094/download/#page=35) · [Lean normalization](Level1/Improved.lean#L216)

## E70 — Erratum — omitted case

The moment expansion classifies ordered `2m`-tuples by
`s` independent entries. The matrix expressing the other
`2m−s` entries in their span has rank `r`. At
`s=2m` this matrix is empty and has rank zero. Independent
`2m`-tuples exist for `2m≤ℓ`, but the displayed inner
sum `1≤r≤min(s,2m−s)` is empty for that class.
Including `r=0` restores the class estimate. For
`s<2m`, rank zero forces the dependent entries to be
zero, which gives zero summands by the convention for
the approximate level-one function.
[§6.3, equations (7) and (11)](https://eccc.weizmann.ac.il/report/2017/094/download/#page=35) · [Lean bound admitting rank zero](Level1/Improved.lean#L3432)

## E72 — Erratum — proof arithmetic

Immediately before (11), the source uses `m²≤2^m`.
Its prescription `m=⌈2/ε⌉` allows `m=3` for
`2/3≤ε<1`, where `9>8`. The proof also accumulates
factors from separating the error and counting the
rank classes. The Lean derivation bounds these factors
explicitly and uses the sufficient denominator
`2^{4m²+11m+3}` in place of `2^{4m²+5m+6}`.
[§6.3, equation (11)](https://eccc.weizmann.ac.il/report/2017/094/download/) · [Lean denominator bound](Level1/Improved.lean#L3362)

## E68 — Erratum — reversed inequality in proof

For `0<δ<1`, the function `δ^a` decreases in
`a`. Thus `δ^{2−2/(m+1)}>δ^{2−1/(m+1)}`,
reversing the last printed inequality. Even using the
printed denominator `2^C` with `C=4m²+5m+6`, the
case `r=m` in (11) gives
`η^{m+1}≤2^Cδ^{2m}`. With `η≥δ^{2−ε}`, this
requires `(ε(m+1)−2)log₂(1/δ)≤C`.
Take `ε=1/2`, `m=4`, `log₂(1/δ)=170`.
The printed threshold `40/170<ε²` holds, while the
necessary inequality for `r=m` reads `85≤90`, so
the scalar argument gives no contradiction. The Lean
contradiction uses a strengthened `ε³ log₂(1/δ)`
condition and the revised denominator.
[Proposition 6.7](https://eccc.weizmann.ac.il/report/2017/094/download/) · [Lean scalar argument](Level1/Improved.lean#L1154)

## E69 — Erratum — conclusion/proof mismatch

Let `R` be the maximum zoom deviation in (8), and put
`K=η^{1+ε/4}/δ>0`. Theorem 3.5 asserts a deviation
above `2^{-20/ε²}K`, while the proof ends with
`R≥2^{-80/ε²}K`. The lower bound is strictly smaller
than the claimed threshold. A non-strict lower bound
on `R` also refutes pseudorandomness only at a smaller
threshold. The Lean theorem uses the weaker
`2^{-80/ε²}` scale and retains the strict comparison
from its quantitative argument.
[Theorem 3.5 and end of §6.3](https://eccc.weizmann.ac.il/report/2017/094/download/) · [Lean quantitative statement](MainStatements.lean#L111)

## E67 — Erratum — asymptotic formula

Fix `ℓ=3`. Choose distinct nonzero characters
`χ₁,χ₂` with kernels `W₁,W₂`, and take
`F(L)=1_{L⊆W₁∩W₂}`. In the coefficient against
`χ₁(x)χ₂(y)`, the lower-order terms of Definition
2.23 depend on just `x`, `y`, or `x+y` and have
zero averages by character orthogonality. Restricting
to independent pairs changes these averages by
`O(2^{-k})`. The plane-conditioned density vanishes
unless `x,y∈W₁∩W₂`, where the character product is
one. The limiting probability of that event is
`1/16`, and the conditional density tends to
`2^{-2(ℓ−2)}=1/4`. Thus the actual coefficient tends
to `1/64`.

In the printed expression the intersection zoom-out
has density one. The three hyperplane zoom-outs
have limiting density `1/8` each and the overall
density tends to `1/64`. The printed bracket
therefore tends to `1−3/8+2/64=21/32`. Dividing
the Gaussian binomial formula for `c₂` by `[k ℓ]`
gives limit `(1/64)/(1−3/8)=1/40`. The printed
coefficient tends to `21/1280`, distinct from the
actual `20/1280`. A term `O(2^{ℓ−k})` cannot
account for this gap. Keeping the coefficients
from the exact count avoids the replacement error.
[Lemma 7.4 and Appendix E.1](https://eccc.weizmann.ac.il/report/2017/094/download/) · [Lean exact coefficient estimate](Level2/Main.lean#L11307)

## E64 — Erratum — unsupported error estimate

Lemma 5.1 estimates `‖F_{≈2}‖₂²` from
`[ℓ 2]‖f_{≈2}‖₂²`. To reach the exact weight
`η=‖F_{=2}‖₂²` requires a second comparison.
Theorem 2.25 bounds a **squared** error
`‖F_{=2}−F_{≈2}‖₂²` by `2^{26ℓ⁴−k}`. Taking
a square root gives the `2^{-k/2}` scale used by
Claim 6.1 when comparing squared norms via
`|a²−b²|=|a−b|(a+b)`. This route only supplies the
slower decay.
[Claim 7.10, Lemma 5.1 and Claim 6.1](https://eccc.weizmann.ac.il/report/2017/094/download/) · [Lean norm comparison](Level2/Setup.lean#L3166)

## E74 — Erratum — proof applicability

Corollary 3.4 requires a dimension bound containing
`3 log₂(1/μ(Fₓ))`. The restricted density has only
an upper bound. A restriction containing one vertex
has density `1/[k−1,ℓ−1]`, so the required
logarithmic term can be approximately
`3(ℓ−1)(k−ℓ)`, larger than `k−1`.
When `μ(Fₓ)≤ε^{4/3}` Parseval directly gives
`W^{=1}[Fₓ]≤ε^{4/3}`. Above this cutoff the
logarithm is at most `(4/3)log₂(1/ε)`, allowing
an explicit dimension bound in terms of `ε`.
The norm comparison from Claim 6.1 retains its
error additively in this argument.
[§7.3.4 and Corollary 3.4](https://eccc.weizmann.ac.il/report/2017/094/download/) · [Lean section 7.3.4 estimate](Level2/Main.lean#L2581)

## E73 — Formalization note

The proof invokes the approximation discussed in
[E67](#e67--erratum--asymptotic-formula). Its
`k`-independent coefficient discrepancy multiplies
linear combinations of centered zoom-out densities.
In the pseudorandom regime each such density differs
from the global density by at most `ε`, so this
discrepancy carries an extra factor `ε`. Keeping
the exact coefficients instead gives a bound of
order `ε·2^{-2ℓ}+2^{-k}` on the Fourier coefficient
used by the class estimate.
[§7.3.5 and Claim 7.9(2)](https://eccc.weizmann.ac.il/report/2017/094/download/) · [Lean coefficient bound](Level2/Main.lean#L11869)

## E77 — Formalization note

Claim 7.9(4) fixes the first character and sums over
`2^k` second characters. An error
`O(2^{ℓ−k})` contributes `O(2^{2ℓ−k})` to the
sum of its squares. Replacing that pointwise
envelope by the `k`-independent one of
[E67](#e67--erratum--asymptotic-formula) would only
give an upper estimate of order `2^{k−8ℓ}`.
The row proof keeps the exact coefficients with
error `O(2^{-k})`, so their approximation error
contributes `O(2^{-k})`. The remaining squared
terms are sums of the centered zoom deviations.
[Claim 7.9(4), equation (13) and §7.3.6](https://eccc.weizmann.ac.il/report/2017/094/download/) · [Lean squared row bound](Level2/Main.lean#L11516)

## E75 — Erratum — missing orbit in proof

Take basis `w,x,y,z` and first three planes
`span(w,x)`, `span(w,y)`, `span(w,z)`. An
eligible fourth plane projects injectively to a
plane in the quotient by `w`. Its image cannot be
a coordinate plane, since then some three original
planes would span only dimension three. The
remaining quotient planes have defining binary
normals of weight two or three. There are three
normals of weight two, one of weight three, and four
graph lifts per quotient plane. Permutations of
`x,y,z` and the allowed `w`-shifts preserve this
weight. The paper's representative `span(x,y+z)`
covers the twelve planes with a weight-two normal.
The missing four are represented by `span(x+y,y+z)`.

In the missing case put `a=x+y`, `b=y+z` and
`g_w(v)=f_{≈2}(w,v)`. The inner average over
`y` is `T_w(a,b)=E_y[g_w(y)g_w(y+a)g_w(y+b)]`.
Its Fourier coefficient at `(φ,ψ)` equals
`ĝ_w(φ)ĝ_w(ψ)ĝ_w(φ+ψ)`. Taking one factor in
sup norm and applying Parseval gives
`‖T_w‖₂≤‖ĝ_w‖_∞‖g_w‖₂²`; Cauchy–Schwarz against
`f_{≈2}` and averaging over `w` yield the
corresponding fourth-moment bound.
[§7.4.6 and footnote 10](https://eccc.weizmann.ac.il/report/2017/094/download/) · [Lean missing-orbit estimate](Level2/Main.lean#L5819)

## E76 — Erratum — proof applicability

Consider the four planes
`span(w,x)`, `span(w,y)`, `span(x,z)`,
`span(w+x,y+z)` for the basis above. The first
meets each other plane in a nonzero vector
(`w`, `x`, or `w+x` respectively). Every
pairing involves that plane, which prevents the
two trivial intersections required by Lemma 7.15.
Every triple contains or generates all four basis
vectors, so the free-direction argument also gives
no bound there. Replacing `y` by `y+w` maps this
case to the other surviving plane in the source.

With `g_v(u)=f_{≈2}(v,u)`, the inner average
in the displayed case is
`E_{y,z}[g_w(y)g_x(z)g_{w+x}(y+z)]`. Fourier
expansion gives `∑_φ ĝ_w(φ)ĝ_x(φ)ĝ_{w+x}(φ)`.
The sup bound on the last factor and
Cauchy–Schwarz on the first two give
`‖ĝ‖_∞‖g_w‖₂‖g_x‖₂`. A further
Cauchy–Schwarz against `f_{≈2}(w,x)` gives
`‖ĝ‖_∞‖f_{≈2}‖₂³` for the whole average.
[§7.4.6 and Lemma 7.15](https://eccc.weizmann.ac.il/report/2017/094/download/) · [Lean convolution estimate](Level2/Main.lean#L6052)

## E79 — Erratum — unresolved error absorption in printed proof

Equation (21) has only `2^{40}η²+2^{50}ε^{4/3}η`
on its right side. The norm comparisons used in
the class bounds carry additive errors, including
the `2^{16ℓ⁴−⌊k/2⌋}` term of
[E64](#e64--erratum--unsupported-error-estimate),
which need not even be small at the scale
`k≈27ℓ⁴`. An additive bound in `k` alone cannot
be compared with `η²` uniformly from those estimates.

The Lean equation keeps an error proportional to
`2^{8ℓ+16ℓ⁴−⌊k/2⌋}`. Under
`k≥60ℓ⁴+10 log₂(1/δ)+ℓ` this power of two is
at most `δ^{8/3}` in the theorem's range.
Negating the conclusion gives
`η>2^{17}δε^{1/3}`. With `δ≤ε` this implies
`ε^{4/3}η>δ^{8/3}`. Only then can the error be
absorbed into the `ε^{4/3}η` term.
[Equation (21) and proof of Theorem 7.17](https://eccc.weizmann.ac.il/report/2017/094/download/) · [Lean equation with additive error](Level2/Main.lean#L12870) · [Lean absorption](Level2/Main.lean#L13107)

## E60 — Clarification

Proposition B.2 subtracts the sum over intersection
dimension at least `d+1` from the sum over at least
`d`. The citation to Proposition B.1 for the
second sum is within its stated range for `d<j`.
At `d=j`, no intersection with `L_j` can have
dimension `j+1`, and the corresponding right-side
sum over `d+1≤r≤j` is likewise empty.
[Appendix B.1, Propositions B.1 and B.2](https://eccc.weizmann.ac.il/report/2017/094/download/) · [Lean boundary-inclusive subtraction](Appendix/B.lean#L680)

## E59 — Erratum — proof estimate

The proof bounds the induction sum by
`(m+1)∑_{n=0}^m 2^{-n}`. The geometric factor
`2−2^{-m}` exceeds one for `m≥1`, so skipping
it breaks the next inequality. Before weakening
the exponent, the `n`th term is
`(n+1)2^{n(n−m−1)}`. For `1≤n≤m` one has
`n(m+1−n)≥m`. The sum is therefore at most
`1+2^{-m}m(m+3)/2≤m+1`, using
`(m+3)/2≤2^m` for `m≥1`. The `m=0` sum
is one. This proves the needed bound.
[Appendix B.1, proof of Proposition B.3](https://eccc.weizmann.ac.il/report/2017/094/download/#page=67) · [Lean induction](Appendix/B.lean#L107)

## E61 — Erratum — wrong count in proof

Take `ℓ=3,i=2,j=1,k≥64`, in the stated range
of Claim 2.18. A fixed line lies in three of
the seven planes of a 3-space. The remaining
four meet it only at zero, while for `d=0`
the printed product `[j d][ℓ−j,i−d]` gives
one. In general choose the intersection
`D⊆L_j` and the image in `L/L_j`. In
`L/D` a lift of that image disjoint from
`L_j/D` is the graph of a linear map into
`L_j/D`, once a complement is fixed.
There are `2^{(i−d)(j−d)}` maps, giving the
missing factor. It cancels in the ratio of
corresponding counts in the proof.
[Appendix B, Claim 2.18 and equation (27)](https://eccc.weizmann.ac.il/report/2017/094/download/) · [Lean corrected count](Eigenspaces.lean#L584)
