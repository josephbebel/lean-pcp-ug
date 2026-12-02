# Source notes: Goldreich, Sudan, Locally Testable Codes and PCPs of Almost-Linear Length

Oded Goldreich, Madhu Sudan, *Locally Testable Codes and PCPs of Almost-Linear Length*,
Electronic Colloquium on Computational Complexity, Report TR02-050. We read the version dated
August 5, 2002.

For later versions, see the authors' [May 2013 correction to Definition 5.7](https://www.wisdom.weizmann.ac.il/~oded/p_ltc.html)
on the strong-soundness distance.

[ECCC TR02-050, August 5, 2002](https://eccc.weizmann.ac.il/report/2002/050/download/) · [Harsha–Sudan, TR00-061](https://eccc.weizmann.ac.il/report/2000/061/) · [Arora–Sudan, journal version](https://madhu.seas.harvard.edu/papers/1997/arora-journ.pdf) · [authors' May 2013 revision](https://www.wisdom.weizmann.ac.il/~oded/R4/ltc.pdf)

See the [notes index](../../ERRATA.md) for the classifications. Each entry is scoped to the cited version.

## E28 — Clarification

There are `B=binom(m+d,m)` coefficients of a polynomial of total
degree at most `d`. The message space is `F^B`. In units of the larger
alphabet `Σ=F^(d+1)`, Equation (1) gives the information-length ratio
`B/(d+1)`, which equals `10/4` at `m=2,d=3`. A code with exactly that
many `Σ`-valued input coordinates would be undefined. The
`F`-linear code and the logarithmic ratios used in the parameter
estimates have their stated meanings.

Source location — §3.1 equation (1), §3.2 F-linearity discussion

## E150 — Erratum — asymptotic estimate

For the `d=m^m` schedule, the estimates in §3.2 give
`k≈m^(m²−2m)` and `n=m^(m²+o(m))`. Thus
`log(n/k)=Θ(m log m)`, whereas `√(log k)=Θ(m√(log m))`.
Their ratio grows without bound. The asserted overhead
`exp(O(√(log k)))` therefore does not follow from this schedule.
The larger overhead `exp(O(√(log k) log log k))` suffices for
these estimates and is eventually bounded by `exp((log k)^c)`
for every fixed `c>1/2`, as required by Theorem 2.2. The likewise
approximate expression in the abstract should be read in light of that
theorem.

Source location — §3.2 first parameter setting and abstract

## E29 — Erratum — proof gap

The definition uses parametrizations `ℓ_{a,b}(t)=a+tb` for all
`a,b∈F^m`. Footnote 4 marks a point column when it lies on the
line and counts `|F|` marks per row. With `b=0`, every parameter
lands at `a`, and this point-indexed row has one mark. Counting
incidences `(ℓ,t)` restores `|F|` entries per row. In this
convention the column multiplicity at `x` is the number of those
incidences with `ℓ(t)=x`, and the test compares the answer
polynomial's value at the sampled parameter `t`. The remaining
double count uses uniform coverage in this incidence sense.

Source location — §3.1 all affine parametrizations, §3.2 footnote 4

## E151 — Erratum — typo

The estimate `1−exp(ε |F|^m)` in the first stage is negative.
For a fixed polynomial, the independently sampled point answers
have expected disagreement count at least `(1−d/|F|)ε |F|^m`.
With `|F|≥4d` this mean is at least `3ε |F|^m/4`. A
relative lower-tail Chernoff bound at a deviation of one third
therefore bounds the failure probability by
`exp(−ε |F|^m/24)`, sufficient for the form of the subsequent
union bound over candidate polynomials.

Source location — §3.2 proof of Lemma 3.1, first stage

## E32 — Erratum — false completeness claim for the written test

For a bilinear codeword `v(x,y)=xy`, the printed first-block
test asks for `v(x,y)+v(s,0)=v(x+s,y)`. The left side is
`xy` and the right side is `xy+sy`, so it rejects whenever
`s,y≠0`. In particular `s=y=1` fails over any field.
Every multilinear monomial with at least two blocks contains a
factor from one of the blocks set to zero in that second query.
Using `v(s,y)` in the bilinear example, or fixing the other
blocks at their sampled values in general, tests the intended
linearity with the same number of queries.

Source location — §3.3 inner-code test

## E152 — Erratum — proof estimate

The sketch uses `0.9−0.5` to lower bound the expected distance
of the restricted input from linear tables. Its `0.9` initially
bounds the probability of retaining a nonlinear polynomial
after specialization. For each specialization where nonlinearity
survives, the residual polynomial differs from every linear
table on at least a `1−d'/|F|` fraction by the polynomial
zero bound. The expectation is therefore bounded below by
`0.9·0.9−0.5=0.31`, using the triangle inequality to subtract
expected corruption. This still gives a constant rejection
bound in this branch of the proof.

Source location — §3.3 proof sketch of Lemma 3.2

## E30 — Clarification — sampled coins

The ECCC PDF extraction gives `Ω_S = {r ∈ Ω | q₂(r) ∈ S}`, which agrees
with the subsequent use of the sampled fibres. The local transcription
gives `q₂(r) ∈ Q₁`. The typeset formula remains visually unverified.

Source location — [§4.1, Definition 4.2 in the ECCC report](https://eccc.weizmann.ac.il/report/2002/050/download/#page=14)

## E31 — Erratum — proof step

The proof identifies the mean of `ε_{q₂(r)}` over the coin set
`Ω_S` with the mean of `ε_q` over the draws in the multiset `S`.
Let the two questions `a,b` have one coin each, with scores 0
and 1. At `S=(a,b,b)`, the set of coins gives the mean `1/2`,
and the draws give `2/3`. With coins `(j,r)` such that
`q₂(r)=S(j)`, each repeated question carries its multiplicity.
The underlying uniform verifier has equal fibre sizes, so the
corrected coin average is exactly the average over independent
draw indices used by the concentration argument.

Source location — §4.1 Lemma 4.3 and the sampled-expectation identity

## E33 — Clarification

The ECCC PDF extraction ends the chain at `6ε`, with bad-event
references as annotations. The local transcription differs.
Excluding BE1 and BE2 permits replacing the two coin
distributions at a cost of `ε` each in total variation.
Excluding BE3 and BE4 then bounds each of the two remaining
restricted acceptance contributions by `2ε`. The total is
`(2ε+ε)+(2ε+ε)=6ε`.

Source location — §4.2.3 displayed soundness chain before Claim 4.10, publisher PDF extraction

## E153 — Erratum — proof estimate

The proof prints a lower bound `exp(−ε |S_i|/|Q|)` on being
within the relative error `ε`, then uses the same type of
expression as an upper bound on failure. With indexed sampling
as in E31, the query-frequency estimate averages independent
conditional probabilities in `[0,1]`, each with mean
`1/|Q|`. For `0<ε≤1`, the relative-deviation Chernoff bound
controls failure by `2 exp(−ε² |S_i|/(3|Q|))`. Taking
`|S_i|≥3ε^(−2)|Q| ln(40|Q|)` makes this at most `1/(20|Q|)`
before the union bound. The sample-size constant may depend on
`ε`, so this adjustment fits the lemma's use.

Source location — §4.2.3 proof of Claim 4.10

## E154 — Erratum — notation

The proof first samples `rᵢ′` and sets `q=q(rᵢ)`, then samples
`rᵢ` in the fibre over `q`. At the fibre-selection step the
available coin is `rᵢ′`, so the expression needs `q(rᵢ′)`.
The common conditional distribution of the two samplers on
each fibre makes their total variation distance the distance
between their query marginals. The ECCC PDF extraction uses the
correct uniform query mass `1/|Q|` in that formula.

Source location — §4.2.3 proof of Claim 4.10, ECCC publisher PDF

## E155 — Erratum — proof estimate

Property (4) bounds the restricted mean `μ` by `ε/2`,
while Claim 4.11 writes an equality with `ε`. For independent
sampled scores `X_j∈[0,1]`, convexity gives
`E[2^X_j] ≤ 1+μ ≤ exp(ε/2)`. Consequently,
`Pr[Σ X_j ≥ εN] ≤ exp(−(ln 2−1/2) εN)` by Markov's
inequality. This also bounds the failure at the larger threshold
`2ε` used in the claim. The exponent depends on `ε`, and
an `ε`-dependent sample-size constant allows the union bound
over the `|A|^|Q|` strategies.

Source location — §4.2.1 property (4) and §4.2.3 proof of Claim 4.11

## E156 — Clarification

The ECCC PDF extraction pairs coins subject to
`q(r₁)=q(r₂)`. The local transcription gives the reflexive
condition `q(r₁)=q(r₁)`. Equality of the two query values
ensures that the two checks access the same first-prover entry.
It is also the pairing rule of Stage I.

Source location — §4.2.4 Stage III, compared with Stage I and publisher PDF extraction

## E49 — Erratum — proof gap

Definition 4.4 permits time polynomial in the full input length
`n`. The Arora–Sudan composition theorem instead bounds the
local decision circuit by a polynomial in the answer length
`a(n)`. A lookup example separates the premises. An explicit
input of length `n=2^a` can store the truth table of an
arbitrary function on `a` answer bits, and the verifier can
look up the answer in polynomial time in `n`. Counting
bounded-fan-in circuits shows that some such functions require
superpolynomial size in `a`. The cited implication needs
the additional circuit bound for its actual Stage III predicate,
the conjunction of the two local acceptance checks.

Source location — §4.2 Definition 4.4 and §4.3 Lemma 4.13; Arora–Sudan Definition 5, Lemma 31

## E34 — Erratum — notation

The displayed length bound is `n^(1+O(√(log n) log log n))`.
The proof starts from Corollary 4.7's claimed length
`n^(1+O(log log n/√(log n)))`, which is
`n·exp(O(√(log n) log log n))`. The compositions described
there change the verifier parameters and leave this reduction
length in place. Moving the factor `√(log n) log log n` to
the exponent of `n` loses the estimate needed for
Theorem 2.3. Independently, E47 concerns the field construction
used to justify the claimed leading exponent.

Source location — Theorem 4.15 part 2; its proof invoking Corollary 4.7; Theorem 2.3

## E157 — Erratum — notation

The soundness clause quantifies over `X₁,…,X_p` and `Π`, then
uses `X_(p+1)` in the distance expression. Its final summand
needs the distance of `Π` from the canonical proof
`P(L,x₁,…,x_p)`. The system `L` is also free in this clause
and should be universally quantified, as it is in completeness.

Source location — §5.2 Definition 5.1, augmented soundness display

## E158 — Erratum — typo

Proposition 5.2 states relative distance at most `δ/2`.
For distinct messages the encoding blocks `E(x)` and `E(y)`
differ on at least a `δ` fraction of their positions. If the
encoding and proof lengths are `n<N`, use `⌈N/n⌉` copies of the
encoding so its part has length at least `N`. It then contributes
at least half of the full block length and hence at least `δ/2`
relative distance. The printed `⌊N/n⌋` repetition count may
leave that part shorter than half when `n` does not divide
`N`. Using the ceiling repairs this estimate at the same block
length order. The application needs the lower bound on
distance. Its identification of
`F^ℓ` with words of length `ℓ/ℓ′` over `F^ℓ′` also requires
divisibility. The natural message space is `F^ℓ`, with padding
if fixed-size blocks are needed.

Source location — §5.2 Proposition 5.2 and its proof

## E159 — Erratum — citation typo

The balancing sentence in the proof of Proposition 5.3 cites
Proposition 5.3 itself. The preceding proof, Proposition 5.2,
repeats the encoding and proof parts by suitable positive
integer counts to make their contributions to block length
comparable. That is the balancing step used by the sentence.

Source location — §5.2 proof of Proposition 5.3

## E160 — Erratum — proof notation

The initial rejection premise and the displayed expectation of
`p₂(R₁)` use equality at the threshold
`γ₁γ₂δ₂ ε/6`. The argument applies to every oracle at or below
this threshold. In fact Markov's inequality at `γ₂δ₂/2`
gives the needed exceptional probability at most `γ₁ ε/3`
from an upper bound on the expectation. In the first distance
display `Δ₁(E₁(x_i),Y_i)` counts disagreements among `n₁`
outer symbols, so dividing by `n₁ ℓ′` would shrink the
relative outer-symbol distance by a factor `ℓ′`. The
normalizer is `n₁`. The earlier composition paragraph uses the
same encoding `E₁` for each of the `p` messages.
[E46](#e46--erratum--proof-gap-in-the-2002-version) explains the
separate sampling and proof-comparison requirements.

Source location — §5.2 proof of Lemma 5.4

## E46 — Erratum — proof gap in the 2002 version

The proof bounds a uniform block distance by an average over
the outer verifier's random coins. In the simplest example,
two blocks have decoding distances 0 and 1, and the outer
query always reads the first. The query-weighted distance
is 0, while the uniform mean is `1/2`. The argument needs
control of the query marginals to transfer that estimate.

For the second proof part, the inner-verifier guarantee gives
closeness to a canonical proof for the decoded local view.
The desired canonical proof uses the restriction of one
globally decoded message. Comparing those two proofs costs
at most the probability that the local and global query
views differ, which is a separate term. The two proof parts
also have different lengths and need their respective
length weights when recombining their distances. The
2013 revision requires almost-uniform outer queries and
changes the soundness constant. These are gaps in the
2002 proof's deductions.

Source location — §5.2 Lemma 5.4 proof, compared with May 2013 Theorem 5.16

## E36 — Erratum — false soundness of the 2002 verifier

Take `p=ℓ=1` and the zero constraint matrix over `F₂`. Then
the row-space shift is always zero. Put the same table
`f(0)=1,f(1)=0` in the input and proof oracles. Every check
compares `f(q)` with itself, so rejection probability is 0.
Every Hadamard codeword takes value 0 at 0, so the distance
of this input from the canonical encodings is at least
`1/2`. The claimed augmented soundness bound would then
require at least `γ/4>0` rejection. The example concerns
the verifier in the 2002 proof. The 2013 construction uses
`p+5` queries and includes an explicit proof-oracle
linearity test.

Source location — §5.3 Lemma 5.5, compared with May 2013 Proposition 5.18

## E39 — Erratum — parameter gap

The proof chooses `h=⌈log₂(p²ℓ²)⌉` and needs `p+1` distinct
tags from an interpolation set of size `h`. For
`p=16,ℓ=2`, this gives ten slots for seventeen tags. If
`h` is enlarged to at least `p+1`, the proof's parameters
`w=2(m′+1)h` and `d=2m′h` make `wd=Ω(p²)`, exceeding
any fixed power of `log(pℓ)` for fixed `ℓ` and growing
`p`. Choosing resources after fixing `p` is consistent
with the later application, which takes the prover count
to be constant.

The preceding padding formula uses `x′_i=x_i 0^(h^m−n)`
for every `i`. Its claimed length `h^m` holds when
`|x_i|=n`, but the input blocks have length `ℓ<n`.
They need `h^m−ℓ` trailing zeros. Padding each block
by `h^m−|x_i|` gives the described grid shape.

Source location — §5.3 Lemma 5.6, choice of H and concatenation

## E40 — Erratum — false completeness step

Setting the fourth coefficient of Rule Zero to 1 and the
other three to 0 tests `f(z)²−f(z)=0` on every grid slice,
including unused first-coordinate values. Pick `p=3` and
`ℓ=(2^128+2)/3`. With `n=p²ℓ²` and the ceiling parameter
choices, `h=257`, `m=33`, and `m′=140≤h`. The grid has
`h^m≥n` positions. Use the intended zero padding of the
shorter blocks. Work in a sufficiently large binary field
containing a root `a` of `a³+a+1=0`. The tags are
`0,1,a,a+1` and the grid also contains `a²`. At a position
used by the input blocks, prescribe bits `0,0,1` on the
first three tags. If the auxiliary bit is 0, the interpolant
is `t(t+1)(t+a+1)/(a(a+1))`, and its value at `a²` is
`a²`. If the auxiliary bit is 1, it is
`t(t+1)/(a(a+1))`, and the value is
`1/(a+1)=a²+a`. Either value fails Booleanity.

A repair can interpolate the entire grid, prescribing zero on
unused slices. This raises the first-variable degree bound
to `|H|−1`. Checking that the unused slices are zero also
retains the intended uniqueness of the canonical proof.

Source location — §5.3 Lemma 5.6, Rule Zero and condition (6)

## E41 — Erratum — proof estimate

Condition (2) bounds the degree by `m′+1`. On any `m′+2`
distinct points, Lagrange interpolation gives a polynomial
of degree at most `m′+1` for every collection of values.
Those points therefore cannot reject on degree alone. A
test can use `m′+3` distinct points on the same line. The
separate query at a random point of the batching curve
does not provide another evaluation on that line, and
the later allowance of `O(h)` points accommodates one
more when `h≥m′`.

Source location — §5.3 Lemma 5.6, condition (2) and batching count

## E161 — Erratum — notation, narrow the list

The summation in `R_i` ranges over `j=0,…,h−1` while
referencing an enumeration by `ζ₁,…,ζ_h`. It can use
`ζ_{j+1}` inside the sum. The extension mentioned after
its definition is the polynomial `L̂″`. The batching
paragraph first counts `w` nodes and then describes
its curve through `m` nodes. The earlier encoding and
proof ranges are in `K^ℓ″`, so their padded responses
need that length in the probe description. The ECCC PDF
extraction lists `u_i` only once in the displayed
argument list for `R_i`.

Source location — §5.3 Lemma 5.6, rules Rᵢ, extension and batching paragraphs

## E35 — Erratum — notation

The restatement prints `n=k^O(√(log k) log log k)`. The
proof's final estimate is `k·exp(O((log k)^c))` for
`c>1/2`, as in Theorem 2.1. An estimate of the form
`k·exp(O(√(log k) log log k))` would also imply that
goal, since `√(log k) log log k=o((log k)^c)`.
Placing the same expression in the exponent of `k`
adds a factor `log k` to the logarithm of the overhead.
This is a mismatch between the restatement and the
proof, of the same form as E34.

Source location — §5.4 Theorem 5.7, Theorem 2.1 and final length computation

## E162 — Erratum — indexing error

The block has `q−1` positions and stores
`s_i=Σ_(a=1)^{i+1} c_a x_{i_a}`. For `j>1`, the
printed difference `s_j−s_(j−1)` equals
`c_(j+1)x_{i_(j+1)}` and is undefined for `j=q`.
The first stored sum checks the weighted pair of
queries 1 and 2. For `j≥3` the correct comparison
with `c_j x_{i_j}` uses `s_(j−1)−s_(j−2)`.

Source location — §5.5 Proposition 5.9 proof, consistency test

## E45 — Erratum — proof gap

Three parts of the Harsha–Sudan transfer need justification.
First, a uniform tape of `M` positions can select `t`
constraints exactly uniformly only if `t` divides `M`.
For the map `u↦u mod t`, preimage sizes are either
`⌊M/t⌋` or `⌈M/t⌉`. This gives additive error at most
`t/M` for any event in the constraint index. Second,
different selection pairs (constraint, anchor) can give
the same curve. Exact uniformity on the pair space gives
an exact marginal on that tagged question space.
Uniformity on the untagged curves would also require
equal fibre sizes. The affine anchor change of variables
needs separate handling at the exceptional zero denominator.

Third, the cited Claim 12 estimate begins
`δ+4ε/δ`, where `ε` is the gap argument transferred to
the verifier. This expression is at least `4√ε` for
positive `δ` and is minimized at `δ=2√ε`.
The cited bound alone cannot yield `O(ε)` with the
same gap argument. Keeping the exact terms or starting
with a stronger input gap addresses this deduction.

Source location — Appendix A Lemmas A.2–A.3; Harsha–Sudan §3.4 verifier and Claim 12

## E44 — Erratum — proof gap in the 2002 version

The 2002 statement bounds auxiliary answer length by
`poly(b(n)) log q(n)`. In the prescribed construction,
a degree-`d` assignment polynomial is evaluated on a
three-variable parameter map of degree at most `r`.
Substitution therefore gives a polynomial of degree at
most `dr`. The explicit coefficient representation
uses `binom(dr+3,3)` field symbols, of `log₂ q` bits
each for a binary field. The premise `d≤b(n)` leaves
`r` uncontrolled relative to `b(n)`. The 2013
revision puts both parameters into the bound. The
calculation concerns the coefficient representation.

Source location — Appendix A Lemma A.3, Harsha–Sudan §3.4, and May 2013 Lemma A.4

## E47 — Erratum — proof parameter obstruction

The route uses a routing field `H` with `|H|^m≥Cn` and
embeds it in the testing field `F`. The low-degree-test
headroom requires `|F|>(d+5)(m+2)|H|`, so the extension is
proper. For finite fields `|F|=|H|^[F:H]` and the
extension degree is an integer. Hence
`|F|^m≥|H|^(2m)≥(Cn)²`. The first prover's question
set in this construction is `F^m`. The claimed
`n^(1+O(1/m))` size therefore fails for this field schedule
as `m` grows. This is an obstruction to the route specified
by the corollary, which leaves other constructions open.

Source location — Appendix A Corollary A.4 and Harsha–Sudan Appendix A, field-based extension of routing polynomials
