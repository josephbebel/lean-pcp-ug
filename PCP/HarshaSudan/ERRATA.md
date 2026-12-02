# Source notes on Small PCPs with Low Query Complexity

Prahladh Harsha and Madhu Sudan, *Small PCPs with Low Query Complexity*,
ECCC TR00-061 (2000). The locations below refer to that report. The final
three entries concern the authors' source for Lemma 5, Arora and Sudan's
*Improved Low-Degree Testing and its Applications*, manuscript dated
August 1, 2001. These are mathematical notes on the two papers.

[ECCC TR00-061](https://eccc.weizmann.ac.il/report/2000/061/download/) ·
[Arora–Sudan, manuscript](https://people.csail.mit.edu/madhu/papers/1997/arora-journ.pdf) ·
[Notes index](../../ERRATA.md)

## E163 — Erratum — randomness accounting

Theorem 2 and Lemma 4 claim `(3+ε) log₂ n` random bits. The
verifier of §3.4 draws three independent vectors in `F^m`, costing
`3m log₂ q` bits before any other choices, where `q=|F|`.
The routing grid of Lemma 8 needs `h^(m−c)≥n` for its field
size `h`, so `m log₂ h≥log₂ n`. Lemma 26 evaluates the embedding,
linear maps and field polynomials over a field extending this routing
field. Its size condition `q≥cmh` forces a proper extension
when `cm>1`, as in the construction's routing regime. Thus
`q=h^k` for an integer `k≥2`, and
`3m log₂ q≥6 log₂ n`. Increasing the routing capacity or changing the
rounding of the dimensions leaves the lower bound in place.

This concerns these three independent draws and this field tower. The
stated upper bound for SAT requires a different construction to bypass
that obstruction.

Source location — Theorem 2, Lemmas 4, 8 and 26, and the verifier in §3.4

## E164 — Clarification — decision circuit size

Definition 3 bounds a decision circuit by `a(n)` and separately
bounds each of `p` answers by `a(n)` bits. In a fan-in-two model, an
output whose gate cone contains `s` gates depends on at most `s+1`
different input bits: the cone is connected, and there are at most
`2s` incoming wires to its gates. So an exact gate bound of `a(n)`
can exclude predicates depending on all the answer bits. The definition
can still be used with that stricter convention. The composition argument
only needs `log |C|=O(log a)`, which follows from the
polynomial-in-answer-length convention of Arora–Sudan Definition 5.

Source location — §2.1 Definition 3 and §4, compared with Arora–Sudan Definition 5

## E165 — Erratum — tuple and soundness notation

Lemma 4 states a three-prover MIP with soundness `μ`. The proof's last
line uses a two-parameter resource tuple and writes `1/2+μ`.
The preceding estimate is `δ+4ε/δ+μ/3≤μ`, so the resource tuple
should begin with 3 and the soundness should be `μ` as in the lemma.
The PCP result later uses a different soundness parameter.

Source location — §3.4, last line of the proof of Lemma 4

## E166 — Erratum — soundness constant in the cited proof

Lemma 5 copies a soundness bound `e^(1/(2p+2))` without the
multiplicative constant introduced by the proof. With the factor
in [E213](#e213--erratum--missing-factor-and-side-condition-in-arorasudan), the
Arora–Sudan case estimates give
`ρ + (4/ρ)(kd/(|F|−k) + ρ² + e₂ + e(2/ρ²)^p)`.
Even dropping all but the first and last terms leaves
`ρ + 2^(p+2)e·ρ^(−2p−1)`. This is minimized at
`ρ=((2p+1)2^(p+2)e)^(1/(2p+2))`, where its value is
strictly greater than `e^(1/(2p+2))` for `e>0`.

Taking `ρ=e^(1/(2p+2))` and bounding each of
`kd/(|F|−k)` and `e₂` by `ρ²` gives the coefficient
`13+4·2^p`. This suffices for the later use with fixed prover
counts and arbitrarily small starting soundness. The calculation
shows the limitation of the cited bound.

Source location — §2.1 Lemma 5 and Arora–Sudan Appendix B.2, Lemma 31

## E167 — Erratum — parameter composition

Lemma 8 uses dimension `m` and routing capacity `h^(m−c)≥n`. Lemma
29 adds a coordinate for the polynomial index and needs
`b≥2cmh`. Composing the two gives dimension `m+1` and requires
room for `(b/(2cm))^(m−c)≥n`. Lemma 10 instead quotes dimension
`m` and capacity `(b/m)^(m−c₁)≥n`. A fixed change in the exponent
cannot replace the base rescaling: set `b/m=m`, and the omitted
factor `(2c)^(m−c)` grows faster than `m^(c₁−c)` for `2c>1`.
The dimension shift and the stronger finite capacity condition
give the parameters of the actual composition.

Source location — §3.2 Lemma 10, Lemma 8, and Appendix B.2 Lemma 29

## E168 — Erratum — exponent notation

Let `q=q(n)` and `m=m(n)`. Lemma 10 writes
`q^m=O(n^(1+o(n)))`. The intended small correction to the
exponent is `o(1)`, as in Lemma 8 and Lemma 26. The weaker
literal bound by itself does not express the asserted
almost-linear size.

Source location — §3.2, Lemma 10

## E169 — Clarification — the base-point sampling law

Section 3.3 assigns one polynomial to each geometric plane, in
fixed canonical coordinates. Section 3.4 draws `a,b,c∈F^m` and
tests the plane polynomial at the base point `a`. Conditional on
`b,c` being independent, the induced pair `(a,P)`, with
`P=a+span(b,c)`, is uniform over incident point–plane pairs.
For each fixed `(a,P)`, the choices of `b,c` are exactly the
ordered bases of the direction space of `P`. Every pair has
`(q²−1)(q²−q)` such preimages. Thus the event in Claim 12 that
only tests `f(a)` and the plane polynomial can use the
point–plane theorem after excluding or charging the degenerate
samples in E170. That event does not depend on the constraint
selected using `b,c`.

Source location — §§3.3–3.4 and Claim 12, Event 1

## E170 — Erratum — handling degenerate samples

The plane oracle is indexed by geometric planes, while the sampling
instructions include all `b,c∈F^m`. A pair with `b=0` or with
`c∈span(b)` does not span a two-dimensional direction space.
Its probability is `q^(−m)+(1−q^(−m))q^(1−m)`, since
`span(b)` has exactly `q` points when `b≠0`. These coins
need a separate convention, with the corresponding soundness
charge or an analysis of the conditioned law. The number of
parametrizations and the number of distinct plane questions
also differ because each geometric plane has many parametrizations.

Source location — §§3.3–3.4, plane oracle and sampling instructions

## E171 — Erratum — grid size and rounding

The construction requests `|S|=k^(1/r)` and an enumeration of
`S^r` by `k` points. If `k` is not a perfect `r`-th power,
the first equality does not specify an integer size. For
`r≥1` use `|S|=⌈k^(1/r)⌉` and inject the `k` required
constraint positions into the grid, provided the field contains
that many elements. The sampling step also needs the complement
of `S` to be nonempty.

Source location — §3.4, notation preceding the verifier

## E172 — Clarification — the grid construction uses positive dimension

The choice `|S|=k^(1/r)` in §3.4 already uses `r>0`.
The restriction matters when implementing the construction.
At `r=0` the expression
`Z_S(y)=∏_(i=1)^r ∏_(u∈S)(y_i−u)` is the constant 1 by the
empty product rule. It does not vanish even on the sole point
of the zero-dimensional grid. The random shift of the variety
would then move that point's prescribed value.

Source location — §3.4, definition of `Z_S` and the canonical variety

## E173 — Erratum — uniform constraint selection

The verifier uses `b,c∈F^m` as the only randomness for a claimed
uniform choice among `t` constraints. A deterministic function on
`q^(2m)` equally likely seeds can have uniform output on `t`
indices only if `t` divides `q^(2m)`, since each index needs a
whole preimage of size `q^(2m)/t`. The printed bound
`t≤q^(2m)` does not imply divisibility. The stated SAT specialization
`t=q^m` permits an equal-fibre selector, for example by using
one of the two vectors. The extra coordinate in E167 still
permits an equal-fibre selector at the corrected power of `q`.

Source location — §3.4, step 2 of the verifier and the preceding bound on `t`

## E174 — Erratum — list-size estimate

Write `ρ=δ/2` for the agreement threshold. Distinct degree-`d`
polynomials can agree on at most a `d/q` fraction. Choose
`A=⌈ρ q^m⌉` agreement points for each candidate. If there are
`L>0` candidates, Cauchy–Schwarz on the incidence counts gives
`(LA)²/q^m ≤ LA + L(L−1)d q^(m−1)`. In particular, if
`ρ²≥4d/q`, then
`L ≤ A/(A²/q^m−d q^(m−1)) ≤ 4/(3ρ) ≤ 2/ρ`.
The printed `δ≥2√(d/q)` only gives `ρ²≥d/q`, where
the corresponding denominator bound can be zero. In fact
this threshold alone does not bound the list by `4/δ`.
Let `q=t²` for a prime power `t≥3`, take `d=1`,
`δ=2/t`, and set `f(x)=x₁^t` over `F_q`.
There are `t+1` slopes of the form `a=u^(t−1)` for
`u≠0`, since the kernel of this multiplicative power map
has order `t−1`. For each such slope, the `F_t`-linear
map `v↦v^t−av` has kernel `uF_t` of size `t`.
It has `t` output values `b`, and each associated
affine polynomial `a x₁+b` agrees with `f` on fraction
`1/t=δ/2` of the domain. The list has at least
`t(t+1)>2t=4/δ` elements. This concerns the isolated
list-size inference. The stronger inequality
`δ≥4√(d/q)` suffices for the bound and can be used in
the proof along with its other field-size conditions.

Source location — §3.4, Claim 12 and its opening list-size estimate

## E175 — Erratum — degree premise of Event 3

For each fixed queried variety `V`, Event 3 applies a polynomial
root bound to the nonzero difference `P_i∘V−h` between a
candidate's restriction and the prover's answer. The honest
restriction has degree at most `dr|S|`. Obtaining the same bound
on the difference requires the declared answer format to give
`deg h≤dr|S|` for arbitrary answers, or a separate degree
check. The polynomial coefficient budget in §3.4 is consistent
with that restriction.

Source location — §3.4, Claim 12, Event 3 and the answer-size estimate

## E176 — Clarification — change of variables in Event 3

Fix the constraint and `z∈(F∖S)^r`. Each factor in `Z_S(z)`
is nonzero, so `a=V⁰(z)+α Z_S(z)` is a bijection from
`α∈F^m` to `a∈F^m`, with inverse
`α=(a−V⁰(z))/Z_S(z)`. This changes variables in the uniform
law of `(a,z)` to give the uniform product law of `(α,z)`.
Fixing `α` fixes the variety and its oracle answer while
leaving `z` uniform, as needed to apply the root bound.

Source location — §3.4, Claim 12, reinterpreted randomness in Event 3

## E177 — Erratum — parenthesis notation

The two conditions in the proof omit the closing parenthesis
after the first input to `P_i`. The test expression applies
`A_j` to the `k` values `P_i(x₁^(j)),…,P_i(x_k^(j))`
and checks whether that result is nonzero.

Source location — §3.4, Claim 12, the two displayed conditions

## E178 — Erratum — projected Fourier index

In Equation (4) a character indexed by `β` contributes
`∏_(x∈β) f_i(π_i(x))`. Since the factors take values in
`{−1,1}`, each `π_i` fibre contributes only its parity.
For example, projecting
`β={(0,0),(0,1),(1,0)}` to the first coordinate produces
ordinary image `{0,1}` but parity image `{1}`. A signed
table's Fourier coefficient at `{0,1}` does not stand for
its coefficient at `{1}`. Folding can even make the former
zero and the latter nonzero: the function on two sign
coordinates returning the second coordinate is folded and
has precisely the singleton Fourier support `{1}`.
In the singleton case the two projection conventions agree.

Source location — §4, Claim 13, displayed acceptance bound (4)

## E179 — Erratum — strictness in the acceptance bound

Appendix D bounds the expression in (4) by `1/2+δ/2`.
The estimate derived there reaches this bound when all Fourier
weight is in the singleton part `η₁=1`. Its displayed
upper bound is then `1/4+(2δ+2⁴/16)/4=1/2+δ/2`.
At `δ=2ε` this gives a non-strict bound `1/2+ε`,
which is compatible with the hypothesis that acceptance is
at least that large. On the negation of the intended
conclusion, for every satisfying tuple at least one player
has a singleton coefficient with absolute value below `2ε`.
Take the maximum, over satisfying tuples, of the minimum
absolute coefficient among the players of that tuple.
This maximum is below `2ε` by finiteness. Use any positive
`δ′` strictly between the maximum and `2ε` to obtain the
required strict contradiction. When the satisfying set is
empty, the corresponding folded sign table is impossible
because its sole input is equal to its own negation.

Source location — §4, end of Claim 13 and Appendix D

## E180 — Erratum — range of the coloring predicate

Definition 16 gives the penalty function `φ` a positive-integer
codomain and requires its value to be zero at every valid
configuration. This condition cannot hold if positive integers
exclude zero. The intended codomain is the nonnegative integers,
with zero indicating validity.

Source location — Appendix A.1, Definition 16

## E181 — Clarification — field generators and multiplicative order

A generator of `F_(2^n)` as a field over `F₂` supplies the
polynomial basis `1,α,…,α^(n−1)`. This is the property used by
Claim 19. A primitive element has this property and also has
multiplicative order `2^n−1`. Proposition 21 needs the latter
type of order bound for its layer tags, as in E185. A field
generator need not be primitive.

Source location — Appendix A.2, Definition 18, footnote 1, Claim 19 and Proposition 21

## E182 — Erratum — wording in Definition 18

The description of the finite-field graph duplicates the noun for a
vertex and later misspells it. The formula specifies a vertex `γ` of
the graph by its value in `GF(2^n)` and gives its two neighbours as
`αγ` and `αγ+1`.

Source location — Appendix A.2, Definition 18

## E183 — Erratum — indices in the basis expansion

In Claim 19, the coefficient expression depends on the bit vector
`(b₁,…,b_n)`. Its sum pairs `c_i` with `b_(n−i)`,
as the subsequent formula does. Repeating `b_(n−1)` for all
`i` changes this linear functional. The triangular basis map is
`φ(b)=Σ_(j=1)^n α^(n−j)(b_j+Σ_(i=1)^(j−1) c_i b_(j−i))`.
When expanding `p(α)=0`, the terms in the descended powers of
`α` must also remain in order, including the `α^(n−2)` term
between the powers `n−1` and `n−3` when those indices exist.

Source location — Appendix A.2, proof of Claim 19, displayed definition and expansion of `φ`

## E184 — Clarification — unordered neighbours

Claim 19 only identifies the two neighbours up to their order.
This distinction is necessary. The cyclic bit rotation has a
nonzero fixed vector, the all-one bit string. Multiplication by
`α` has none when the degree of `α` is at least two, since then
`α≠1`. Thus a linear isomorphism cannot send the bit rotation to
multiplication by `α` as a labelled map. In the basis formula the
two candidate images differ by the field element 1, so a
discrepancy by a bit can swap the labels and still give the same
unordered neighbour pair. E194 concerns the later use of labels.

Source location — Appendix A.2, proof of Claim 19, final neighbour check

## E185 — Erratum — distinct layer tags

Proposition 21 uses the tags `1,α,…,α^(5n)` in a field of
size `2^(n/m)`. A primitive element has order
`2^(n/m)−1`. The tags are distinct exactly when
`5n<2^(n/m)−1`. For instance, when `m=n/2` the order is 3.
The stated vertex count of the embedding uses distinct tags
and needs the order bound. The intended parameter choices
must ensure it.

Source location — Appendix A.2, Proposition 21

## E186 — Erratum — missing reduction argument

The proof of Lemma 8 invokes a reduction from `AP′` to `AP`.
Definition 22 passes the raw field element `ρ(x)` to the
last argument of its constraint polynomial. In Definition 7
the corresponding argument is an assignment value at a
queried position. Duplicating an assignment along a new
coordinate and querying at `(ρ(x),0,…,0)` returns an assignment
value at that position. It does not force the answer to equal
the field element `ρ(x)`. The definitions alone therefore
do not give the claimed reduction. A direct polynomial-rule
construction can carry the raw value as part of the known
coefficients, which is distinct from supplying a reduction
to Definition 7.

Source location — Appendix A.3, first paragraph, compared with Definitions 7 and 22

## E187 — Erratum — field embedding premise

The size inequality `h^(m−2)≥n` does not ensure that a chosen
field of size `h` contains the binary field used for the
routing coordinates. For example, take `h=5` and
`m=⌈log₅ n⌉+2`. This meets the capacity and almost-linear
size conditions, yet the characteristic of `GF(5)` prevents
it from containing any characteristic-two subfield.
Even when `h=2^e`,
embedding `GF(2^u)` requires `u∣e` by the tower formula
for extension degrees. This arithmetic needs to be part
of the field schedule.

Source location — Appendix A.3, Proposition 23, choice of the field `H`

## E188 — Erratum — graph-size notation

The SAT input length is `n`. Proposition 17 gives a graph
with a bit dimension `n′` and `2^n′` bit strings per layer.
The field construction divides the graph bit dimension
into its `m′` blocks, so the field degree and the last layer
tag use `n′/m′` and `5n′`, respectively. The proof writes
`n` in those uses after introducing the two sizes.

Source location — Appendix A.3, Proposition 23, field degree and layer tags

## E189 — Erratum — affine maps in a linear-map format

In the displayed maps `ρ₃,ρ₄,ρ₅`, a nonzero constant is
added independently of the input. These maps send zero to
a nonzero vector, although Definition 22 calls for linear
maps. An affine map `Ax+b` can be obtained on the
`z=1` slice of the linear map `(x,z)↦Ax+bz`.
Using this method also requires specifying the slices
on which the corresponding constraints apply.

Source location — Appendix A.3, Proposition 23, displayed maps; Definition 22

## E190 — Erratum — name of the tag map

The raw tag map of Definition 22 is named `ρ`. The named
map `ρ₆` in the later paragraph belongs to the different
argument convention of Definition 7. The Proposition 23
construction uses the raw tag map.

Source location — Appendix A.3, Proposition 23, tag-map paragraph

## E191 — Erratum — zero-set encoding of natural-valued penalties

The coloring predicate takes values in the natural numbers,
while its polynomial replacement takes values in a field
of characteristic two. Using the field cast would send the
positive penalty `2` to zero, accepting a configuration
whose penalty is nonzero. It is enough to assign 0 to
zero-penalty configurations and 1 to positive-penalty
configurations. Interpolating this table on the finite
product of the encoded color sets gives the intended zero
test.

Source location — Appendix A.3, Proposition 23, definition of `φ₁`

## E192 — Clarification — degree accounting for the color tests

Proposition 23 only calls for a constant degree depending
on the sizes of the two color sets. A concrete bound
`4(|C₁|+|C₂|)+1` covers interpolation of the color table,
the membership tests, and the equality test `φ₂=X₀−X₁`.
The final test has degree one even in an empty-color
extension of this construction.

Source location — Appendix A.3, Proposition 23, degree bound for the `φ_i`

## E193 — Erratum — field tags and interpolation

Proposition 23 uses four integer tags for its cases.
In characteristic two, the casts of `1,2,3,4`
are `1,0,1,0`, so different cases are assigned the
same field element. Four distinct field elements
restore the case split. For fixed values of the other
arguments, Lagrange interpolation in the tag variable
gives a degree-at-most-three polynomial with the four
prescribed values. Its off-tag values are then
determined. In particular they vanish whenever all
four prescribed values vanish, by linearity of this
interpolation formula. The proof also needs that
assignments meet the constraints at the off-tag
points actually tested. For the color-membership branches,
the intended exact zero sets follow by using
`∏_(c∈C₂)(b−c)` and `∏_(c∈C₁)(a−c)`. The displayed
conditions specify vanishing on the color sets alone.

Source location — Appendix A.3, Proposition 23, definition of `ψ`

## E194 — Erratum — scope and edge labels of the coloring reduction

Definition 22 tests its constraints on the whole field
grid. The embedded graph in Proposition 21 only occupies
the layers tagged by `1,α,…,α^(5n′)`. The displayed
color-membership tests still require colors off that image.
One repair would guard the color-membership tests on the
embedded layers and guard the outgoing-edge predicate on
`C′={1,α,…,α^(5n′−1)}`, which excludes the last extended
layer. The first-to-last layer equality is a separate check.
An alternative needs a valid extension to the rest of the
grid and a justification of the checks on the final layer.
The proof supplies neither construction.

The reduction also assigns fixed left and right roles to
the outgoing neighbours, but Claim 19 identifies the two
neighbours as an unordered set (E184). An asymmetric
color predicate can change its value when those two
arguments are swapped. A proof using the unordered
embedding needs a symmetric color predicate or an
explicit encoding of the swap. These are proof
obligations for the displayed reduction.

Source location — Appendix A.3, Proposition 23, compared with Definition 22 and Claims 19–21

## E195 — Erratum — numbering of polynomial rules

Definition 25 and Proposition 27 write `R^{p_(i−1)}`
without the rule subscript. The `i`-th iteration is
`p_i=R_i^{p_(i−1)}`, so the input to `R_(i+1)` is
`p_i`. In the specialization to `m+1` rules, the chain
names `m+2` polynomials `p₀,…,p_(m+1)` because the
initial polynomial precedes the first rule. The closing
condition is on the last polynomial.

Source location — Appendix B.1, Definition 25, the rule displays and Proposition 27

## E196 — Erratum — assignment field mismatch

Definition 7 requires an assignment valued in the
routing field `H`. The polynomial-rule construction can
instead yield an assignment valued in the extension
field `F`. For a counterexample, set `H=F₂`,
`F=F_(2^(3k))` for any sufficiently large `k`, and
`m=1`. Take the zero `T`, identity query maps,
and constraint polynomial `ψ(y₀,…,y₆)=y₁³+y₁+1`.
The only possible input values in `H` are 0 and 1,
and both give 1. The cubic has no root in `F₂`,
so it is irreducible and has a root `α∈F₈⊆F`.
The constant polynomial `p₀=α` then produces zero
at the first rule, and the remaining linear amplification
rules preserve zero. It meets the polynomial degree bound
and accepts the polynomial-rule instance. Increasing
`k` allows any sufficiently large field threshold for
these fixed input parameters. A reverse implication needs a
descent condition or an extension-valued target problem.

Source location — Appendix B.1, Lemma 26, compared with Definition 7

## E197 — Clarification — nonzero polynomial versus nonzero function

The amplification step combines values in a polynomial
whose coefficients include a nonzero entry, hence gives a
nonzero formal polynomial. This alone does not prove it is a
nonzero function on a finite field. The degree of the
amplification polynomial is bounded by `|H|`. In the
proper-field regime `|H|<|F|`, a root count rules out
vanishing everywhere. The required size margin is already
available in the intended schedule.

Source location — Appendix B.1, Lemma 26, amplification step

## E198 — Erratum — degree and soundness margins

Replacing a variable by a field constant and multiplying
each term by a power of the new variable can increase total
degree by up to `h`, where `h=|H|`. Indeed a term independent
of the variable being substituted retains its entire old
degree and can gain a new factor of degree up to `h`.
Starting with degree `c₀mh` after the first rule gives an
upper bound `c₀mh+jh` after `j` amplifications. A fixed
constant of at least `c₀+1` covers this completeness bound.

The reverse argument needs a bound on the difference between
a supplied polynomial and the rule applied to the preceding
one. For a uniform degree cap `D≥deg T̂` on the polynomial
provers, an upper bound is `max(c₀D,D+h)` when the first
rule substitutes polynomials into a degree-at-most-`c₀`
constraint. Without `D≥deg T̂`, replace the first term by
`c₀ max(D,deg T̂)`. Agreement strictly above this degree divided
by `q` then gives polynomial equality by the root bound.
In Proposition 30 the bundled polynomial's degree cap only
bounds each slice by the full bundled cap. The printed
appeal to Proposition 27 does not supply the sharper slice
bound it invokes. Increasing the field margin and separately
handling the assignment field issue of E196 addresses these
deductions.

Source location — Appendix B.1 Proposition 27 and Appendix B.2 Proposition 30

## E199 — Erratum — weak root bound and grid domain

Lemma 28 gives a strict upper bound `d/|F|` for agreement
of distinct degree-at-most-`d` polynomials. For
`d=1`, the polynomials `X` and 0 agree on exactly a
`1/|F|` fraction. The correct bound is non-strict.
The same polynomial root argument on a nonempty product
grid `S′^r` gives the bound `d/|S′|`, using induction
on the number of variables and the one-variable root
count. Claim 12 needs this form with `S′=F∖S`.

Source location — Appendix B.1 Lemma 28 and §3.4, Claim 12, Event 3

## E200 — Erratum — selector set name

The set containing the `m+2` tags `f₀,…,f_(m+1)`
is written with an undefined subscript `l`.
The following Lagrange conditions use the same
set under the name `F_(m+1)`.

Source location — Appendix B.2, proof of Lemma 29

## E201 — Erratum — bundled degree bound

The bundle `p(v,x)=Σ_(i=0)^(m+1) δ_i(v)p_i(x)`
has `m+2` selector nodes. Each Lagrange selector has
degree `m+1`. If the slices have degree at most
`cmh`, the product expansion guarantees
`deg p≤cmh+(m+1)`. A family with one slice a monomial
of degree `cmh` and all other slices zero attains that
bound. The displayed estimate `cmh+m` needs an
additional cancellation among the specialized slices.
The field schedule can budget for the larger bound.

Source location — Appendix B.2, proof of Lemma 29, interpolation formula

## E202 — Erratum — circuit-size estimate

The proof equates the circuit size of each local constraint
with the order of its probe count. A gate-count analysis
must also combine `m+2` field equalities into one zero
test and realize the polynomial `ψ̂` as a circuit.
For discrepancies `e_i`, the polynomial
`1−∏_i(1−e_i^(q−1))` is zero precisely when all
`e_i=0`, by the multiplicative group order of `F`.
Repeated squaring computes this check in
`O((m+2)log q)` gates, in addition to computing the
discrepancies. A compiled-size bound for `ψ̂`
and the other polynomial evaluations must also be
included. This identifies the omitted terms for this
implementation.

Source location — Appendix B.2, proof of Lemma 29, construction of `C_x`

## E203 — Clarification — size constant and strict threshold

The inequality `2cmh≥(c+1)mh` in Proposition 30
uses `c≥1`. A constant constraint polynomial can be
handled separately, or the global bound can be enlarged
to have `c>1`. Strict slack in the final comparison
also supplies the strict inequality that Proposition 27
uses to turn agreement into polynomial equality.

Source location — Appendix B.2, proof of Proposition 30

## E204 — Erratum — uniform agreement bound in the random-extension proof

In Lemma 32, set `γ=δ^c₂/c₃` and let `S` be the points where
the function `f` disagrees with all polynomials on the list.
The proof preserves `f` on `S` and chooses fresh uniform values
elsewhere. Acceptance on `S` is preserved. To apply Theorem 31
and transfer its agreement back to `S`, the proof needs every
degree-at-most-`d` polynomial to agree with the extension on
fewer than a `γ/2` fraction of all points outside `S`, measured
with denominator `q^m`. The printed argument appeals to
agreement being approximately `1/q`. An expectation for
one fixed polynomial does not give the required simultaneous
bound. For example, take `d=0`, `f≡0` and `δ` small enough
that `γ/2≤1/q`. The constant zero is on the list, so
`S=∅`. Every extension agrees with some constant on at
least a `1/q` fraction, and the printed field bound
`q≥c₀d(m/δ)^c₁` is vacuous at `d=0`. This example tests
the simultaneous extension assertion in isolation.

One sufficient budget is `γq≥4` and
`q^B exp(−((log 2)/2−1/4)γq^m)<1`, where
`B=binom(m+d,d)` and `log` is natural. For each fixed polynomial
its outside agreement count `X` satisfies
`E[2^X]=(1+1/q)^(q^m−|S|)≤exp(q^m/q)`.
Markov's inequality at `γq^m/2` and a union bound over at
most `q^B` polynomials then give an extension satisfying the
needed condition. The polynomial from Theorem 31 agrees with
this extension on at least `γq^m` points, so more than
`γq^m/2` agreements lie in `S`. This repairs the proof under
the budget conditions.

Source location — Appendix C, proof of Lemma 32

## E205 — Erratum — exponent in the agreement threshold

The transferred number of agreements is printed with the
factor `δ^c/(2c₃)`. Lemma 32 defines the threshold as
`δ^c₂/(2c₃)`. Theorem 31 supplies `δ^c₂/c₃`, of which
half is the expression needed in this step.

Source location — Appendix C, proof of Lemma 32, agreement on `S`

## E206 — Clarification — point–plane incidence averages

The two expected success probabilities in Appendix C agree
in the geometric model of §3.3. Each plane contains `q²`
points and each point lies on the same number of planes.
Consequently sampling a uniform point and a uniform incident
plane gives the same uniform distribution on incident pairs
as sampling a uniform plane and a uniform point on it. Both
expectations average the same acceptance indicator. See
[E169](#e169--clarification--the-base-point-sampling-law)
for how the full-rank part of the §3.4 sampler induces this
distribution.

Source location — Appendix C, between Lemma 32 and Lemma 33

## E207 — Erratum — missing argument in an expectation

The first line of the proof of Lemma 33 leaves the argument
of the averaged success probability blank. The expectation
is over planes and its integrand is the success probability
of the sampled plane `℘`, as defined immediately above.

Source location — Appendix C, proof of Lemma 33, first line

## E208 — Erratum — probability estimates in Lemma 33

For case (i), the printed field-size bound has denominator
`δ^(c₂+1)` and is claimed to imply `q>40ld/(3δ)`.
The stated estimate is `l≤4c₃(20/δ²)^c₂`. Substitution in
`40ld/(3δ)` yields
`2^(2c₂+5)5^(c₂+1)c₃d/(3δ^(2c₂+1))`, giving the
denominator required by this argument.

For case (ii), let `ρ_i` be the agreement fraction of
`P_i` with `f` on all of `F^m`, and `γ_i` the
fraction on a uniform plane. The variance bound follows
by choosing a uniform affine parametrization of the plane.
For each pair of distinct parameter points, their two
images are a uniform ordered pair of distinct ambient
points by affine invariance. Their agreement indicators
therefore have covariance `−ρ_i(1−ρ_i)/(q^m−1)≤0`.
It follows that `E[γ_i]=ρ_i` and
`Var(γ_i)≤ρ_i(1−ρ_i)/q²≤ρ_i/q²`. If all
`ρ_i<3δ/4`, even `γ_i≥7δ/8` implies
`γ_i−ρ_i>δ/8`. Chebyshev's inequality followed by the
union bound gives `64∑_iρ_i/(δ²q²)`. The printed union
bound uses an unbound `ρ_i` and writes the event with a
strict inequality, while the event in (3) allows equality.
Its final bound follows by applying `ρ_i<3δ/4` to each
summand.

Source location — Appendix C, proof of Lemma 33, cases (i) and (ii)

## E209 — Erratum — final case split in Lemma 33

The last display adds the probability of Case (i) to itself.
Every plane in `E` has an agreement witness either equal to
some `P_i|_℘` (Case (ii)) or different from them all (Case
(i)). Therefore `Pr[E]≤Pr[(i)]+Pr[(ii)]`. Equality is
available if one fixes exactly one witness for each plane in
`E`, since the resulting events are disjoint. For application
of Lemma 32 one can take the plane polynomial in the fixed
oracle as the witness and define `E` by that polynomial's
agreement. The original averaging argument still gives (3)
for this event.

Source location — Appendix C, proof of Lemma 33, last comparison with (3)

## E210 — Clarification — tail coefficients in the Fourier bound

The coefficients `25/32` and `5⁴/4⁶` in the first display
following (4) follow from the folding condition. With
`r=|β|≥5`, folding gives zero Fourier coefficients on
even subsets, and there are `2^(r−1)` odd subsets of
`β`. Cauchy–Schwarz and Parseval give
`γ_β≤sqrt(2^(r−1))`. Hence
`(1+γ_β)²/2^r≤(2^(−r/2)+1/sqrt(2))²≤25/32`
and
`(1+γ_β)⁴/4^(r+1)≤(2^(−r/2)+1/sqrt(2))⁴/4≤5⁴/4⁶`.
These upper bounds are evaluated at `r=5`.
The real power `2^((r−1)/2)` equals the square root used
here. A formulation using integer division in the exponent
can use this square root directly. The even values of `r`
in (4) already carry zero weight `B̂_β²`.

Source location — Appendix D, first display after (4)

## E211 — Erratum — sign in the cubic coefficient

Appendix D prints the coefficient of `x³` in `μ₁(x)`
as `−567/128+(305/512)sqrt(3)`. For `s=sqrt(3)`,
`v=1−x`, `0≤x≤1`, and `U=2−v²/2+sv`, the polynomial
being expanded is
`v²(1+v)⁴/16+(1−v²)(U²/8+U⁴/256)`.
Extracting the `x³` coefficient and reducing powers by
`s²=3` gives `−567/128−(305/512)s`. At `x=1` the
printed sign gives `μ₁(1)=3065/4096+(35/32)s>1`.

Here is one check of the repaired estimate `μ₁≤1` on
the interval actually used. Let `χ(x)=(μ₁(x)−1)/x`
with its polynomial value at zero. A rational quartic
majorant `P` of `χ` on `[0,1]` is obtained by replacing
`s` in its coefficients with `1733/1000` when the multiplier
of `s` is positive and with `1732/1000` when it is negative.
Both rational bounds follow by squaring. On each of
`[a,b]=[0,1/2]` and `[1/2,1]`, expand
`P(a+(b−a)t)=∑_(k=0)^4 A_k t^k`. Its degree-four
Bernstein coefficients are
`∑_(k=0)^i A_k binom(i,k)/binom(4,k)` for `0≤i≤4`.
Substitution gives all ten coefficients below `−1/20`.
The Bernstein basis is nonnegative and sums to one on
`[0,1]`, so `χ<0` on this interval.

Source location — Appendix D, displayed expansion of `μ((1−x)²)`

## E212 — Erratum — domain of the high-degree tail estimate

Appendix D asserts `μ₂(x)≤0` for every `x≥0`.
Substitution in its printed coefficients gives
`μ₂(2)=−223/32+(35/8)sqrt(3)>0`, since
`140²·3=58800>49729=223²`.

The proof only uses `x=1−sqrt(η₁)∈[0,1]`. For this
interval factor `x⁶` out of the displayed `μ₂`.
Using the rational square-root bounds from E211 gives a
coefficientwise upper bound on the remaining quartic.
Its linear and quadratic coefficients are positive, and
its cubic and quartic coefficients are negative. Bounding
the positive monomials by their value at one and dropping
the negative nonconstant terms leaves the upper bound
`−979/64000`. This proves `μ₂≤0` on the required interval.

Source location — Appendix D, estimate following the display of `μ₁` and `μ₂`

## E213 — Erratum — missing factor and side condition in Arora–Sudan

The final sum in the proof of Lemma 31 in the August 1,
2001 manuscript is
`ρ+(4/ρ)(kd/(q−k)+ρ²+e₂+e(2/ρ²)^p)`.
The text concludes `13ρ+e(2/ρ²)^p` and assumes
`e₂≤ρ`. To obtain the contribution `13ρ` for the
first four terms, use `kd/(q−k)≤ρ²` and
`e₂≤ρ²`. The stated field-size condition of the form
`q>poly(m,d,log|C|)/ρ²` indeed gives this latter
condition for `e₂=poly(m,d,log|C|)/q`. The fifth term
still has its factor `4/ρ`. With `ρ=e^(1/(2p+2))`
one has `e(2/ρ²)^p=2^pρ²`, so the corrected
bound is `(13+4·2^p)ρ`. This has the claimed
order for fixed `p`.

Source location — Arora–Sudan, Appendix B.2, p. 40, last paragraph

## E214 — Erratum — projection missing from a curve node

Arora–Sudan's completeness premise for the circuit checker
is `f_i(x)=f_R(ρ_i(x))`. In the described composed verifier,
step 4 sets `C(a₂+i)=x_i` and step 6(a) compares the
honest block answer `f_i(x_i)` against the honest curve
answer `g(a₂+i)=f_R(C(a₂+i))=f_R(x_i)`.
These answers can differ under the completeness premise.
For example, for a projection that drops the first
coordinate, a polynomial reading that coordinate vanishes
on the projected subspace but is nonzero at any point
whose first coordinate is one.

Use `C(a₂+i)=ρ_i(x_i)` while still sending `x_i` to
the block prover. Now the two answers in step 6(a) are
equal by the premise. In the corresponding soundness
comparison the joint polynomial is evaluated at
`ρ_i(x_i)` and the block polynomial at `x_i`, so the
test compares on the projection used in the circuit
checker's soundness premise.

Source location — Arora–Sudan, Appendix B.2, pp. 38–39, circuit checker completeness and verifier steps 4 and 6(a)

## E215 — Erratum — probability of drawing the accepting tuple

The last soundness case in Arora–Sudan lower-bounds the
probability of the decoded provers choosing an accepting
answer tuple by `(ρ²)^p` and then uses the reciprocal
`(2/ρ²)^p`. Each of the `p` provers chooses uniformly
from a list of at most `2/ρ²` answers, as described earlier
in the proof, so the probability of choosing a specified
tuple on the fixed random string `R` is at least
`(ρ²/2)^p`. When the last case occurs there is such
an accepting tuple on the lists. Thus its indicator is
bounded by `(2/ρ²)^p e_R`, where `e_R` is the
decoded verifiers' acceptance probability on `R`.
The later estimate already uses this reciprocal.

Source location — Arora–Sudan, Appendix B.2, p. 40, last soundness case
