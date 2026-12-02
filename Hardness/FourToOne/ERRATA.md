# Source notes: Fei, Minzer and Wang, On the Hardness of 4-to-1 Games with Perfect Completeness

Yumou Fei, Dor Minzer and Shuo Wang, *On the Hardness of 4-to-1 Games with Perfect
Completeness*, ECCC TR26-179 (2026). The observations refer to the version first posted in
September 2026. The entries identify repairs verified in the October revision.

[September ECCC TR26-179, original report](https://eccc.weizmann.ac.il/report/2026/179/download/) · [October ECCC revision 3](https://eccc.weizmann.ac.il/report/2026/179/revision/3/download/) · [arXiv v2](https://arxiv.org/abs/2610.12378v2) · [DKKMS, ToC 21(11)](https://theoryofcomputing.org/articles/v021a011/v021a011.pdf)

See the [notes index](../../ERRATA.md) for the classifications. Each entry is scoped to the cited version.

## E91 — Erratum — historical definition mismatch

September Definition 3.5(2) asks whether any occurring functional `g`
has domain `W'` strictly containing `W`. In the cited extension order
only `g` with `g|_W=f` can disqualify `(f,W)`. Therefore every maximal
pair in the September definition is maximal in the cited order. The
converse can fail.

For example, let `Q=0`, let `W` be a hyperplane of `F₂ⁿ`, and pick a
nonzero functional `f` on `W`. On each `ℓ`-space `L⊆W` put `F[L]=f|_L`.
Put `F[L]=0` elsewhere. The pair `(f,W)` occurs with probability 1.
Let `p=(2^(n−ℓ)−1)/(2^n−1)` be the fraction of `ℓ`-spaces in a fixed
hyperplane, from counting annihilating nonzero functionals. Any extension
of `f` to the ambient space agrees on at most a fraction `2p`: agreement
lies in the union of the `ℓ`-spaces in `W` and those in the extension's
kernel. The global zero functional agrees on at least `1−p`. Take the
ambient threshold between `2p` and `1−p`, which is possible for `ℓ≥2`.
The unrelated zero functional removes `(f,W)` under the September
definition. Under the extension order the pair remains maximal.
October Definition 3.8 adds the restriction.

Source location — September Definition 3.5(2), DKKMS Definition 3.16, October Definition 3.8

## E94 — Erratum — historical false bound and citation qualification

For any proposed `C≥40`, take `w=q=0`, `n=2ℓ`, `ℓ≥2C`, and `τ₀=1/4`.
These satisfy `n−w≥2ℓ≥C(q+1)` and `τ₀≥2^(−ℓ/C)`; there are no
recursion inequalities when `w=0`. Split the Grassmannian of `ℓ`-spaces
into two parts with sizes differing by at most one. Fill each part with
the restrictions of one of two distinct global linear forms. Each form
occurs on its whole part, a fraction at least `1/4`, and is maximal
because its domain is the ambient space. The list has at least two
entries, whereas the printed bound `exp(Cw²ℓ)` is 1.

The directly cited DKKMS lemma has its own largeness hypotheses and
uses a specified threshold recursion for total tables. September also
allows a fixed subspace `Q` in the occurrence conditioning and permits
`nil` symbols. Those changes need a separate argument. October Lemma
3.9 uses `exp(C(w+1)²ℓ)`, and Appendix E treats the `nil` entries.

Source location — September Lemma 3.6 and Definition 3.4, DKKMS Definition 3.16 and Lemma 3.17, October Lemma 3.9 and Appendix E

## E93 — Erratum — historical notation and proof typos

1. Corollary 4.15 prints an `F₂^E`-valued form. Definition 4.11 uses a
   scalar on each pair of coordinates of a triple. Choose one coordinate
   per triple and take the tensor square of its indicator functional.
   Each triple sees both diagonal values, as required for the rank-one
   witness with codomain `F₂`.
2. In Lemma 4.20 put `p=2^(−q)β`. The independent trials give success
   probability `1−(1−p)^k ≥ 1−2^(−kp)` because `1−p≤exp(−p)≤2^(−p)`.
   The printed exponent uses `1/p` in place of `p`. The hypothesis
   `k≥1/p` gives the intended lower bound `1/2`.
3. Lemma 4.21's last display has `exp(−k^(−1/5))`. Its statement and
   the use in Lemma 4.25 require `exp(−k^(1/5))`, from bounding the
   repetition exponent below by `k^(1/5)`.
4. In Lemma 4.24, `G` is Bob's table. Definition 4.22 sends Bob `E'`
   with the advice, so the argument of `G` in Steps 2 and 3 is `E'`.
5. Lemma 5.21 leaves `q₀` out of the argument list. Definition 5.20 has
   both `q₀` and `q₁`, both used by Lemma 5.22.
6. In Lemma 5.22, Definition 5.20 draws the noncritical block from the
   middle distribution with both advice lengths zero and target
   dimension parameter `ℓ₂`. The span is made by drawing `ℓ₂` vectors
   from the ghost-thinned coordinates. The printed `q₀` vectors on the
   unthinned set give a different sampling instruction.

Source location — September Corollary 4.15, proofs of Lemmas 4.20, 4.21, 4.24, 5.22 and statement of Lemma 5.21

## E89 — Clarification

Rao's theorem supplies an absolute constant `c>0`. The source takes
`k₀=⌈2^(q₁+q₂)β⁻¹⌉` and needs `cε²⌊k/k₀⌋≥k^(1/5)`.
Writing `Q=q₁+q₂` and using `β=k^(−3/4)` gives
`k₀≤2·2^Q k^(3/4)`. For `k/k₀≥2` the floor is at least half its
argument, so it is sufficient that `k^(1/20)≥4·2^Q/(cε²)`.
Table 1 yields `k^(1/20)≥ε^(−C/20) exp(exp(ℓ₂)/20)`.
Taking `C≥40` covers `ε^(−2)`, and the choice of sufficiently large
`C` and then `ℓ₂≥Cq₂²` covers the factor `4·2^Q/c`. Here
`q₁≤3ℓ₁4^ℓ₁` and `q₂≥Cℓ₁²`, so `exp(ℓ₂)` dominates `Q` uniformly.
A fixed numerical `C` in an implementation requires an explicit check
against the chosen Rao constant.

Source location — September Condition 3.9, Table 1 and proof of Lemma 4.21

## E88 — Clarification

The Grassmann decoding agreement is at least `2^(−C₃q₂²)`. The
rank-exclusion estimate in Lemma B.5 is at most `2^(4−(ℓ₂−q₂)/2)`.
The first strictly exceeds the second exactly when
`ℓ₂>q₂+8+2C₃q₂²`. The paper allows a sufficiently large absolute
`C` in the lower bound `ℓ₂≥Cq₂²`, and `C₃` is an independent constant.
For example, `C>2C₃+9` suffices for `q₂≥1`. For a fixed `C`, the
implementation can impose the inequality directly when choosing `ℓ₂`.

Source location — September Condition 3.9, Theorem 3.3, Lemma 5.16 and Lemma B.5

## E120 — Erratum — historical proof inequality

Immediately after (6.11) the proof compares

`γ₀p + H⁻¹(γ₁p + Σ γ_{W'}p_{W'}) ≤ 2γ₀p + 2H⁻¹Σ(γ₀p + ½γ_{W'}p_{W'})`,

where `H=2^(ℓ+1−q₀)−1` and `p=Pr[L'⊆W]`. Take `W` to be the
whole space and `f=0`. For each `L'` strictly containing the fixed `Q`,
choose a nonzero table functional vanishing on `Q`. Use `nil` when
`L'=Q`. Full-rank advice has positive probability when the critical
coordinate set is large enough for independent factors. Fix its
`q₀`-dimensional prefix as `Q`. On one such supported pair `L⊂L'`, use
the nonzero functional vanishing on `L`, so the agreement premise has
positive probability. Then `p=1`, exact agreement has mass `γ₀=0`,
and the mass `γ₁` for agreement just on `Q` is positive.
The sums in the display cancel and the positive `γ₁/H` is left on the
wrong side.

The extra term can be controlled by averaging over all extensions of
`f|_Q`. For any `L'⊆W`, the restriction map from functionals on `W/Q`
onto functionals on `L'/Q` is surjective with equal fibre sizes. Thus
each eligible table entry is matched by a fraction
`2^(−(dim L'−q₀))≥1/(H+1)` of the extensions. This gives
`γ₁p/H ≤ (1+1/H)ηp` when `η` is the best extension agreement.
October retains `γ₁` through the corresponding averaging argument and
obtains `5η`.

Source location — September proof of Lemma 6.25, display after (6.11), October §6.2.5 equations (6.12)–(6.14)

## E87 — Erratum — historical parameter typo

Definition 6.11 uses `s₁` rank-one tensors per nonzero Hadamard
character, and each tensor is specified by two vectors. The critical
block in Game2c therefore carries `2s₁(2^q₀−1)` vectors. Game2b's
question carries `q₁` vectors. The printed identification with
`q₁=2^q₀ s₁` requires `2(2^q₀−1)=2^q₀`, which holds only at `q₀=1`.
The discrepancy affects the justification by matching the question
laws. Equality of the two numerical game values would require its
own argument for the mismatched parameters. October Proposition 6.30
uses the corrected length.

Source location — September Proposition 6.28, Definitions 5.20, 6.13, 6.16, 6.27, October Proposition 6.30

## E86 — Formalization note

Definition 6.29 sends Alice the sum `L+𝒩(ℰ,𝒰)`, sends Bob the sum
`L'+⊕𝒰'`, and compares their answers on `L+⊕𝒰`. The referee has `L`
from the preceding sampling step and can retain it as part of the
private constraint edge. Several edges between the same pair of
questions can then carry different comparisons. For a model with
one deterministic predicate per question pair, the alternative is to
prove that the comparison is determined by that pair. The unfolded
questions in Notation 6.34 explicitly track `L` for the analysis.
Transmitting it in a game would give the prover additional information.

Source location — September Definition 6.29 steps 4–5 and Notation 6.34, October §6.3

## E84 — Erratum — historical false fibre bound

Bob's unrestricted answers are the linear functionals on
`B=L'+⊕𝒰'`. The check fixes their restriction to `S=L+⊕𝒰`.
Extending a basis of `S` to a basis of `B` gives exactly
`2^(dim B−dim S)` extensions of any fixed restriction. The September
argument counts one extra dimension from `U'_c/U_c`, but the sum uses
tensor squares: passing from a `u`-dimensional space to a
`(u+1)`-dimensional one adds `(u+1)²−u²=2u+1` tensor dimensions.

For a supported example, take one 3-element edge with parameter
`k=ℓ₁=ℓ₂=s=1`, `t=2`, and use the first block as critical. Retain the
full triple in both blocks. Let both `U_j=⟨e₁⟩` and the critical
`U'_1=⟨e₁,e₂⟩`. Take all critical advice zero. In block 2 the first
two advice tensors are `e₂⊗e₂` and `e₃⊗e₃`, so `L` adds the first
direction there and `L'` adds both. The tensors are independent of
the `e₁⊗e₁` direction. Thus `dim S=1+1+1=3` and `dim B=4+1+2=7`.
No thinning, the indicated `U_j`, and all these advice choices have
positive probability: the paper samples the unsaturated advice
family. An honest labeling of the single triple with both colors
supplies a legal Alice answer. It has `2^4=16` accepted Bob answers.

October Definition 6.31 restricts Bob to symmetric rank-at-most-one
forms on the `U'_j` blocks. A symmetric rank-one form over `F₂` is
`a⊗a`, determined by the linear functional `a` read off its diagonal.
There is now one free bit in the new direction of the critical
`U'_c` and at most one from `L'/L`. This is the basis for the revised
fibre count.

Source location — September Definitions 6.4 and 6.29, October Definition 6.31 and §6.3 end

## E85 — Formalization note

The paragraph following Definition 6.29 says that an exact
four-to-one game can be constructed and defers the details. Its claim
is used for perfect completeness and small soundness. Exact value
preservation on the old questions is a stronger specification: for
one supported question pair, a verifier that rejects all answers has
value zero, while an exact nonempty four-to-one constraint on that
pair has an accepted answer and value one. October Appendix B gives
a completion with parallel constraint edges and an additive bound on
the increase in value. The hidden choice among parallel edges belongs
to the referee's sample, while the strategies remain vertex labels.

Source location — September text after Definition 6.29, October Appendix B

## E121 — Erratum — historical notation and covering constant

Proposition C.1 gives `√(K/(4t))`, with `K` the alphabet size of one
coordinate of the product. Each block contains `2ℓ₁` tensors on
`3k` coordinates, so it has `K=2^((3k)²·2ℓ₁)=2^(18k²ℓ₁)` possible
values. The September exponent includes an extra factor `t`, as if
it used the size of the entire product. With the per-block alphabet,
`t≥K³` already yields `√(K/(4t))≤t^(−1/3)`, and Table 1 permits
that choice of `t`.

The map for the conditional event `ρ(𝒜_[q₀])` must keep the first
`q₀` tensors. Its printed definition keeps `q₁`, which may exceed
the domain length `2ℓ₁`. October Lemma 6.41 uses the per-block
alphabet and the `q₀` prefix.

Source location — September Lemma 6.38 and Proposition C.1, October Lemma 6.41

## E95 — Clarification

Definition 6.50 supplies `Pr[accept | y]≥η` for an unfolded Alice
question `y=(ℰ,𝒰,L)` with non-`nil` answer. Step 1 also specifies the
hidden prefix span `Q`. In an arbitrary law the stronger conditioning
could select a bad slice. For example, with `y` fixed, accept on one
of two equally likely values of `Q` and reject on the other.

The sampler's symmetry gives the necessary equality
`Pr[accept | y,Q]=Pr[accept | y]`. Write the advice as the linear
parameter map for (6.2). Reparametrize the first `ℓ₁` coordinates by
an arbitrary invertible linear map and extend it by the identity
on the remaining coordinates. This preserves the images of the
first `ℓ₁` and first `ℓ₁+1` coordinate spaces, hence preserves both
unfolded questions. In the critical block it permutes the nonzero
Hadamard characters and their vector pairs. In each other block it
makes an invertible linear change among the independent uniform
tensors. Both changes preserve the advice law. Because `q₀≤ℓ₁`, this
averages the hidden prefix over all `q₀`-dimensional parameter
subspaces of `F₂^ℓ₁`. Its image law depends only on `L`: any two
surjections from `F₂^ℓ₁` to the same `L` differ by an invertible
change of basis of their domain. This also handles deficient rank.

Source location — September Lemma 6.51 step 1, Definitions 6.49–6.50 and Notation 6.36

## E122 — Erratum — historical arithmetic typo

The event of favorable Alice packets has probability at least `δ/4`.
On every such packet the conditional answerability probability is at
least `exp(−6ℓ₁²)`. The law of total probability gives
`(δ/4)exp(−6ℓ₁²)`, while (6.23) uses `δ exp(−6ℓ₁²)`. The final
bound `exp(−7ℓ₁²)` still follows from `ln(4/δ)≤ℓ₁²`, using
`q₀≥C log₂(1/δ)` and the subsequent choice of `ℓ₁` in Table 1.

Source location — September Lemma 6.31, derivation ending in (6.23)

## E90 — Erratum — historical false distribution comparison

The actual law chooses a saturated mixed-type upper space `L'`
containing `Q` and then an `ℓ₁`-dimensional `L⊆L'`. The September
comparison replaces this by taking `Q*=Q` with probability `2^(−q₀)`
and a uniform hyperplane `Q*` of `Q` otherwise, then drawing `L`
uniformly among mixed-type lower spaces containing `Q*`. Take `W` to
be the whole space, choose `1≤q=q₀≤e=ℓ₁`, and use the `q`-prefix of
a saturated upper space as `Q`. Such an upper space exists by taking
independent coordinate vectors for all left factors and, separately,
all right factors in the critical block. The critical coordinate set
can be as large as `3k` on a sample with no thinning.

Let `m=2^(e−1)s` be the number of tensor pairs per nonzero character
in the upper space. For a space of matrices `T`, let `C(T)` be the sum
of their column spaces in the critical block. The saturated
mixed-type `j`-spaces occurring here have
`r_j=dim C(T)=(2^j−1)2^(e+1−j)m`. Indeed, every nonzero Hadamard
character on the `j`-dimensional parameter subspace has
`2^(e+1−j)` extensions in the upper indexing space. The independence
of the right factors gives the column span of the active left
factors, and those left factors are independent as well. The same
count applies directly to the sampled mixed-type lower spaces.
In particular `r_(e+1)−r_e=m`, so under the actual law

`dim(C(Q) ∩ C(L)) ≥ r_q+r_e−r_(e+1) = r_q−m`.

In the hyperplane branch of the replacement law consider the
quotient by `C(Q*)`. Put `A=r_q−r_(q−1)`, `B=r_e−r_(q−1)`, and
`N=|E'_c|−r_(q−1)`. The quotient of `C(L)` is uniform among the
`B`-spaces of the quotient ambient space. To see this, apply any
invertible transformation on the left factors fixing `C(Q*)`
pointwise. It fixes every matrix in `Q*`, preserves the finite
sampling family, and induces arbitrary invertible transformations
of the quotient. Since `A=2^(e+1−q)m>m`, the actual-law event above
requires a nonzero intersection with `C(Q)/C(Q*)`. Each fixed
nonzero vector lies in a uniform `B`-space with probability
`(2^B−1)/(2^N−1)`, by symmetry and counting. The intersection
probability is therefore at most `(2^A−1)(2^B−1)/(2^N−1)`. For
`N≥A+B+1`, this is at most `1/2`. The actual-law event has probability
1, while its replacement probability is at most
`2^(−q)+(1−2^(−q))/2≤3/4`. This gives total variation at least `1/4`
even for arbitrarily large `ℓ₁`.

The conclusion concerns the proposed distribution comparison.
October's revised comparison keeps `L+Q` compatible in the hyperplane
case, precisely the information that the example uses.

[September Claim 6.56 following (6.24)](https://eccc.weizmann.ac.il/report/2026/179/download/#page=60) · [October Lemma 6.61](https://eccc.weizmann.ac.il/report/2026/179/revision/3/download/#page=76)

## E80 — Erratum — historical counting identity

Counting both sides of the projection graph gives
`|E|=3^u|V₀|=5^u|V₁|`. Thus `|V₁|/|V₀|=(3/5)^u` for nonempty
instances. Substituting in the middle term of (A.1) gives
`|ℰ_ij|=3^(u(j−i))(3/5)^(u(i−1))|V₀|^(ℓ−1)`. September prints
`5/3` in place of `3/5`, changing the count for `i>1` and `u>0`.
The upper bound in (A.2) still follows since `|V₁|≤|V₀|`.
October rewrites the formula with `|V₁|` as the base.
See the [Lean layer-edge count](AppendixA/HypergraphCore.lean#L1975).

Source location — September Equation (A.1), Definition A.1(2), October Appendix C

## E82 — Formalization note

The proof uses the monochromatic hyperedge fraction and projection
game value. On the empty instance the corresponding denominators
are both zero. Lean's total division assigns `0/0=0`, so the
empty coloring satisfies every positive monochromatic threshold but
the empty game has value zero. This is the mechanism of the
[Lean degenerate-instance counterexample](AppendixA/HypergraphCore.lean#L4529).
The source ratios require nonzero denominators. The formalized
soundness chain carries a nonempty edge set explicitly.

Source location — September Definition A.1, Appendix A Steps 4–8

## E81 — Erratum — historical proof inequality

Step 6 substitutes `|ℰ_ij|` for `|V₀|^(ℓ−1)` as an upper bound.
The corrected count from E80 gives a ratio
`[3^(j−i)(3/5)^(i−1)]^u`. For `i=7,j=8,ℓ=8` this is
`[3(3/5)^6]^u<1` for `u>0`. A uniform replacement is
`|V₀|^(ℓ−1)≤(5/3)^(u(ℓ−1))|ℰ_ij|`. In the estimate this changes
`3^(u(ℓ−1))` to `5^(u(ℓ−1))`. It affects the constant in the choice
`ε=exp(−exp(O(c³)))`. October uses the base `|V₁|` with the
corresponding factor `5^(u(ℓ−1))`. The
[Lean condition](AppendixA/HypergraphCore.lean#L2688) states the
required numerical bound on `ε` directly.

Source location — September Appendix A Step 6 and (A.1), October Appendix C Step 6

## E83 — Clarification

The source assumes `|R|/3≤r≤2|R|/3` and `|R|≥6c`. Since
`2|R|/3≤|R|`, the family of `r`-subsets used as the uniform
denominator is nonempty. The factored Lean counting estimate takes
`r≤|R|` explicitly and the [application](AppendixA/HypergraphCore.lean#L1298)
obtains it from the stated range.

Source location — September Lemma A.3, October Lemma C.3

## E92 — Clarification

The induction applies to `f'(x,y)=f(πx,πy)`, giving functionals
`x↦f'(x,v_i)`. To turn them into functionals of the original form,
one needs the two projection identities. In the nonalternating case
choose `v` with `f(v,v)=1` and put `πx=x−f(x,v)v`. The projection
lands in the orthogonal complement of `v`, and both expressions
`f(πx,y)` and `f(x,πy)` equal `f(x,y)−f(x,v)f(v,y)`. In the
alternating case choose `u,v` with `f(u,v)=1` and use
`πx=x−f(x,v)u−f(x,u)v`. Its image is orthogonal to both `u` and `v`,
and expanding the two cross terms shows the same self-adjointness.
Thus `π²=π` in both cases, and `f'(x,v_i)=f(x,πv_i)`. Induction
witnesses can be replaced by `πv_i` in the original form.

The removed plane in the alternating case contributes
`a(x)b(y)+b(x)a(y)`, with `a=f(·,u)` and `b=f(·,v)`. In `F₂`
this equals the sum of the three squares of `a`, `b`, and `a+b`.
The line in the nonalternating case contributes a single square.
These cost at most three squares for every two ranks removed and
give the stated count.

Source location — September Lemma B.4, equations (B.2)–(B.3) and Case 2
