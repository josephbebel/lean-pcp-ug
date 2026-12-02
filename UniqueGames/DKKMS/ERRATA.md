# Source notes: Dinur, Khot, Kindler, Minzer, Safra, Towards a Proof of the 2-to-1 Games Conjecture?

Irit Dinur, Subhash Khot, Guy Kindler, Dor Minzer, Muli Safra, *Towards a Proof of the 2-to-1
Games Conjecture?*, Theory of Computing 21, Article 11 (published November 26, 2025). Conference
version: STOC 2018. We read the Theory of Computing version. Entry E2 also concerns Khot, Minzer,
Safra, *On Independent Sets, 2-to-2 Games and Grassmann Graphs*, Theory of Computing 21, Article 10
(2025), cited below as [KMS]; DKKMS cite its Section 3.4.

See the [notes index](../../ERRATA.md) for the classifications. Each entry is scoped to the cited version.

## E233 — Erratum — distribution definition

The left vertex set requires `L ∩ H_U = {0}`, where `H_U` is the span of
the equation vectors of `U`. The sampler picks `L'` uniformly in
`Gr(X_V,ℓ−1)` and then an `ℓ`-dimensional extension `L` inside `X_U`.
On the positive-probability branch `V=U`, take `L'` inside a complement
of `H_U` and extend it by a nonzero equation vector. The printed sampler
can then output a pair outside the left vertex set.

Here is a bound on the discarded mass. If `a` of the `k` disjoint
equations are retained whole, then `dim X_V=k+2a` and
`dim(H_U ∩ X_V)=a`. A fixed nonzero vector of `X_V` belongs to `L'`
with probability `(2^(ℓ−1)−1)/(2^(k+2a)−1)`. A union bound over
nonzero vectors in `H_U ∩ X_V` bounds the probability that `L'`
meets `H_U` nontrivially by `2^(ℓ−k)`. Otherwise each nonzero vector
of `H_U` belongs to `L` precisely when the line added in `X_U/L'`
is its image, an event of probability `1/(2^(3k−ℓ+1)−1)`. This gives
a further contribution at most `2^(ℓ−2k)`. In particular the bad mass
is at most `2^(ℓ+2−k)`, the bound used in Lean.

Let `p` be the kept mass and `v` the folded value on the renormalized
sample. Reading that assignment back on the kept edges of the original
sample contributes `pv`, which is at least `v−(1−p)`. This accounts for
conditioning in the transfer back to the unfolded game, with vanishing
loss for fixed `ℓ` and growing `k`.
[Lean discarded-mass bound](Reduction/UnfoldedGame.lean#L269) ·
[Lean value transfer](Soundness/FoldedBridge.lean#L359)

Source location — [§4.2, vertices](https://theoryofcomputing.org/articles/v021a011/v021a011.pdf#page=33) and [§4.2, edge sampler](https://theoryofcomputing.org/articles/v021a011/v021a011.pdf#page=34)

## E234 — Clarification

The left label decomposes each `x ∈ L` as `x_I+y`, where `x_I` is
supported on the singled-out coordinates `I_U(L)` and `y` is a sum
of equation vectors outside that set. Given the assignment `a`, the
label is `⟨a,x_I⟩+h_U(y)` with `h_U(x_e)=b_e`, the right-hand side of
equation `e`. When defining the analogous right label on `L'`, the
individual coordinates must include the retained single variables of
equations that were dropped from the equation subtuple. This covers
every coordinate of `X_V` outside the surviving equations.

To see consistency on `L'`, write the label as `⟨a,x⟩` plus the sum of
defects `⟨a,x_e⟩+b_e` for the equation vectors used in the decomposition.
A dropped equation has at most one retained variable, so it cannot
contribute an equation vector for `x ∈ L'`. Every left defect term also
occurs on the right, since the right singled-out coordinates within
the surviving equations are contained in `I_U(L)`. The only additional
right terms are for equations lying inside `I_U(L)`, for which
assignability of the left endpoint gives `⟨a,x_e⟩=b_e`. Those defects
vanish over `F₂`, so the labels agree as required by Claim 5.2.
[Lean label consistency](Completeness/LabelConsistency.lean#L203)

Source location — [§5.1, assignment definition and Claim 5.2](https://theoryofcomputing.org/articles/v021a011/v021a011.pdf#page=39)

## E235 — Erratum — exact bound in proof

The proof's sufficient condition for both endpoints to be assigned is
that `U` miss the set `E'` of equations violated by the starting
labeling. For `|E'|=ε|E|` the unconditioned union bound is `kε`. With
uniform sampling of legitimate tuples `𝒰`, the union bound is instead
`Pr[U meets E'] ≤ Σ_{e∈E'} deg_𝒰(e)/|𝒰|`, where `deg_𝒰(e)` counts the
tuples containing `e`. The identity `Σ_e deg_𝒰(e)=k|𝒰|` fixes the
average degree. Individual equation degrees can differ.

For a concrete regular instance, use one component with 20 equations
and `r ≥ k−1` components with 25 equations each, all on disjoint
variables. Each component has the property that two of its equations
cannot occur in a legitimate tuple. Construct the 20-equation component
by translating `{0,1,4}` and `{0,2,7}` modulo 13, then deleting vertex 0
and all triples through it. The two base triples account for each
nonzero ordered difference modulo 13 exactly once, so each pair is in
one triple before deletion. Afterwards each variable occurs five times
and has just one other variable with which it shares no equation.
Construct each 25-equation component from the triples
`{a_i,b_j,c_(i+j)}` for `i,j` modulo 5. Every variable occurs five times
and all pairs from different parts occur. Both constructions have
pairwise intersections of size at most one. In either component,
two equations either share a variable or have a pair of variables
across them that occur together in some equation. This is exactly
what legitimacy forbids.

For `k ≥ 2`, a fixed equation in the small component has
`binom(r,k−1)25^(k−1)` completions to an unordered legitimate tuple.
An equation in a large component has
`binom(r−1,k−1)25^(k−1)+20 binom(r−1,k−2)25^(k−2)` completions, strictly
fewer. The ordering contributes the same `k!` for both. If all
right-hand sides are zero except for one equation in the small
component, the all-zero assignment violates just that equation. Its
probability of appearing in `U` is greater than `k/|E| = kε`. The
example applies to the sufficient-condition count in the proof.

If the probability of failing legitimacy in the original experiment
is `η`, a bound for the conditioned event is `kε/(1−η)` for `η<1`.
The resulting loss in the useful range `kε≤1` is `O(η)` as `η→0`.
Section 4.2 gives the asymptotic size `η=O(k²/|X|)`.
[Lean degree-weighted bound](Completeness/ClassAssignment.lean#L386)

Source location — [§4.2 and §5.1, Lemma 5.1](https://theoryofcomputing.org/articles/v021a011/v021a011.pdf#page=39)

## E2 — Erratum — citation transfer

Lemma 5.4 gives the exact bound `exp(−βk/exp(q))` for the outer game.
The citation is to independent parallel repetition of KMS's base game.
In that game the provers get a list of `q` points in their second-question
coordinate space, padded with zeros for the first prover. On a
singleton question (probability `β`), the list is all zero with
probability `2^(-q)`. This event leaves the selected variable hidden
from the first prover and supplies the rejection estimate used in §3.3.
DKKMS instead choose a `q`-dimensional advice subspace after sampling a
legitimate tuple. The dimension requirement excludes the zero span
for `q>0`, and legitimacy conditions the whole repeated question.
Both changes require quantitative comparisons to use the cited bound.

For example, outside the standing hierarchy, take `β=1` and `q=k`.
The second question keeps one variable per disjoint equation, so its
coordinate space has dimension `k`. The advice is the entire space,
revealing the selected variable in each equation to the first prover.
The second prover answers zero, and the first can extend those answers
to satisfy every equation of its tuple independently. The value is
one even when the overall instance is unsatisfiable. The proof of the
reduction uses the large-`k` regime with `q` fixed.

For a fixed second question of dimension `m≥k`, the probability that
`q` independent uniform points form a linearly dependent list is at
most `Σ_{i=0}^{q−1} 2^(i−m) ≤ 2^(q−k)`. Conditional on independence,
their span is uniform by invariance under invertible linear maps.
A subspace strategy lifted to the point game therefore contributes
at least `(1−2^(q−k))` times its original value. The Lean soundness
bound also accounts for the legitimacy loss and gives
`4 · (exp(−cβk/exp(q)) + 241k(k−1)/(2|E|))`, with `c>0` depending
on the starting soundness bound `s<1`.

The hypotheses called H1–H4 in the Lean
comments are regularity (H1), `q < k` (H2), an instance-size condition
relative to `k` (H3), and `482k ≤ (1−s)|E|` for the single-coordinate
rejection estimate (H4). The soundness assembly uses `k³ ≤ |X|` for H3,
which makes the `O(k²/|X|)` loss tend to zero as `k` grows.
[Lean span comparison](Soundness/OuterBlockGame.lean#L177) ·
[Lean soundness bound](Soundness/OuterBlockGame.lean#L414)

Source location — [§5.2, Lemma 5.4](https://theoryofcomputing.org/articles/v021a011/v021a011.pdf#page=41) and [KMS §§3.3–3.4](https://theoryofcomputing.org/articles/v021a010/v021a010.pdf#page=21)
