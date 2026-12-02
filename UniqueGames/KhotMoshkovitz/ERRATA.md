# Source notes on Candidate Hard Unique Game

Subhash Khot and Dana Moshkovitz, *Candidate Hard Unique Game*, author
manuscript dated November 2, 2015. Numbering follows that manuscript.
[Author manuscript](https://www.cs.utexas.edu/~danama/papers/ugc/candidate-linear.pdf)

See the [notes index](../../ERRATA.md) for the classifications. These
notes concern the manuscript and its proofs.

## E238 — Erratum — extractor claim in Lemma 8.1

The left vertices `A` are the `n`-subsets of `[N]`. The `M` labeled
constraints of arity `k` are the right vertices, and a left vertex is
adjacent to each constraint whose support it contains. By Definitions
10–11, Lemma 8.1 claims that every source on `A` with min-entropy at
least `log₂|A| − ε²n/k + log₂(1/ε)` gives a neighbor law within `O(ε)`
of uniform on the constraints. The neighbor is chosen uniformly after
drawing the left vertex from the source.

Consider any such graph of average left degree `d > 0` with at most
`|A|/4` isolated left vertices. Set `D = ceil(4d)` and assume `D < M`.
Markov's inequality gives at least `|A|/2` left vertices of degrees
between `1` and `D`. Each has one of at most `(M+1)^D` possible exact
neighborhoods, by encoding the neighbors in sorted order and padding the
list to length `D`. Thus some nonempty neighborhood `H` is shared by at
least `|A|/(2(M+1)^D)` left vertices. The uniform source on these
vertices has min-entropy at least `log₂|A| − 1 − D log₂(M+1)`, and its
neighbor law is uniform on `H`. The resulting total variation distance
from uniform on all constraints is `1−|H|/M ≥ 1−D/M`.

In the random support model, each constraint independently has a
uniform `k`-element support. A fixed left vertex contains one support
with probability `p = binom(n,k)/binom(N,k)`. Double counting gives
`d = Mp` for every realization. The expected fraction of isolated
left vertices is `(1−p)^M ≤ e^(-d)`, and that fraction is at most
`1/4` with probability at least `1−4e^(-d)`.

Take `M=TN` and the block size `n ∼ cN/log N` from §7 with `T` and
the other block-size parameters fixed. For fixed arity `k ≥ 3`, this
gives `d ∼ Tc^k N/(log N)^k`, `D/M → 0`, and
`D log₂(M+1)/n = O((log N)^(2−k)) → 0`. For every fixed `ε > 0` and
sufficiently large `N`, the source above meets the lemma's entropy
threshold. Its output distance tends to one with high probability.
Given a proposed absolute constant `C` in the error `Cε`, take
`0 < ε < min(1, 1/(2C))`. This contradicts the printed guarantee.

The proof of Theorem 14 invokes Lemma 8.1 for a specific conditional
sampling step. That use would need a bound for its actual sources. The
counterexample concerns the extractor guarantee over all sources.
[Lemma 8.1 and Definitions 10–11, §8.1](https://www.cs.utexas.edu/~danama/papers/ugc/candidate-linear.pdf#page=20) ·
[Theorem 14, §10](https://www.cs.utexas.edu/~danama/papers/ugc/candidate-linear.pdf#page=26)

## E239 — Erratum — cardinality of the second question

Sections 9.1 and 9.2 require a set `R` of size `n` constructed by
retaining some entries of an ordered `S` and replacing the other
entries by uniform elements of the universe. Take two entries
`S=(a,b)`, keep the second, and replace the first. The replacement can
equal `b`, giving the set `{b}` of size one. In §9.2 this example uses
the event `T={1}` on the two positions. An ordered tuple, a draw
conditioned on distinct entries, and replacement without collisions
give different question laws. The proof of Lemma 9.1 needs an explicit
law to derive the conditional distributions it uses.
[Second-question sampling in §9.1](https://www.cs.utexas.edu/~danama/papers/ugc/candidate-linear.pdf#page=22) ·
[§9.2](https://www.cs.utexas.edu/~danama/papers/ugc/candidate-linear.pdf#page=23)

## E240 — Erratum — choosing the leakage value

The first step of the proof of Lemma 9.1 fixes a value of the leakage
`y` and asserts that the event `E` of seeing that value has probability
at least `2^(-d)`. The bound `H_∞(y) ≤ d` means
`max_a Pr[y=a] ≥ 2^(-d)`. For a variable with atom masses `(3/4,1/4)`
one has `H_∞(y)=log₂(4/3)<1`, yet selecting the second atom gives
`Pr[E]=1/4<1/2`. Selecting the largest atom secures the probability
bound. It still needs a success bound conditional on that atom. For
example, an event of total probability `1/4` could be supported entirely
on the smaller atom and have conditional probability zero on the
largest one. This leaves the selection step in the proof unsupported.
[Definition 10, §8.1](https://www.cs.utexas.edu/~danama/papers/ugc/candidate-linear.pdf#page=20) ·
[Proof of Lemma 9.1, §9.2](https://www.cs.utexas.edu/~danama/papers/ugc/candidate-linear.pdf#page=24)

## E241 — Erratum — conditioning on both questions

Section 9.2 assumes matching one-sided conditional laws of the switch
bits given `y` and `S`, or given `y` and `R`. In the proof of Lemma 9.1
the corresponding law on the unembedded positions is asserted to
agree also after conditioning on both players' embedded questions.
This does not follow in general, even if the two one-sided laws are
the same for every possible pair of conditioning values. Take
independent fair bits `S,R`, set `B=S⊕R`, and take `y` constant. The
conditional law of `B` is fair given any `S` and given any `R`, while
given `S=R=0` it is concentrated at zero. The proof needs an additional
conditional-independence argument for the specified question sampler.

The same issue can arise with the set sampler repaired by drawing
distinct replacement elements from outside `S`. Order the four
elements of `S` uniformly and take `I={1}`. Consider the event that
the publicly sampled `T={1,2}`, and choose leakage
`y=b₁⊕b₂`, which does not depend on `T`. Conditional on the full bit
vector and on `T`, either ordered question separately is uniform
among distinct tuples, by permutation symmetry of the universe.
Thus the one-sided premise holds. When `y=0`, looking at both
embedded entries reveals `b₁` (the two entries agree exactly when
`b₁=0`), and hence reveals `b₂` in `T−I`. The one-sided laws of
`b₂` at this leakage value remain nondegenerate for `0<δ<1`.
[Leakage premise, §9.2](https://www.cs.utexas.edu/~danama/papers/ugc/candidate-linear.pdf#page=23) ·
[Proof of Lemma 9.1](https://www.cs.utexas.edu/~danama/papers/ugc/candidate-linear.pdf#page=24)
