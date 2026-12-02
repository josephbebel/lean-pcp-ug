# Source notes on Strong Parallel Repetition for Unique Games on Small Set Expanders

Dana Moshkovitz, *Strong Parallel Repetition for Unique Games on Small Set
Expanders*, arXiv:2103.08743v2 (July 2021). The author subsequently withdrew
the preprint. [arXiv withdrawal notice](https://arxiv.org/abs/2103.08743)

## E14 — Erratum — completeness strategy in Lemma 3.1

The displayed strategy fixes a base labeling of value at least `1−δ`.
It takes a suggestion when at most an `α` fraction of its coordinates
disagree with that labeling, with `α` drawn jointly from `[0.001,0.01]`.
The proof estimates the separation probability using a uniform cutoff
even after conditioning on one prover taking. That conditioning weights
each cutoff by its Hamming-ball mass.

The displayed strategy in fact has disagreement of order `γ`, where
`γ` is its take probability. Encode each prover's suggestion by its
binary discrepancy pattern with respect to the fixed labeling. Each
pattern is uniform, and in each coordinate the second discrepancy bit
is a noisy copy of the first. If `e₀≤δ` is the base labeling's edge
disagreement rate, the flip probability is
`e=(1−δ)e₀+δ/2 ∈ [δ/2,3δ/2]`. The coordinate choices are independent.
For small `δ` the correlation is therefore `0≤1−2e≤1−δ`. For an
acceptance set of mass `u`, noisy-cube hypercontractivity bounds the
joint take probability by `u^(2/(2−δ))`. The ball mass at every allowed
cutoff is at most `2^(−0.9ℓ)`, by the binary entropy bound at `0.01`.
It follows that `u^(δ/(2−δ))` tends to zero for the paper's
`ℓ≥10 log(1/δ)/δ`. The disagreement probability conditional on each
cutoff is at least `2u(1−(2^(−0.9ℓ))^(δ/(2−δ)))`. Averaging gives
`(2−o(1))γ`, which exceeds every fixed multiple of `δγ` as `δ→0`.
This covers the displayed strategy and leaves the existential question
over strategies that use the vertex tuples open.

[Lemma 3.1 and its proof](https://arxiv.org/pdf/2103.08743v2#page=13) · [Hypercontractive estimate in §2.1](https://arxiv.org/pdf/2103.08743v2#page=11)

## E13 — Erratum — binomial estimate in Lemma 3.6

The zero-hit estimate uses `(1−p)^t ≤ 1−tp`. Bernoulli's inequality
has the opposite direction, and `p=1/2,t=2` gives `1/4>0`.
The binomial conclusion still follows. Put `a=γ^η` and
`t=⌈100/γ⌉`. For `γ^(1+η)≤p≤γ`, the mean `μ` of the number `X`
of taken suggestions lies in `[100a,101]`. If `μ<50`, the first-hit
bound `Pr[X≥1]≥1−exp(−μ)≥μ/(1+μ)` and Markov's bound
`Pr[X>1000]≤μ/1001` give
`Pr[1≤X≤1000]≥μ(1/51−1/1001)>μ/100≥a`. If `μ≥50`, the
zero-hit probability is at most `exp(−50)` and Chebyshev bounds
the upper tail by `101/900²`. Their sum is below `0.01`.
These estimates give the stated lower bound `min(a,0.99)` and
cover the interval of take probabilities used in Lemma 3.8.

[Lemma 3.6 and its proof](https://arxiv.org/pdf/2103.08743v2#page=17)

## E102 — Erratum — rare-event conditioning in Lemmas 3.7 and 3.9

The simulation compares the coordinate law `P` with the original law
`Q` to additive total-variation error `τ`, then uses the comparison
conditional on the coordinate being taken. For an event `A` of
`Q`-mass greater than `τ`, direct subtraction of the two conditional
probabilities of an event `B` gives

`|P(B|A)−Q(B|A)| ≤ (|P(A∩B)−Q(A∩B)|+Q(B|A)|P(A)−Q(A)|)/P(A) ≤ 2τ/(Q(A)−τ)`.

There can be full loss when the original error equals the event mass.
On three points take `P=(γ,0,1−γ)` and `Q=(0,γ,1−γ)`, with `A` the
first two points. The original distance is `γ` and the conditional
distance is 1. In the paper the guaranteed additive error is of order
`O(δ)` and the take event is at scale `γ=2^(−Θ(ℓ))`, far smaller at the
chosen `ℓ`. The estimate therefore supplies no small conditional
error. The author names this extra conditioning in the withdrawal.

[Lemma 3.7](https://arxiv.org/pdf/2103.08743v2#page=17) · [Lemma 3.9](https://arxiv.org/pdf/2103.08743v2#page=18) · [Withdrawal notice](https://arxiv.org/abs/2103.08743)

## E103 — Erratum — proof step in Lemma 4.3

The proof partitions the two endpoints by their answers on earlier
coordinates. It needs a soundness bound on the edges between each matched
pair of parts `S,T`. Definition 4.1 bounds the value of the induced game on
`S ∪ T`. That bound controls an average over all internal edges. The
crossing edges can have a higher success rate. Also, a vertex in both parts
can receive different labels from the two fixed coordinate contexts.

For a concrete instance of the local mismatch, let `S` and `T` each
have two vertices and take the complete graph on `S ∪ T`. Give the
four crossing edges equality constraints and the two within-part
edges inequality constraints, over binary labels. All four crossing
edges can be satisfied. The induced game has value `4/6`. If both
parts are constant, at most the four crossing edges are satisfied.
If either part has mixed labels, only two crossing edges are
satisfied and there are at most two satisfied within-part edges.

A rectangular soundness assumption can control these crossing edges
with separate endpoint labels. In a repeated unique game, after
freezing the other coordinate edges, the matched answer classes
use each side's parts at most once because the earlier constraints
are permutations. If a rectangle is small when its edge mass is less
than `ρ` times the sum of its endpoint masses, the total mass of the
matched small rectangles is at most `2ρ`. If every larger rectangle
has value at most `1−Δ`, the one-step bound has the form
`v_(k+1) ≤ (1−Δ)v_k + 2ρΔ`. The
[geometric recursion lemma](../Fortification/Corollary.lean#L63) gives
`v_k ≤ (1−Δ)^k + 2ρ` for `Δ>0`.

[Definition 4.1](https://arxiv.org/pdf/2103.08743v2#page=19) and
[proof of Lemma 4.3](https://arxiv.org/pdf/2103.08743v2#page=20) in arXiv v2.
