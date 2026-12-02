# Source notes on The Hardness of 3-Uniform Hypergraph Coloring

Irit Dinur, Oded Regev and Clifford Smyth, *The Hardness of 3-Uniform
Hypergraph Coloring*, Combinatorica 25(5), 2005. The earlier and later
author copies differ on the parameter range at the start of §2.

## E246 — Clarification — the strict cycle range in Claim 2.1

The claim bounds the number of stable `s`-subsets of an `n`-cycle
by `binom(n,n−2s)`. The later author copy works with `n≥2s+1`
throughout the section. This range is inherited by the claim.
The earlier copy allows `n≥2s−1` at the start of §2. Its range
therefore admits `n=2s` for `s≥1`, at which the bound fails. The
two alternating stable sets both have size `s`, whereas
`binom(2s,0)=1`.

For `n>2s`, the proof sends a stable set `S` to the positions
`T` for which both the position and its cyclic predecessor lie
outside `S`. The complement of `T` is the disjoint union of `S`
and its successor shift, so `|T|=n−2s>0`. Starting at a known
position in `T`, the membership of each next position is forced.
A position in `T` is outside `S`. If its predecessor is in `S`,
stability excludes it. In the remaining case it must be in `S`,
since otherwise it would be in `T`. This proves injectivity and
explains the strict range in the [Lean statement](Cycle.lean#L169).

[Earlier author copy, Claim 2.1](https://www.wisdom.weizmann.ac.il/~dinuri/mypapers/hyper-color.pdf#page=4) · [Later author copy, §2](https://cims.nyu.edu/~regev/papers/hyper_color.pdf#page=4)
