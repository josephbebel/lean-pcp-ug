# Source notes: Khot, Minzer, Safra, On Independent Sets, 2-to-2 Games and Grassmann Graphs

Subhash Khot, Dor Minzer, Muli Safra, *On Independent Sets, 2-to-2 Games and Grassmann Graphs*,
Theory of Computing 21, Article 10 (published November 26, 2025). Conference version: STOC 2017;
preprint: ECCC TR16-124. We read the Theory of Computing version. In the STOC version the
appendix discussed below is Appendix D and its theorem is Theorem D.1.

See the [notes index](../../ERRATA.md) for the classifications. Each entry is scoped to the cited version.

## E1 — Erratum — proof step

Let `A[B]` and `F[L]` be the tables tested for agreement on pairs `B ⊆ L`
of dimensions `b` and `ℓ`. Put
`B* = {B : Pr_{L⊇B}[F[L]|_B=A[B]] > ε/2}`. The proof changes the entries of
`A` outside `B*` to independent uniform functionals and calls the new
table `A'`. The original table contributes at most `ε/2` to the test
success probability from those entries. The proof uses the preceding
extraction at the remaining surplus `ε/2` to find a global `g` with
agreement at least `ε²/40` with `A'`. The earlier extraction uses a
surplus above `4·2^(-b/4)`, so this invocation has that margin, for
example, when `ε > 8·2^(-b/4)`. The proof then bounds the off-`B*`
agreement with this `g` by `2^(-b)`. The calculation giving probability
`2^(-b)` is for a fixed `g` independent of the replacement labels. The
extracted `g` can depend on those labels. For example, on any single
replaced `B`, a global functional chosen by extending `A'[B]` agrees
on `B` with probability one.

A bound simultaneous in `g` supplies the needed order of quantifiers.
Let `M` be the total number of `b`-spaces in `F₂ⁿ`. For each fixed `g`,
the probability of at least `r` off-`B*` matches is bounded by
`binom(M,r) 2^(-br)`, by a union bound over sets of `r` matched entries.
For `r = ceil(θM)` this is at most `(e 2^(-b)/θ)^r`. A second union bound
over all `2^n` global functionals is less than one when `e 2^(-b)/θ ≤ 1/2`
and `r > n`. These conditions hold for fixed `θ > 0` and sufficiently
large `b` in the large-dimension regime `n ≥ 2b`. For the size estimate,
take the `2^(b(n−b))` graphs of linear maps from a fixed `b`-space to a
complement. There is therefore a replacement table with off-`B*`
agreement at most `θ` for every extracted function. At `θ = ε²/80` the
extraction gives at least `ε²/80` agreement on `B*`.

On each such `B` the test agrees with the original table with probability
at least `ε/2`, giving joint restriction agreement at least `ε³/160`.
If `F[L]` and `g|_L` differ, their difference vanishes on a random
`b`-space of `L` with probability
`(2^(ℓ−b)−1)/(2^ℓ−1) ≤ 2^(-b)`, by counting those contained in its
kernel. Hence the conclusion in this regime is agreement on at least
`ε³/160−2^(-b)` of the `ℓ`-spaces. The Lean proof establishes the
simultaneous bound with explicit finite side conditions and uses it in
the large-`ℓ` theorem used by DKKMS, with `b = ⌊ℓ/10⌋` and agreement
`δ³/300` at test success `δ`.
[Lean simultaneous bound](Grassmann/Agreement.lean#L4037) ·
[Lean agreement theorem](Grassmann/Agreement.lean#L4397)

Source location — [Theorem B.1](https://theoryofcomputing.org/articles/v021a010/v021a010.pdf#page=42) and [Appendix B.2, final proof step](https://theoryofcomputing.org/articles/v021a010/v021a010.pdf#page=47)
