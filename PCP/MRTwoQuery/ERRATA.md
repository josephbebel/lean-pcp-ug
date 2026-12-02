# Source notes on Two-query PCP with subconstant error

Dana Moshkovitz and Ran Raz, *Two-query PCP with subconstant error*,
July 28, 2008 manuscript. The numbering below follows that manuscript.

## E216 — Erratum — the instance size in Corollary 16's low-error branch

Theorem 10 promises Label Cover size `n^(1+o(1)) poly(1/ε)`.
Corollary 16 cites Theorem 5 directly in the branch below an
inverse-polylogarithmic error floor. Theorem 5 supplies `O(log n)`
randomness. Listing its seeds in the standard Label Cover conversion
gives a polynomial-size instance, which does not give the claimed
almost-linear exponent in the whole branch.

For example, take `ε=exp(−√(ln n))`. It is below `(log n)^(−β)`
for every fixed `β>0` eventually, while
`(1/ε)^C=exp(C√(ln n))=n^o(1)` for every fixed `C`. Thus the allowance
`poly(1/ε)` still leaves the desired size `n^(1+o(1))`. A bound of
`O(log n)` on the random bits, for instance `2 log₂ n`, can give
`n²` seeds. The cited theorem as stated gives no leading constant
of 1 in that bound. For an error at most `n^(−c)` with fixed `c>0`,
the allowance `poly(1/ε)` can absorb a fixed polynomial size, since
`n^B≤(1/ε)^(B/c)`. This leaves an intermediate regime where the
citation needs stronger size information. The example exposes the
inference about sizes and gives no lower bound on all reductions.

[Theorem 5](https://www.wisdom.weizmann.ac.il/~ranraz/publications/Ptwo-prover.pdf#page=4) · [Theorem 10](https://www.wisdom.weizmann.ac.il/~ranraz/publications/Ptwo-prover.pdf#page=6) · [Corollary 16](https://www.wisdom.weizmann.ac.il/~ranraz/publications/Ptwo-prover.pdf#page=14)

## E217 — Clarification — choice of the split exponent

Theorem 14 has an inverse-polylogarithmic floor on the error fed
to the LDRC constructor. If the applicable floor is
`ε≥(log n)^(−α)` with `α>0` fixed, the split written in Corollary 16
with `ε≥(log n)^(−β)` implies it by choosing `0<β≤α`. When the
constructor sees `ε^K` for a fixed positive power `K`, choose
`β≤α/K` instead. The exponent in the split can be fixed this way
before using the construction.

[Theorem 14 and the proof of Corollary 16](https://www.wisdom.weizmann.ac.il/~ranraz/publications/Ptwo-prover.pdf#page=14)
