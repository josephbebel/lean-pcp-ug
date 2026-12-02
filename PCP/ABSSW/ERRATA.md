# Source notes on A Simple Algebraic Proof of the PCP Theorem

Prashanth Amireddy, Amik Raj Behera, Srikanth Srinivasan, Madhu Sudan and
Sophus Valentin Willumsgaard, *A Simple Algebraic Proof of the PCP Theorem*.
The notes distinguish the August 2026 report from arXiv:2608.17429v2.

## E139 — Erratum — historical all-one low-degree check

The August version of Fact 2.7, Lemma 3.3 and Algorithm 5 uses an
all-one test on `0` and the powers of a primitive `(c+1)`-st root
of unity. The test on a univariate function `p` is
`p(u)+Σ_(i=1)^(c+1) p(u+ζ^i v)`. The converse claiming that
acceptance forces degree at most `c` fails in characteristic two.

Set `N=c+1`, odd as `c` is even, and take `p(X)=X^(N+1)`. The
constant-in-`v` coefficient is `1+N=0`. At each index `j>0`, the
root-of-unity sum is zero unless `N|j`, by summing a geometric
progression. For `N≥3` the only possible remaining index is `j=N`.
Its binomial coefficient is `N+1`, also zero in characteristic
two. A concrete example is `c=2` and `p(X)=X^4` over a field
`F_(2^(2a))` with `a≥2`, which has primitive cube roots. The test
always accepts. A polynomial of degree at most 2 can agree with
`X^4` at at most four points, by the root bound for their difference.
Taking `a` arbitrarily large also meets any fixed field-size floor
at `c=2`.

The later version uses distinct nodes from the full multiplicative
generator and interpolation weights. For distinct nodes `z_i`, the
coefficient of `Z^(c+1)` in the interpolant through `c+2` values
`v_i` is `Σ_i v_i/∏_(j≠i)(z_i−z_j)` by the Lagrange formula. This
explains the weighted local check. The earlier counterexample uses
the old nodes and all-one weights. Version 2 credits Troy Lee
with pointing out the earlier problem in Lemma 3.3.

[Lean counterexample for `c=2`](LDT/Warmup.lean#L328) · [Corrected Section 7 verifier guarantee](Section7/FinalTheorem.lean#L29)

[August version, Fact 2.7 and Lemma 3.3](https://arxiv.org/html/2608.17429v1#S2) · [Revised definitions and acknowledgment](https://arxiv.org/html/2608.17429v2)

## E140 — Unresolved — soundness transfer for the expanded verifier

Appendix E describes Algorithm 9 as essentially equivalent to
Algorithm 8 and lists the corresponding subroutines. It also uses
degree-three encodings where Algorithm 8 can use degree-one
encodings. Algorithm 9 shares sampling within its expanded checks.
Agreement of the subroutines' intended roles does not identify
their event probabilities on arbitrary alleged proofs.

To transport a positive lower bound on rejection, one sufficient
argument is to convert any Algorithm 9 proof word `w` into an
Algorithm 8 proof word `h(w)` and prove
`Pr[R₈(h(w))] ≤ C Pr[R₉(w)]` for a uniform constant `C`, where
`R_i` is rejection by Algorithm `i`. Independence between rejection
events is unnecessary. For example, bounds of this direction for
every Algorithm 8 check would suffice by the union bound. A bound
comparing only the Hadamard check with its counterpart can be used
in that argument, but leaves the other checks to compare. Honest
proof equivalence alone gives completeness. The proof of the main
soundness guarantee in §7 analyzes Algorithm 8.

There are two separate details in such a comparison. A uniform
affine degree-one Hadamard query has an independent constant bit `s`
and homogeneous part `L`. An implementation using `s+L` samples
the whole degree-one query space, while fixing `s=0` samples a
single slice. Also, restricting an arbitrary degree-three word to
degree-one queries discards all its values at higher-degree queries.
For example, a single word value at a degree-two monomial can be
flipped without changing that restriction. Bounds for checks that
read such values need their own argument.

[Appendix E, comparison of Algorithms 8 and 9](https://arxiv.org/html/2608.17429v2#A5) · [Algorithm 8 and its analysis](https://arxiv.org/html/2608.17429v2#S7)

## E245 — Formalization note — the margin for an arbitrary grid

Theorem 6.1 states a rejection lower bound of the form
`Ω_c(1)−2d'|H|/q−δ`, with `q=|F|`. Appendix D uses the
degree bound `d'|H|` on the difference of the substituted certificate
and input polynomial, and needs their disagreement probability below
the polynomial-identity threshold `1−d'|H|/q`. At `H=F` this threshold
is `1−d'`, which is nonpositive for positive `d'`. A lower bound on
`q` in terms of the degree alone cannot make that threshold positive
when the grid grows with the field. A uniform positive-soundness
statement using this route needs an explicit field-to-grid margin.
Section 7 chooses `|H|=h`, `D=c₂hm`, and the field size together so
the loss tends to zero at the degree scales used by the verifier.

[August version, Theorem 6.1](https://arxiv.org/html/2608.17429v1#S6) · [Proof in Appendix D](https://arxiv.org/html/2608.17429v1#A4) · [Verifier parameters](https://arxiv.org/html/2608.17429v1#S7)
