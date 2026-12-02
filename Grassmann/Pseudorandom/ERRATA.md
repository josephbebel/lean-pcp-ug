# Source notes: Khot, Minzer, Safra, Pseudorandom Sets in Grassmann Graph have Near-Perfect Expansion

Subhash Khot, Dor Minzer, Muli Safra, *Pseudorandom Sets in Grassmann Graph have Near-Perfect
Expansion*, Electronic Colloquium on Computational Complexity, ECCC TR18-006 (2018); conference
version in FOCS 2018. The version read is the ECCC report.

[original ECCC TR18-006, 10 January 2018](https://eccc.weizmann.ac.il/report/2018/006/download/) · [revision 2](https://eccc.weizmann.ac.il/report/2018/006/revision/2/download/)

See the [notes index](../../ERRATA.md) for the classifications. Each entry is scoped to the cited version.

## E22 — Erratum — exact statement

Use a singleton `S` and `a=b=0` for arbitrarily large `ℓ` and
`k≫ℓ`. The formal bound is `Φ(S)≤1−ε`, with density
`ε=1/|Gr_{k,ℓ}|>0`. A vertex has intersection dimension `ℓ` with
itself, whereas adjacency requires dimension `ℓ−1`. Hence `Φ(S)=1`.
The same witness refutes the preceding blanket assertion that a
set of density `ε` contains at least an `ε²` fraction of edges.

The up-down count explains the correction. Put `r=2^ℓ−1`, the
number of `(ℓ−1)`-subspaces per vertex, and
`g=2^{k−ℓ+1}−1`, the number of vertices over each
`(ℓ−1)`-subspace. If `n_T` counts the vertices of `S` over
`T`, then `∑_T n_T=r|S|` and the number of such `T` is
`r|Gr_{k,ℓ}|/g`. Cauchy–Schwarz gives
`∑_T n_T²≥rgε|S|`. The count includes `r|S|` diagonal pairs.
Subtract them and divide by `r(g−1)|S|` to lower-bound the inside
probability by `ε−(1−ε)/(g−1)`. In a nondegenerate interval
`Gr_{k,ℓ}[A,B]` the same count applies after passing to `B/A`,
and the interval stay probability accounts for the remaining factor.
This recovers the constant-density asymptotic estimate. The count
and the counterexample use nonempty sets. The Lean expansion
definition separately assigns expansion one to the empty set.
[Definition 1.5 and Fact 1.7 in the original report](https://eccc.weizmann.ac.il/report/2018/006/download/#page=4) · [Fact 1.11 in revision 2](https://eccc.weizmann.ac.il/report/2018/006/revision/2/download/#page=12) · [Exact Lean inside-probability bound](../Graph/DensityEdgeBound.lean#L190) · [Lean singleton counterexample](Fact17.lean#L307) · [Corrected asymptotic bound](Fact17.lean#L198) · [Empty-set convention](../Graph/Expansion.lean#L62)

## E115 — Erratum — notation typo

In the second display for `V₁` the shifted variables are
`D+σ(B,Z)` and `W+σ(B)`. Reindex the summation of `D,W` by
those shifts. The corresponding change in `V₃` can be removed
by the basis operation using its existing `B,Z` entries. The
shift to remove from the `W` entry is consequently `σ(B)`.
The printed sentence gives `σ(Z)` there.
[Lemma 7.2 proof in the original report](https://eccc.weizmann.ac.il/report/2018/006/download/#page=46) · [Revision 2](https://eccc.weizmann.ac.il/report/2018/006/revision/2/download/#page=54) · [Lean reindexing and bound](Eq30/TermOne.lean#L104)

## E116 — Erratum — printed induction

Each independent variable is read by exactly two factors `λᵢ`.
Condition on all variables except the last and apply Cauchy–Schwarz
to its two factors. Their replacements are
`λᵢ'=(E_last[λᵢ²])^{1/2}`. The printed replacements omit the
square root and the second repeats the first factor's argument
list. With the square roots, `E[(λᵢ')²]=E[λᵢ²]` by averaging
over the remaining variables, so the induction gives the original
product of second-moment norms. Factors reading no variables
pull out as constants, including in the base case.
[Appendix A, Lemma A.4 in the original report](https://eccc.weizmann.ac.il/report/2018/006/download/#page=53) · [Revision 2](https://eccc.weizmann.ac.il/report/2018/006/revision/2/download/#page=63) · [Lean induction](Paper/AppendixA.lean#L197)
