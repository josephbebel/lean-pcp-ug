# Source notes: Dinur and Reingold, Assignment Testers: Towards a Combinatorial Proof of the PCP Theorem

Irit Dinur and Omer Reingold, *Assignment testers: towards a combinatorial proof of the PCP
theorem*, SIAM J. Comput. 36(4), 2006 (preliminary version FOCS 2004). We read the version dated
January 29, 2006.

[Dinur–Reingold, January 29, 2006](https://www.wisdom.weizmann.ac.il/~dinuri/mypapers/pcptesters.pdf)

See the [notes index](../../ERRATA.md) for the classifications. Each entry is scoped to the cited version.

## E11 — Erratum — proof gap

Proposition A.2 aims to deduce soundness for arbitrary tables by randomly replacing each
rotation orbit with a rotation-consistent table. For example, take tuples of length two
and an alphabet containing bits. Let the input table return `(0,1)` on the constant tuple
`(v,v)`. That tuple is its entire orbit. Equivariance would require its answer to be fixed
by swapping the two coordinates, but both `(0,1)` and its rotation `(1,0)` fail that test.
The recipe cannot produce the claimed table. This obstruction singles out the reduction
step. The revised test can instead keep the distinguished position as part of its state,
`(j,z)` with `z_j=x`, so rotating also moves the marked position.

Source location — Figure 3, §4 rotation consistency, Appendix A Proposition A.2

## E12 — Erratum — substitution typo

Write `λ = λ(A₀) > 0`. Proposition A.11 bounds `max_z P_a(z)` by
`1/(16 |S_a| λ²)`. Since `P_a` is a probability distribution,
`∑_z P_a(z)² ≤ (max_z P_a(z)) · ∑_z P_a(z) = max_z P_a(z)`.
Thus the mixing error term is
`λ√(|S_a| · ‖P_a‖₂²) ≤ λ√(1/(16λ²)) = 1/4`. The printed substitution
`λ√(λ²/16)` has the reciprocal reversed. The corrected algebra is
[`lam_mul_sqrt_le_quarter`](Aggregation/Mixing.lean#L231).

Source location — Appendix A, Proposition A.11 and closing line of proof of Lemma A.9, PDF p. 54
