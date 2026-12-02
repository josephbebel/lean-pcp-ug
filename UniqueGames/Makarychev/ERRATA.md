# Source notes: Makarychev, Makarychev, How to Play Unique Games on Expanders

Konstantin Makarychev, Yury Makarychev, *How to Play Unique Games on Expanders*,
arXiv:0903.0367v1 (2009). We read version 1.

See the [notes index](../../ERRATA.md) for the classifications. Each entry is scoped to the cited version.

## E17 — Formalization note

The paper uses the second Laplacian eigenvalue `λ_G`, which requires at
least two vertices. The Lean gap inequality compares average squared
profile differences across edges and across all vertex pairs. On a
singleton both averages are zero. Both sides of the cut inequality
also vanish, since every cut has an empty side. Thus on this
domain both predicates allow arbitrary positive constants.

For a concrete witness, take one vertex with a self-loop whose constraint
swaps the two labels. Every labeling fails. Assign the orthogonal SDP
vectors `(3/5,0)` and `(0,4/5)` at that vertex. Their squared norms sum to
one, and the swap has zero correlation, so the SDP defect is `1`.
For any proposed `c,C > 0`, take `λ = max(1,1/c)` and `h = C+1`.
The generalized inequalities hold and the claimed lower bound on the
value becomes `1−C/(C+1)>0`. The source's eigenvalue definition excludes
this game. The formalization states the graph-domain condition explicitly
with `Nontrivial V`. Its theorem gives existence of a labeling and the
corresponding value bound, and its counterexample proves the failure when
the condition is dropped.
[Lean theorem](Main.lean#L424) · [Lean counterexample](Main.lean#L323)

For a graph with at least two vertices, in the uniform symmetric
orientation of undirected edges, the probability of an edge leaving
`S` is `#crossing/(2·#edges)`. The source divides by `#edges` and both
conventions divide by the same ratio `min(|S|,|Sᶜ|)/|V|`. Thus the optimal
Lean `h` is `h_G/2`, with values `1` and `2` respectively on `K₂`. With
uniform endpoint marginals the probability of leaving a singleton is at
most `1/|V|`, which gives `h ≤ 1` in the Lean convention. The source has
`h_G ≤ 2`, so its last bound `100ε/(h_G R) + 64ε` is at most
`(100/R+128)ε/h_G` for its fixed `R`. Both conventions give the same
approximation form up to the absolute constant.
[Lean cut and expansion definitions](Basic.lean#L40)

Source location — [§1.1, definitions](https://arxiv.org/pdf/0903.0367v1#page=1) ·
[Theorem 2.10](https://arxiv.org/pdf/0903.0367v1#page=7) ·
[End of its proof](https://arxiv.org/pdf/0903.0367v1#page=8)
