# Source notes: Arora, Khot, Kolla, Steurer, Tulsiani, Vishnoi, Unique Games on Expanding Constraint Graphs are Easy

Sanjeev Arora, Subhash A. Khot, Alexandra Kolla, David Steurer, Madhur Tulsiani, Nisheeth K.
Vishnoi, *Unique Games on Expanding Constraint Graphs are Easy*, Proceedings of the 40th ACM
Symposium on Theory of Computing (STOC 2008), pp. 21–28. We read the extended abstract.

See the [notes index](../../ERRATA.md) for the classifications. Each entry is scoped to the cited version.

## E231 — Erratum — proof step

Write `S` for the event that the edge `uv` is satisfied by the optimal
labeling. Its probability is `1−ε`. The vectors `V_u` and `V_v` selected
by that labeling satisfy `½‖V_u−V_v‖² = η_uv` on `S`, where `η_uv` is
the edge's SDP defect. The same energy is at most `2` on every edge, by
the unit-vector bound. These facts give

```text
E[½‖V_u−V_v‖²] ≤ E[1_S η_uv] + 2ε ≤ E[η_uv] + 2ε.
```

The proof's last display replaces `E[1_S η_uv]` by
`(1−ε) E[η_uv]`. This would require a comparison between the conditional
and unconditional means of `η_uv` that the proof does not give. Even for
nonnegative `η_uv`, choosing `η_uv = 1_S` gives `E[1_S η_uv] = 1−ε`
and `(1−ε) E[η_uv] = (1−ε)²`. The bound above proves the stated item
with its original constants by using `η_uv ≥ 0`.

Source location — [§3, Lemma 3.1, item 2, p. 25](https://www.dsteurer.org/paper/ugexpansion.pdf#page=5)

## E232 — Erratum — typo

Put `x = η/λ`. The last estimate before the conclusion is
`ε ≤ K x log(1/x)` for an absolute `K`. For small `ε`, write
`L = log(1/ε)`. The function `x log(1/x)` increases on `(0,1/e)`.
At `x = aε/L` its value divided by `ε` is
`a(1 + (log L − log a)/L)`, which tends to `a` as `ε → 0`. Choosing
`a < 1/K` gives `x ≥ aε/L` for all sufficiently small `ε`, including
`x ≥ 1/e`. The conclusion is `η = Ω(λε/log(1/ε))`, as in the theorem
statement. The printed `Ω(λε log(1/ε))` in the last sentence is stronger
and does not follow. For example, the preceding estimate allows
`x = ε/L`, since `x log(1/x) = ε(1 + log L/L)`.

Source location — [§4, end of the proof of Theorem 4.3, p. 26](https://www.dsteurer.org/paper/ugexpansion.pdf#page=6)
