# Source notes: Amireddy, Behera, Srinivasan, Sudan, Willumsgaard, Low-Degree Testing Over Boolean Slices

Prashanth Amireddy, Amik Raj Behera, Srikanth Srinivasan, Madhu Sudan, Sophus Valentin
Willumsgaard, *Low-Degree Testing Over Boolean Slices*, ECCC TR26-152. We read the version dated
August 21, 2026; numbering below follows it.

[Amireddy–Behera–Srinivasan–Sudan–Willumsgaard, ECCC TR26-152](https://eccc.weizmann.ac.il/report/2026/152/)

See the [notes index](../../ERRATA.md) for the classifications. Each entry is scoped to the cited version.

## E221 — Erratum — proof gap

Let `E` be the disagreement set between the function and the glued
polynomial on the product of the cube and the balanced slice
`{0,1}_{n₀}^{2n₀}`. For each of the `t` selected pairs `(aᵢ,bᵢ)`, let
`Sᵢ = {y : y[aᵢ] ≠ y[bᵢ]}`. Equation (7) gives
`Pr[E | Sᵢ] ≤ δ` separately for each pair. The slice is uniform, so
`Pr[Sᵢ] = 2 · (n₀/(2n₀)) · (n₀/(2n₀−1)) = n₀/(2n₀−1)`.
The local estimates therefore give
`Pr[E ∩ ⋃ᵢ Sᵢ] ≤ ∑ᵢ Pr[Sᵢ]Pr[E | Sᵢ] ≤ δ·t·n₀/(2n₀−1)`.
The printed final display replaces this term by `δ` without controlling how
disagreements are distributed among the domains. The estimate on the
complement still contributes `2^{1−t}`. The corrected argument and its use
in the balanced-slice tester are in the snapshot.
[Lemma 6.1, equations (7)–(9)](https://eccc.weizmann.ac.il/report/2026/152/download/#page=22) · [Corrected distance bound](Lemma61/Assembly.lean#L30) · [Balanced-slice tester](Section7/Theorem11.lean#L26)

## E222 — Erratum — proof gap

Lemma 5.2 shows that the random distance `X∈[0,1]` after completion of
the matching has `E[X] ≥ Δ/2`, where `Δ ≥ ε₀` is the partial distance.
Equation (21) invokes this to claim `Pr[X ≥ ε₀/2] ≥ 1/2`. As a test of
that inference, set `Δ=ε₀∈(0,1)` and take `X=1` with probability
`ε₀/2` and zero otherwise. The expectation is `ε₀/2` and the claimed
probability bound fails. This example concerns the implication from mean
to tail. For the actual matcher, `E[X] ≤ Δ/4 + Pr[X≥Δ/4]` gives
`Pr[X≥ε₀/4] ≥ ε₀/4`. The proof can use this weaker tail since
`ε₀=2^{-20d}` is still exponentially small in `d`.
[Section 7, equation (21)](https://eccc.weizmann.ac.il/report/2026/152/download/#page=30) · [Corrected completion tail](Section7/SmallDistanceTail.lean#L57)
