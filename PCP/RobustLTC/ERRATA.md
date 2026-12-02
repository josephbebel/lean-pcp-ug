# Source notes: Ben-Sasson and Sudan, Robust Locally Testable Codes and Products of Codes

Eli Ben-Sasson and Madhu Sudan, *Robust Locally Testable Codes and Products of Codes*.
Conference version in RANDOM 2004. The version read is the full version, arXiv:cs/0408066v1;
theorem numbers below are those of that version as compiled from its source (full-version
switch on).

[Ben-Sasson–Sudan, arXiv:cs/0408066v1](https://arxiv.org/abs/cs/0408066v1)

See the [notes index](../../ERRATA.md) for the classifications. Each entry is scoped to the cited version.

## E4 — Erratum — proof hypotheses

The theorem assumes `d/n ≥ 1−1/(7m)`. Lemma 4.3 requires the stronger
`d−1 ≥ (1−1/(10m))n`. At `m=4`, a Reed–Solomon code with 35 coefficients and
1000 evaluation points has minimum distance `966`: a nonzero polynomial of degree at most
34 has at most 34 roots, and the product of 34 chosen linear factors has exactly 34.
Then `966/1000 ≥ 27/28`, whereas `d−1=965<975`.

The printed premise `n=p(k)` also permits `m=4` throughout a family. For example, take
Reed–Solomon codes with `n=32k` over fields of sufficient size. Their relative distance is
`(31k+1)/(32k) ≥ 27/28`, but `n=N^(1/4)` when `N=n^4`. The proof's
`O(n²/α^O(log₂ m))` query estimate does not give a polylogarithmic estimate in `N` for
this family. The snapshot's [family theorem](Final.lean#L691) uses the finite distance
condition and an explicit polylogarithmic size premise. The distance of the tensor power
itself is unaffected by these proof gaps: the printed bound gives
`(d/n)^m ≥ (1−1/(7m))^m ≥ 6/7` by Bernoulli's inequality.

Source location — Theorem 2.7, Lemma 4.3 and closing Section 4 proof

## E3 — Erratum — reversed inequality

Theorem 2.6 requires `((d−1)/n)^j ≥ 7/8` for each tensor tester to which it is applied.
Lemma 4.2 invokes it at `j=3,4`. Since `0 ≤ (d−1)/n ≤ 1`, the lower bound for
the fourth power implies the lower bound for the third. The lemma's printed upper bound
has the opposite direction. [`fourTwo_soundness`](Composition.lean#L170) uses the lower bound
stated in the proof.

Source location — Lemma 4.2 and its proof, Theorem 2.6
