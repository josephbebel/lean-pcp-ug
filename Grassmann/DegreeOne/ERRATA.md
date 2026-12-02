# Boolean degree-one functions on some classical association schemes

This source-paper errata note concerns Filmus and Ihringer’s
[arXiv:1801.06034v4](https://arxiv.org/pdf/1801.06034v4).
The examples and finite checks below are self-contained.

## E114 — Erratum — Theorem 1.5 fails on a hyperbolic quadric

**Statement erratum.** Theorem 1.5 says that Boolean degree-one functions on the
stated polar Grassmann graphs are disjoint unions of restrictions of trivial
Boolean degree-one functions from the ambient Grassmann graph. Its ambient
notation has a fixed second parameter of `2`, and the counterexample below takes
`k=2` so that it applies even with that parameter read literally. The example
is among the functions listed in part (e) of the more detailed Theorem 5.2.
[Theorem 1.5](https://arxiv.org/pdf/1801.06034v4#page=2),
[Theorem 5.2](https://arxiv.org/pdf/1801.06034v4#page=13).

Work over `F₂⁸` with quadratic form `Q(x)=x₀x₁+x₂x₃+x₄x₅+x₆x₇`.
Let `p=⟨e₀⟩`. For a totally singular 2-space `U` set
`F(U)=1[U≤p⊥]−1[p≤U]`, where `p⊥` is taken with respect to the polar
bilinear form of `Q`. If `p≤U`, total singularity gives `U≤p⊥`,
so `F` is Boolean. Both terms are restrictions of ambient degree-one functions.
For the hyperplane term, the sum of the point indicators over the points of a
hyperplane is `3` when the 2-space lies inside it and `1` otherwise.

The finite check below enumerates all `1,575` vertices and all distinct
restrictions of the trivial ambient Boolean functions listed in Section 4. Each
nonempty restriction meets the complement of the `420`-vertex support of
`F`. Every constituent of a union representing that support would have to lie
inside it.
[Ambient classification in Theorem 4.1](https://arxiv.org/pdf/1801.06034v4#page=7).

```python
def quadratic(x):
    return sum((x >> i & 1) * (x >> (i + 1) & 1) for i in range(0, 8, 2)) % 2


def dot(x, a):
    return (x & a).bit_count() % 2


points = range(1, 256)
vertices = sorted({
    tuple(sorted((x, y, x ^ y)))
    for x in points
    for y in range(x + 1, 256)
    if quadratic(x) == quadratic(y) == quadratic(x ^ y) == 0
})
assert len(vertices) == 1575
full = (1 << len(vertices)) - 1
point = {
    q: sum(1 << i for i, line in enumerate(vertices) if q in line)
    for q in points
}
hyperplane = {
    a: sum(1 << i for i, line in enumerate(vertices)
           if all(dot(u, a) == 0 for u in line))
    for a in points
}

# The hyperplane p-perpendicular has second coordinate zero.
support = hyperplane[2] & (full ^ point[1])
assert support.bit_count() == 420

restrictions = {0, full, *point.values(), *hyperplane.values()}
restrictions.update(
    point[q] | hyperplane[a] for q in points for a in points if dot(q, a)
)
restrictions |= {full ^ mask for mask in restrictions}
assert len(restrictions) == 35342
assert all(mask == 0 or mask & (full ^ support) for mask in restrictions)
```

## E247 — Erratum — Theorem 5.2 omits rank-three examples

The case `(n, k) = (3, 2)` needs additional forms. Two nondegenerate
hyperplanes can have disjoint sets of totally singular 2-spaces, so the
union of their sections can be Boolean degree one. Ihringer and Rodgers
already identified this correction and point to the broader formulation
in Conjecture 5.1. [Theorem 5.2](https://arxiv.org/pdf/1801.06034v4#page=13) ·
[Ihringer and Rodgers, Section 3.10 of arXiv v2](https://arxiv.org/html/2312.02397v2#S3.SS10)

For an explicit example, write vectors of `F₂⁶` as `(a, b)` with
`a, b ∈ F₂³`, and take `Q(a, b) = a · b`. Let `H₁` have equation
`a₀ + b₀ = 0` and `H₂` have equation `a₁ + b₁ + b₀ = 0`.
For a totally singular 2-space `U`, set
`F(U) = 1[U ≤ H₁] + 1[U ≤ H₂]`. A hyperplane section indicator is
`(m − 1)/2`, where `m` counts the nonzero vectors of `U` in the
hyperplane. This is an affine combination of point indicators since
`m` is either 1 or 3. The two sections are disjoint and each contains
15 spaces, so `F` is Boolean degree one and has support size 30.

The ambient polar space has 105 totally singular 2-spaces. A point
lies on nine, an ambient hyperplane contains 15 or 33, and a point's
perpendicular hyperplane contains 33. The point branches in forms
(c)–(e) are pairwise disjoint. They are disjoint from the hyperplane
branch in (d) by nonincidence and from the degenerate branch in (e) by
noncollinearity with its defining point. The degenerate branch
contributes `33 − 9 = 24`. Consequently every listed form has size
congruent to 0 or 6 modulo 9. Complementation preserves those two
residues because `105 ≡ 6 (mod 9)`. The support sizes 30 and 75 of
the example and its complement are both congruent to 3.

Lean verifies the rank-three example, including Boolean degree one
and the exclusion of the five forms in both orientations. It proves
the corrected classification in both directions. Every Boolean degree-one
function, up to complement, is a disjoint union of basic sections, and
each such union has Boolean degree one. The standalone check below
independently enumerates the two-dimensional spaces using their three
nonzero vectors.
[General-range theorem](Polar/Classification.lean) ·
[Rank-two theorem](Polar/RankTwoClassification.lean) ·
[Rank-three counterexample](Polar/RankThreeCounterexample.lean) ·
[Disjoint sections](Polar/RankThreeForms.lean) ·
[Corrected rank-three classification](Polar/RankThree/Classification.lean)

```python
from itertools import combinations


def parity(x):
    return x.bit_count() % 2


def quadratic(x):
    return parity(x & (x >> 3))


# Encode (a, b) as 8*a + b, with the zeroth components in the low bits.
points = [x for x in range(1, 64) if quadratic(x) == 0]
planes = {frozenset((x, y, x ^ y))
          for x, y in combinations(points, 2) if quadratic(x ^ y) == 0}
assert len(points) == 35
assert len(planes) == 105
assert {sum(p in plane for plane in planes) for p in points} == {9}

sections = {
    a: {plane for plane in planes if all(parity(a & x) == 0 for x in plane)}
    for a in range(1, 64)
}
assert {len(section) for section in sections.values()} == {15, 33}
assert {len(sections[((p & 7) << 3) | (p >> 3)]) for p in points} == {33}
h1, h2 = sections[9], sections[19]
assert len(h1) == len(h2) == 15
assert h1.isdisjoint(h2)
assert len(h1 | h2) == 30
```
