# Source notes: Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan, Short PCPs Verifiable in Polylogarithmic Time

Eli Ben-Sasson, Oded Goldreich, Prahladh Harsha, Madhu Sudan and Salil Vadhan, *Short PCPs
Verifiable in Polylogarithmic Time*. Conference version in CCC 2005. The version read is the full
version dated August 25, 2006.

[BGHSV, full version, August 25, 2006](https://people.seas.harvard.edu/~madhusudan/papers/2005/bghsv2-full.pdf)

See the [notes index](../../ERRATA.md) for the classifications. Each entry is scoped to the cited version.

## E6 — Erratum — false universality statement

At fixed `t`, condition (2) checks that `f_extract` of the color at each
specified input cell yields the corresponding bit. Its graph and
coloring constraints are unchanged when the supplied word is shortened,
so a coloring for an input also witnesses its prefix. At `t=3`,
both lengths 5 and 6 are below 8 and have the same ceiling base-two
logarithm. Take a fixed machine that moves right six cells, halts on a
1 there, and loops otherwise. The input of length six ending in 1
halts within eight steps, and its prefix of length five leaves a blank
at that position. By the forward direction, the accepted word gives a
coloring, which also satisfies the printed checks for the nonhalting
prefix. The corrected condition also requires the unused input cells to
extract to the blank symbol. See
[`exists_deBruijnColoringUniversal_corrected`](Coloring/DeBruijnEmbedding.lean#L2074).

Source location — Definition 4.3 condition (2), Theorem 4.4, Lemma 4.7 proof

## E8 — Erratum — proof gap

Item 6 requires unchanged symbols outside the fitted window. With block
width `w=2^(t−i)` and a window starting at offset 0, block 3 is inside the
window `[0,4w)`, and block 4 is outside. The same changed cell triple
and the same pair of window offsets give the same arguments to the
printed `ψ₂` in both blocks. This predicate cannot impose the
position-dependent condition. Adding the block index `⌊k/w⌋` supplies the
missing information in the corrected
[`lemma4_6`](Coloring/BoundedHalting.lean#L855).

Source location — Lemma 4.6 items 5–6 and wrapping-window definition in Lemma 4.5

## E7 — Erratum — false universality statements

Condition (2) in both variants checks the extracted value of the
assignment polynomial at `I_t(k)` for each supplied input position
`k`. At fixed admissible `t` and `m`, the field, constraints and
input map are unchanged when the input is shortened. The same
polynomial therefore witnesses both the length-six word and its
nonhalting length-five prefix in [E6](#e6--erratum--false-universality-statement).
The corrected equivalences require blank extraction after the supplied
prefix. See [`theorem6_2`](CSP/Universality.lean#L4588) and
[`theorem6_4`](CSP/Universality.lean#L5594).

Source location — Definitions 6.1 and 6.3 condition (2), Theorems 6.2 and 6.4

## E9 — Erratum — notation

Item 7 gives `I_t : [2^t] → H_t` as a bijection, and condition (2) evaluates
an `m`-variate polynomial at `I_t(k)`. The codomain therefore needs to be
`H_t^m`. With `h=⌈(t+3)/m⌉` there are `2^(mh) ≥ 2^(t+3)` such tuples,
so the map is an injection, or a bijection onto the input locations
in its image.

Source location — Definition 6.3 item 7 and condition (2)

## E10 — Erratum — proof gap

The proof chooses `t=⌈T/K⌉` and forms a word of length `tK+T`, but then
invokes the verifier specification with a `2T` input slot. For
`T=5,K=2` the lengths are 11 and 10. The fix is to use the actual
implicit length, including its effect on the verifier parameters.
The rounding inequalities `T ≤ tK < T+K` and admissibility
`|x|+K ≤ T` imply `|x|+tK+T ≤ 3T`, giving a constant-factor
change. These bounds are written in
[`repeatedInputCount_mul_bounds`](Spec/Proposition72.lean#L114)
and [`repeatedInputLength_le_three_mul`](Spec/Proposition72.lean#L106).

Source location — Proposition 7.2, Step 1 and immediately preceding choice of repetition count
