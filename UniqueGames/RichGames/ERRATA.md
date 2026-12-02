# Source notes: Braverman, Khot, Minzer, On Rich 2-to-1 Games

Mark Braverman, Subhash Khot, Dor Minzer, *On Rich 2-to-1 Games*, ECCC TR19-141. We read the ECCC
report; numbering below follows it.

See the [notes index](../../ERRATA.md) for the classifications. Each entry is scoped to the cited version.

## E15 — Erratum — range in Theorem 2.13

Theorem 2.9 on permutations inherits `d ≤ n` from Definition 2.7.
The degree definition for two-to-one maps in Theorem 2.13 also allows
`d ≤ n`, while Definition 2.11 tests the conditional second moment
after fixing `2d` distinct target fibers, or `4d` distinct source
positions. For `n/2 < d ≤ n` there are no such choices. The constant
function `F ≡ 1` satisfies the pseudorandomness condition vacuously,
and for `ε = 2^(-80d²−1)` its claimed fourth-moment bound reads
`1 ≤ 2^(160d²) ε² = 1/4`.

The transfer proof works with the additional range `2d ≤ n`. Each
two-to-one map lifts to `2^n` permutations by ordering the two elements
of every fiber independently. The uniform law thus pushes forward to
the uniform law. A monomial fixing `a` complete fibers lifts to a sum
over their `2^a` orientations, with each summand fixing `2a` positions.
The lifted function has degree at most `2d`. A conditioning on up to
`2d` distinct permutation positions specifies membership in at most
`2d` target fibers in the two-to-one map. For each compatible map, the
number of lifts satisfying the specified positions is the same, since
each fiber touched has its orientation forced. Complete the partially
specified fibers and extend to `2d` full fibers. There is room for this
extension because `2d ≤ n`. Averaging the conditional second-moment
bound over all completions gives pseudorandomness for the permutation
lift. Theorem 2.9 at degree `2d` then gives the stated constant
`2^(40(2d)²)=2^(160d²)` with the corrected range.

Source location — [Definitions 2.7–2.10 and Theorem 2.9](https://eccc.weizmann.ac.il/report/2019/141/download/#page=9) and [Definition 2.11, Remark 2.12 and Theorem 2.13](https://eccc.weizmann.ac.il/report/2019/141/download/#page=10)

## E242 — Erratum — proof coverage

The two lemmas promise an influence bound for all dimensions, with
the Fourier-tail threshold `γ` independent of the degree `d`. The
proof of Lemma 4.9 invokes Theorem 2.13 at degree `2d` after fixing a
fiber, so the corrected range requires `4d ≤ n−1`. In §4.5 the bound
on the sum of fourth powers of influences absorbs `1/√n` into `τ³`,
where `τ` is the degree-`d` influence threshold. The printed argument
therefore needs a separate step below a dimension threshold depending
on `d` and the selected large-dimension parameters.

The exponentially small additive term in Lemma 4.8 can be kept through
the large-dimension estimate. Write it as `ξ_n`, and write
`S=E[G²]` and `M=E[G]` for the first two moments of the nonnegative
influence variable. The balance cutoff in each pullback depends on its
target string, since every symbol count doubles, so it is constant as
`π` varies for that string. The degree-`d` Fourier truncation then
gives an influence variable of degree at most `2d` by completing the
partially specified fibers of each monomial. Use a pseudorandomness
threshold `C S+ξ_n` in the fourth-moment bound. For degree `2d`, repeat
the conditional estimate of Lemma 4.8 with `4d` full fibers of the
remaining map, or `8d` distinct source positions, as required by
Definition 2.11. Then `E[G⁴]≤C'(S+ξ_n)²`. Hölder gives
`S³≤M² E[G⁴]`. If `S≥ξ_n`, division yields `S≤4C'M²` when `S>0`.
If `S<ξ_n`, the additive upper bound already holds. Thus
`E[G⁴]≤C''(M⁴+ξ_n²)`. For fixed `d,m,K` the term `nξ_n²` tends
to zero, which is the additive loss after taking the union bound over
restricted coordinates for a fixed influence target.

For the small-dimension step, let `J` contain exactly the source
coordinates with degree-`d` influence greater than `τ`. Write
`g = E[f | x_J]` and `u=f−g`. The Fourier terms surviving in `u` all
use at least one coordinate outside `J`. Hence under the uniform
law,

```text
E[u²] ≤ ‖f^{>d}‖²₂ + Σ_{i∉J} I_i^{≤d}[f] ≤ γ+2nτ.
```

Since `f,g ∈ [0,1]`, one has `|u|≤1`. The influence of a restricted
coordinate with fiber disjoint from `J` is the same for `f|_π` and
`u|_π`, and it is bounded by `E_x[u(π⁻¹x)²]`. For a uniform `π` and
uniform `x`, fix the balance constant `K` large enough that the pullback
is imbalanced with probability at most `δζ/4`. In fact the count of
each symbol in the pullback is twice a binomial count with variance
at most `n/m` before doubling, so Chebyshev and a union bound give
`4m/(K log m)` for the imbalance probability. On balanced inputs
Lemma 4.2 bounds the pullback density relative to uniform by a
constant `C(K,m)`, uniformly in `n`. Enlarging this constant by the
maximum finite density ratio covers any finite initial range needed
by the multinomial estimate. Thus the expected restricted influence
bound is at most `C(K,m)(γ+2nτ)+δζ/4`.

Choose `γ` so that `C(K,m)γ ≤ δζ/4` and so it meets the
large-dimension requirement. Choose a threshold `τ_large` for that
argument and a corresponding dimension cutoff `n₀`. Now decrease
`τ` to ensure `2C(K,m)n₀τ ≤ δζ/4`. The large-dimension conclusion
persists, since decreasing `τ` shrinks the bad event in Lemma 3.1
and strengthens the assumption of Lemma 3.2. For `n≤n₀`, Markov
bounds the probability of a restricted influence greater than `δ`
on any fiber disjoint from `J` by `ζ`. Lemma 3.2 has `J` empty. This
supplies the missing dimension range with `γ` chosen before `d`.

Source location — [§3, Lemmas 3.1–3.2](https://eccc.weizmann.ac.il/report/2019/141/download/#page=11), [§4.3, proof of Lemma 4.9](https://eccc.weizmann.ac.il/report/2019/141/download/#page=16), and [§4.5, proofs of Lemmas 3.1–3.2](https://eccc.weizmann.ac.il/report/2019/141/download/#page=18)

## E16 — Erratum — local proof estimate

Remark 4.3 removes the final pair of equal symbols, asserting that
the shortened string is `(K+1)`-roughly balanced. The radius for
alphabet size `m` and length `2n` is `√(K log(m) n/m)`. Take
`m=2`, `n=16`, `K=8/log 2`, and counts `(8,24)`, with the prescribed
last pair having the first symbol. The counts are even and such a
string is possible under the conditioned law by pairing identical
symbols. The radius is 8 around mean 16. Removing the last pair gives
counts `(6,24)`, with deviation 9 around mean 15, exceeding the proposed
radius `√((8+log 2)·15/2)`.

Let `B=√(K log(m) n/m)`. The new deviation is at most `B+2` since
each count changes by 0 or 2 and its center by `2/m`. For `n≥2`,
`(B+2)²≤2B²+8` and `n≤2(n−1)`. Thus
`K'=4K+8m/log(m)` suffices for the shorter string uniformly in `n`.
For `n=1` its length is zero. The argument comparing to uniform can
use the enlarged balance constant. The same bound allows a change
of up to two entries at fixed length, as needed for the difference
inside Lemma 4.6.

Source location — [Remark 4.3](https://eccc.weizmann.ac.il/report/2019/141/download/#page=12) and [proof of Lemma 4.6](https://eccc.weizmann.ac.il/report/2019/141/download/#page=13)

## E19 — Erratum — proof constants and range

For total size `N`, initial counts `v_i` and removed counts `u_i`, let
`u=Σ_i u_i`. The ratio of the shortened to the original multinomial
is `∏_i (v_i)_(u_i)/(N)_u`, using falling factorials. Lemma A.3's
proof estimates the reciprocal and assigns its bounds to the ratio
in the statement. Taking reciprocals gives valid constants
`c=(20r)^(-rt)` and `C=2^(rt)` for `r` counts and `u_i≤t`.

There are two more range checks in the application. Lemma A.3 uses
`v_i≥N/(10r)` for sufficiently large `N`. Lemma 4.7 instead has
`r=m²`, with at least `2n/(20m²)` occurrences of each pattern. For
the initial counts `v_i` at length `2n`, and the halved counts `v_i/2`
at length `n`, this supplies `N/(20m²)`. Under `v_i≥N/κ` and
`2κu≤N`, every factor in the product of falling factorials is at
least `N/(2κ)`, so the ratio is at least `(2κ)^(-u)`. The upper bound
`2^u` uses only `2u≤N`, since the numerator is at most `N^u` and the
denominator is at least `(N/2)^u`. Apply the lower bound with
`κ=20m²` to the shortened denominator of the probability formula,
with `N=2n` and `u=2d`. Apply the upper bound to its numerator, with
`N=n` and `u=d`. For `n≥40m²d` the combined density factor is at most
`2^d(40m²)^(2d)` on typical pairs. The count argument concerns pairs
compatible with the prescribed fibers, since other pairs have
conditioned probability zero.

In the probability formulas (1) and (2), the ratios of multinomials
give the respective probabilities that the sampled matching is
compatible with the pattern classes. Both formulas need the common
factor `m^(-2n)` to give the stated probabilities of the actual pair
of strings. Given a compatible map, exactly one pair of `n`-strings
has the required pullbacks. Hence the common factor cancels from the
density comparison. For instance at `n=1`, any two constant strings
with ordered symbols `(a,b)` have probability `1/m²`, while the
compatibility ratio is one.

For smaller `n`, conditioning on a nonempty set of maps multiplies
any event's probability by at most the reciprocal of the conditioning
event. Under the uniform map law this is at most the number of maps,
which is at most `n^(2n)`. In the finite range `d≤n<40m²d` this is
bounded by a constant depending only on `d,m`, as required by Lemma
4.7. When `d=0` no fibers are prescribed.

Source location — [§4.2, Lemma 4.7](https://eccc.weizmann.ac.il/report/2019/141/download/#page=14) and [Appendix A, Lemma A.3](https://eccc.weizmann.ac.il/report/2019/141/download/#page=24)

## E20 — Clarification

Lemma 4.7's set `A` contains the final `d` pairs. In Lemma 4.8 its
new set `A` contains the preceding `d−1` pairs, and the final pair is
already fixed to be the fiber of `n`. Thus its two expectations are
under the laws with all `d` prescribed pairs and with only the final
pair prescribed, respectively.

This matters when turning the square of the influence into an
expectation under a law on pairs of strings. Let `e` have ones in the
prescribed final pair and zeros elsewhere. Define
`h(z)=(g(z)−E_s[g(z+s e)])²` for uniform alphabet shift `s`. The
influence `I_n[g|_π]` is the expectation of `h(π⁻¹x)` over uniform
`x`. Fixing the final fiber ensures it uses the same `h` for every
sampled `π`. Squaring gives the expectation of `h(z₁)h(z₂)` for the
two pullbacks of independent `x₁,x₂` through a common `π`. With an
unrestricted final fiber the direction `e` would depend on `π`, and
the expression would need the joint law including `π`.

On typical pairs the same multinomial comparison used in Lemma 4.7
can be applied starting after removal of the final pair, and removing
the `d−1` further pairs. This compares the two conditioned laws in
equation (3). The paper then estimates atypical pairs separately.

Source location — [Lemmas 4.7–4.9](https://eccc.weizmann.ac.il/report/2019/141/download/#page=14)
