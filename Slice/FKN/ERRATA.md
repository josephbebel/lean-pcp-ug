# FKN theorems on the slice and multislice

These source-paper errata notes concern Filmus’s
[*FKN theorem for the multislice*, arXiv:1809.03089v1](https://arxiv.org/pdf/1809.03089v1)
and [*FKN theorem for the slice*, arXiv:1410.7834v3](https://arxiv.org/pdf/1410.7834v3).

## E218 — Erratum — Singleton color classes in the equality characterization

**Statement erratum.** In the 2018 multislice preprint, Corollary 14 extends
the equality characterization to every composition. The tightness lemma
used there assumes that every color class has size at least two.
[Multislice Corollary 14 and preceding tightness lemma](https://arxiv.org/pdf/1809.03089v1#page=11).

On composition `(1,1,2)`, consider the family where the first color occupies
one of two specified positions. A uniform random transposition moves that
color to each other position with probability `1/6`. The family therefore
has expansion `2/6=1/3`, exactly the bound `2(1−α)/(n−1)` at `α=1/2`
and `n=4`. The two singleton class sizes sum to `αn=2`, as required by
the opening condition in Corollary 14. For any candidate dictator
coordinate, fix its color to be the second singleton color. Among the
three remaining positions there is a permitted position and a forbidden
position for the first color, so membership varies while the chosen
coordinate stays fixed. A single-coordinate classification therefore
needs an additional restriction or a treatment of singleton classes.

The same example is `1/4`-balanced and satisfies Lemma 13's near-equality
hypothesis for every positive `ε`. The multislice has 12 words, and every
dictator differs from the example on at least one word. The normalized
distance is therefore at least `1/12`, while the proposed bound is a
constant times `ε/4`. The all-size stability theorem assumes each color
occurs at least twice. The large-size theorem uses balance to guarantee
that condition.
[Lemma 13](https://arxiv.org/pdf/1809.03089v1#page=11) ·
[Lean-checked singleton counterexample](Spectrum/SingletonColorExample.lean) ·
[All-size stability](Spectrum/ExpansionFiniteSizes.lean) ·
[Large-size stability](Spectrum/ExpansionStability.lean)

## E219 — Erratum — Variance coefficient in Lemma 4.4

**Formula correction.** In the displayed equality, the denominator of
the factor multiplying the mean squared coefficient difference should be
`2n` in place of `2(n−2)`.
[Slice Lemma 4.4](https://arxiv.org/pdf/1410.7834v3#page=8).

On the uniform `k`-slice of `{0,1}ⁿ`, put `p=k/n` and center the coefficients
so that `∑ᵢdᵢ=0`. The ordered-distinct-pair average of `(dᵢ−dⱼ)²` is
`2∑ᵢdᵢ²/(n−1)`. The coordinates have variance `p(1−p)` and
distinct-coordinate covariance `−p(1−p)/(n−1)`. Consequently
`Var(∑ᵢdᵢxᵢ)=k(n−k)∑ᵢdᵢ²/[n(n−1)]`, giving the corrected factor.
For `n=4`, `k=2` and `d=(1,−1,0,0)`, the variance is `2/3` and the
mean squared difference is `4/3`. The printed factor would give variance
`4/3`. The upper bound in the lemma still follows from the corrected formula.

## E220 — Erratum — Inclusion-exclusion step in the proof of Lemma 4.10

**Proof correction.** Let `X` count the ones in a given set of `t`
coordinates of a uniform `k`-slice word. The proof uses
`P[X≥2]≥E[C(X,2)−C(X,3)]`. At `X=4`, the integrand on the right is
`2`. Indeed, for `n=1000`, `k=100` and `t=15`, the left side equals
`1−[C(900,15)+100 C(900,14)]/C(1000,15) ≈ 0.45203`, whereas the right
side equals `C(15,2)(100)₂/(1000)₂−C(15,3)(100)₃/(1000)₃ ≈ 0.59777`.
Here `(a)ᵣ` is a falling factorial. These parameters have `tp=3/2`
for `p=k/n`. The displayed proof also uses `t²/2` as a lower bound
for `C(t,2)`. [Slice Lemma 4.10](https://arxiv.org/pdf/1410.7834v3#page=11).

The stated order bound follows by applying Cauchy–Schwarz to `Y=C(X,2)`.
The moment formula is `E[C(X,r)]=C(t,r)(k)ᵣ/(n)ᵣ` for
`r≤min(t,k)`, and the moments vanish above that range. For `k,t≥2`,
`EY≥(tp)²/8`. Each further hit probability is at most `p`, so
`E[Y²]=EY+6E[C(X,3)]+6E[C(X,4)]≤(1+2tp+(tp)²/2)EY≤(41/8)EY`.
It follows that `P[X≥2]≥(EY)²/E[Y²]≥(tp)²/41`.
